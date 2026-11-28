#!/usr/bin/env python3
"""Search and independently verify disjoint, resumable chunks of the ternary family."""

import argparse
from concurrent.futures import as_completed, ThreadPoolExecutor
import csv
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Event
from time import perf_counter


HERE = Path(__file__).resolve().parent
VERIFIER = HERE / "verify_width_eighteen_search.py"
MANIFEST_FIELDS = (
    "start_mask", "stop_mask", "count", "first_endpoint", "last_endpoint",
    "distinct_primes", "primes_at_most_34", "primes_above_square_root",
    "compressed_bytes", "raw_sha256", "gzip_sha256", "file",
)


def sha256(path: Path, *, decompress: bool = False) -> str:
    open_input = gzip.open if decompress else open
    with open_input(path, "rb") as stream:
        result = hashlib.sha256()
        for block in iter(lambda: stream.read(1 << 20), b""):
            result.update(block)
    return result.hexdigest()


def write_json_atomic(path: Path, data: dict) -> None:
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(data, sort_keys=True) + "\n", encoding="utf-8")
    temporary.replace(path)


def check_survivor(stderr: str, output: Path, halt: Event) -> None:
    halt.set()
    match = re.search(r"Candidate witness (\d+) at mask (\d+)", stderr)
    if match is None:
        raise RuntimeError(f"Search stopped without a parseable candidate: {stderr.strip()}")
    endpoint, mask = map(int, match.groups())
    print(f"Candidate at mask {mask}: {endpoint}. Starting independent verification.", flush=True)
    check = subprocess.check_output([
        sys.executable, "-B", str(VERIFIER), "--candidate", str(endpoint),
    ], text=True)
    data = json.loads(check)
    data["mask"] = mask
    report = output / f"candidate_{mask:08d}.json"
    write_json_atomic(report, data)
    if data["witness"]:
        print(f"Verified full width-18 witness {endpoint} at mask {mask}. See {report}", flush=True)
    else:
        print(f"Independent verification excluded candidate {endpoint}. See {report}", flush=True)
    raise RuntimeError(f"Stopped after candidate at mask {mask}. See {report}")


def process_chunk(args: argparse.Namespace, start: int, stop: int, halt: Event) -> dict | None:
    if halt.is_set():
        return None
    label = f"chunk_{start:08d}_{stop:08d}"
    output = args.output
    file_relative = Path("chunks") / f"{label}.primes.txt.gz"
    final_archive = output / file_relative
    record_path = output / "records" / f"{label}.json"
    if record_path.is_file():
        record = json.loads(record_path.read_text(encoding="utf-8"))
        if (record["start_mask"], record["stop_mask"], record["count"], record["file"]) != (
            start, stop, stop - start, file_relative.as_posix(),
        ) or sha256(final_archive) != record["gzip_sha256"]:
            raise ValueError(f"Checkpoint does not match its saved archive: {record_path}")
        return record

    with TemporaryDirectory(prefix=f"{label}_", dir=output) as directory:
        work = Path(directory)
        raw = work / "primes.txt"
        archive = work / "primes.txt.gz"
        search_started = perf_counter()
        with raw.open("wb") as stdout:
            result = subprocess.run([
                str(args.executable), str(args.digits), str(start), str(stop),
            ], stdout=stdout, stderr=subprocess.PIPE, text=True, check=False)
        search_seconds = perf_counter() - search_started
        if result.returncode == 3:
            check_survivor(result.stderr, output, halt)
        if result.returncode != 0:
            raise RuntimeError(f"Search failed for [{start},{stop}): {result.stderr.strip()}")
        raw_digest = sha256(raw)
        reused = False
        if start == 0 and args.reuse_first is not None:
            if sha256(args.reuse_first, decompress=True) != raw_digest:
                raise ValueError("The previous first chunk differs from the reproduced prime records")
            shutil.copyfile(args.reuse_first, archive)
            reused = True
        else:
            with archive.open("wb") as stdout:
                subprocess.run(["gzip", "-n", "-9", "-c", str(raw)], stdout=stdout, check=True)
        if sha256(archive, decompress=True) != raw_digest:
            raise ValueError(f"Compression changed the prime records for [{start},{stop})")
        check = subprocess.check_output([
            sys.executable, "-B", str(VERIFIER), str(args.digits), str(archive),
            "--start", str(start), "--stop", str(stop), "--json",
        ], text=True)
        record = json.loads(check)
        record.update({
            "compressed_bytes": archive.stat().st_size,
            "file": file_relative.as_posix(),
            "gzip_sha256": sha256(archive),
            "raw_sha256": raw_digest,
            "reused": reused,
            "search_seconds": round(search_seconds, 3),
        })
        archive.replace(final_archive)
        write_json_atomic(record_path, record)
        return record


def write_manifest(output: Path, records: list[dict]) -> None:
    temporary = output / "manifest.tmp"
    with temporary.open("w", encoding="ascii", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=MANIFEST_FIELDS, delimiter="\t",
                                lineterminator="\n", extrasaction="ignore")
        writer.writeheader()
        writer.writerows(sorted(records, key=lambda record: record["start_mask"]))
    temporary.replace(output / "manifest.tsv")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=4)
    parser.add_argument("--digits", type=int, choices=range(1, 26), default=25)
    parser.add_argument("--chunk-bits", type=int, choices=range(1, 20), default=19)
    parser.add_argument("--executable", type=Path, default=HERE / "search_width_eighteen")
    parser.add_argument("--output", type=Path, default=HERE / "width_eighteen_family")
    parser.add_argument("--reuse-first", type=Path)
    args = parser.parse_args()
    args.executable = args.executable.resolve(strict=True)
    args.output = args.output.resolve()
    (args.output / "chunks").mkdir(parents=True, exist_ok=True)
    (args.output / "records").mkdir(exist_ok=True)
    lock = args.output / "run.lock"
    try:
        lock.mkdir()
    except FileExistsError:
        parser.error(f"Another run may be writing to {args.output}. Check {lock} before resuming.")
    try:
        run_family(args)
    finally:
        lock.rmdir()


def run_family(args: argparse.Namespace) -> None:
    count = 1 << args.digits
    span = 1 << args.chunk_bits
    chunks = [(start, min(count, start + span)) for start in range(0, count, span)]
    records = []
    halt = Event()
    started = perf_counter()
    print(f"Searching {count} masks in {len(chunks)} chunks with up to {args.jobs} workers", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = {pool.submit(process_chunk, args, start, stop, halt): (start, stop)
                   for start, stop in chunks}
        try:
            for future in as_completed(futures):
                record = future.result()
                if record is None:
                    continue
                records.append(record)
                write_manifest(args.output, records)
                print(f"Verified chunk {len(records)}/{len(chunks)} at masks "
                      f"[{record['start_mask']},{record['stop_mask']}): "
                      f"{record['count']} rows, search {record['search_seconds']:.3f}s, "
                      f"verification {record['verify_seconds']:.3f}s"
                      f"{' (reused identical archive)' if record['reused'] else ''}", flush=True)
        except BaseException:
            halt.set()
            for future in futures:
                future.cancel()
            raise
    checkpoint = 0
    for record in sorted(records, key=lambda item: item["start_mask"]):
        if record["start_mask"] != checkpoint or record["count"] != record["stop_mask"] - checkpoint:
            raise ValueError(f"Non-contiguous mask coverage at {checkpoint}")
        checkpoint = record["stop_mask"]
    if checkpoint != count:
        raise ValueError(f"Covered masks through {checkpoint}, expected {count}")
    manifest = args.output / "manifest.tsv"
    (args.output / "manifest.sha256").write_text(f"{sha256(manifest)}  manifest.tsv\n", encoding="ascii")
    print(f"Verified all {count} candidates, zero witnesses, in {perf_counter() - started:.3f}s. "
          f"Manifest {manifest}", flush=True)


if __name__ == "__main__":
    main()
