#!/usr/bin/env python3
"""Replay prime obstructions in a ternary-family scan of Erdős 396."""

import argparse
from functools import cache
import gzip
from itertools import count
import json
from math import gcd, prod
from pathlib import Path
from time import perf_counter


PRIME_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23)
# Jiang and Deng, Strong pseudoprimes to the first 9 prime bases, Theorem 1.
# https://arxiv.org/abs/1207.0063
SMALLEST_COMMON_STRONG_PSEUDOPRIME = 3_825_123_056_546_413_051
WIDTH = 18
FIRST_ENDPOINT = (3**9 + 1) // 2 + 3**35


@cache
def is_prime(value: int) -> bool:
    if value < 2 or value >= SMALLEST_COMMON_STRONG_PSEUDOPRIME:
        raise ValueError(f"Prime {value} is outside the verified test range")
    for base in PRIME_BASES:
        if value % base == 0:
            return value == base
    odd_part = value - 1
    twos = 0
    while odd_part % 2 == 0:
        odd_part //= 2
        twos += 1
    for base in PRIME_BASES:
        result = pow(base, odd_part, value)
        if result in (1, value - 1):
            continue
        for _ in range(twos - 1):
            result = result * result % value
            if result == value - 1:
                break
        else:
            return False
    return True


def factorial_valuation(n: int, p: int) -> int:
    total = 0
    while n >= p:
        n //= p
        total += n
    return total


def valuations(n: int, p: int) -> tuple[int, int]:
    endpoint_factorial = factorial_valuation(n, p)
    demand = endpoint_factorial - factorial_valuation(n - WIDTH, p)
    supply = factorial_valuation(2 * n, p) - 2 * endpoint_factorial
    return demand, supply


def endpoint_for_mask(mask: int, weights: tuple[int, ...]) -> int:
    return FIRST_ENDPOINT + sum(weight for i, weight in enumerate(weights) if mask & (1 << i))


def verify(path: Path, digits: int, start: int = 0, stop: int | None = None) -> dict:
    is_prime.cache_clear()
    stop = (1 << digits) if stop is None else stop
    if not 0 <= start < stop <= 1 << digits:
        raise ValueError("The half-open mask range must be nonempty and inside the digit count")
    expected = stop - start
    weights = tuple(3 ** (10 + i) for i in range(digits))
    count_rows = 0
    beyond_square_root = 0
    at_most_34 = 0
    began = perf_counter()
    open_text = gzip.open if path.suffix == ".gz" else open
    with open_text(path, "rt", encoding="ascii") as lines:
        for mask, line in enumerate(lines, start):
            if mask >= stop:
                raise ValueError(f"Found more than the expected {expected} rows")
            endpoint = endpoint_for_mask(mask, weights)
            prime = int(line)
            if not is_prime(prime):
                raise ValueError(f"Composite obstruction {prime} at mask {mask}")
            if valuations(endpoint, 3) != (9, 9):
                raise ValueError(f"Ternary validity check failed at endpoint {endpoint}")
            demand, supply = valuations(endpoint, prime)
            if demand <= supply:
                raise ValueError(f"Prime {prime} is not deficient at endpoint {endpoint}")
            count_rows += 1
            at_most_34 += prime <= 34
            beyond_square_root += prime * prime > 2 * endpoint
    if count_rows != expected:
        raise ValueError(f"Found {count_rows} rows and expected {expected}")
    return {
        "start_mask": start,
        "stop_mask": stop,
        "count": count_rows,
        "first_endpoint": endpoint_for_mask(start, weights),
        "last_endpoint": endpoint_for_mask(stop - 1, weights),
        "distinct_primes": is_prime.cache_info().currsize,
        "primes_at_most_34": at_most_34,
        "primes_above_square_root": beyond_square_root,
        "verify_seconds": round(perf_counter() - began, 3),
    }


def proper_factor(value: int) -> int:
    """Use deterministic Pollard–Brent splitting for an already composite input."""
    for base in PRIME_BASES:
        if value % base == 0:
            return base
    for constant in count(1):
        power = 1
        current = 2
        divisor = 1
        while divisor == 1 and power <= 1 << 17:
            fixed = current
            for _ in range(power):
                current = (current * current + constant) % value
            for index in range(0, power, 128):
                saved = current
                batch_product = 1
                batch_size = min(128, power - index)
                for _ in range(batch_size):
                    current = (current * current + constant) % value
                    batch_product = batch_product * (fixed - current) % value
                divisor = gcd(batch_product, value)
                if divisor != 1:
                    break
            power *= 2
        if divisor == value:
            for _ in range(batch_size):
                saved = (saved * saved + constant) % value
                divisor = gcd(fixed - saved, value)
                if divisor != 1:
                    break
        if 1 < divisor < value:
            return divisor


def factorize(value: int) -> list[int]:
    if value == 1:
        return []
    if is_prime(value):
        return [value]
    factor = proper_factor(value)
    return factorize(factor) + factorize(value // factor)


def check_candidate(endpoint: int) -> dict:
    """Independently factor each window term and test all relevant primes."""
    if endpoint < WIDTH:
        raise ValueError("The endpoint must exceed every offset")
    factorizations = [sorted(factorize(endpoint - index)) for index in range(WIDTH)]
    for index, factors in enumerate(factorizations):
        if prod(factors) != endpoint - index or not all(is_prime(p) for p in factors):
            raise ValueError(f"Invalid factorization at offset {index}")
    primes = sorted({prime for factors in factorizations for prime in factors})
    table = [(prime, *valuations(endpoint, prime)) for prime in primes]
    return {
        "endpoint": endpoint,
        "witness": all(demand <= supply for _, demand, supply in table),
        "factorizations": factorizations,
        "valuations": table,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("digits", nargs="?", type=int, choices=range(1, 26))
    parser.add_argument("certificate", nargs="?", type=Path)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int)
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--candidate", type=int)
    args = parser.parse_args()
    if args.candidate is not None:
        print(json.dumps(check_candidate(args.candidate)))
        return
    if args.digits is None or args.certificate is None:
        parser.error("provide DIGITS and CERTIFICATE, or specify --candidate")
    result = verify(args.certificate, args.digits, args.start, args.stop)
    if args.json:
        print(json.dumps(result))
        return
    print(f"Verified {result['count']} endpoints from {result['first_endpoint']} through "
          f"{result['last_endpoint']} in {result['verify_seconds']:.3f} s")
    print(f"{result['distinct_primes']} distinct certified primes")
    print(f"{result['primes_at_most_34']} recorded obstructing primes at most 34")
    print(f"{result['primes_above_square_root']} recorded obstructing primes above sqrt(2n)")


if __name__ == "__main__":
    main()
