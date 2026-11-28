# Carry deficits in Erdős #396

Erdős asked whether, for every $k$, some integer $n$ satisfies $n(n-1)\cdots(n-k)\mid\binom{2n}{n}$. The published sequence reaches $k=16$. We studied the next case, a window of 18 factors, and checked two counterexamples to a conjecture about how successful windows work. The 18-factor existence question remains open. [Problem](https://www.erdosproblems.com/396) · [Published witnesses](https://oeis.org/A375077) · [Left to Solve assignment](https://lefttosolve.com/p/Erdos396.erdos_396.R1.H2.R1.H2)

Write $B(a)=\binom{2a}{a}$. The witness-search literature calls $a$ a *governor* when $a$ divides $B(a)$. A *deficit* at a prime $p$ counts the copies of $p$ in $a$ that are missing from $B(a)$. A successful window can contain such a term because its entire product is tested against $B(n)$ at the endpoint. Dehorty's Unit Deficit Conjecture describes a pattern in previously verified windows. [Conjecture and search rationale](https://github.com/jdehorty/erdos396/blob/ff2ca6020b8e8fc0c2a2154e79dd2e606ea6dd5d/docs/formal_verification_rationale.md#future-formalization-targets)

## Two successful windows

| Factors | Endpoint $n$ | Terms that fail their own tests |
| --- | ---: | --- |
| 4 | 953,633,320,188 | Only $n-3$ fails, short by one copy each of 3 and 5. |
| 6 | 15,283,895,765 | $n-2$ is short by one copy of 3 and $n-5$ is short by two copies of 3. |

The four-factor example disproves the proposed one-prime rule even when only one term fails. In the six-factor example, the window requires exactly three copies of 3 and the endpoint supplies exactly three. A search limited to windows with exactly one failing term skips this example. Neither example asserts a smallest endpoint. [Four-factor proof](TwoPrimeDeficit.lean) · [Six-factor proof](DeficitCounterexample.lean) · [Independent verifier](verify_deficit_counterexample.py) · [Search filter](https://github.com/jdehorty/erdos396/blob/ff2ca6020b8e8fc0c2a2154e79dd2e606ea6dd5d/crates/carry-diagnostic/src/scanner.rs#L15-L17)

## What holds at every width

There is a precise replacement for the magnitude part of the conjecture. **If exactly one term fails its own test, its deficit is at most one at each prime.** More generally, a deficit of $d\ge2$ at an odd prime $p$ requires at least $((p+1)/2)^{d-1}$ terms in the window to fail at that same prime. This follows by constructing the terms explicitly from low base-$p$ digits. At 2 a deficit of two is impossible at any width. At width 18 only 3 and 5 can give a deficit of two or more. [Structural theorems](DeficitStructure.lean) · [Counting proof](Companions.lean)

The proof uses an exact factorization of the test into individual weighted offsets. For $n>k$, the least common multiple of the $k+1$ integers $(n-j)j!(k-j)!$ is the full product $n(n-1)\cdots(n-k)$. To see why, fix a prime and pick a term $n-j$ containing the most copies of it. Every prime power dividing another term $n-i$ also divides their difference $|i-j|$. Multiplying those distances on both sides gives $j!(k-j)!$. Conversely, each weighted term divides the full product because each of the two adjacent blocks is divisible by its length factorial. [Proof for every width](WeightedOffsets.lean)

For the 18-factor search we also checked $n=19{,}377{,}914$. It passes every prime through 34, yet 127 divides the window and does not divide $B(n)$. At 3 the four failing offsets are 2, 5, 11 and 14, with respective deficits 1, 2, 1 and 3. This is a regression example for a small-prime filter. [Lean certificate](LocalCompensation.lean)

The relative density estimate for polynomial families has a written proof and two kernel-checked finite counting bounds. The remaining existence question requires control of larger primes at the same endpoints. [Polynomial cutoff](PolynomialCutoff.md) · [Carry count](CarryCover.lean) · [Per-prime window recursion](WindowValuations.lean)

## The 18-factor search

We constructed a family of 33,554,432 endpoints whose low base-three digits force exactly nine factors of 3 on both sides of the divisibility test when the higher digits are all 0 or 1. A second program verified a deficient prime at every endpoint. In 22,705,528 cases the recorded prime exceeded $\sqrt{2n}$. This excludes the entire specified family. [Search, results and replay instructions](ternary/README.md) · [Formal proof of the ternary identity](TernaryClass.lean)

We also verified the 16 published blocks in A375077 and Dehorty's additional 10-factor example at their reported widths. All 137 distinct positive 18-factor windows containing any of those blocks fail. The two extensions of the 17-factor example illustrate the obstruction. At $n=20{,}021{,}368{,}432{,}952{,}099$, the product needs two primes absent from $B(n)$, namely 39,679 and 12,013,892,699. At $n+1$ the only missing prime is 51,774,937,763. Those two extensions had already been identified on the problem desk. [OEIS endpoint list](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A375/A375077.seq) · [Additional published example](https://github.com/jdehorty/erdos396#results) · [Recheck any endpoint](ternary/verify_width_eighteen_search.py)

For a window containing a fixed monomial $Ct^D$, at least a proportion $\log 2-o(1)$ of the parameters fail at a large prime even while passing every test up to a prescribed subpower cutoff. The elementary prime-power bound behind this obstruction is kernel-checked. The density calculation and the comparison with translated smooth families have written proofs. [Prime-power bound](EndpointObstruction.lean) · [Smooth families and the remaining primes](PolynomialCutoff.md#testing-a-smooth-number-construction)

## Reproducing the checks

After the standard Left to Solve setup, run `bash research/erdos396/check.sh` from the repository root. A custom formal-conjectures checkout can be supplied through `OMA_FC`. The script compiles the Lean modules, checks the axiom report for the named results, and reruns both numerical certificates with Python's standard library. It writes compiled files under `.oma/erdos396-checked`. The numerical verifier factors each window term by trial division and independently counts primes in factorials using Legendre's formula. [Check script](check.sh) · [Audited declarations](Audit.lean)

Prepared for `johnlong-dev` using Codex with GPT-6.2 Sol and GPT-6.2 Astra, against the project's pinned Lean 4.33.1 environment. Related prime-power carry results and other contributors' sources are recorded in the polynomial note and the per-prime window source. [Reference toolchain](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lean-toolchain)
