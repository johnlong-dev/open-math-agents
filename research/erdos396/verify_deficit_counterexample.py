"""An independent verifier using trial division and Legendre's formula."""

from collections import Counter


def factor(n: int) -> Counter[int]:
    factors = Counter()
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            factors[divisor] += 1
            n //= divisor
        divisor += 1
    if n > 1:
        factors[n] += 1
    return factors


def factorial_valuation(n: int, p: int) -> int:
    exponent = 0
    while n >= p:
        n //= p
        exponent += n
    return exponent


def central_valuation(n: int, p: int) -> int:
    return factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)


def verify(n: int, width: int, expected_deficits: dict[int, dict[int, int]]) -> None:
    demand = Counter()
    actual_deficits = {}
    for offset in range(width):
        m = n - offset
        factors = factor(m)
        deficits = {
            p: e - central_valuation(m, p) for p, e in factors.items()
            if e > central_valuation(m, p)
        }
        if deficits:
            actual_deficits[offset] = deficits
        print(f'{m}: {sorted(factors.items())}, governor deficits={deficits}')
        demand.update(factors)
    valuations = [(p, required, central_valuation(n, p)) for p, required in sorted(demand.items())]
    print('window valuations (prime, demand, supply):', valuations)
    assert all(required <= supply for _, required, supply in valuations)
    assert actual_deficits == expected_deficits


if __name__ == '__main__':
    verify(15_283_895_765, 6, {2: {3: 1}, 5: {3: 2}})
    verify(953_633_320_188, 4, {3: {3: 1, 5: 1}})
