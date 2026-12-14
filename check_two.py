"""Independent finite checks of the two notes. Run with Python 3.8 or later.

The reference values are from https://oeis.org/A390875 (revision 52)
and https://oeis.org/A396967 (revision 4). No network access is needed.
These checks test definitions and examples. The Lean files prove the theorems.
"""

from itertools import islice, product
from math import prod


def check_residues():
    expected = [6, 12, 14, 24, 39, 56, 62, 112, 155, 254, 992, 1984, 3279,
                5219, 16256, 16382, 19607, 32512, 70643]
    limit = expected[-1]
    factors = [[] for _ in range(limit + 1)]
    for p in range(2, limit + 1):
        if not factors[p]:
            for n in range(p, limit + 1, p):
                factors[n].append(p)
    rad = list(map(prod, factors))

    def admissible(k):
        # Every positive integer supported on k is a product of zero or
        # more primes dividing k. Their residues are therefore precisely
        # the closure of {1} under these multiplications modulo k.
        stack, seen = [1], {1}
        while stack:
            x = stack.pop()
            for p in factors[k]:
                r = x * p % k
                if r not in seen:
                    if r % rad[k] and k % rad[r]:
                        return False
                    stack.append(r)
                    seen.add(r)
        return True

    # Exclude prime powers by definition. Include all higher factor counts.
    actual = [k for k in range(2, limit + 1)
              if len(factors[k]) >= 2 and admissible(k)]
    assert actual == expected, actual
    assert all(len(factors[k]) == 2 for k in actual)
    assert 81 % 30 == 21 and 30 % rad[81] == 0
    assert 21 % rad[30] and 30 % rad[21]
    assert 27 % 10 == 7 and not admissible(10)
    print(f"A396967 agrees for all {len(actual)} terms through {limit}.")


RULES = list(product((0, 1), repeat=3))


def states(k, rule, start):
    # Continue even after zero to test the unrestricted process.
    x = [1, 1, 1]
    a = start
    while True:
        yield (a, *x)
        step = 1 if rule[a] != x[a] % 2 else -1
        b = (a + step) % 3
        x[b] = (x[b] + x[a]) % k
        a = b


def check_tables():
    rows = ["101212020", "101201012", "120201020", "121021210",
            "212012120", "202102021", "210102010", "202121010"]
    for rule, row in zip(RULES, rows):
        for start in range(3):
            s = list(islice(states(2, rule, start), 11))
            assert s[1] == s[10], (rule, start)
            if start == 0:
                assert "".join(str(t[0]) for t in s[1:10]) == row, rule
                assert s[1] == ((2, 1, 1, 0) if rule[0] else (1, 1, 0, 1))
    s = list(islice(states(4, (0, 0, 1), 0), 38))
    assert "".join(str(t[0]) for t in s[:11]) == "01012010121"
    assert ["".join(map(str, t[1:])) for t in s[:11]] == [
        "111", "121", "321", "311", "312", "112", "122", "322",
        "312", "313", "303"]
    assert s[35:38] == [(1, 1, 1, 0), (2, 1, 1, 1), (1, 1, 2, 1)]
    print("A390875 agrees with the parity table and both modulus-four examples.")


def outcome(k, rule, start):
    seen = {}
    for time, state in enumerate(states(k, rule, start)):
        if state[state[0] + 1] == 0:
            return time, 0
        if state in seen:
            return seen[state], time - seen[state]
        seen[state] = time


def check_routing():
    # Distinguish exact cycles from transient states, testing every rule
    # and starting vertex. No stopping-time cutoff is imposed.
    limit = 512
    found = {}
    for k in range(2, limit + 1):
        for rule in RULES:
            for start in range(3):
                time, period = outcome(k, rule, start)
                if k % 2 == 0:
                    assert period == 0 and 1 <= time < 9 * (k // 2)**3
                if period:
                    found.setdefault(k, []).append((time, period))
    assert found == {59: [(39, 194)] * 12}, found
    print(f"A390875 agrees for all 24 choices at every k from 2 to {limit}.")
    # Spot-check the second published cycle without testing the whole gap.
    assert outcome(107821, (0, 1, 0), 0) == (156534, 37866)
    print("A390875 also agrees at k = 107821 for rule 010 with start 0.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this program without Python's -O flag.")
    check_residues()
    check_tables()
    check_routing()
