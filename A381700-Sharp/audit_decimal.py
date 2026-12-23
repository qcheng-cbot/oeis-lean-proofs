"""Independent finite regression checks. No network and no Lean or C++ inputs.

Optionally supply the two OEIS b-files, A381700 first and A381946 second.
This audit uses integer division on full products, with no search-tree pruning.
"""
from pathlib import Path
import sys

M = 41639587
P = 10**11
B = 2332


def digits(x):
    """Bit set of ordinary digits. A zero carry contributes no positions."""
    mask = 0
    while x:
        x, d = divmod(x, 10)
        mask |= 1 << d
    return mask


allowed = [k for k in range(1, B+1) if digits(k) & 0b1111111100]


def minimum(n):
    need = digits(n)
    for k in allowed:
        if need & ~digits(n*k) == 0:
            return k
    raise AssertionError(("no witness", n))


def copies(r):
    return M*((P**r-1)//(P-1))


def test_ends():
    assert len(allowed) == 2317
    assert digits(102) & ~digits(6*102) == 1  # 612 lacks zero
    assert minimum(16) == 26 and 11 not in allowed
    for n, k in [(42941736805,270), (10782864953,1112), (1749023865,1454),
                 (M,333), (copies(2),2332), (copies(3),2332), (copies(6),2332)]:
        assert minimum(n) == k
    assert digits(5609*42941736805) == 1023
    for r in (2,3,6):
        assert minimum(10**8*copies(r)) == 333
    print("Exact examples, zero carries and terminal zeros passed.")


def test_changes():
    total = 0
    for r in (2, 3, 4, 5, 12):
        n = copies(r)
        # Change each position to every other possible digit. Keep the length.
        place = 1
        while place <= n:
            old = n//place % 10
            for d in range(10):
                if old == d or (d == 0 and 10*place > n):
                    continue
                changed = n + (d-old)*place
                assert minimum(changed) < B, changed
                total += 1
            place *= 10
    print(total, "single-digit changes of extremal inputs passed.")


def test_deletions():
    # Four nines and five nines have identical carries k-1 for the whole range.
    # Test several possible high parts directly, including a high part with zeros.
    for k in range(1, B+1):
        assert k*9999//10000 == k*99999//100000 == k-1
        for v in (1,10,1234,copies(2)):
            short, long = v*10000 + 9999, v*100000 + 99999
            assert digits(short) == digits(long)
            assert not digits(k*short) & ~digits(k*long)
    print("Shortening tests passed for all 2332 multipliers.")


def read_table(path, length):
    rows = []
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        line = line.partition("#")[0].strip()
        if line:
            rows.append(tuple(map(int,line.split())))
    assert [n for n,_ in rows[:length]] == list(range(1, length+1))
    return rows[:length]


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) not in (1,3):
        raise SystemExit("Use python3 audit_decimal.py [b381700.txt b381946.txt] without -O")
    test_ends()
    test_changes()
    test_deletions()
    if len(sys.argv) == 3:
        for n, product in read_table(sys.argv[1],3500):
            assert n*minimum(n) == product, n
        for n, multiplier in read_table(sys.argv[2],79):
            assert minimum(n) == multiplier, n
        print("Matched 3500 products of A381700 and 79 multipliers of A381946.")
