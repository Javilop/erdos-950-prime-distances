#!/usr/bin/env python3
"""Independent small moments and exact verification of the certificate."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import factorial as fac, isqrt
from pathlib import Path
import subprocess as sp
import sys

here = Path(__file__).resolve().parent
prog = str(Path(sys.argv[1]).resolve())


def check(test, why):
    if not test:
        raise ValueError(why)


def negative(call, reason):
    try:
        call()
    except ValueError as exc:
        if str(exc) != reason:
            raise
        print("Rejected:", reason)
        return
    raise RuntimeError("negative control passed: " + reason)


def run(k, d):
    vals = list(map(int, sp.check_output([prog, str(k), str(d)]).split()))
    check(len(vals) == d + 1 and vals[0] == 1, "moment table")
    return vals


def labelled(k, d):
    # All exponents, including slack, are explicit. No orbits or prefix sums.
    u = {(0,) * (k + 1): 1}
    ans = [1]
    for _ in range(d):
        v = defaultdict(int)
        for t, w in u.items():
            for i in range(1, k + 1):
                n = t[0] + t[i] + 1
                for j in range(n + 1):
                    a = list(t)
                    a[i], a[0] = j, n - j
                    v[tuple(a)] += w
        u = v
        ans.append(sum(u.values()))
    return ans


def independent(k, a):
    check(a == labelled(k, len(a) - 1), "labelled recurrence")


def admissible(h):
    check(len(h) == 100 and sorted(set(h)) == h and h[0] == 0
          and h[-1] == 574, "offset range")
    missing = []
    for p in range(2, 101):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        residues = set(range(p)).difference(x % p for x in h)
        check(bool(residues), "admissibility")
        missing.append(min(residues))
    return missing


def lower(v, z, cutoff):
    check(len(z) == 25 and len(v) == 50, "dimensions")
    w = [s * (fac(149) // fac(100 + i)) for i, s in enumerate(v)]
    def dot(d):
        return sum(a*b*w[i+j+d] for i, a in enumerate(z)
                   for j, b in enumerate(z))
    den = dot(0)
    check(den > 0, "positive norm")
    r = Q(dot(1), den)
    check(r > cutoff, "variational lower bound")
    return r


def finite_test(h, b, start, claimed):
    D = h[-1]
    check(4 * (D + 2) <= 5 * b, "width")
    c = {x: Q(1, max(b, b + start - x, 1 + x - start)) for x in h}
    check(all(0 < w <= Q(1, b) for w in c.values()), "single")
    for x, y in combinations(h, 2):
        check(c[x] + c[y] <= Q(1, b) + Q(1, 1 + y - x), "pair")
    # Independent exhaustive three-point check of the stronger spread bound.
    # max(1/a,1/d+1/e) >= 2/b, using integer arithmetic only.
    for x, y, z in combinations(h, 3):
        a, d, e = 1+y-x, 1+z-x, 1+z-y
        check(b >= 2*a or b*(d+e) >= 2*d*e, "three")
    value = sum(c.values()) * Q(44642, 4_000_000) - Q(1, b)
    check(value > claimed, "final margin")
    return value


for s in (2, 3, 5, 7):
    independent(s, run(s, s))
print("Labelled moments agree for k = 2, 3, 5, 7.")
h = list(map(int, (here / "offsets.txt").read_text().split()))
z = list(map(int, (here / "polynomial.txt").read_text().split()))
print("Missing residues for the 25 primes through 100:", *admissible(h))
v = run(100, 49)
check(v[:4] == [1, 200, 50100, 14100000], "initial moments")
q = lower(v, z, Q(44642, 10000))
r = finite_test(h, 465, 52, Q(1, 4500))
print("Exact comparisons passed. Decimal approximations only:")
print("Rayleigh quotient", float(q))
print("Increment using 4.4642", float(r))
print("Tested 100 singles, 4950 pairs and 161700 triples.")
negative(lambda: independent(2, [1, 4, 21]), "labelled recurrence")
negative(lambda: admissible([0, 3] + h[2:]), "admissibility")
negative(lambda: admissible(h[:-1] + [575]), "offset range")
negative(lambda: lower(v, z, Q(44643, 10000)), "variational lower bound")
negative(lambda: lower(v, [0]*25, 4), "positive norm")
negative(lambda: finite_test(h, 460, 52, 0), "width")
negative(lambda: finite_test(h, 465, 52, Q(1, 4400)), "final margin")
