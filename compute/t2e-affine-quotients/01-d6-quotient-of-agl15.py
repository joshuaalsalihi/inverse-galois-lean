#!/usr/bin/env python3
"""
Claim (computational): D_6 = DihedralGroup 6 (order 12) is a quotient of the affine group
AGL_1(Z/15) = { x -> a*x + b : a in (Z/15)^x, b in Z/15 }, of order 15*phi(15) = 120.

This refutes the statement "D_n is a quotient of AGL_1(Z/m) only if phi(m) = 2".
The counterexample is the normal subgroup N = <(1,3), (4,0)> of order 10.

The script builds the quotient's Cayley table and proves it is isomorphic to D_6 by an
explicit order-preserving backtracking search for a multiplicative bijection. It prints PASS
for each check and exits 0 only if every check passes.

Software: Python 3 (standard library only). No third-party packages.
"""

import itertools
from math import gcd

N_MOD = 15
CHECKS = []


def check(name, ok):
    CHECKS.append((name, bool(ok)))
    print(f"{'PASS' if ok else 'FAIL'}  {name}")
    return ok


def mul(g, h, n=N_MOD):
    a, b = g
    c, d = h
    return ((a * c) % n, (a * d + b) % n)


def inv(g, n=N_MOD):
    a, b = g
    ai = pow(a, -1, n)
    return (ai, (-ai * b) % n)


def units(n):
    return [u for u in range(1, n) if gcd(u, n) == 1]


def dihedral_table(n):
    """Cayley table of D_n = <r,s | r^n = s^2 = 1, s r s = r^-1>, elements (i, eps)."""

    def d_mul(x, y):
        i, e = x
        j, f = y
        if e == 0 and f == 0:
            return ((i + j) % n, 0)
        if e == 0 and f == 1:
            return ((i + j) % n, 1)
        if e == 1 and f == 0:
            return ((i - j) % n, 1)
        return ((i - j) % n, 0)

    els = [(i, e) for e in (0, 1) for i in range(n)]
    ix = {x: i for i, x in enumerate(els)}
    return els, [[ix[d_mul(x, y)] for y in els] for x in els]


def is_isomorphic(t1, t2, k):
    """Decide isomorphism of two groups given by k x k Cayley tables."""
    def order(tb, e, i):
        x, o = i, 1
        while x != e:
            x = tb[x][i]
            o += 1
            if o > k + 2:
                return -1
        return o

    e1 = next(i for i in range(k) if all(t1[i][x] == x for x in range(k)))
    e2 = next(i for i in range(k) if all(t2[i][x] == x for x in range(k)))
    o1 = [order(t1, e1, i) for i in range(k)]
    o2 = [order(t2, e2, i) for i in range(k)]
    if sorted(o1) != sorted(o2):
        return None

    order_idx = sorted(range(k), key=lambda i: o1[i])
    m = {e1: e2}

    def consistent():
        for a in list(m):
            for b in list(m):
                if t1[a][b] in m and m[t1[a][b]] != t2[m[a]][m[b]]:
                    return False
        return True

    def rec(pos):
        if pos == k:
            return dict(m)
        i = order_idx[pos]
        if i in m:
            return rec(pos + 1)
        for j in range(k):
            if j in m.values() or o2[j] != o1[i]:
                continue
            m[i] = j
            if consistent():
                got = rec(pos + 1)
                if got is not None:
                    return got
            del m[i]
        return None

    return rec(0)


def main():
    G = [(a, b) for a in units(N_MOD) for b in range(N_MOD)]
    check(f"|AGL_1(Z/15)| = 120", len(G) == 120)
    check("phi(15) = 8 (so phi(m)=2 is not the criterion)", len(units(N_MOD)) == 8)

    N = frozenset(
        [(1, k) for k in range(0, N_MOD, 3)] + [(4, k) for k in range(0, N_MOD, 3)]
    )
    check("|N| = 10", len(N) == 10)
    check("N is a subgroup", all(mul(x, y) in N for x in N for y in N))
    check(
        "N is normal in AGL_1(Z/15)",
        all(mul(mul(g, x), inv(g)) in N for x in N for g in G),
    )

    remaining = set(G)
    cosets = []
    while remaining:
        g = next(iter(remaining))
        C = frozenset(mul(g, x) for x in N)
        cosets.append(C)
        remaining -= set(C)
    k = len(cosets)
    check(f"quotient order = |AGL_1(Z/15)| / |N| = {k}", k == 12)

    ix = {}
    for i, C in enumerate(cosets):
        for g in C:
            ix[g] = i
    reps = [next(iter(C)) for C in cosets]
    table = [[ix[mul(reps[i], reps[j])] for j in range(k)] for i in range(k)]

    D, dtab = dihedral_table(6)
    check("D_6 table has order 12", len(D) == 12)

    iso = is_isomorphic(table, dtab, k)
    check("AGL_1(Z/15)/N is isomorphic to D_6", iso is not None)

    if iso is not None:
        # sanity: the found map really is a homomorphism on all 144 products
        ok = all(iso[table[a][b]] == dtab[iso[a]][iso[b]] for a in range(k) for b in range(k))
        check("the found bijection is multiplicative on all 144 products", ok)

    failed = [n for n, ok in CHECKS if not ok]
    print()
    print(f"{len(CHECKS) - len(failed)}/{len(CHECKS)} checks passed")
    if failed:
        print("FAILED:", failed)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
