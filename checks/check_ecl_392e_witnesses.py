#!/usr/bin/env python3
"""Check the four 392e witnesses listed by the page
https://extremal-combinatorics-lab-650ebf.gitlab.io/verify_wow2_counterexamples.py
(section "Conjecture #392e-Def66") against the formal-conjectures statement of WOWII 392e,
which uses the open neighbourhood N(A2) = {v | exists u in A2, v ~ u}.
Standard library only."""
import itertools

WITNESSES = [("GCQQV?", 8), ("GCQQVg", 8), ("H?`@EOu", 9), ("H?`CQJo", 9)]

def decode_graph6(s):
    b = [ord(c) - 63 for c in s]
    n = b[0]
    bits = []
    for x in b[1:]:
        for k in range(5, -1, -1):
            bits.append((x >> k) & 1)
    edges = set()
    i = 0
    for j in range(1, n):
        for k in range(j):
            if bits[i]:
                edges.add((k, j))
            i += 1
    return n, edges

def matching_number(vertices, edges):
    es = [e for e in edges if e[0] in vertices and e[1] in vertices]
    best = 0
    def rec(i, used, c):
        nonlocal best
        best = max(best, c)
        if i == len(es) or c + (len(es) - i) <= best:
            return
        a, b = es[i]
        if a not in used and b not in used:
            rec(i + 1, used | {a, b}, c + 1)
        rec(i + 1, used, c)
    rec(0, frozenset(), 0)
    return best

def gamma2(n, adj):
    for k in range(n + 1):
        for D in itertools.combinations(range(n), k):
            Ds = set(D)
            if all(v in Ds or len(adj[v] & Ds) >= 2 for v in range(n)):
                return k
    return n

for s, expected_n in WITNESSES:
    n, E = decode_graph6(s)
    assert n == expected_n, (s, n)
    adj = {v: set() for v in range(n)}
    for a, b in E:
        adj[a].add(b); adj[b].add(a)
    deg = {v: len(adj[v]) for v in range(n)}
    dmin = min(deg.values())
    Ad = [v for v in range(n) if deg[v] == dmin]
    A2 = [v for v in range(n) if deg[v] == 2]
    N = set(u for v in A2 for u in adj[v])
    g2 = gamma2(n, adj)
    mu = matching_number(set(range(n)), E)
    muN = matching_number(N, E)
    rhs = mu + muN + len(Ad)
    print(f"{s!r}: n={n} m={len(E)} gamma2={g2} mu={mu} mu(G[N(A2)])={muN} |Ad|={len(Ad)} rhs={rhs} "
          f"violates_FC_statement={g2 > rhs}")
