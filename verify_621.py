"""Finite verifications for Five ninths, by Peilin Liu. Python 3.10+.
Run 'python verify_621.py' (standard library, exact arithmetic).
"""
from collections import Counter, defaultdict
from itertools import combinations as choose, combinations_with_replacement
from itertools import permutations, product
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

S = frozenset


def sets(X, k):
    return map(S, choose(X, k))


def subsets(X):
    for k in range(len(X) + 1):
        yield from sets(X, k)


def edges(spec):
    return tuple(S(map(int, t)) for t in spec.split())


def degree(A):
    return Counter(v for e in A for v in e)


def gap(A):
    return len(degree(A)) - len(A)


def linear(A):
    return all(len(a & b) <= 1 for a, b in choose(A, 2))


def hits(C, A):
    return all(C & e for e in A)


def relabel(A, f):
    return tuple(S(f.get(v, v) for v in e) for e in A)


F = edges("601 623 645 024 135")
Q = edges("601 712 623 734 645 750")
blocks = (edges("134 235 367 468 479 589"),
          edges("134 235 367 468 569 789"),
          edges("183 284 856 879 357 469"))
inside = S(range(3, 10))


def relation_test(A):
    # All choices of distinct middles.  Test forbidden consequences by
    # reducing the candidate row against a rational row-echelon basis.
    V = sorted(degree(A))

    def row(L, R):
        return [Fraction(L.count(x) - R.count(x)) for x in V]

    forbidden = [row([x], [y]) for x, y in choose(V, 2)]
    forbidden += [row([a, b], [c, d]) for a, b, c, d in permutations(V, 4)
                  if a < b and c < d and a < c]
    n = 0
    for mids in product(*A):
        if len(set(mids)) < len(A):
            continue
        n += 1
        basis = {}

        def reduce_row(u):
            for i in sorted(basis):
                if u[i]:
                    u = [x - u[i]*y for x, y in zip(u, basis[i])]
            return u

        for e, x in zip(A, mids):
            r = reduce_row(row([x, x], list(e - {x})))
            if any(r):
                i = next(j for j, a in enumerate(r) if a)
                basis[i] = [a/r[i] for a in r]
        assert any(not any(reduce_row(r)) for r in forbidden)
    return n


def upper():
    O = (0, 49, 75, 83, 98, 101, 117, 119, 121, 159, 269)
    aps = [S([a, b, c]) for a, b, c in choose(O, 3) if a+c == 2*b]
    assert len(aps) == 9 and linear(aps)
    table = [[-1]*4 for _ in range(4)]
    for A in subsets(O):
        if any(e <= A for e in aps):
            continue
        i = (0 in A) + 2*(269 in A)
        j = (101 in A) + 2*(119 in A)
        table[i][j] = max(table[i][j], len(A - {0, 269}))
    assert table == [[5, 6, 6, 6]] + [[4, 5, 5, 5]]*3

    # Multiply x-L by 251*269**K.  The resulting coordinates are integers.
    K = 18
    X, expected = set(), set()
    for j in range(K+1):
        f = {x: (251*x - 27169)*18**j*269**(K-j) for x in O}
        X.update(f.values())
        expected.update(relabel(aps, f))
    assert len(X) == 11+9*K and len(expected) == 9*(K+1)
    assert linear(expected)
    sums = defaultdict(list)
    for x, y in combinations_with_replacement(sorted(X), 2):
        sums[x+y].append((x, y))
    actual = set()
    for rows in sums.values():
        for a, b in choose(rows, 2):
            assert len(set(a+b)) == 3
            actual.add(S(a+b))
    assert actual == expected
    print("Tile: 18 steps, all 171 progression triples and the transition table")


def blocks_test():
    for i, A in enumerate(blocks):
        D = degree(A)
        assert linear(A) and sum(D[v] for v in inside) == 16
        assert D[1] == D[2] == 1 and min(D[v] for v in inside) == 2
        assert all(max(D[x] for x in e) >= 3 for e in A[:2])
        assert D[next(iter(A[0] & A[1]))] >= 3
        for J in subsets(A):
            if J:
                assert len(set(degree(J)) & inside) > len(J)
                assert len(J) == 1 or gap(J) >= 3
        opts = []
        for k, E in enumerate((S(), {1}, {2}, {1, 2})):
            C = [R for R in subsets(inside) if hits(R | E, A)]
            m = min(map(len, C))
            assert m == (3, 3, 3, 2)[k]
            opts.append([R for R in C if len(R) == m])
        assert all(S.union(*L) == inside for L in opts[:3])
        U = S.union(*opts[3])
        assert U == (S([6, 7, 8, 9]), S([6, 7, 8, 9]), S([5, 6, 7, 9]))[i]
        for pair in sets(inside, 2):
            assert any(pair <= C for C in opts[1]+opts[2])
            if not any(pair <= C for C in opts[0]):
                assert pair & U and any(pair <= e for e in A)
                assert not any(pair <= C for C in opts[3])

    # Lift one of the edges of F, repeating any one of its three points.
    for T in F:
        G = tuple(e for e in F if e != T)
        C = [Y for Y in sets(range(7), 2) if hits(Y, G)]
        assert C and S.union(*C) == S(range(7))-T
        for a, b, c in permutations(T):
            A = G + (S([7, a, b]), S([8, a, c]))
            assert any(S(relabel(A, dict(enumerate(p)) | {7: i, 8: j})) in
                       [S(B) for B in blocks] for i, j in ((1, 2), (2, 1))
                       for p in permutations(inside))
    print("Blocks: four end states, subfamilies, and the lifts of F")


def small_covers(A, k):
    # Branch on an uncovered edge. At a minimum k this lists all optima.
    def extend(C):
        e = next((f for f in A if not f & C), None)
        if e is None:
            yield C
        elif len(C) < k:
            for x in e:
                yield from extend(C | {x})
    return list(extend(S()))


def fourteen():
    n = m = 0
    Y = S(range(10, 17))
    for A, B in product(blocks, repeat=2):
        Z = [C for C in sets(inside, 3) if hits(C, A)]
        for x, y in permutations(inside, 2):
            if any({x, y} <= C for C in Z):
                continue
            R = relabel(B, {v: v+7 for v in inside} | {1: x, 2: y})
            for u, v in permutations(Y, 2):
                H = R + relabel(A, {1: u, 2: v})
                if not linear(H):
                    continue
                n += 1
                if small_covers(H, 5):
                    continue
                m += 1
                C = small_covers(H, 6)
                assert all(any(p <= c for c in C) for p in sets(inside | Y, 2))
    assert (n, m) == (3564, 100)
    print("Two blocks:", n, "linear placements,", m, "of cost six")


def copies(A):
    # On linear triples these degree conditions characterize F, Q.
    for J in choose(A, 5):
        D = degree(J)
        if sorted(D.values()) == [2]*6+[3]:
            yield S(J)
    for J in choose(A, 6):
        D = degree(J)
        if sorted(D.values()) != [2]*6+[3, 3]:
            continue
        high = S(x for x in D if D[x] == 3)
        if all(len(e & high) == 1 for e in J):
            yield S(J)


def circuit(A):
    return gap(A) == 1 and all(gap(J) >= 2 for k in range(2, len(A))
                               for J in choose(A, k))


def groups(X, k):
    # Unordered partition into <= k parts of size 1 or 2, padded by empties.
    if not X:
        yield (S(),)*k
    elif 0 < len(X) <= 2*k:
        x = min(X)
        for size in (0, 1):
            for R in sets(X-{x}, size):
                P = R | {x}
                for tail in groups(X-P, k-1):
                    yield (P,) + tail


def cubic():
    tally = Counter()
    bad = []
    for i, A in enumerate(blocks):
        for X in subsets(inside):
            if len(X) < 3:
                continue
            for L in groups(X, 3):
                if any(len(e & P) > 1 for e in A for P in L):
                    continue
                if not L[2]:
                    tally["two"] += 1
                    for z in (1, 2):
                        assert any(hits(C | {z}, A) and hits(C, L[:2])
                                   for C in sets(inside, 3))
                    continue
                tally["three"] += 1
                fresh = iter(range(10, 16-len(X)))
                off = tuple(P if len(P) == 2 else P | {next(fresh)} for P in L)
                E = A + off
                Y = S(degree(E)) - inside
                if any(hits(C | R, E) for k in (1, 2)
                       for R in sets(Y, k) for C in sets(inside, 4-k)):
                    continue
                bad.append((i, L))
                if len(X) == 6:
                    H = A[2:] + tuple(P | {0} for P in off)
                    assert circuit(H) and max(degree(A[:2]+H).values()) >= 4
                    Fs = [J for J in copies(H) if len(J) == 5]
                    assert len(set(S(degree(J)) for J in Fs)) >= 3
                    assert any(len(J & K) >= 2 for J, K in choose(Fs, 2))
                else:
                    assert len(X) == 3 and i == 2 and X in A[-2:]
    assert len(bad) == 8
    print("Cubic link patterns:", dict(tally))
    for i, L in bad:
        print("  block", i+1, "parts", *[sorted(e) for e in L])


def overlaps(A, T, B, R):
    # T and R are identified. Enumerate the image of V(B)-R up to
    # permutation of new vertices, fixing A pointwise.
    n = len(degree(A))
    Y = S(degree(A)) - T
    Z = sorted(S(degree(B)) - R)
    seen = set()
    for b in range(len(Z)+1):
        for old in choose(Y, len(Z)-b):
            for new in permutations(old + tuple(range(n, n+b))):
                f = dict(zip(Z, new))
                for t in permutations(T):
                    C = S(A) | S(relabel(B, f | dict(zip(R, t))))
                    if len(C) != n+b-1 or C in seen:
                        continue
                    seen.add(C)
                    D = degree(C)
                    if (max(D.values()) > 4 or any(D[x] > 3 for x in T)
                            or not linear(C) or not circuit(C)):
                        continue
                    W = list(copies(C))
                    J = S.intersection(*(S(degree(H)) for H in W))
                    if all(T in H for H in W) and all(D[x] <= 3 for x in J):
                        yield C


def intersections():
    for A in (F, Q):
        assert gap(A) == 2
        assert all(gap(J) >= 3 for k in range(2, len(A)) for J in choose(A, k))
    cases = ((F, F[0]), (F, F[3]), (Q, Q[0]))
    K = S(edges("016 038 057 127 148 236 347 456"))
    for (A, T), (B, R) in combinations_with_replacement(cases, 2):
        results = set(overlaps(A, T, B, R))
        assert results == ({K} if A == B == Q else set())
    W = list(copies(K))
    V = S(degree(K))
    assert len(W) == 3 and all(len(J) == 6 for J in W)
    assert S.intersection(*(S(degree(J)) for J in W)) == V-{2, 5, 8}
    # Even allowing an arbitrary exterior requirement on the three contacts,
    # the removal of 038 cannot help.
    for X in subsets({2, 5, 8}):
        vals = [min(len(R) for R in subsets(V) if X <= R and hits(R, J))
                for J in (K, K-S(edges("038")))]
        assert vals == [(3, 3, 4, 5)[len(X)]]*2
    print("Intersections: one labelled union, redundant edge 038")


def partitions(R):
    if not R:
        yield ()
        return
    x = min(R)
    for k in range(3):
        for Y in sets(R-{x}, k):
            P = Y | {x}
            if all(len(P & e) <= 1 for e in Q):
                for L in partitions(R-P):
                    yield (P,) + L


def canonical(L):
    return min(tuple(sorted(tuple(sorted((x*r+i) % 6 for x in P)) for P in L))
               for r in (1, -1) for i in range(6))


def survives(L):
    # For each possible value k use the necessary external cost bound
    # and require both the three-point and the edge-deletion tests.
    L = tuple(map(S, L))
    A = S(L)
    V = S(range(8))
    covers = [C for C in subsets(V) if hits(C, Q)]
    g = {I: min(len(C) for C in covers if hits(C, A-I))
         for I in subsets([P for P in L if len(P) < 3])}
    for k in range(3, g[S()]+1):
        lb = {I: max(0, k-g[I]) for I in g}
        opt = [C for C in covers if any(len(C)+lb[I] == k and hits(C, A-I)
                                         for I in g)]
        if not all(any(T <= C for C in opt) for T in sets(V, 3)):
            continue
        for e in Q + L:
            ok = [C for C in subsets(V-e) if hits(C, S(Q)-{e})
                  and any(len(C)+lb[I] == k-1 and hits(C, A-I-{e}) for I in g)]
            if not S(range(6))-e <= S().union(*ok):
                break
        else:
            return True
    return False


def eight():
    L = set(canonical(P) for P in partitions(S(range(6))))
    assert len(L) == 12
    assert {P for P in L if survives(P)} == {
        tuple((i,) for i in range(6)), ((0, 2, 4), (1, 3, 5))}
    print("Q: 12 rim partitions, two survivors")


def seven():
    # Comparison for the merge 03 and the two triples z12, l45.
    covers = [R for R in subsets(range(7)) if hits(R, F)]
    for C in subsets(range(6)):
        d = max(1, bool(C & {0, 3})+len(C & {1, 2})) + max(1, len(C & {4, 5}))
        assert any(C <= R and len(R) <= d+1 for R in covers)
    print("F: 64 comparisons for a merge")


if __name__ == "__main__":
    assert (relation_test(F), relation_test(Q)) == (54, 95)
    print("Arithmetic exclusions: 54 and 95 injective assignments")
    upper()
    blocks_test()
    fourteen()
    cubic()
    intersections()
    eight()
    seven()
    print("All finite checks passed.")
