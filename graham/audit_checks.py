"""Independent arithmetic and SAT checks for graham/upper-bound.md.

Requires Python 3 and python-sat (pysat).  The script does not replace the
unreleased report certificate package; it checks the finite claims that can
be reconstructed from the note.
"""
from itertools import product, combinations

# ---------- exact arithmetic ----------
M = 21017281
A2 = 53031936
A3 = 14355927801094910973468256
U = 2**40 * M + A2 * (M * (M - 1) // 2) + A3 * (M * (M - 1) * (M - 2) // 6)
assert U == 22213119113579616226996098225653579489358550016
assert U < 2**154
assert 1 + 2 * (2 * 3163072 + 704) + 8 * 1045448 == M
assert 8 * 6242496 + 2 * 704 * 2196 == A2

d = 297253
H = 5157127884
K = 1427936511289224
assert d * H > K
a = 3 * d
T = 3 * K // 2 + 1
S = 2**13 * (T - 1) + 1
assert 2**63 < S <= 2**64          # b = ceil(log2 S) = 64
assert 2**19 <= a < 2**20         # bitlength(a) = 20
assert 2**18 <= d < 2**19         # bitlength(d) = 19
b = 64
J = 13 + T * b + 19 * (T * (T - 1) // 2)
h = J + 20
c = J + h * a + 19 * T * (a * (a - 1) // 2) + 1
p = b + h + c
assert p == 38866228119536219463555908918977295783
assert 2 * p + 6 == 77732456239072438927111817837954591572
assert 2 * p + 6 < 2**126
print("arithmetic checks: OK")

# ---------- SAT helpers ----------
from pysat.solvers import Cadical195


def canon(vec):
    vec = tuple(vec)
    for x in vec:
        if x != 0:
            if x < 0:
                vec = tuple(-y for y in vec)
            break
    return vec


def dirs(dim):
    out = []
    for v in product([-1, 0, 1], repeat=dim):
        if any(v) and canon(v) == v:
            out.append(v)
    return out


def rect_sets_q6():
    def bits(x):
        return tuple((x >> i) & 1 for i in range(6))
    def unbits(v):
        return sum(v[i] << i for i in range(6))
    rects = set()
    for x in range(64):
        xv = bits(x)
        opts = [[0, 1] if xv[i] == 0 else [0, -1] for i in range(6)]
        for aa in product(*opts):
            if not any(aa):
                continue
            yv = tuple(xv[i] + aa[i] for i in range(6))
            y = unbits(yv)
            if y <= x:
                continue
            opts_b = []
            for i in range(6):
                if aa[i] != 0:
                    opts_b.append([0])
                else:
                    opts_b.append([0, 1] if xv[i] == 0 else [0, -1])
            for bb in product(*opts_b):
                if not any(bb):
                    continue
                zv = tuple(xv[i] + bb[i] for i in range(6))
                wv = tuple(yv[i] + bb[i] for i in range(6))
                if any(zv[i] not in (0, 1) or wv[i] not in (0, 1) for i in range(6)):
                    continue
                z, w = unbits(zv), unbits(wv)
                if len({x, y, z, w}) < 4:
                    continue
                rects.add(tuple(sorted([x, y, z, w])))
    return rects


def check_5d_split32():
    ds = dirs(5)
    var = {v: i + 1 for i, v in enumerate(ds)}
    clauses = set()
    for i, aa in enumerate(ds):
        for bb in ds[i + 1:]:
            if any(x != 0 and y != 0 for x, y in zip(aa, bb)):
                continue
            vs = [aa, bb, canon(tuple(aa[k] + bb[k] for k in range(5))),
                  canon(tuple(aa[k] - bb[k] for k in range(5)))]
            ids = [var[v] for v in vs]
            clauses.add(tuple(sorted(-x for x in ids)))
            clauses.add(tuple(sorted(ids)))
    cls = [list(c) for c in clauses]
    units = [var[canon(tuple(1 if k == j else 0 for k in range(5)))] for j in range(5)]
    assum = [[-units[0]], [units[1]], [units[2]], [units[3]], [units[4]]]  # pattern 4:1
    s = Cadical195(bootstrap_with=cls + assum)
    assert s.solve()
    s.delete()
    assum = [[-units[0]], [-units[1]], [-units[2]], [units[3]], [units[4]]]  # 3:2
    s = Cadical195(bootstrap_with=cls + assum)
    assert not s.solve()
    s.delete()
    print("5D 3:2 exclusion: OK")


def dirs5_and_profiles():
    ds = dirs(5)
    pvar = {v: i + 1 for i, v in enumerate(ds)}
    return ds, pvar


def build_two_slice(k, m):
    """k internal prefix bits, m internal tail bits, k+m=5; two slices."""
    ds, pvar = dirs5_and_profiles()
    rects = rect_sets_q6()
    tdiffs = list(product([-1, 0, 1], repeat=m))
    cvar = {}
    nxt = len(pvar) + 1
    for p0 in range(1 << k):
        for p1 in range(1 << k):
            for td in tdiffs:
                cvar[(p0, p1, td)] = nxt
                nxt += 1

    def vkey(x):
        b = [(x >> i) & 1 for i in range(6)]
        pp = sum(b[i] << i for i in range(k))
        tt = sum(b[k + i] << i for i in range(m))
        return pp, tt, b[5]

    def evar(u, v):
        p0, t0, s0 = u
        p1, t1, s1 = v
        if s0 == s1:
            b0 = [(p0 >> i) & 1 for i in range(k)] + [(t0 >> i) & 1 for i in range(m)]
            b1 = [(p1 >> i) & 1 for i in range(k)] + [(t1 >> i) & 1 for i in range(m)]
            vec = tuple(b1[i] - b0[i] for i in range(5))
            return pvar[canon(vec)]
        if s0 == 1:
            p0, p1, t0, t1 = p1, p0, t1, t0
        td = tuple(((t1 >> i) & 1) - ((t0 >> i) & 1) for i in range(m))
        return cvar[(p0, p1, td)]

    cls = set()
    for rect in rects:
        ks = [vkey(x) for x in rect]
        edges = [evar(ks[i], ks[j]) for i, j in combinations(range(4), 2)]
        cls.add(tuple(sorted(-e for e in edges)))
        cls.add(tuple(sorted(edges)))
    rect_cls = [list(c) for c in cls]
    eq = []
    base = [cvar[(0, 0, td)] for td in tdiffs]
    for pp in range(1, 1 << k):
        for idx, td in enumerate(tdiffs):
            aa, bb = cvar[(pp, pp, td)], base[idx]
            eq.append([-aa, bb])
            eq.append([aa, -bb])
    units = [pvar[canon(tuple(1 if kk == j else 0 for kk in range(5)))] for j in range(5)]
    unit_cls = [[-u] for u in units]  # all unit directions same colour
    return (len(pvar) + len(cvar), rect_cls, eq, unit_cls)


def check_three_tail_slice():
    # k=2 prefix bits, m=3 tail bits: 553 variables, 4728 rectangle clauses,
    # 162 equality clauses, 5 unit clauses; each unit pattern is UNSAT.
    nvars, rect_cls, eq, unit_cls = build_two_slice(2, 3)
    assert nvars == 553
    assert len(rect_cls) == 4728
    assert len(eq) == 162
    base = rect_cls + eq
    # reconstruct the five unit variables via the same canonical list
    ds = dirs(5)
    pvar = {v: i + 1 for i, v in enumerate(ds)}
    units = [pvar[canon(tuple(1 if kk == j else 0 for kk in range(5)))] for j in range(5)]
    patterns = [(0, 0, 0, 0, 0), (0, 0, 1, 0, 0), (1, 0, 0, 0, 0)]
    for pat in patterns:
        assumptions = [[(-units[j] if pat[j] == 0 else units[j])] for j in range(5)]
        s = Cadical195(bootstrap_with=base + assumptions)
        assert not s.solve()
        s.delete()
    print("six-dimensional two-slice obstruction (3 unit patterns): UNSAT OK")


def check_two_tail_block():
    # k=3 prefix bits, m=2 tail bits: 697 variables, 5484 rectangle clauses,
    # 126 equality clauses, 5 unit clauses = 5615 clauses; SAT.
    nvars, rect_cls, eq, unit_cls = build_two_slice(3, 2)
    assert nvars == 697
    assert len(rect_cls) == 5484
    assert len(eq) == 126
    assert len(rect_cls) + len(eq) + len(unit_cls) == 5615
    s = Cadical195(bootstrap_with=rect_cls + eq + unit_cls)
    assert s.solve()
    s.delete()
    print("two-tail-block model: 5615 clauses, SAT OK")


if __name__ == "__main__":
    check_5d_split32()
    check_three_tail_slice()
    check_two_tail_block()
    print("all audit checks: OK")
