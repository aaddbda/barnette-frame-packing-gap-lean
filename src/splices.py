"""Systematic comparison of splice topologies and bounded-face-length barriers.

Tests:
1. Direct pole-to-pole 3-edge-cut gluing of T(2,2,2) + T(2,2,2) (n=62).
2. Vertex-gluing of T(2,2,2) + T(2,2,2) at (4,8,8) and (4,4,8) vertices (n=62).
3. Cube-collared Q_3-gluing of T(2,2,2) + Q_3 + T(2,2,2) (n=68) and k=1..4.
4. All distinct 1-step max-face <= 8 C_4-expansions of T(2,2,2) (n=36).
5. All distinct 3-connected pure (4,8) 4-edge-cut splices of 2x T(2,2,2) (n=64).
6. Proof-by-enumeration of the 3-edge-cut face-length barrier on T(2,2,2):
   every vertex of T(2,2,2) lies on at least one 8-gon.
"""
from collections import Counter
from pathlib import Path
import json
import sys
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

from families_chain import ROOT, build_chain, build_cube, build_theta, edge, verify_barnette


def prune_masks(masks, dom=()):
    s = sorted(set(x for x in masks if x), key=int.bit_count)
    res = []
    for f in s:
        if any((g & f) == g for g in dom):
            continue
        if not any((g & f) == g for g in res):
            res.append(f)
    return res


def extract_single_cycle_frames(n, E):
    adj_e = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(E):
        adj_e[u].append((v, ei))
        adj_e[v].append((u, ei))
    pms = []

    def enum_pm(mask, cur):
        if mask == 0:
            pms.append(cur)
            return
        u = (mask & -mask).bit_length() - 1
        for v, ei in adj_e[u]:
            if (mask >> v) & 1:
                enum_pm(mask ^ (1 << u) ^ (1 << v), cur | (1 << ei))

    enum_pm((1 << n) - 1, 0)
    cycles = set()
    for i in range(len(pms)):
        M = pms[i]
        for j in range(i + 1, len(pms)):
            rem = M ^ pms[j]
            while rem:
                e0 = (rem & -rem).bit_length() - 1
                u0, v0 = E[e0]
                cyc = 1 << e0
                cur = v0
                prev_e = e0
                while cur != u0:
                    for nxt, ei in adj_e[cur]:
                        if ei != prev_e and ((rem >> ei) & 1):
                            cyc |= 1 << ei
                            cur = nxt
                            prev_e = ei
                            break
                rem ^= cyc
                cycles.add(cyc)
    out = []
    for cyc in cycles:
        e0 = (cyc & -cyc).bit_length() - 1
        u0, v0 = E[e0]
        f0 = 1 << e0
        f1 = 0
        cur = v0
        prev_e = e0
        parity = 1
        while cur != u0:
            for nxt, ei in adj_e[cur]:
                if ei != prev_e and ((cyc >> ei) & 1):
                    if parity:
                        f1 |= 1 << ei
                    else:
                        f0 |= 1 << ei
                    parity ^= 1
                    cur = nxt
                    prev_e = ei
                    break
        out.append((cyc, f0))
        out.append((cyc, f1))
    return out, len(pms)


def compress_cf(cf_list, active_cut_masks):
    buckets = {}
    for cyc, f in cf_list:
        sig = tuple((cyc & cm, f & cm) for cm in active_cut_masks)
        buckets.setdefault(sig, []).append(f)
    zero_sig = tuple((0, 0) for _ in active_cut_masks)
    internal = prune_masks(buckets.get(zero_sig, []))
    out = [(f, f) for f in internal]
    for sig, flist in buckets.items():
        if sig == zero_sig:
            continue
        cm_union = 0
        for c_part, _ in sig:
            cm_union |= c_part
        for f in prune_masks(flist, dom=internal):
            out.append((cm_union | f, f))
    return out


def glue_cf(mA, eA_cut, cfA, mB, eB_cut, cfB, keepA, keepB, perm=(0, 1, 2)):
    eBp = [eB_cut[p] for p in perm]
    b_map = {}
    nxt = mA
    for j in range(mB):
        if j in eBp:
            b_map[j] = eA_cut[eBp.index(j)]
        else:
            b_map[j] = nxt
            nxt += 1

    def remap(mask):
        res = 0
        while mask:
            lsb = mask & -mask
            res |= 1 << b_map[lsb.bit_length() - 1]
            mask ^= lsb
        return res

    cutA = sum(1 << e for e in eA_cut)
    cfA = compress_cf(cfA, [cutA] + [sum(1 << e for e in c) for c in keepA])
    cfB = compress_cf(cfB, [sum(1 << e for e in eB_cut)] + [sum(1 << e for e in c) for c in keepB])
    out = []
    portA = {}
    portB = {}
    for cyc, f in cfA:
        u = cyc & cutA
        if u == 0:
            out.append((cyc, f))
        else:
            portA.setdefault((u, f & cutA), []).append((cyc, f))
    for cyc, f in cfB:
        mc, mf = remap(cyc), remap(f)
        u = mc & cutA
        if u == 0:
            out.append((mc, mf))
        else:
            portB.setdefault((u, mf & cutA), []).append((mc, mf))
    for key, listA in portA.items():
        for cA, fA in listA:
            for cB, fB in portB.get(key, ()):
                out.append((cA | cB, fA | fB))
    new_keeps = list(keepA) + [[b_map[e] for e in c] for c in keepB]
    out = compress_cf(out, [sum(1 << e for e in c) for c in new_keeps])
    return nxt, new_keeps, out


def solve_frames_exact(m, min_fr):
    A = np.zeros((len(min_fr), m))
    for i, f in enumerate(min_fr):
        x = f
        while x:
            lsb = x & -x
            A[i, lsb.bit_length() - 1] = 1.0
            x ^= lsb
    lp = linprog(np.ones(m), A_ub=-A, b_ub=-np.ones(len(min_fr)), bounds=(0, 1))
    assert lp.success
    tau_star = float(round(lp.fun, 6))
    nu_ub = int(np.floor(tau_star + 1e-7))
    ip_cf = milp(
        c=np.ones(m),
        integrality=np.ones(m),
        bounds=Bounds(np.zeros(m), np.ones(m)),
        constraints=LinearConstraint(A, np.ones(len(min_fr)), np.inf),
    )
    assert ip_cf.success
    cf = int(round(ip_cf.fun))
    # Bottleneck Fix A: pack short frames (<= 7 edges) first; if hitting floor(tau*), done!
    short_fr = [f for f in min_fr if f.bit_count() <= 7]
    nu = -1
    if short_fr:
        As = np.zeros((len(short_fr), m))
        for i, f in enumerate(short_fr):
            x = f
            while x:
                lsb = x & -x
                As[i, lsb.bit_length() - 1] = 1.0
                x ^= lsb
        ip_s = milp(
            c=-np.ones(len(short_fr)),
            integrality=np.ones(len(short_fr)),
            bounds=Bounds(np.zeros(len(short_fr)), np.ones(len(short_fr))),
            constraints=LinearConstraint(As.T, -np.inf, np.ones(m)),
            options={"time_limit": 2.0},
        )
        if ip_s.fun is not None:
            nu = int(round(-ip_s.fun))
    if nu < nu_ub:
        ip_nu = milp(
            c=-np.ones(len(min_fr)),
            integrality=np.ones(len(min_fr)),
            bounds=Bounds(np.zeros(len(min_fr)), np.ones(len(min_fr))),
            constraints=LinearConstraint(A.T, -np.inf, np.ones(m)),
            options={"time_limit": 10.0},
        )
        assert ip_nu.success
        nu = int(round(-ip_nu.fun))
    return nu, tau_star, cf


def read_plantri_full(line):
    t, r = line.split()
    rot = [[ord(c) - 97 for c in w] for w in r.split(",")]
    dart = {(i, j): (j, rot[j][rot[j].index(i) - 1]) for i, w in enumerate(rot) for j in w}
    e_dual = sorted(d for d in dart if d[0] < d[1])
    tri_map = {d: tuple(sorted({d[0], dart[d][0], dart[dart[d]][0]})) for d in dart}
    vlist = sorted(set(tri_map.values()))
    vmap = {v: i for i, v in enumerate(vlist)}
    n = len(vlist)
    E = sorted(edge(vmap[tri_map[(i, j)]], vmap[tri_map[(j, i)]]) for i, j in e_dual)
    vf = [tuple(sorted(len(rot[f]) for f in v)) for v in vlist]
    faces = [[vmap[tri_map[(i, j)]] for j in w] for i, w in enumerate(rot)]
    return n, E, faces, vf


def ord_nbrs(fcs, v):
    rots = [fc[fc.index(v):] + fc[:fc.index(v)] for fc in fcs if v in fc]
    out = [rots[0]]
    rem = rots[1:]
    while rem:
        nxt = next(x for x in rem if x[1] == out[-1][-1])
        out.append(nxt)
        rem.remove(nxt)
    return [fc[1] for fc in out]


def glue_planar_3cut_local(nA, EA, fA, vA, nB, EB, fB, vB, shiftB=0):
    def ord_f(fcs, v):
        rots = [fc[fc.index(v):] + fc[:fc.index(v)] for fc in fcs if v in fc]
        out = [rots[0]]
        rem = rots[1:]
        while rem:
            nxt = next(x for x in rem if x[1] == out[-1][-1])
            out.append(nxt)
            rem.remove(nxt)
        return out

    ordA = ord_f(fA, vA)
    ordB = ord_f(fB, vB)
    ordB = ordB[shiftB:] + ordB[:shiftB]
    nbrA = [fc[1] for fc in ordA]
    nbrB = [ordB[0][1], ordB[2][1], ordB[1][1]]
    matchB = [ordB[2], ordB[1], ordB[0]]
    mA = {u: i for i, u in enumerate(x for x in range(nA) if x != vA)}
    mB = {u: len(mA) + i for i, u in enumerate(x for x in range(nB) if x != vB)}
    newE = sorted(
        [edge(mA[u], mA[w]) for u, w in EA if u != vA and w != vA]
        + [edge(mB[u], mB[w]) for u, w in EB if u != vB and w != vB]
        + [edge(mA[nbrA[t]], mB[nbrB[t]]) for t in range(3)]
    )
    nf = (
        [[mA[u] for u in fc] for fc in fA if vA not in fc]
        + [[mB[u] for u in fc] for fc in fB if vB not in fc]
        + [[mA[u] for u in ordA[t][1:]] + [mB[u] for u in matchB[t][1:]] for t in range(3)]
    )
    return len(mA) + len(mB), newE, nf, mA, mB


def c4_expand_face(n, E, faces, f_idx, pos1, pos2):
    f = faces[f_idx]
    L = len(f)
    u1, v1 = f[pos1], f[(pos1 + 1) % L]
    u2, v2 = f[pos2], f[(pos2 + 1) % L]
    e1, e2 = edge(u1, v1), edge(u2, v2)
    a1, b1, a2, b2 = n, n + 1, n + 2, n + 3
    newE = [e for e in E if e != e1 and e != e2] + [
        edge(u1, a1), edge(a1, b1), edge(b1, v1),
        edge(u2, a2), edge(a2, b2), edge(b2, v2),
        edge(a1, b2), edge(b1, a2),
    ]
    new_faces = []
    for idx, fc in enumerate(faces):
        if idx == f_idx:
            p12 = []
            k = (pos1 + 1) % L
            while k != pos2:
                p12.append(fc[k])
                k = (k + 1) % L
            p12.append(fc[pos2])
            p21 = []
            k = (pos2 + 1) % L
            while k != pos1:
                p21.append(fc[k])
                k = (k + 1) % L
            p21.append(fc[pos1])
            new_faces.append([b1] + p12 + [a2])
            new_faces.append([a1, b1, a2, b2])
            new_faces.append([b2] + p21 + [a1])
        else:
            nfc = []
            Lf = len(fc)
            for k in range(Lf):
                x, y = fc[k], fc[(k + 1) % Lf]
                nfc.append(x)
                if (x, y) == (u1, v1):
                    nfc.extend([a1, b1])
                elif (x, y) == (v1, u1):
                    nfc.extend([b1, a1])
                elif (x, y) == (u2, v2):
                    nfc.extend([a2, b2])
                elif (x, y) == (v2, u2):
                    nfc.extend([b2, a2])
            new_faces.append(nfc)
    return n + 4, sorted(newE), new_faces


def solve_factored_4cut(n, E):
    m = len(E)
    adj_e = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(E):
        adj_e[u].append((v, ei))
        adj_e[v].append((u, ei))
    cut_e = [ei for ei, (u, v) in enumerate(E) if (u < 32) != (v < 32)]
    cut_mask = sum(1 << e for e in cut_e)
    hm1 = sum(1 << ei for ei, (u, v) in enumerate(E) if u < 32 and v < 32)
    hm2 = sum(1 << ei for ei, (u, v) in enumerate(E) if u >= 32 and v >= 32)

    def half_pms(v_off):
        by_cut = {}
        for cm in range(16):
            used_v = 0
            emask = 0
            ok = True
            for bi, ei in enumerate(cut_e):
                if (cm >> bi) & 1:
                    u, v = E[ei]
                    w = u if (v_off <= u < v_off + 32) else v
                    if (used_v >> (w - v_off)) & 1:
                        ok = False
                        break
                    used_v |= 1 << (w - v_off)
                    emask |= 1 << ei
            if not ok:
                continue
            rem = ((1 << 32) - 1) ^ used_v
            if rem.bit_count() % 2 != 0:
                continue
            res = []

            def rec(rm, cur):
                if rm == 0:
                    res.append(cur)
                    return
                ul = (rm & -rm).bit_length() - 1
                u = ul + v_off
                for v, ei in adj_e[u]:
                    if v_off <= v < v_off + 32 and ((rm >> (v - v_off)) & 1):
                        rec(rm ^ (1 << ul) ^ (1 << (v - v_off)), cur | (1 << ei))

            rec(rem, emask)
            if res:
                by_cut[cm] = res
        return by_cut

    h1 = half_pms(0)
    h2 = half_pms(32)
    active = [cm for cm in range(16) if cm in h1 and cm in h2]
    npm = sum(len(h1[cm]) * len(h2[cm]) for cm in active)

    def extract_pair(M, N):
        rem = M ^ N
        frs = []
        while rem:
            e0 = (rem & -rem).bit_length() - 1
            u0, v0 = E[e0]
            cyc = 1 << e0
            fM = (1 << e0) if ((M >> e0) & 1) else 0
            fN = (1 << e0) ^ fM
            cur = v0
            prev_e = e0
            while cur != u0:
                for nxt, ei in adj_e[cur]:
                    if ei != prev_e and ((rem >> ei) & 1):
                        cyc |= 1 << ei
                        if (M >> ei) & 1:
                            fM |= 1 << ei
                        else:
                            fN |= 1 << ei
                        cur = nxt
                        prev_e = ei
                        break
            rem ^= cyc
            frs.append(fM)
            frs.append(fN)
        return frs

    def find_half(h_dict, Sh, cm1, cm2):
        L1 = h_dict[cm1]
        L2 = h_dict[cm2]
        owns = {}
        all2 = (1 << len(L2)) - 1
        for j, np_m in enumerate(L2):
            x = np_m & Sh
            while x:
                lsb = x & -x
                e = lsb.bit_length() - 1
                owns[e] = owns.get(e, 0) | (1 << j)
                x ^= lsb
        for i, mp_m in enumerate(L1):
            comm = all2
            x = mp_m & Sh
            while x:
                lsb = x & -x
                e = lsb.bit_length() - 1
                comm &= owns.get(e, 0)
                x ^= lsb
            if cm1 == cm2:
                comm ^= 1 << i
            if comm:
                return mp_m, L2[(comm & -comm).bit_length() - 1]
        return None

    def find_violations(S_mask):
        S1, S2, Sc = S_mask & hm1, S_mask & hm2, S_mask & cut_mask
        viols = []
        for cm1 in active:
            m1a, m2a = h1[cm1][0], h2[cm1][0]
            w1 = find_half(h1, S1, cm1, cm1)
            if w1:
                viols.append((w1[0] | m2a, w1[1] | m2a))
            w2 = find_half(h2, S2, cm1, cm1)
            if w2:
                viols.append((m1a | w2[0], m1a | w2[1]))
            for cm2 in active:
                if cm1 == cm2:
                    continue
                if (h1[cm1][0] & Sc) & ~(h1[cm2][0] & cut_mask):
                    continue
                w1 = find_half(h1, S1, cm1, cm2)
                if not w1:
                    continue
                w2 = find_half(h2, S2, cm1, cm2)
                if not w2:
                    continue
                viols.append((w1[0] | w2[0], w1[1] | w2[1]))
        return viols

    frames = set()
    rng = np.random.RandomState(7)
    for cm1 in active:
        for _ in range(30):
            m1 = h1[cm1][rng.randint(len(h1[cm1]))]
            m2 = h2[cm1][rng.randint(len(h2[cm1]))]
            cm2 = active[rng.randint(len(active))]
            n1p = h1[cm2][rng.randint(len(h1[cm2]))]
            n2p = h2[cm2][rng.randint(len(h2[cm2]))]
            if (m1 | m2) != (n1p | n2p):
                frames.update(extract_pair(m1 | m2, n1p | n2p))
    while True:
        flist = sorted(frames)
        A = np.zeros((len(flist), m))
        for i, f in enumerate(flist):
            x = f
            while x:
                lsb = x & -x
                A[i, lsb.bit_length() - 1] = 1.0
                x ^= lsb
        ip_cf = milp(
            c=np.ones(m),
            integrality=np.ones(m),
            bounds=Bounds(np.zeros(m), np.ones(m)),
            constraints=LinearConstraint(A, np.ones(len(flist)), np.inf),
        )
        cf_cand = int(round(ip_cf.fun))
        S_mask = sum(1 << e for e in range(m) if ip_cf.x[e] > 0.5)
        viols = find_violations(S_mask)
        if not viols:
            cf = cf_cand
            break
        for M, N in viols:
            for fr in extract_pair(M, N):
                if (fr & S_mask) == 0:
                    frames.add(fr)
    flist = sorted(frames)
    A = np.zeros((len(flist), m))
    for i, f in enumerate(flist):
        x = f
        while x:
            lsb = x & -x
            A[i, lsb.bit_length() - 1] = 1.0
            x ^= lsb
    lp = linprog(np.ones(m), A_ub=-A, b_ub=-np.ones(len(flist)), bounds=(0, 1))
    return npm, float(round(lp.fun, 6)), cf


def run_all():
    nT, ET, facesT, _, _, _ = build_theta((2, 2, 2))
    cfT, _ = extract_single_cycle_frames(nT, ET)
    adjT, _ = verify_barnette(nT, ET, facesT)
    colT = [-1] * nT
    colT[0] = 0
    q = [0]
    for u in q:
        for v in adjT[u]:
            if colT[v] == -1:
                colT[v] = 1 - colT[u]
                q.append(v)

    v_faces = [[] for _ in range(nT)]
    for fc in facesT:
        for v in fc:
            v_faces[v].append(len(fc))
    # Verify 3-edge-cut face-length barrier on T(2,2,2)
    assert all(8 in vf for vf in v_faces), "Every vertex of T(2,2,2) must lie on an 8-gon"

    results = {
        "direct_3cut": [],
        "q3_chain": [],
        "pure468_chain": [],
        "pure468_zero_port": {},
        "direct_3cut_extra": [],
        "c4_max8": [],
        "pure48_4cut": [],
    }

    # 1. Direct 3-edge-cut gluings of T(2,2,2) + T(2,2,2)
    for ftype in ([8, 8, 8], [4, 8, 8], [4, 4, 8]):
        v0 = next(v for v in range(nT) if sorted(v_faces[v]) == ftype and colT[v] == 0)
        v1 = next(v for v in range(nT) if sorted(v_faces[v]) == ftype and colT[v] == 1)
        e0 = [ei for ei, (u, v) in enumerate(ET) if u == v0 or v == v0]
        e1 = [ei for ei, (u, v) in enumerate(ET) if u == v1 or v == v1]
        for perm in ((0, 1, 2), (0, 2, 1)):
            m2, _, cf2 = glue_cf(len(ET), e0, cfT, len(ET), e1, cfT, [], [], perm=perm)
            nu, ts, cf = solve_frames_exact(m2, prune_masks(f for _, f in cf2))
            results["direct_3cut"].append(
                {
                    "vertex_type": ftype,
                    "perm": list(perm),
                    "n": 62,
                    "nu_fr": nu,
                    "tau_star": ts,
                    "cf": cf,
                    "gap_int": cf - nu,
                    "gap_frac": round(cf - ts, 6),
                }
            )

    # 2. Q_3-collared chain k = 1..4
    eT0 = [ei for ei, (u, v) in enumerate(ET) if u == 0 or v == 0]
    eT1 = [ei for ei, (u, v) in enumerate(ET) if u == 1 or v == 1]
    nQ, EQ, _ = build_cube()
    cfQ, _ = extract_single_cycle_frames(nQ, EQ)
    eQ0 = [ei for ei, (u, v) in enumerate(EQ) if u == 0 or v == 0]
    eQ7 = [ei for ei, (u, v) in enumerate(EQ) if u == 7 or v == 7]

    cur_m, cur_keeps, cur_cf = len(ET), [eT1], compress_cf(cfT, [sum(1 << e for e in eT1)])
    for k in range(1, 5):
        if k > 1:
            cur_m, cur_keeps, cur_cf = glue_cf(cur_m, cur_keeps[0], cur_cf, len(EQ), eQ0, cfQ, [], [eQ7])
            cur_m, cur_keeps, cur_cf = glue_cf(cur_m, cur_keeps[0], cur_cf, len(ET), eT0, cfT, [], [eT1])
        nu, ts, cf = solve_frames_exact(cur_m, prune_masks(f for _, f in cur_cf))
        results["q3_chain"].append(
            {
                "k": k,
                "n": 36 * k - 4,
                "m": cur_m,
                "tau_face": 18 * k,
                "nu_fr": nu,
                "tau_star": ts,
                "cf": cf,
                "gap_int": cf - nu,
                "gap_frac": round(cf - ts, 6),
            }
        )

    # 2b. Pure (4,6,8)-polyhedron chain H_k from n=34 row 3760 at (v0=28, v1=9)
    line3760 = next(l for l in (ROOT / "results" / "gaps_34.txt").read_text().splitlines() if l.startswith("3760 "))
    p3760 = line3760.split()
    nH, EH, fH, vfH = read_plantri_full(p3760[10] + " " + p3760[11])
    adjH, _ = verify_barnette(nH, EH, fH)
    colH = [-1] * nH
    colH[0] = 0
    qH = [0]
    for u in qH:
        for v in adjH[u]:
            if colH[v] == -1:
                colH[v] = 1 - colH[u]
                qH.append(v)
    v0, v1 = 28, 9
    assert colH[v0] != colH[v1] and vfH[v0] == (6, 6, 6) and vfH[v1] == (6, 6, 6)
    f_v0 = {i for i, fc in enumerate(fH) if v0 in fc}
    f_v1 = {i for i, fc in enumerate(fH) if v1 in fc}
    assert not (f_v0 & f_v1), "Incident hexagons of v0 and v1 must be disjoint"

    cfH, npmH = extract_single_cycle_frames(nH, EH)
    minH = prune_masks(f for _, f in cfH)
    AH = np.zeros((len(minH), len(EH)))
    for i, f in enumerate(minH):
        x = f
        while x:
            lsb = x & -x
            AH[i, lsb.bit_length() - 1] = 1.0
            x ^= lsb
    ub_zp = np.ones(len(EH))
    port_edges = [ei for ei, (a, b) in enumerate(EH) if a in (v0, v1) or b in (v0, v1)]
    assert len(port_edges) == 6
    for ei in port_edges:
        ub_zp[ei] = 0.0
    lp_zp = linprog(np.ones(len(EH)), A_ub=-AH, b_ub=-np.ones(len(minH)), bounds=list(zip(np.zeros(len(EH)), ub_zp)))
    assert lp_zp.success and abs(lp_zp.fun - 61.0 / 3.0) < 1e-6
    w3_zp = [int(round(x * 3)) for x in lp_zp.x]
    assert sum(w3_zp) == 61 and all(w3_zp[ei] == 0 for ei in port_edges)
    assert set(w3_zp) <= {0, 1, 2, 3}
    ip_zp = milp(
        c=np.ones(len(EH)),
        integrality=np.ones(len(EH)),
        bounds=Bounds(np.zeros(len(EH)), ub_zp),
        constraints=LinearConstraint(AH, np.ones(len(minH)), np.inf),
    )
    assert ip_zp.success and int(round(ip_zp.fun)) == 21
    S0_zp = [ei for ei in range(len(EH)) if ip_zp.x[ei] > 0.5]
    assert len(S0_zp) == 21 and not (set(S0_zp) & set(port_edges))
    results["pure468_zero_port"] = {
        "graph_id": 3760,
        "n": nH,
        "pm": npmH,
        "v0": v0,
        "v1": v1,
        "v0_color": colH[v0],
        "v1_color": colH[v1],
        "v0_faces": list(vfH[v0]),
        "v1_faces": list(vfH[v1]),
        "lp_weight_x3_sum": sum(w3_zp),
        "lp_weights_x3": w3_zp,
        "cf_zero_port_size": len(S0_zp),
        "cf_zero_port_edges": S0_zp,
    }

    eidxH = {e: i for i, e in enumerate(EH)}
    eidxQ = {e: i for i, e in enumerate(EQ)}
    _, _, fQ = build_cube()
    eq0_ord = [eidxQ[edge(0, x)] for x in ord_nbrs(fQ, 0)]
    eq7_ord = [eidxQ[edge(7, x)] for x in ord_nbrs(fQ, 7)]
    e0_ord = [eidxH[edge(v0, x)] for x in ord_nbrs(fH, v0)]
    e1_ord = [eidxH[edge(v1, x)] for x in ord_nbrs(fH, v1)]

    cm, ck, ccf = len(EH), [e1_ord], compress_cf(cfH, [sum(1 << e for e in e1_ord)])
    cn, cE, cfcs, cv1 = nH, EH, fH, v1
    for k in range(1, 5):
        if k > 1:
            cm, ck, ccf = glue_cf(cm, ck[0], ccf, len(EQ), eq0_ord, cfQ, [], [eq7_ord], perm=(2, 1, 0))
            cm, ck, ccf = glue_cf(cm, ck[0], ccf, len(EH), e0_ord, cfH, [], [e1_ord], perm=(2, 1, 0))
            cn, cE, cfcs, mA1, mQ = glue_planar_3cut_local(cn, cE, cfcs, cv1, nQ, EQ, fQ, 0, shiftB=1)
            cn, cE, cfcs, mA2, mH = glue_planar_3cut_local(cn, cE, cfcs, mQ[7], nH, EH, fH, v0, shiftB=0)
            if k == 2:
                adj2 = {u: set() for u in range(cn)}
                for u, v in cE:
                    adj2[u].add(v)
                    adj2[v].add(u)
                qv = {mA2[mQ[u]] for u in range(1, 7)}
                beta = [next(w for w in adj2[mA2[mA1[x]]] if w in qv) for x in ord_nbrs(fH, v1)]
                alpha = [next(w for w in adj2[mH[x]] if w in qv) for x in ord_nbrs(fH, v0)]
                mat = [[int(alpha[j] in adj2[beta[i]]) for j in range(3)] for i in range(3)]
                assert mat == [[0, 1, 1], [1, 1, 0], [1, 0, 1]], f"Unexpected C6 collar matrix: {mat}"
            cv1 = mH[v1]
        verify_barnette(cn, cE, cfcs)
        flens = dict(sorted(Counter(len(x) for x in cfcs).items()))
        assert max(flens) == 8
        nu, ts, cf = solve_frames_exact(cm, prune_masks(f for _, f in ccf))
        # Exact tau_face via MILP on facial frames
        ceidx = {e: i for i, e in enumerate(cE)}
        ffr = []
        for fc in cfcs:
            eds = [ceidx[edge(fc[i], fc[(i + 1) % len(fc)])] for i in range(len(fc))]
            ffr.append(eds[::2])
            ffr.append(eds[1::2])
        Af = np.zeros((len(ffr), len(cE)))
        for i, f in enumerate(ffr):
            for e in f:
                Af[i, e] = 1.0
        ipf = milp(
            c=np.ones(len(cE)),
            integrality=np.ones(len(cE)),
            bounds=Bounds(np.zeros(len(cE)), np.ones(len(cE))),
            constraints=LinearConstraint(Af, np.ones(len(ffr)), np.inf),
        )
        fac = int(round(ipf.fun))
        results["pure468_chain"].append(
            {
                "k": k,
                "n": cn,
                "m": cm,
                "faces": {str(a): b for a, b in flens.items()},
                "tau_face": fac,
                "nu_fr": nu,
                "tau_star": ts,
                "cf": cf,
                "gap_int": cf - nu,
                "gap_frac": round(cf - ts, 6),
            }
        )

    # 2c. Direct 3-edge-cut splices of G_1566 + G_1566 (n=62) and G_3760 + G_3760 at (4,4,6) (n=66, max<=8)
    line1566 = next(l for l in (ROOT / "results" / "gaps_8_32.txt").read_text().splitlines() if l.startswith("1566 "))
    p1566 = line1566.split()
    n15, E15, f15, vf15 = read_plantri_full(p1566[10] + " " + p1566[11])
    adj15, _ = verify_barnette(n15, E15, f15)
    col15 = [-1] * n15
    col15[0] = 0
    q15 = [0]
    for u in q15:
        for v in adj15[u]:
            if col15[v] == -1:
                col15[v] = 1 - col15[u]
                q15.append(v)
    cf15, _ = extract_single_cycle_frames(n15, E15)
    eidx15 = {e: i for i, e in enumerate(E15)}
    u0_15 = next(v for v in range(n15) if col15[v] == 0 and vf15[v] == (4, 10, 10))
    u1_15 = next(v for v in range(n15) if col15[v] == 1 and vf15[v] == (4, 10, 10))
    eu0_15 = [eidx15[edge(u0_15, x)] for x in ord_nbrs(f15, u0_15)]
    eu1_15 = [eidx15[edge(u1_15, x)] for x in ord_nbrs(f15, u1_15)]
    m_15, _, cf_15 = glue_cf(len(E15), eu0_15, cf15, len(E15), eu1_15, cf15, [], [], perm=(2, 1, 0))
    nu15, ts15, cf15_v = solve_frames_exact(m_15, prune_masks(f for _, f in cf_15))
    results["direct_3cut_extra"].append(
        {"label": "G1566+G1566 at (4,10,10)", "n": 62, "nu_fr": nu15, "tau_star": ts15, "cf": cf15_v, "gap_int": cf15_v - nu15}
    )

    u0_37 = next(v for v in range(nH) if colH[v] == 0 and vfH[v] == (4, 4, 6))
    u1_37 = next(v for v in range(nH) if colH[v] == 1 and vfH[v] == (4, 4, 6))
    eu0_37 = [eidxH[edge(u0_37, x)] for x in ord_nbrs(fH, u0_37)]
    eu1_37 = [eidxH[edge(u1_37, x)] for x in ord_nbrs(fH, u1_37)]
    # Check planar gluing at (4,4,6)+(4,4,6) matching 4-6, 6-4, 4-4 gives max face <= 8
    n37d, E37d, f37d, _, _ = glue_planar_3cut_local(nH, EH, fH, u0_37, nH, EH, fH, u1_37)
    fl37d = dict(sorted(Counter(len(x) for x in f37d).items()))
    m_37, _, cf_37 = glue_cf(len(EH), eu0_37, cfH, len(EH), eu1_37, cfH, [], [], perm=(2, 1, 0))
    nu37, ts37, cf37_v = solve_frames_exact(m_37, prune_masks(f for _, f in cf_37))
    results["direct_3cut_extra"].append(
        {
            "label": "G3760+G3760 direct at (4,4,6)",
            "n": n37d,
            "max_face": max(fl37d),
            "faces": {str(a): b for a, b in fl37d.items()},
            "nu_fr": nu37,
            "tau_star": ts37,
            "cf": cf37_v,
            "gap_int": cf37_v - nu37,
        }
    )

    # 3. All distinct 1-step max-face <= 8 C_4-expansions of T(2,2,2) (Bottleneck Fix B: pre-dedup!)
    seen_c4_topo = set()
    for fi, fc in enumerate(facesT):
        L = len(fc)
        for p1 in range(L):
            for p2 in range(p1 + 2, L, 2):
                n2, E2, f2 = c4_expand_face(nT, ET, facesT, fi, p1, p2)
                if max(len(x) for x in f2) <= 8:
                    flens = tuple(sorted(len(x) for x in f2))
                    vf2 = tuple(sorted(tuple(sorted(len(x) for x in f2 if v in x)) for v in range(n2)))
                    topo_sig = (L, p2 - p1, flens, vf2)
                    if topo_sig in seen_c4_topo:
                        continue
                    seen_c4_topo.add(topo_sig)
                    cf2, npm = extract_single_cycle_frames(n2, E2)
                    nu, ts, cf = solve_frames_exact(len(E2), prune_masks(f for _, f in cf2))
                    results["c4_max8"].append(
                        {
                            "face_len": L,
                            "split_dist": p2 - p1,
                            "n": n2,
                            "pm": npm,
                            "faces": {str(a): b for a, b in sorted(Counter(flens).items())},
                            "nu_fr": nu,
                            "tau_star": ts,
                            "cf": cf,
                            "gap_int": cf - nu,
                        }
                    )

    # 4. All distinct 3-connected pure (4,8) 4-edge-cut splices of 2x T(2,2,2)
    edge_faces = {e: [] for e in ET}
    for fi, fc in enumerate(facesT):
        L = len(fc)
        for k_i in range(L):
            edge_faces[edge(fc[k_i], fc[(k_i + 1) % L])].append(fi)
    seen_4cut = set()
    for fi, fc in enumerate(facesT):
        L = len(fc)
        for p1 in range(L):
            for p2 in range(p1 + 2, L):
                if p1 == 0 and p2 == L - 1:
                    continue
                u1, v1 = fc[p1], fc[(p1 + 1) % L]
                u2, v2 = fc[p2], fc[(p2 + 1) % L]
                e1, e2 = edge(u1, v1), edge(u2, v2)
                for flip in (False, True):
                    cand = [(u1, v1), (v1, u1), (u2, v2), (v2, u2)] if not flip else [(u1, v2), (v1, u2), (u2, v1), (v2, u1)]
                    if not all(colT[a] != colT[b] for a, b in cand):
                        continue
                    other1 = [x for x in edge_faces[e1] if x != fi][0]
                    other2 = [x for x in edge_faces[e2] if x != fi][0]
                    if other1 == other2:
                        continue
                    d12 = (p2 - p1 - 1) % L
                    d21 = (p1 - p2 - 1) % L
                    rem_f = [len(facesT[x]) for x in range(len(facesT)) if x not in (fi, other1, other2)] * 2
                    merged = (
                        [len(facesT[other1]) * 2, len(facesT[other2]) * 2, 2 * d12 + 2, 2 * d21 + 2]
                        if not flip
                        else [len(facesT[other1]) + len(facesT[other2])] * 2 + [2 * d12 + 2, 2 * d21 + 2]
                    )
                    if max(rem_f + merged) > 8:
                        continue
                    newE = sorted(
                        [e for e in ET if e != e1 and e != e2]
                        + [edge(a + nT, b + nT) for a, b in ET if edge(a, b) != e1 and edge(a, b) != e2]
                        + [edge(a, b + nT) for a, b in cand]
                    )
                    N = 2 * nT
                    adj = [[] for _ in range(N)]
                    for a, b in newE:
                        adj[a].append(b)
                        adj[b].append(a)
                    conn3 = True
                    for x in range(N):
                        for y in range(x + 1, N):
                            s = next(z for z in range(3) if z != x and z != y)
                            vis = {x, y, s}
                            qq = [s]
                            for a in qq:
                                for b in adj[a]:
                                    if b not in vis:
                                        vis.add(b)
                                        qq.append(b)
                            if len(qq) != N - 2:
                                conn3 = False
                                break
                        if not conn3:
                            break
                    if not conn3:
                        continue
                    key = (L, p2 - p1, flip, tuple(sorted(rem_f + merged)))
                    if key in seen_4cut:
                        continue
                    seen_4cut.add(key)
                    npm, ts_lb, cf = solve_factored_4cut(N, newE)
                    results["pure48_4cut"].append(
                        {
                            "face_len": L,
                            "split_dist": p2 - p1,
                            "flip": flip,
                            "n": N,
                            "pm": npm,
                            "faces": {str(a): b for a, b in sorted(Counter(rem_f + merged).items())},
                            "tau_star_lb": ts_lb,
                            "cf": cf,
                            "gap_frac_ub": round(cf - ts_lb, 6),
                        }
                    )
    return results


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "--check"
    data = run_all()
    out_path = ROOT / "results" / "splices.json"
    text = json.dumps(data, indent=2) + "\n"
    if mode == "--write":
        out_path.write_text(text)
    elif mode == "--check":
        assert out_path.read_text() == text, "splices.json mismatch"
    else:
        raise SystemExit("usage: splices.py [--check|--write]")
    print("splices: verified", {k: len(v) for k, v in data.items()})
    for r in data["q3_chain"]:
        print(f"  Q3-chain k={r['k']} (n={r['n']}): fac={r['tau_face']}, nu={r['nu_fr']}, tau*={r['tau_star']}, cf={r['cf']}, gap={r['gap_int']}")


if __name__ == "__main__":
    main()
