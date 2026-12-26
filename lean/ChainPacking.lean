import Chain
/- Exact packing, scaled fractional duality, facial cover, and linear unbounded
   gap theorems for the cube-collared theta-chain family C_k(p^(1),...,p^(k)). -/
namespace ChainPacking
open Theta Ladder Collar Chain
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def chainZero : (L : Spec) → ChainVal L
  | .single _ => zero3
  | .cons _ r => (zero3, Collar.Edges.zero, chainZero r)

def chainJoin : (L : Spec) → ChainVal L → ChainVal L → ChainVal L
  | .single _, a, b => join3 a b
  | .cons _ r, (a, ha, ar), (b, hb, br) => (join3 a b, Collar.Edges.add ha hb, chainJoin r ar br)

def chainDiff : (L : Spec) → ChainVal L → ChainVal L → ChainVal L
  | .single _, a, b => diff3 a b
  | .cons _ r, (a, ha, ar), (b, hb, br) => (diff3 a b, Collar.Edges.sub ha hb, chainDiff r ar br)

def ChainRow (L : Spec) (x : ChainVal L) : Prop :=
  ∃ m l, ChainPM L m ∧ ChainPM L l ∧ ¬ChainSame L m l ∧ x = chainDiff L m l

def ChainCap : (L : Spec) → Nat → ChainVal L → Prop
  | .single t, c, m => Cap (2 * t.1) c m.u ∧ Cap (2 * t.2.1) c m.v ∧ Cap (2 * t.2.2) c m.w
  | .cons t r, c, (m, h, rest) =>
      Cap (2 * t.1) c m.u ∧ Cap (2 * t.2.1) c m.v ∧ Cap (2 * t.2.2) c m.w ∧
      Collar.Edges.cap c h ∧ ChainCap r c rest

def ChainPack (L : Spec) (c n : Nat) : Prop :=
  ∃ x, Bag (chainZero L) (chainJoin L) (ChainRow L) n x ∧ ChainCap L c x

def chainVal : (L : Spec) → ChainVal L → ChainVal L → Nat
  | .single t, s, b => val3 (2 * t.1) (2 * t.2.1) (2 * t.2.2) s b
  | .cons t r, (s, hs, sr), (b, hb, br) =>
      val3 (2 * t.1) (2 * t.2.1) (2 * t.2.2) s b + Collar.Edges.val hs hb + chainVal r sr br

def ChainCovers (L : Spec) (d : Nat) (s : ChainVal L) : Prop :=
  ∀ b, ChainRow L b → d ≤ chainVal L s b

theorem chainVal_join (L : Spec) (s a b : ChainVal L) :
    chainVal L s (chainJoin L a b) = chainVal L s a + chainVal L s b := by
  induction L with
  | single t =>
    simp only [chainVal, chainJoin, val3, join3, valAdd]
    simp only [ve, plus, Nat.mul_add]
    omega
  | cons t r ih =>
    rcases s with ⟨s1, hs, sr⟩
    rcases a with ⟨a1, ha, ar⟩
    rcases b with ⟨b1, hb, br⟩
    simp only [chainVal, chainJoin, val3, join3, valAdd, Collar.collar_val_add, ih sr ar br]
    simp only [ve, plus, Nat.mul_add]
    omega

theorem chainCap_bound (L : Spec) (c : Nat) (s b : ChainVal L) (hc : ChainCap L c b) :
    chainVal L s b ≤ chainCost L s * c := by
  induction L with
  | single t =>
    have cu := capBound s.u hc.1
    have cv := capBound s.v hc.2.1
    have cw := capBound s.w hc.2.2
    simp only [chainVal, chainCost, blockCost, val3, cost3, Nat.add_mul]
    omega
  | cons t r ih =>
    rcases s with ⟨s1, hs, sr⟩
    rcases b with ⟨b1, hb, br⟩
    have cu := capBound s1.u hc.1
    have cv := capBound s1.v hc.2.1
    have cw := capBound s1.w hc.2.2.1
    have ch := Collar.collar_cap_bound c hs hb hc.2.2.2.1
    have cr := ih sr br hc.2.2.2.2
    simp only [chainVal, chainCost, blockCost, val3, cost3, Nat.add_mul]
    omega

theorem chain_weak_duality {L : Spec} {c d n : Nat} {s : ChainVal L}
    (pack : ChainPack L c n) (cov : ChainCovers L d s) :
    n * d ≤ chainCost L s * c := by
  obtain ⟨b, hb, hc⟩ := pack
  have h1 := hb.weight (chainVal L s) (chainVal_join L s) d cov
  have h2 := chainCap_bound L c s b hc
  omega

/-- Half-weight cover: 1 on all internal ladder edges (denominator 2), 0 on connectors/collars. -/
def chainHalf : (L : Spec) → ChainVal L
  | .single _ => half
  | .cons _ r => (half, Collar.Edges.zero, chainHalf r)

theorem chainHalf_cost (L : Spec) :
    chainCost L (chainHalf L) = 6 * L.sumP + 3 * L.blocks := by
  induction L with
  | single t =>
    simp only [chainCost, chainHalf, blockCost, Spec.sumP, Spec.blocks, paramSum, halfSize]
  | cons t r ih =>
    simp only [chainCost, chainHalf, blockCost, Spec.sumP, Spec.blocks, paramSum, halfSize,
      Collar.Edges.cost, Collar.Edges.posCost, Collar.Edges.negCost, Collar.Edges.zero, ih]
    omega

theorem chain_two_inside {L : Spec} (hv : L.valid) {m l : ChainVal L}
    (fm : ChainPM L m) (fl : ChainPM L l) (hne : ¬ChainSame L m l) :
    2 ≤ chainVal L (chainHalf L) (chainDiff L m l) := by
  induction L with
  | single t =>
    have h := twoInside (valid_ge4_1 hv) (valid_ge4_2 hv) (valid_ge4_3 hv) fm fl hne
    simpa [chainVal, chainHalf, chainDiff, val3, half, diff3, value, allInside, ve, ZeroP, loss, slots] using h
  | cons t r ih =>
    rcases m with ⟨m1, hm, mr⟩
    rcases l with ⟨l1, hl, lr⟩
    by_cases h1 : blockSame t m1 l1
    · have hsr : ¬ChainSame r mr lr := by
        intro hr
        apply hne
        have hq : poleQ m1 = poleQ l1 := by simp [poleQ, h1.1.1, h1.2.1.1, h1.2.2.1]
        have hp : poleP (headTri mr) = poleP (headTri lr) := by
          cases r with
          | single _ => simp [headTri, poleP, hr.1.1, hr.2.1.1, hr.2.2.1]
          | cons _ _ => simp [headTri, poleP, hr.1.1.1, hr.1.2.1.1, hr.1.2.2.1]
        exact ⟨h1, by rw [fm.2.1, fl.2.1, hq, hp], hr⟩
      have hsub := ih hv.2 fm.2.2 fl.2.2 hsr
      simp only [chainVal, chainHalf, chainDiff]
      omega
    · have h := twoInside (valid_ge4_1 hv.1) (valid_ge4_2 hv.1) (valid_ge4_3 hv.1) fm.1 fl.1 h1
      have hval : 2 ≤ val3 (2 * t.1) (2 * t.2.1) (2 * t.2.2) half (diff3 m1 l1) := by
        simpa [val3, half, diff3, value, allInside, ve, ZeroP, loss, slots] using h
      simp only [chainVal, chainHalf, chainDiff]
      omega

theorem chain_half_cover (L : Spec) (hv : L.valid) :
    ChainCovers L 2 (chainHalf L) := by
  rintro _ ⟨m, l, fm, fl, hne, rfl⟩
  exact chain_two_inside hv fm fl hne

/-- Helper identities for zero/diff collars and packing bags. -/
theorem collar_diff_self (q p : PoleVec) :
    Collar.Edges.sub (fill q p) (fill q p) = Collar.Edges.zero := by
  simp [Collar.Edges.sub, Collar.Edges.zero]

theorem minus_self_B (b : B) : minus b b = blank := by
  apply Bext
  · simp [minus, blank, ZeroP]
  all_goals intro i; simp [minus, blank]

theorem plus_blank_left_B (b : B) : plus blank b = b := by
  apply Bext
  · simp [plus, blank, ZeroP]
  all_goals intro i; simp [plus, blank]

theorem plus_blank_right_B (b : B) : plus b blank = b := by
  apply Bext
  · simp [plus, blank, ZeroP]
  all_goals intro i; simp [plus, blank]

theorem diff3_self (x : Tri) : diff3 x x = zero3 := by
  cases x; simp [diff3, zero3, minus_self_B]

theorem join3_zero_left (x : Tri) : join3 zero3 x = x := by
  cases x; simp [join3, zero3, plus_blank_left_B]

theorem join3_zero_right (x : Tri) : join3 x zero3 = x := by
  cases x; simp [join3, zero3, plus_blank_right_B]

theorem chainDiff_self (L : Spec) (x : ChainVal L) :
    chainDiff L x x = chainZero L := by
  induction L with
  | single _ => exact diff3_self x
  | cons _ r ih =>
    rcases x with ⟨x1, hx, xr⟩
    simp [chainDiff, chainZero, diff3_self, Collar.Edges.sub, Collar.Edges.zero, ih xr]
    rfl

theorem chainJoin_zero_left (L : Spec) (x : ChainVal L) :
    chainJoin L (chainZero L) x = x := by
  induction L with
  | single _ => exact join3_zero_left x
  | cons _ r ih =>
    rcases x with ⟨x1, hx, xr⟩
    cases hx
    simp [chainJoin, chainZero, join3_zero_left, Collar.Edges.add, Collar.Edges.zero, ih xr]
    rfl

theorem chainJoin_zero_right (L : Spec) (x : ChainVal L) :
    chainJoin L x (chainZero L) = x := by
  induction L with
  | single _ => exact join3_zero_right x
  | cons _ r ih =>
    rcases x with ⟨x1, hx, xr⟩
    cases hx
    simp [chainJoin, chainZero, join3_zero_right, Collar.Edges.add, Collar.Edges.zero, ih xr]
    rfl

theorem collar_add_zero_left (h : Collar.Edges) :
    Collar.Edges.add Collar.Edges.zero h = h := by
  cases h; simp [Collar.Edges.add, Collar.Edges.zero]

theorem collar_add_zero_right (h : Collar.Edges) :
    Collar.Edges.add h Collar.Edges.zero = h := by
  cases h; simp [Collar.Edges.add, Collar.Edges.zero]

theorem collar_cap_zero (c : Nat) : Collar.Edges.cap c Collar.Edges.zero := by
  simp [Collar.Edges.cap, Collar.Edges.zero]

theorem cap_zero (n c : Nat) : Cap n c blank := by
  simp [Cap, blank, ZeroP]

theorem chainCap_zero (L : Spec) (c : Nat) : ChainCap L c (chainZero L) := by
  induction L with
  | single _ => exact ⟨cap_zero _ _, cap_zero _ _, cap_zero _ _⟩
  | cons _ r ih => exact ⟨cap_zero _ _, cap_zero _ _, cap_zero _ _, collar_cap_zero _, ih⟩

/-- Exact definitions for the three single-block cyclic path switches (idx = 0, 1, 2). -/
def extraP0 (t : Param) : Tri := baseTri t 0
def extraQ0 (t : Param) : Tri := baseTri t 1
def extraP1 (t : Param) : Tri := baseTri t 1
def extraQ1 (t : Param) : Tri := baseTri t 2
def extraP2 (t : Param) : Tri := baseTri t 2
def extraQ2 (t : Param) : Tri := baseTri t 0

theorem extra_row_spec {t : Param} (hv : ValidParam t) (idx : Nat) :
    let (m, l, ln, rp) := match idx with
      | 0 => (extraP0 t, extraQ0 t, (⟨0,0,0,0,0,1⟩ : Collar.Edges), (⟨0,0,0,0,1,0⟩ : Collar.Edges))
      | 1 => (extraP1 t, extraQ1 t, (⟨0,1,0,0,0,0⟩ : Collar.Edges), (⟨1,0,0,0,0,0⟩ : Collar.Edges))
      | _ => (extraP2 t, extraQ2 t, (⟨0,0,1,0,0,0⟩ : Collar.Edges), (⟨0,0,0,1,0,0⟩ : Collar.Edges))
    blockPM t m ∧ blockPM t l ∧ ¬blockSame t m l ∧
    (∃ q_prev, q_prev.sum = 1 ∧ Collar.Edges.sub (fill q_prev (poleP m)) (fill q_prev (poleP l)) = ln) ∧
    (∃ p_next, p_next.sum = 1 ∧ Collar.Edges.sub (fill (poleQ m) p_next) (fill (poleQ l) p_next) = rp) := by
  match idx with
  | 0 =>
    refine ⟨baseTri_PM hv 0, baseTri_PM hv 1, ?_, ?_, ?_⟩
    · intro d; have := d.1.1; simp [extraP0, extraQ0, baseTri, path, rot, basic] at this
    · refine ⟨⟨0, 1, 0⟩, rfl, ?_⟩
      simp [extraP0, extraQ0, baseTri, poleP, path, rot, basic, fill, Collar.Edges.sub]
    · refine ⟨⟨0, 1, 0⟩, rfl, ?_⟩
      simp [extraP0, extraQ0, baseTri, poleQ, path, rot, basic, fill, Collar.Edges.sub]
  | 1 =>
    refine ⟨baseTri_PM hv 1, baseTri_PM hv 2, ?_, ?_, ?_⟩
    · intro d; have := d.1.1; simp [extraP1, extraQ1, baseTri, path, rot, basic] at this
    · refine ⟨⟨0, 0, 1⟩, rfl, ?_⟩
      simp [extraP1, extraQ1, baseTri, poleP, path, rot, basic, fill, Collar.Edges.sub]
    · refine ⟨⟨0, 0, 1⟩, rfl, ?_⟩
      simp [extraP1, extraQ1, baseTri, poleQ, path, rot, basic, fill, Collar.Edges.sub]
  | _ + 2 =>
    refine ⟨baseTri_PM hv 2, baseTri_PM hv 0, ?_, ?_, ?_⟩
    · intro d; have := d.1.1; simp [extraP2, extraQ2, baseTri, path, rot, basic] at this
    · refine ⟨⟨1, 0, 0⟩, rfl, ?_⟩
      simp [extraP2, extraQ2, baseTri, poleP, path, rot, basic, fill, Collar.Edges.sub]
    · refine ⟨⟨1, 0, 0⟩, rfl, ?_⟩
      simp [extraP2, extraQ2, baseTri, poleQ, path, rot, basic, fill, Collar.Edges.sub]

/-- Lift a single-block `Row3` with fixed ports `(m.u.a = l.u.a, ...)` into `ChainRowL L`. -/
def leftZero (L : Spec) : ChainVal L × Collar.Edges := (chainZero L, Collar.Edges.zero)
def leftJoin (L : Spec) (a b : ChainVal L × Collar.Edges) : ChainVal L × Collar.Edges :=
  (chainJoin L a.1 b.1, Collar.Edges.add a.2 b.2)

def ChainRowL (L : Spec) (p : ChainVal L × Collar.Edges) : Prop :=
  ∃ m l, ChainPM L m ∧ ChainPM L l ∧ ¬ChainSame L m l ∧
    p.1 = chainDiff L m l ∧
    ∃ q_prev, q_prev.sum = 1 ∧
      p.2 = Collar.Edges.sub (fill q_prev (poleP (headTri m))) (fill q_prev (poleP (headTri l)))

/-- Direct head-block embedding helper (sets all tail blocks to a base matching). -/
def headOnly (L : Spec) (x : Tri) (rn : Collar.Edges) : ChainVal L :=
  match L with
  | .single _ => x
  | .cons _ r => (x, rn, chainZero r)

/-- Exact lifting rule for ANY single-block `Row3` whose left/right collar diffs are `lp`/`rn`. -/
theorem mk_head_rowL (L : Spec) (hv : L.valid)
    (t : Param) (ht : L.headParam = t)
    {m l : Tri} (fm : blockPM t m) (fl : blockPM t l) (hne : ¬blockSame t m l)
    {lp rn : Collar.Edges}
    (hlp : ∃ q_prev, q_prev.sum = 1 ∧ Collar.Edges.sub (fill q_prev (poleP m)) (fill q_prev (poleP l)) = lp)
    (hrn : ∃ p_next, p_next.sum = 1 ∧ Collar.Edges.sub (fill (poleQ m) p_next) (fill (poleQ l) p_next) = rn) :
    ChainRowL L (headOnly L (diff3 m l) rn, lp) := by
  cases L with
  | single t0 =>
    simp only [Spec.headParam] at ht
    subst ht
    obtain ⟨q_prev, hq, eq_lp⟩ := hlp
    exact ⟨m, l, fm, fl, hne, rfl, q_prev, hq, eq_lp.symm⟩
  | cons t0 r =>
    simp only [Spec.headParam] at ht
    subst ht
    obtain ⟨q_prev, hq, eq_lp⟩ := hlp
    obtain ⟨p_next, hp, eq_rn⟩ := hrn
    have hex_idx : ∃ idx : Nat, poleP (baseTri r.headParam idx) = p_next := by
      rcases p_next with ⟨e0, e1, e2⟩
      simp only [PoleVec.sum] at hp
      have he0 : e0 = 0 ∨ e0 = 1 := by omega
      have he1 : e1 = 0 ∨ e1 = 1 := by omega
      have he2 : e2 = 0 ∨ e2 = 1 := by omega
      rcases he0 with rfl | rfl <;> rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> try omega
      · exact ⟨2, (baseTri_poleP r.headParam).2.2⟩
      · exact ⟨1, (baseTri_poleP r.headParam).2.1⟩
      · exact ⟨0, (baseTri_poleP r.headParam).1⟩
    obtain ⟨idx, hidx⟩ := hex_idx
    let tailHead := baseTri r.headParam idx
    let tail := fillChainWith r tailHead 0
    have hhead_pm : blockPM r.headParam tailHead := by
      cases r with
      | single _ => exact baseTri_PM hv.2 idx
      | cons _ _ => exact baseTri_PM hv.2.1 idx
    have htp : ChainPM r tail := fillChainWith_PM hv.2 0 hhead_pm
    have htail_p : poleP (headTri tail) = p_next := by
      rw [headTri_fillChainWith]; exact hidx
    refine ⟨(m, fill (poleQ m) (poleP (headTri tail)), tail),
            (l, fill (poleQ l) (poleP (headTri tail)), tail),
            ⟨fm, rfl, htp⟩, ⟨fl, rfl, htp⟩, fun d => hne d.1, ?_, q_prev, hq, eq_lp.symm⟩
    simp [headOnly, chainDiff, htail_p, eq_rn, chainDiff_self]
    rfl

/-- Direct lifting of `band` (size `2*p + p = 3*p` per strip, total `3*paramSum t`) into `ChainRowL L`. -/
theorem lift_head_bands (L : Spec) (hv : L.valid) (t : Param)
    (ht : L.headParam = t)
    {au av aw : Nat} {bu bv bw : B}
    (hu : Local (2 * t.1) au bu) (hv_b : Local (2 * t.2.1) av bv) (hw : Local (2 * t.2.2) aw bw) :
    Bag (leftZero L) (leftJoin L) (ChainRowL L) (au + av + aw)
      (headOnly L ⟨bu, bv, bw⟩ Collar.Edges.zero, Collar.Edges.zero) := by
  have lift1 : ∀ {t' : Param} (hv' : ValidParam t') {a : Nat} {b : B}
      (hb : Local (2 * t'.1) a b)
      (mk : Tri → Tri) (perm_pm : ∀ z, blockPM t' z → blockPM t (mk z))
      (perm_same : ∀ z w, blockSame t (mk z) (mk w) → blockSame t' z w)
      (perm_diff : ∀ z w, diff3 (mk z) (mk w) = mk (diff3 z w))
      (perm_zero : mk zero3 = zero3)
      (perm_join : ∀ z w, mk (join3 z w) = join3 (mk z) (mk w))
      (perm_p : ∀ m1 l1 : B, m1.a = ZeroP → l1.a = ZeroP →
        poleP (mk ⟨m1, basic (2 * t'.2.1) 1 0, basic (2 * t'.2.2) 0 1⟩) =
        poleP (mk ⟨l1, basic (2 * t'.2.1) 1 0, basic (2 * t'.2.2) 0 1⟩))
      (perm_q : ∀ m1 l1 : B, m1.a = ZeroP → l1.a = ZeroP →
        poleQ (mk ⟨m1, basic (2 * t'.2.1) 1 0, basic (2 * t'.2.2) 0 1⟩) =
        poleQ (mk ⟨l1, basic (2 * t'.2.1) 1 0, basic (2 * t'.2.2) 0 1⟩)),
      Bag (leftZero L) (leftJoin L) (ChainRowL L) a
        (headOnly L (mk ⟨b, blank, blank⟩) Collar.Edges.zero, Collar.Edges.zero) := by
    intro t' hv' a b hb mk perm_pm perm_same perm_diff perm_zero perm_join perm_p perm_q
    exact hb.lift (fun z => (headOnly L (mk ⟨z, blank, blank⟩) Collar.Edges.zero, Collar.Edges.zero))
      (by cases L <;> simp [headOnly, leftZero, chainZero, show (⟨blank, blank, blank⟩ : Tri) = zero3 from rfl, perm_zero])
      (fun x y => by
        cases L <;> simp [headOnly, leftJoin, chainJoin, Collar.Edges.add, Collar.Edges.zero,
          show (⟨plus x y, blank, blank⟩ : Tri) = join3 ⟨x, blank, blank⟩ ⟨y, blank, blank⟩ from by simp [join3, plus_blank_left_B],
          perm_join, chainJoin_zero_left])
      (by
        intro z hz
        obtain ⟨m1, l1, fm1, fl1, pm1, pl1, hne1, rfl⟩ := fromSquare (valid_pos1 hv') hz
        let v := basic (2 * t'.2.1) 1 0
        let w := basic (2 * t'.2.2) 0 1
        have hv_f : Fit (2 * t'.2.1) v := baseFit (valid_pos2 hv') (by decide) (by decide)
        have hw_f : Fit (2 * t'.2.2) w := baseFit (valid_pos3 hv') (by decide) (by decide)
        let M : Tri := ⟨m1, v, w⟩
        let N : Tri := ⟨l1, v, w⟩
        have hM : blockPM t' M := ⟨fm1, hv_f, hw_f, by simp [ED, M, pm1, ZeroP, v, basic], rfl,
          by simp [ED, M, pm1, ZeroP, w, basic], by simp [Pole, M, pm1, ZeroP, v, w, basic],
          by simp [Pole, M, pm1, ZeroP, v, w, basic]⟩
        have hN : blockPM t' N := ⟨fl1, hv_f, hw_f, by simp [ED, N, pl1, ZeroP, v, basic], rfl,
          by simp [ED, N, pl1, ZeroP, w, basic], by simp [Pole, N, pl1, ZeroP, v, w, basic],
          by simp [Pole, N, pl1, ZeroP, v, w, basic]⟩
        have hdiff_eq : (⟨minus m1 l1, blank, blank⟩ : Tri) = diff3 M N := by
          simp [diff3, M, N, minus_self_B]
        rw [hdiff_eq, ← perm_diff M N]
        exact mk_head_rowL L hv t ht (perm_pm M hM) (perm_pm N hN)
          (fun d => hne1 (perm_same M N d).1)
          ⟨⟨1, 0, 0⟩, rfl, by rw [perm_p m1 l1 pm1 pl1, collar_diff_self]⟩
          ⟨⟨1, 0, 0⟩, rfl, by rw [perm_q m1 l1 pm1 pl1, collar_diff_self]⟩)
  have hvt : ValidParam t := by
    cases L with
    | single _ => simp only [Spec.headParam] at ht; subst ht; exact hv
    | cons _ _ => simp only [Spec.headParam] at ht; subst ht; exact hv.1
  have h1 := lift1 hvt hu id (fun _ h => h) (fun _ _ h => h) (fun _ _ => rfl) rfl (fun _ _ => rfl)
    (fun _ _ a b => by simp [poleP, a, b]) (fun _ _ a b => by simp [poleQ, a, b])
  have h2 := lift1 (t' := (t.2.1, t.2.2, t.1)) ⟨hvt.2.1, hvt.2.2, hvt.1⟩ hv_b
    (fun x => rot (rot x)) (fun _ h => pmrot (pmrot h))
    (fun _ _ ⟨x1, x2, x3⟩ => ⟨x2, x3, x1⟩) (fun _ _ => rfl) rfl (fun _ _ => rfl)
    (fun _ _ a b => by simp [poleP, rot, a, b]) (fun _ _ a b => by simp [poleQ, rot, a, b])
  have h3 := lift1 (t' := (t.2.2, t.1, t.2.1)) ⟨hvt.2.2, hvt.1, hvt.2.1⟩ hw
    rot (fun _ h => pmrot h)
    (fun _ _ ⟨x1, x2, x3⟩ => ⟨x3, x1, x2⟩) (fun _ _ => rfl) rfl (fun _ _ => rfl)
    (fun _ _ a b => by simp [poleP, rot, a, b]) (fun _ _ a b => by simp [poleQ, rot, a, b])
  have hp := Bag.pair (Bag.pair h1 h2) h3
  cases L <;> simpa [leftJoin, headOnly, chainJoin, join3, rot, Collar.Edges.add, Collar.Edges.zero,
    plus_blank_left_B, plus_blank_right_B, chainJoin_zero_left] using hp

/-- Tail lift: embed a `Bag (leftZero r) (leftJoin r) (ChainRowL r) n (xr, le)` into
    `cons t r`, placing `le` onto the connecting collar `h` and `chainZero` on block `t`. -/
theorem lift_tail_bag (t : Param) (r : Spec) (hv : ValidParam t) {n : Nat}
    {xr : ChainVal r} {le : Collar.Edges}
    (hb : Bag (leftZero r) (leftJoin r) (ChainRowL r) n (xr, le)) :
    Bag (leftZero (.cons t r)) (leftJoin (.cons t r)) (ChainRowL (.cons t r)) n
      ((zero3, le, xr), Collar.Edges.zero) := by
  exact hb.lift (fun p => ((zero3, p.2, p.1), Collar.Edges.zero))
    (by simp [leftZero, chainZero, Collar.Edges.zero]; rfl)
    (fun a b => by simp [leftJoin, chainJoin, join3_zero_left, Collar.Edges.add, Collar.Edges.zero]; rfl)
    (by
      rintro ⟨val, le'⟩ ⟨m, l, fm, fl, hne, rfl, q_prev, hq, rfl⟩
      have hex_q : ∃ idx : Nat, poleQ (baseTri t idx) = q_prev := by
        rcases q_prev with ⟨e0, e1, e2⟩
        simp only [PoleVec.sum] at hq
        have he0 : e0 = 0 ∨ e0 = 1 := by omega
        have he1 : e1 = 0 ∨ e1 = 1 := by omega
        have he2 : e2 = 0 ∨ e2 = 1 := by omega
        rcases he0 with rfl | rfl <;> rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> try omega
        · exact ⟨1, (baseTri_poleQ t).2.1⟩
        · exact ⟨0, (baseTri_poleQ t).1⟩
        · exact ⟨2, (baseTri_poleQ t).2.2⟩
      obtain ⟨idx, hidx⟩ := hex_q
      let h1 := baseTri t idx
      have fh1 : blockPM t h1 := baseTri_PM hv idx
      refine ⟨(h1, fill (poleQ h1) (poleP (headTri m)), m),
              (h1, fill (poleQ h1) (poleP (headTri l)), l),
              ⟨fh1, rfl, fm⟩, ⟨fh1, rfl, fl⟩, fun d => hne d.2.2, ?_,
              ⟨1, 0, 0⟩, rfl, by simp [headTri, collar_diff_self]⟩
      simp [chainDiff, diff3_self, h1, hidx]
      rfl)

/-- Exact integral packing of `3 * L.sumP + L.blocks` pairwise disjoint frames in `L`. -/
theorem chain_pack_integral (L : Spec) (hv : L.valid) :
    ChainPack L 1 (3 * L.sumP + L.blocks) := by
  have aux : ∀ (L' : Spec), L'.valid →
      ∃ (x : ChainVal L') (le : Collar.Edges),
        Bag (leftZero L') (leftJoin L') (ChainRowL L') (3 * L'.sumP + L'.blocks) (x, le) ∧
        ChainCap L' 1 x ∧
        Collar.Edges.cap 1 le ∧
        le.h01 = 0 ∧ le.h12 = 0 ∧ le.h20 = 0 := by
    intro L' hv'
    induction L' with
    | single t =>
      have hb := lift_head_bands (.single t) hv' t rfl
        (bands (2 * t.1) 0 t.1 (by rcases hv' with ⟨a, _, _⟩; omega))
        (bands (2 * t.2.1) 1 t.2.1 (by rcases hv' with ⟨_, b, _⟩; omega))
        (bands (2 * t.2.2) 0 t.2.2 (by rcases hv' with ⟨_, _, c⟩; omega))
      have he0 := extra_row_spec hv' 0
      have hex : Bag (leftZero (.single t)) (leftJoin (.single t)) (ChainRowL (.single t)) 1
          (headOnly (.single t) (diff3 (extraP0 t) (extraQ0 t)) ⟨0,0,0,0,1,0⟩, ⟨0,0,0,0,0,1⟩) :=
        .leaf (mk_head_rowL (.single t) hv' t rfl he0.1 he0.2.1 he0.2.2.1 he0.2.2.2.1 he0.2.2.2.2)
      have hall := Bag.pair hb hex
      rw [show (2 * t.1 + t.1) + (2 * t.2.1 + t.2.1) + (2 * t.2.2 + t.2.2) + 1 =
            3 * Spec.sumP (.single t) + Spec.blocks (.single t) by
            simp [Spec.sumP, Spec.blocks, paramSum]; omega] at hall
      refine ⟨_, _, hall, ?_, ?_, ?_, ?_, ?_⟩
      · simp [leftJoin, headOnly, chainJoin, ChainCap, Cap, join3, band, railBand, rungBand,
          extraP0, extraQ0, baseTri, diff3, path, rot, minus, basic, plus, ZeroP]
        <;> grind
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero, Collar.Edges.cap]
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero]
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero]
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero]
    | cons t r ih =>
      obtain ⟨xr, ler, hbr, hcap_r, hle_cap, hl01, hl12, hl20⟩ := ih hv'.2
      have htail := lift_tail_bag t r hv'.1 hbr
      have hb := lift_head_bands (.cons t r) hv' t rfl
        (bands (2 * t.1) 0 t.1 (by rcases hv'.1 with ⟨a, _, _⟩; omega))
        (bands (2 * t.2.1) 1 t.2.1 (by rcases hv'.1 with ⟨_, b, _⟩; omega))
        (bands (2 * t.2.2) 0 t.2.2 (by rcases hv'.1 with ⟨_, _, c⟩; omega))
      have he0 := extra_row_spec hv'.1 0
      have hex : Bag (leftZero (.cons t r)) (leftJoin (.cons t r)) (ChainRowL (.cons t r)) 1
          (headOnly (.cons t r) (diff3 (extraP0 t) (extraQ0 t)) ⟨0,0,0,0,1,0⟩, ⟨0,0,0,0,0,1⟩) :=
        .leaf (mk_head_rowL (.cons t r) hv' t rfl he0.1 he0.2.1 he0.2.2.1 he0.2.2.2.1 he0.2.2.2.2)
      have hall := Bag.pair (Bag.pair hb hex) htail
      rw [show (2 * t.1 + t.1) + (2 * t.2.1 + t.2.1) + (2 * t.2.2 + t.2.2) + 1 +
            (3 * r.sumP + r.blocks) = 3 * Spec.sumP (.cons t r) + Spec.blocks (.cons t r) by
            simp [Spec.sumP, Spec.blocks, paramSum]; omega] at hall
      refine ⟨_, _, hall, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [leftJoin, headOnly, chainJoin, Cap, join3, zero3, band, railBand, rungBand,
            extraP0, extraQ0, baseTri, diff3, path, rot, minus, basic, plus, ZeroP, blank] <;> grind
        · simp [leftJoin, headOnly, chainJoin, Cap, join3, zero3, band, railBand, rungBand,
            extraP0, extraQ0, baseTri, diff3, path, rot, minus, basic, plus, ZeroP, blank] <;> grind
        · simp [leftJoin, headOnly, chainJoin, Cap, join3, zero3, band, railBand, rungBand,
            extraP0, extraQ0, baseTri, diff3, path, rot, minus, basic, plus, ZeroP, blank] <;> grind
        · simp only [leftJoin, headOnly, chainJoin, Collar.Edges.add, Collar.Edges.zero, Collar.Edges.cap] at hle_cap ⊢
          omega
        · simpa [leftJoin, headOnly, chainJoin, chainJoin_zero_left] using hcap_r
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero, Collar.Edges.cap]
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero]
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero]
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero]
  obtain ⟨x, le, hb, hcap, _⟩ := aux L hv
  refine ⟨x, ?_, hcap⟩
  exact hb.lift Prod.fst rfl (fun _ _ => rfl) (by
    rintro ⟨val, le'⟩ ⟨m, l, fm, fl, hne, rfl, _⟩
    exact ⟨m, l, fm, fl, hne, rfl⟩)

/-- Exact half-integral packing of `6 * L.sumP + 3 * L.blocks` frames at capacity 2. -/
theorem chain_pack_half (L : Spec) (hv : L.valid) :
    ChainPack L 2 (6 * L.sumP + 3 * L.blocks) := by
  have aux : ∀ (L' : Spec), L'.valid →
      ∃ (x : ChainVal L') (le : Collar.Edges),
        Bag (leftZero L') (leftJoin L') (ChainRowL L') (6 * L'.sumP + 3 * L'.blocks) (x, le) ∧
        ChainCap L' 2 x ∧
        Collar.Edges.cap 1 le ∧
        le.h01 = 0 ∧ le.h12 = 0 ∧ le.h20 = 0 := by
    intro L' hv'
    induction L' with
    | single t =>
      have hb := lift_head_bands (.single t) hv' t rfl
        (doubleLocal t.1) (doubleLocal t.2.1) (doubleLocal t.2.2)
      have he0 := extra_row_spec hv' 0
      have he1 := extra_row_spec hv' 1
      have he2 := extra_row_spec hv' 2
      have hx0 : Bag (leftZero (.single t)) (leftJoin (.single t)) (ChainRowL (.single t)) 1
          (headOnly (.single t) (diff3 (extraP0 t) (extraQ0 t)) ⟨0,0,0,0,1,0⟩, ⟨0,0,0,0,0,1⟩) :=
        .leaf (mk_head_rowL (.single t) hv' t rfl he0.1 he0.2.1 he0.2.2.1 he0.2.2.2.1 he0.2.2.2.2)
      have hx1 : Bag (leftZero (.single t)) (leftJoin (.single t)) (ChainRowL (.single t)) 1
          (headOnly (.single t) (diff3 (extraP1 t) (extraQ1 t)) ⟨1,0,0,0,0,0⟩, ⟨0,1,0,0,0,0⟩) :=
        .leaf (mk_head_rowL (.single t) hv' t rfl he1.1 he1.2.1 he1.2.2.1 he1.2.2.2.1 he1.2.2.2.2)
      have hx2 : Bag (leftZero (.single t)) (leftJoin (.single t)) (ChainRowL (.single t)) 1
          (headOnly (.single t) (diff3 (extraP2 t) (extraQ2 t)) ⟨0,0,0,1,0,0⟩, ⟨0,0,1,0,0,0⟩) :=
        .leaf (mk_head_rowL (.single t) hv' t rfl he2.1 he2.2.1 he2.2.2.1 he2.2.2.2.1 he2.2.2.2.2)
      have hall := Bag.pair hb (Bag.pair (Bag.pair hx0 hx1) hx2)
      rw [show 6 * t.1 + 6 * t.2.1 + 6 * t.2.2 + (1 + 1 + 1) =
            6 * Spec.sumP (.single t) + 3 * Spec.blocks (.single t) by
            simp [Spec.sumP, Spec.blocks, paramSum]; omega] at hall
      refine ⟨_, _, hall, ?_, ?_, ?_, ?_, ?_⟩
      · simp [leftJoin, headOnly, chainJoin, ChainCap, Cap, join3, doubled, band, railBand, rungBand,
          extraP0, extraQ0, extraP1, extraQ1, extraP2, extraQ2, baseTri, diff3, path, rot, minus, basic, plus, ZeroP]
        <;> grind
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero, Collar.Edges.cap]
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero]
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero]
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero]
    | cons t r ih =>
      obtain ⟨xr, ler, hbr, hcap_r, hle_cap, hl01, hl12, hl20⟩ := ih hv'.2
      have htail := lift_tail_bag t r hv'.1 hbr
      have hb := lift_head_bands (.cons t r) hv' t rfl
        (doubleLocal t.1) (doubleLocal t.2.1) (doubleLocal t.2.2)
      have he0 := extra_row_spec hv'.1 0
      have he1 := extra_row_spec hv'.1 1
      have he2 := extra_row_spec hv'.1 2
      have hx0 : Bag (leftZero (.cons t r)) (leftJoin (.cons t r)) (ChainRowL (.cons t r)) 1
          (headOnly (.cons t r) (diff3 (extraP0 t) (extraQ0 t)) ⟨0,0,0,0,1,0⟩, ⟨0,0,0,0,0,1⟩) :=
        .leaf (mk_head_rowL (.cons t r) hv' t rfl he0.1 he0.2.1 he0.2.2.1 he0.2.2.2.1 he0.2.2.2.2)
      have hx1 : Bag (leftZero (.cons t r)) (leftJoin (.cons t r)) (ChainRowL (.cons t r)) 1
          (headOnly (.cons t r) (diff3 (extraP1 t) (extraQ1 t)) ⟨1,0,0,0,0,0⟩, ⟨0,1,0,0,0,0⟩) :=
        .leaf (mk_head_rowL (.cons t r) hv' t rfl he1.1 he1.2.1 he1.2.2.1 he1.2.2.2.1 he1.2.2.2.2)
      have hx2 : Bag (leftZero (.cons t r)) (leftJoin (.cons t r)) (ChainRowL (.cons t r)) 1
          (headOnly (.cons t r) (diff3 (extraP2 t) (extraQ2 t)) ⟨0,0,0,1,0,0⟩, ⟨0,0,1,0,0,0⟩) :=
        .leaf (mk_head_rowL (.cons t r) hv' t rfl he2.1 he2.2.1 he2.2.2.1 he2.2.2.2.1 he2.2.2.2.2)
      have hall := Bag.pair (Bag.pair hb (Bag.pair (Bag.pair hx0 hx1) hx2)) htail
      rw [show 6 * t.1 + 6 * t.2.1 + 6 * t.2.2 + (1 + 1 + 1) +
            (6 * r.sumP + 3 * r.blocks) = 6 * Spec.sumP (.cons t r) + 3 * Spec.blocks (.cons t r) by
            simp [Spec.sumP, Spec.blocks, paramSum]; omega] at hall
      refine ⟨_, _, hall, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [leftJoin, headOnly, chainJoin, Cap, join3, zero3, doubled, band, railBand, rungBand,
            extraP0, extraQ0, extraP1, extraQ1, extraP2, extraQ2, baseTri, diff3, path, rot, minus, basic, plus, ZeroP, blank] <;> grind
        · simp [leftJoin, headOnly, chainJoin, Cap, join3, zero3, doubled, band, railBand, rungBand,
            extraP0, extraQ0, extraP1, extraQ1, extraP2, extraQ2, baseTri, diff3, path, rot, minus, basic, plus, ZeroP, blank] <;> grind
        · simp [leftJoin, headOnly, chainJoin, Cap, join3, zero3, doubled, band, railBand, rungBand,
            extraP0, extraQ0, extraP1, extraQ1, extraP2, extraQ2, baseTri, diff3, path, rot, minus, basic, plus, ZeroP, blank] <;> grind
        · simp only [leftJoin, headOnly, chainJoin, Collar.Edges.add, Collar.Edges.zero, Collar.Edges.cap] at hle_cap ⊢
          omega
        · simpa [leftJoin, headOnly, chainJoin, chainJoin_zero_left] using hcap_r
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero, Collar.Edges.cap]
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero]
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero]
      · simp [leftJoin, Collar.Edges.add, Collar.Edges.zero]
  obtain ⟨x, le, hb, hcap, _⟩ := aux L hv
  refine ⟨x, ?_, hcap⟩
  exact hb.lift Prod.fst rfl (fun _ _ => rfl) (by
    rintro ⟨val, le'⟩ ⟨m, l, fm, fl, hne, rfl, _⟩
    exact ⟨m, l, fm, fl, hne, rfl⟩)

/-- Componentwise upper bound on chain assignments (used to project capacity bounds). -/
def BLe (n : Nat) (a b : B) : Prop :=
  (∀ i, i < n → a.x i ≤ b.x i ∧ a.y i ≤ b.y i) ∧
  (∀ i, i ≤ n → a.v i ≤ b.v i) ∧
  a.a.p ≤ b.a.p ∧ a.a.c ≤ b.a.c ∧ a.a.d ≤ b.a.d ∧ a.a.q ≤ b.a.q

def TriLe (t : Param) (a b : Tri) : Prop :=
  BLe (2 * t.1) a.u b.u ∧ BLe (2 * t.2.1) a.v b.v ∧ BLe (2 * t.2.2) a.w b.w

def ChainLe : (L : Spec) → ChainVal L → ChainVal L → Prop
  | .single t, a, b => TriLe t a b
  | .cons t r, (a1, ha, ar), (b1, hb, br) =>
      TriLe t a1 b1 ∧
      ha.h01 ≤ hb.h01 ∧ ha.h02 ≤ hb.h02 ∧ ha.h10 ≤ hb.h10 ∧
      ha.h12 ≤ hb.h12 ∧ ha.h20 ≤ hb.h20 ∧ ha.h21 ≤ hb.h21 ∧
      ChainLe r ar br

theorem bLe_refl (n : Nat) (a : B) : BLe n a a := by simp [BLe]
theorem bLe_zero (n : Nat) (a : B) : BLe n blank a := by simp [BLe, blank, ZeroP]
theorem bLe_add (n : Nat) {a1 b1 a2 b2 : B} (h1 : BLe n a1 b1) (h2 : BLe n a2 b2) :
    BLe n (plus a1 a2) (plus b1 b2) := by
  simp only [BLe, plus] at h1 h2 ⊢
  exact ⟨fun i hi => ⟨Nat.add_le_add (h1.1 i hi).1 (h2.1 i hi).1,
                      Nat.add_le_add (h1.1 i hi).2 (h2.1 i hi).2⟩,
         fun i hi => Nat.add_le_add (h1.2.1 i hi) (h2.2.1 i hi),
         Nat.add_le_add h1.2.2.1 h2.2.2.1, Nat.add_le_add h1.2.2.2.1 h2.2.2.2.1,
         Nat.add_le_add h1.2.2.2.2.1 h2.2.2.2.2.1, Nat.add_le_add h1.2.2.2.2.2 h2.2.2.2.2.2⟩
theorem cap_of_bLe (n c : Nat) {a b : B} (hle : BLe n a b) (hc : Cap n c b) : Cap n c a := by
  simp only [BLe, Cap] at hle hc ⊢
  exact ⟨fun i hi => ⟨Nat.le_trans (hle.1 i hi).1 (hc.1 i hi).1,
                      Nat.le_trans (hle.1 i hi).2 (hc.1 i hi).2⟩,
         fun i hi => Nat.le_trans (hle.2.1 i hi) (hc.2.1 i hi),
         Nat.le_trans hle.2.2.1 hc.2.2.1, Nat.le_trans hle.2.2.2.1 hc.2.2.2.1,
         Nat.le_trans hle.2.2.2.2.1 hc.2.2.2.2.1, Nat.le_trans hle.2.2.2.2.2 hc.2.2.2.2.2⟩

theorem chainLe_refl (L : Spec) (a : ChainVal L) : ChainLe L a a := by
  induction L with
  | single _ => exact ⟨bLe_refl _ _, bLe_refl _ _, bLe_refl _ _⟩
  | cons _ r ih =>
    rcases a with ⟨a1, ha, ar⟩
    exact ⟨⟨bLe_refl _ _, bLe_refl _ _, bLe_refl _ _⟩,
      Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ih ar⟩

theorem chainLe_zero_left (L : Spec) (a : ChainVal L) : ChainLe L (chainZero L) a := by
  induction L with
  | single _ => exact ⟨bLe_zero _ _, bLe_zero _ _, bLe_zero _ _⟩
  | cons _ r ih =>
    rcases a with ⟨a1, ha, ar⟩
    exact ⟨⟨bLe_zero _ _, bLe_zero _ _, bLe_zero _ _⟩,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, ih ar⟩

theorem chainLe_add (L : Spec) {a1 b1 a2 b2 : ChainVal L}
    (h1 : ChainLe L a1 b1) (h2 : ChainLe L a2 b2) :
    ChainLe L (chainJoin L a1 a2) (chainJoin L b1 b2) := by
  induction L with
  | single _ =>
    exact ⟨bLe_add _ h1.1 h2.1, bLe_add _ h1.2.1 h2.2.1, bLe_add _ h1.2.2 h2.2.2⟩
  | cons _ r ih =>
    rcases a1 with ⟨x1, hx1, xr1⟩; rcases b1 with ⟨y1, hy1, yr1⟩
    rcases a2 with ⟨x2, hx2, xr2⟩; rcases b2 with ⟨y2, hy2, yr2⟩
    rcases h1 with ⟨ht1, h1_01, h1_02, h1_10, h1_12, h1_20, h1_21, hr1⟩
    rcases h2 with ⟨ht2, h2_01, h2_02, h2_10, h2_12, h2_20, h2_21, hr2⟩
    exact ⟨⟨bLe_add _ ht1.1 ht2.1, bLe_add _ ht1.2.1 ht2.2.1, bLe_add _ ht1.2.2 ht2.2.2⟩,
      Nat.add_le_add h1_01 h2_01, Nat.add_le_add h1_02 h2_02,
      Nat.add_le_add h1_10 h2_10, Nat.add_le_add h1_12 h2_12,
      Nat.add_le_add h1_20 h2_20, Nat.add_le_add h1_21 h2_21, ih hr1 hr2⟩

theorem chainCap_of_le (L : Spec) {c : Nat} {a b : ChainVal L}
    (hle : ChainLe L a b) (hc : ChainCap L c b) : ChainCap L c a := by
  induction L with
  | single _ =>
    exact ⟨cap_of_bLe _ _ hle.1 hc.1, cap_of_bLe _ _ hle.2.1 hc.2.1, cap_of_bLe _ _ hle.2.2 hc.2.2⟩
  | cons _ r ih =>
    rcases a with ⟨a1, ha, ar⟩; rcases b with ⟨b1, hb, br⟩
    rcases hle with ⟨ht, h01, h02, h10, h12, h20, h21, hr⟩
    exact ⟨cap_of_bLe _ _ ht.1 hc.1, cap_of_bLe _ _ ht.2.1 hc.2.1, cap_of_bLe _ _ ht.2.2 hc.2.2.1,
      by rcases hc.2.2.2.1 with ⟨c1, c2, c3, c4, c5, c6⟩
         exact ⟨Nat.le_trans h01 c1, Nat.le_trans h02 c2, Nat.le_trans h10 c3,
                Nat.le_trans h12 c4, Nat.le_trans h20 c5, Nat.le_trans h21 c6⟩,
      ih hr hc.2.2.2.2⟩

/-- Universal integral packing upper bound: `∀ n, ChainPack L 1 n → n ≤ 3 * L.sumP + L.blocks`. -/
theorem split_bag_head {t : Param} {r : Spec} {n : Nat} {x : ChainVal (.cons t r)}
    (hv : ValidParam t) (hb : Bag (chainZero (.cons t r)) (chainJoin (.cons t r)) (ChainRow (.cons t r)) n x) :
    ∃ (n1 n2 : Nat) (xr : ChainVal r),
      n = n1 + n2 ∧
      2 * n1 ≤ val3 (2 * t.1) (2 * t.2.1) (2 * t.2.2) half x.1 ∧
      Bag (chainZero r) (chainJoin r) (ChainRow r) n2 xr ∧
      ChainLe r xr x.2.2 := by
  induction hb with
  | empty =>
    exact ⟨0, 0, chainZero r, rfl, by simp [val3, half, chainZero, zero3, value, ve, blank, ZeroP],
      .empty, chainLe_refl r _⟩
  | leaf hr =>
    obtain ⟨m, l, fm, fl, hne, rfl⟩ := hr
    rcases m with ⟨m1, hm, mr⟩
    rcases l with ⟨l1, hl, lr⟩
    by_cases h1 : blockSame t m1 l1
    · have hsr : ¬ChainSame r mr lr := by
        intro hsame
        apply hne
        have hq : poleQ m1 = poleQ l1 := by simp [poleQ, h1.1.1, h1.2.1.1, h1.2.2.1]
        have hp : poleP (headTri mr) = poleP (headTri lr) := by
          cases r with
          | single _ => simp [headTri, poleP, hsame.1.1, hsame.2.1.1, hsame.2.2.1]
          | cons _ _ => simp [headTri, poleP, hsame.1.1.1, hsame.1.2.1.1, hsame.1.2.2.1]
        exact ⟨h1, by rw [fm.2.1, fl.2.1, hq, hp], hsame⟩
      exact ⟨0, 1, chainDiff r mr lr, rfl, Nat.zero_le _,
        .leaf ⟨mr, lr, fm.2.2, fl.2.2, hsr, rfl⟩, chainLe_refl r _⟩
    · have htwo := twoInside (valid_ge4_1 hv) (valid_ge4_2 hv) (valid_ge4_3 hv) fm.1 fl.1 h1
      have hval : 2 ≤ val3 (2 * t.1) (2 * t.2.1) (2 * t.2.2) half (diff3 m1 l1) := by
        simpa [val3, half, diff3, value, allInside, ve, ZeroP, loss, slots] using htwo
      exact ⟨1, 0, chainZero r, rfl, by simpa [chainDiff] using hval, .empty, chainLe_zero_left r _⟩
  | @pair _ _ a b _ _ ih1 ih2 =>
    rcases a with ⟨a1, ha, ar⟩
    rcases b with ⟨b1, hb, br⟩
    obtain ⟨n1a, n2a, xra, eqa, lba, ba, lea⟩ := ih1
    obtain ⟨n1b, n2b, xrb, eqb, lbb, bb, leb⟩ := ih2
    exact ⟨n1a + n1b, n2a + n2b, chainJoin r xra xrb, by omega,
      by simp only [chainJoin, val3, join3, valAdd] at lba lbb ⊢
         simp only [ve, plus, Nat.mul_add] at lba lbb ⊢
         omega,
      .pair ba bb, chainLe_add r lea leb⟩

theorem chain_pack_integral_upper (L : Spec) (hv : L.valid) :
    ∀ n, ChainPack L 1 n → n ≤ 3 * L.sumP + L.blocks := by
  induction L with
  | single t =>
    intro n hp
    have := chain_weak_duality hp (chain_half_cover (.single t) hv)
    rw [chainHalf_cost] at this
    simp only [Spec.sumP, Spec.blocks] at this ⊢
    omega
  | cons t r ih =>
    intro n ⟨x, hb, hcap⟩
    obtain ⟨n1, n2, xr, rfl, hlb1, hbr, hle⟩ := split_bag_head hv.1 hb
    have h1_bound : val3 (2 * t.1) (2 * t.2.1) (2 * t.2.2) half x.1 ≤ 6 * paramSum t + 3 := by
      have cu := capBound half.u hcap.1
      have cv := capBound half.v hcap.2.1
      have cw := capBound half.w hcap.2.2.1
      have hsz := halfSize t.1 t.2.1 t.2.2
      simp only [val3, cost3, paramSum, Nat.mul_one] at cu cv cw hsz ⊢
      omega
    have ih2 := ih hv.2 n2 ⟨xr, hbr, chainCap_of_le r hle hcap.2.2.2.2⟩
    simp only [Spec.sumP, Spec.blocks] at *
    omega

/-- Exact facial cover number: `tau_face(C_k) = 3 * L.sumP`. -/
def chainFace (L : Spec) : ChainVal L :=
  match L with
  | .single t => ⟨mark (2 * t.1) false, mark (2 * t.2.1) false, mark (2 * t.2.2) false⟩
  | .cons t r => (⟨mark (2 * t.1) false, mark (2 * t.2.1) false, mark (2 * t.2.2) false⟩,
                  Collar.Edges.zero, chainFace r)

def ChainFaces : (L : Spec) → ChainVal L → Prop
  | .single t, s => Face3 (2 * t.1) (2 * t.2.1) (2 * t.2.2) s
  | .cons t r, (s, _, sr) => Face3 (2 * t.1) (2 * t.2.1) (2 * t.2.2) s ∧ ChainFaces r sr

theorem chain_face (L : Spec) (hv : L.valid) :
    (∃ s, ChainFaces L s ∧ chainCost L s = 3 * L.sumP) ∧
    ∀ s, ChainFaces L s → 3 * L.sumP ≤ chainCost L s := by
  constructor
  · refine ⟨chainFace L, ?_, ?_⟩
    · induction L with
      | single t =>
        exact ⟨sqAll _, sqAll _, sqAll _,
          seeLong (valid_ge4_1 hv) _ _ _,
          seeLong (valid_ge4_2 hv) _ _ _,
          seeLong (valid_ge4_3 hv) _ _ _⟩
      | cons t r ih =>
        exact ⟨⟨sqAll _, sqAll _, sqAll _,
          seeLong (valid_ge4_1 hv.1) _ _ _,
          seeLong (valid_ge4_2 hv.1) _ _ _,
          seeLong (valid_ge4_3 hv.1) _ _ _⟩, ih hv.2⟩
    · induction L with
      | single t =>
        simp only [chainCost, chainFace, blockCost, Spec.sumP, paramSum, cost3, sizeT]
        simp [outside, mark, ZeroP]
        omega
      | cons t r ih =>
        have hcost := ih hv.2
        simp only [chainCost, chainFace, blockCost, Spec.sumP, paramSum, cost3, sizeT,
          Collar.Edges.cost, Collar.Edges.posCost, Collar.Edges.negCost, Collar.Edges.zero, hcost]
        simp [outside, mark, ZeroP]
        omega
  · intro s hs
    induction L with
    | single t =>
      have := sqT t.1 s.u hs.1
      have := sqT t.2.1 s.v hs.2.1
      have := sqT t.2.2 s.w hs.2.2.1
      simp only [chainCost, blockCost, Spec.sumP, paramSum, cost3]
      omega
    | cons t r ih =>
      rcases s with ⟨s1, hs1, sr⟩
      have := sqT t.1 s1.u hs.1.1
      have := sqT t.2.1 s1.v hs.1.2.1
      have := sqT t.2.2 s1.w hs.1.2.2.1
      have hr := ih hv.2 sr hs.2
      simp only [chainCost, blockCost, Spec.sumP, paramSum, cost3]
      omega

/-- Headline Master Theorem: for every k >= 1 (represented as `uniformSpec (k-1)`),
    the (4,8,10)-polyhedron C_k(2,2,2) achieves:
      tau_face = 18*k,  nu_fr = 19*k,  2*nu* = 2*tau* = 39*k,  cf = 20*k,
    giving simultaneous linear gaps:
      cf - nu_fr = k,  2*(cf - tau*) = k,  2*(nu* - nu_fr) = k,  cf - tau_face = 2*k. -/
theorem unbounded_barnette_gaps (k : Nat) :
    let L := uniformSpec k
    let K := k + 1
    ((∃ s, ChainFaces L s ∧ chainCost L s = 18 * K) ∧
      ∀ s, ChainFaces L s → 18 * K ≤ chainCost L s) ∧
    ChainPack L 1 (19 * K) ∧ (∀ n, ChainPack L 1 n → n ≤ 19 * K) ∧
    ChainPack L 2 (39 * K) ∧ (∀ d n, ChainPack L d n → 2 * n ≤ (39 * K) * d) ∧
    (∃ s, ChainCovers L 2 s ∧ chainCost L s = 39 * K) ∧
    (∀ d s, ChainCovers L d s → (39 * K) * d ≤ 2 * chainCost L s) ∧
    ((∃ s, ChainComplete L s ∧ chainCost L s = 20 * K) ∧
      ∀ s, ChainComplete L s → 20 * K ≤ chainCost L s) := by
  dsimp only
  have hv := uniformSpec_valid k
  have hb := uniformSpec_blocks k
  have hp := uniformSpec_sumP k
  have hface := chain_face (uniformSpec k) hv
  have hpi := chain_pack_integral (uniformSpec k) hv
  have hpiu := chain_pack_integral_upper (uniformSpec k) hv
  have hph := chain_pack_half (uniformSpec k) hv
  have hhc := chain_half_cover (uniformSpec k) hv
  have hhsz := chainHalf_cost (uniformSpec k)
  have hcf := chain_cf (uniformSpec k) hv
  rw [hp] at hface
  rw [hp, hb] at hpi hpiu hph hhsz hcf
  have e18 : 3 * (6 * (k + 1)) = 18 * (k + 1) := by omega
  have e19 : 3 * (6 * (k + 1)) + (k + 1) = 19 * (k + 1) := by omega
  have e39 : 6 * (6 * (k + 1)) + 3 * (k + 1) = 39 * (k + 1) := by omega
  have e20 : 3 * (6 * (k + 1)) + 2 * (k + 1) = 20 * (k + 1) := by omega
  rw [e18] at hface
  rw [e19] at hpi hpiu
  rw [e39] at hph hhsz
  rw [e20] at hcf
  refine ⟨hface, hpi, hpiu, hph, ?_, ⟨chainHalf _, hhc, hhsz⟩, ?_, hcf⟩
  · intro d n up
    have := chain_weak_duality up hhc
    rw [hhsz] at this
    omega
  · intro d s hc
    have := chain_weak_duality hph hc
    omega

end ChainPacking
