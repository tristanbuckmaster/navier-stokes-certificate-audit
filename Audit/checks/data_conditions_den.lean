import Audit.checks.data_conditions_log2

/-!
# Helper for `data_conditions.lean`: the values that go into the logarithms of `finite_log2_bounds`

Each held argument of a logarithm is close to the exact one: `1 - t`, `D` at an end node, `D` at the middle point
`rc^2 / (L0^2 + rc^2)`, and the term in `x`.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Classical

namespace checks.data_conditions

lemma ue : u = 1 / 9007199254740992 := by unfold u; norm_num

lemma low45 {z : ℝ} (h : 256 * u ≤ z) : (2 : ℝ) ^ (-45 : ℤ) ≤ z := by
  rw [show (2 : ℝ) ^ (-45 : ℤ) = 256 * u by rw [ue]; norm_num]; exact h

lemma high45 {z : ℝ} (h : z ≤ 100000) : z ≤ (2 : ℝ) ^ (45 : ℤ) := le_trans h (by norm_num)

lemma Den_form {L r : ℝ} (h : 0 < L ^ 2 + r ^ 2) (z : ℝ) :
    Den L r z = (L ^ 2 + r ^ 2) * (z - r ^ 2 / (L ^ 2 + r ^ 2)) ^ 2 + L ^ 2 * r ^ 2 / (L ^ 2 + r ^ 2) := by
  unfold Den
  field_simp
  ring

/-- The ranges of `L0` and `rc` (data check). -/
structure Scales (L r : ℝ) : Prop where
  L10 : 10 ≤ L
  L100 : L ≤ 100
  r10 : 10 ≤ r
  r200 : r ≤ 200

lemma Scales.sq {L r : ℝ} (h : Scales L r) :
    100 ≤ L ^ 2 ∧ L ^ 2 ≤ 10000 ∧ 100 ≤ r ^ 2 ∧ r ^ 2 ≤ 40000 := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma Scales.pos {L r : ℝ} (h : Scales L r) : 0 < L ^ 2 + r ^ 2 := by
  obtain ⟨a, -, c, -⟩ := h.sq
  linarith

lemma Scales.least {L r : ℝ} (h : Scales L r) : 50 ≤ L ^ 2 * r ^ 2 / (L ^ 2 + r ^ 2) := by
  obtain ⟨a, -, c, -⟩ := h.sq
  rw [le_div_iff₀ h.pos]
  nlinarith [mul_le_mul (show 50 ≤ L ^ 2 - 50 by linarith) (show 50 ≤ r ^ 2 - 50 by linarith)
    (by norm_num) (by linarith)]

lemma Scales.Dlow {L r : ℝ} (h : Scales L r) (z : ℝ) : 50 ≤ Den L r z := by
  rw [Den_form h.pos]
  have := mul_nonneg h.pos.le (sq_nonneg (z - r ^ 2 / (L ^ 2 + r ^ 2)))
  linarith [h.least]

lemma Scales.Dhigh {L r : ℝ} (h : Scales L r) {z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) : Den L r z ≤ 50000 := by
  obtain ⟨-, L2', -, r2''⟩ := h.sq
  have a : z ^ 2 ≤ 1 := pow_le_one₀ z0 z1
  have b : (1 - z) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have c := mul_le_mul L2' a (sq_nonneg z) (by norm_num)
  have d := mul_le_mul r2'' b (sq_nonneg (1 - z)) (by norm_num)
  unfold Den
  linarith

/-- The held `1 - t` at an end node. -/
lemma one_minus (M : ArithModel) {t : Float64Val} (tf : t.IsFin) {τ : ℝ} (te : |t.val - τ| ≤ 9 * u)
    (lo : 256 * u ≤ τ) (hi : 256 * u ≤ 1 - τ) :
    (M.sub_rn float64One t).IsFin ∧ |(M.sub_rn float64One t).val - (1 - τ)| ≤ u * (1 - τ) + 10 * u := by
  have u0 := u_nonneg
  have one : float64One.val = 1 := val_float64One
  have a := abs_le.1 te
  have s9 : 9 * u ≤ 1 / 10 := by rw [ue]; norm_num
  have b : |1 - t.val| ≤ 2 := abs_le.2 ⟨by linarith [a.2], by linarith [a.1]⟩
  obtain ⟨f, v⟩ := sub_fin M isFin_float64One tf (by rw [one]; exact le_trans b (by norm_num))
  refine ⟨f, ?_⟩
  rw [v, one]
  have p : 0 ≤ 1 - t.val := by linarith [a.2]
  have q := abs_le.1 (err M (x := 1 - t.val) (X := 1 - t.val) (le_of_eq (abs_of_nonneg p)))
  have w : u * (1 - t.val) ≤ u * (1 - τ) + u * (9 * u) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [a.1]) u0
  have z : u * (9 * u) ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) u0
  have y := eta_tiny.trans (mul_le_mul_of_nonneg_left (show (1 : ℝ) / 10 ^ 250 ≤ 1 / 2 by norm_num) u0)
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, q.1, q.2]

/-- The held `L0^2` and `rc^2`. -/
lemma square_near (M : ArithModel) {a : Float64Val} (af : a.IsFin) (a0 : 0 ≤ a.val) (a2 : a.val ≤ 200) :
    (M.mul_rn a a).IsFin ∧ |(M.mul_rn a a).val - a.val ^ 2| ≤ 1 / 10 ^ 10 := by
  have h : |a.val| ≤ 200 := abs_le.2 ⟨by linarith, a2⟩
  have z : |a.val - a.val| ≤ 0 := by simp
  obtain ⟨f, e⟩ := prod_near M af af (x := a.val) (y := a.val) (δ := 0) (ε := 0) (X := 200) (Y := 200)
    z z h h (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f, ?_⟩
  rw [sq]
  exact le_trans e (by norm_num)

/-- The held `D` at an end node is within 1 of the exact value. -/
lemma den_near (M : ArithModel) {L r τ : ℝ} (sc : Scales L r) {l2 r2 t s : Float64Val}
    (l2f : l2.IsFin) (l2e : |l2.val - L ^ 2| ≤ 1 / 10 ^ 10) (r2f : r2.IsFin) (r2e : |r2.val - r ^ 2| ≤ 1 / 10 ^ 10)
    (tf : t.IsFin) (te : |t.val - τ| ≤ 9 * u) (sf : s.IsFin) (se : |s.val - (1 - τ)| ≤ u * (1 - τ) + 10 * u)
    (lo : 256 * u ≤ τ) (hi : 256 * u ≤ 1 - τ) :
    (M.add_rn (M.mul_rn l2 (M.mul_rn t t)) (M.mul_rn r2 (M.mul_rn s s))).IsFin ∧
      |(M.add_rn (M.mul_rn l2 (M.mul_rn t t)) (M.mul_rn r2 (M.mul_rn s s))).val - Den L r τ| ≤ 1 := by
  have u0 := u_nonneg
  obtain ⟨-, L2', -, r2''⟩ := sc.sq
  have L2a : |L ^ 2| ≤ 10000 := by rw [abs_of_nonneg (sq_nonneg L)]; exact L2'
  have r2a : |r ^ 2| ≤ 40000 := by rw [abs_of_nonneg (sq_nonneg r)]; exact r2''
  have t0 : 0 ≤ τ := le_trans (by rw [ue]; norm_num) lo
  have t1 : τ ≤ 1 := by
    have : (0 : ℝ) ≤ 256 * u := by linarith
    linarith
  have ta1 : |τ| ≤ 1 := abs_le.2 ⟨by linarith, t1⟩
  have sa1 : |1 - τ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have te' : |t.val - τ| ≤ 1 / 10 ^ 10 := le_trans te (by rw [ue]; norm_num)
  have se' : |s.val - (1 - τ)| ≤ 1 / 10 ^ 10 := by
    refine le_trans se ?_
    have : u * (1 - τ) ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith) u0
    rw [ue] at this ⊢
    linarith
  obtain ⟨af, ae⟩ := prod_near M tf tf te' te' ta1 ta1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨bf, be⟩ := prod_near M sf sf se' se' sa1 sa1 (by norm_num) (by norm_num) (by norm_num)
  have tt : |τ * τ| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ ta1 (abs_nonneg _) ta1
  have ss : |(1 - τ) * (1 - τ)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ sa1 (abs_nonneg _) sa1
  obtain ⟨cf, ce⟩ := prod_near M l2f af l2e ae L2a tt (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨df, de⟩ := prod_near M r2f bf r2e be r2a ss (by norm_num) (by norm_num) (by norm_num)
  have ce' := le_trans ce (show _ ≤ (1 : ℝ) / 10 ^ 4 by norm_num)
  have de' := le_trans de (show _ ≤ (1 : ℝ) / 10 ^ 4 by norm_num)
  have eq : Den L r τ = L ^ 2 * (τ * τ) + r ^ 2 * ((1 - τ) * (1 - τ)) := by unfold Den; ring
  have D5 := sc.Dhigh t0 t1
  have D0 := sc.Dlow τ
  have sz : |(M.mul_rn l2 (M.mul_rn t t)).val + (M.mul_rn r2 (M.mul_rn s s)).val| ≤ 100000 := by
    have p := abs_le.1 ce'
    have q := abs_le.1 de'
    have m1 : 0 ≤ L ^ 2 * (τ * τ) := mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    have m2 : 0 ≤ r ^ 2 * ((1 - τ) * (1 - τ)) := mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    rw [abs_le]
    constructor <;> linarith [p.1, p.2, q.1, q.2]
  obtain ⟨f, e⟩ := sum_near M cf df ce' de' sz
  exact ⟨f, by rw [eq]; exact le_trans e (by norm_num)⟩

/-- The middle point `rc^2 / (L0^2 + rc^2)` of line 1529 and the value `D` there (line 1531). -/
lemma middle_near (M : ArithModel) {sqr : Float64Val → Float64Val} (hsqr : SquareSpec sqr)
    {L r : ℝ} (sc : Scales L r) {l2 r2 : Float64Val}
    (l2f : l2.IsFin) (l2e : |l2.val - L ^ 2| ≤ 1 / 10 ^ 10) (r2f : r2.IsFin)
    (r2e : |r2.val - r ^ 2| ≤ 1 / 10 ^ 10) {m : Float64Val} (hm : m = M.div_rn r2 (M.add_rn l2 r2)) :
    m.IsFin ∧ |m.val - r ^ 2 / (L ^ 2 + r ^ 2)| ≤ 1 / 10 ^ 9 ∧
      (M.add_rn (M.mul_rn (M.mul_rn l2 m) m) (M.mul_rn r2 (sqr (M.sub_rn float64One m)))).IsFin ∧
      |(M.add_rn (M.mul_rn (M.mul_rn l2 m) m) (M.mul_rn r2 (sqr (M.sub_rn float64One m)))).val
        - Den L r (r ^ 2 / (L ^ 2 + r ^ 2))| ≤ 1 := by
  have u0 := u_nonneg
  have one : float64One.val = 1 := val_float64One
  obtain ⟨L2, L2', r2', r2''⟩ := sc.sq
  have sumpos := sc.pos
  have L2a : |L ^ 2| ≤ 10000 := by rw [abs_of_nonneg (sq_nonneg L)]; exact L2'
  have r2a : |r ^ 2| ≤ 40000 := by rw [abs_of_nonneg (sq_nonneg r)]; exact r2''
  set tm := r ^ 2 / (L ^ 2 + r ^ 2) with htm
  have tm0 : 9 / 1000 ≤ tm := by
    rw [htm, le_div_iff₀ sumpos]; linarith
  have tm1 : tm ≤ 998 / 1000 := by
    rw [htm, div_le_iff₀ sumpos]; linarith
  have sumsize : |l2.val + r2.val| ≤ 100000 := by
    have p := abs_le.1 l2e
    have q := abs_le.1 r2e
    rw [abs_le]
    constructor <;> linarith [p.1, p.2, q.1, q.2]
  obtain ⟨qf, qe⟩ := sum_near M l2f r2f l2e r2e sumsize
  have qe' := le_trans qe (show _ ≤ (3 : ℝ) / 10 ^ 10 by norm_num)
  set q := M.add_rn l2 r2 with hq
  have q199 : 199 ≤ q.val := by
    have p := (abs_le.1 qe').1
    linarith
  have quot : |r2.val / q.val - tm| ≤ 1 / 10 ^ 10 := by
    have qpos : 0 < q.val := by linarith
    have e : r2.val / q.val - tm = (r2.val * (L ^ 2 + r ^ 2) - r ^ 2 * q.val) / (q.val * (L ^ 2 + r ^ 2)) := by
      rw [htm]; field_simp
    have num : |r2.val * (L ^ 2 + r ^ 2) - r ^ 2 * q.val| ≤ 4 / 10 ^ 10 * (L ^ 2 + r ^ 2) := by
      have e' : r2.val * (L ^ 2 + r ^ 2) - r ^ 2 * q.val
          = (r2.val - r ^ 2) * (L ^ 2 + r ^ 2) - r ^ 2 * (q.val - (L ^ 2 + r ^ 2)) := by ring
      rw [e']
      refine le_trans (abs_sub _ _) ?_
      rw [abs_mul, abs_mul, abs_of_pos sumpos, abs_of_nonneg (sq_nonneg r)]
      have a := mul_le_mul_of_nonneg_right r2e sumpos.le
      have b := mul_le_mul (show r ^ 2 ≤ L ^ 2 + r ^ 2 by linarith) qe' (abs_nonneg _) sumpos.le
      linarith
    rw [e, abs_div, abs_of_pos (mul_pos qpos sumpos), div_le_iff₀ (mul_pos qpos sumpos)]
    refine le_trans num ?_
    have := mul_le_mul_of_nonneg_right q199 sumpos.le
    linarith
  have quot1 : |r2.val / q.val| ≤ 1 := by
    have p := abs_le.1 quot
    rw [abs_le]
    constructor <;> linarith [p.1, p.2]
  obtain ⟨mf, mv⟩ := div_fin M r2f qf (by linarith) (le_trans quot1 (by norm_num))
  rw [← hm] at mf mv
  have me : |m.val - tm| ≤ 1 / 10 ^ 9 := by
    have a := crude M (le_trans quot1 (by norm_num : (1 : ℝ) ≤ 100000))
    rw [← mv] at a
    have b := abs_sub_le m.val (r2.val / q.val) tm
    linarith
  have sm : (M.sub_rn float64One m).IsFin ∧ |(M.sub_rn float64One m).val - (1 - tm)| ≤ 2 / 10 ^ 9 ∧
      1 / 1000 ≤ (M.sub_rn float64One m).val ∧ (M.sub_rn float64One m).val ≤ 1 := by
    have p := abs_le.1 me
    have a : |1 - m.val| ≤ 1 := abs_le.2 ⟨by linarith [p.2], by linarith [p.1]⟩
    obtain ⟨f, v⟩ := sub_fin M isFin_float64One mf (by rw [one]; exact le_trans a (by norm_num))
    rw [one] at v
    have b := abs_le.1 (crude M (le_trans a (by norm_num : (1 : ℝ) ≤ 100000)))
    refine ⟨f, ?_, ?_, ?_⟩
    · rw [v, abs_le]
      constructor <;> linarith [b.1, b.2, p.1, p.2]
    · rw [v]
      linarith [b.1, p.2]
    · rw [v]
      exact rn_le_of_le M isFloat64Unbounded_one (by linarith [p.1])
  obtain ⟨sf, se, slo, shi⟩ := sm
  obtain ⟨wf, we⟩ := hsqr _ sf slo shi
  set s' := M.sub_rn float64One m with hs'
  have we' : |(sqr s').val - (1 - tm) ^ 2| ≤ 1 / 10 ^ 8 := by
    have a : s'.val ^ 2 ≤ 1 := pow_le_one₀ (by linarith) shi
    have b : 8 * u * s'.val ^ 2 ≤ 1 / 10 ^ 9 := by
      have := mul_le_mul_of_nonneg_left a (show 0 ≤ 8 * u by linarith)
      rw [ue] at this ⊢
      linarith
    have c : |s'.val ^ 2 - (1 - tm) ^ 2| ≤ 5 / 10 ^ 9 := by
      rw [sq_sub_sq, abs_mul]
      have d : |s'.val + (1 - tm)| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      exact le_trans (mul_le_mul d se (abs_nonneg _) (by norm_num)) (by norm_num)
    have e := abs_sub_le (sqr s').val (s'.val ^ 2) ((1 - tm) ^ 2)
    linarith
  have tma : |tm| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have tma2 : |(1 - tm) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (by linarith) (by linarith)
  obtain ⟨c1f, c1e⟩ := prod_near M l2f mf l2e me L2a tma (by norm_num) (by norm_num) (by norm_num)
  have c1e' := le_trans c1e (show _ ≤ (2 : ℝ) / 10 ^ 5 by norm_num)
  have c1a : |L ^ 2 * tm| ≤ 10000 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul L2a tma (abs_nonneg _) (by norm_num)) (by norm_num)
  obtain ⟨c2f, c2e⟩ := prod_near M c1f mf c1e' me c1a tma (by norm_num) (by norm_num) (by norm_num)
  have c2e' := le_trans c2e (show _ ≤ (1 : ℝ) / 10 ^ 4 by norm_num)
  obtain ⟨c3f, c3e⟩ := prod_near M r2f wf r2e we' r2a tma2 (by norm_num) (by norm_num) (by norm_num)
  have c3e' := le_trans c3e (show _ ≤ (1 : ℝ) / 10 ^ 3 by norm_num)
  have Dm : Den L r tm = L ^ 2 * tm * tm + r ^ 2 * (1 - tm) ^ 2 := by unfold Den; ring
  have Dm5 := sc.Dhigh (z := tm) (by linarith) (by linarith)
  have msize : |(M.mul_rn (M.mul_rn l2 m) m).val + (M.mul_rn r2 (sqr s')).val| ≤ 100000 := by
    have p := abs_le.1 c2e'
    have q := abs_le.1 c3e'
    have m1 : 0 ≤ L ^ 2 * tm * tm := by rw [mul_assoc]; exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    have m2 : 0 ≤ r ^ 2 * (1 - tm) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [abs_le]
    constructor <;> linarith [p.1, p.2, q.1, q.2]
  obtain ⟨dmf, dme⟩ := sum_near M c2f c3f c2e' c3e' msize
  exact ⟨mf, me, dmf, by rw [Dm]; exact le_trans dme (by norm_num)⟩

/-- The held `1 - x^2` at an end node is near the exact value, relative to it. -/
lemma x_near (M : ArithModel) {x : Float64Val} (xf : x.IsFin) {ξ : ℝ} (xe : |x.val - ξ| ≤ 9 * u)
    (ξ0 : 0 ≤ ξ) (ξ1 : ξ ≤ 1) (z0 : 12 / 10 ^ 9 ≤ 1 - ξ ^ 2) :
    (M.sub_rn float64One (M.mul_rn x x)).IsFin ∧
      |(M.sub_rn float64One (M.mul_rn x x)).val - (1 - ξ ^ 2)| ≤ (1 - ξ ^ 2) / 28 := by
  have u0 := u_nonneg
  have one : float64One.val = 1 := val_float64One
  have xa1 : |ξ| ≤ 1 := abs_le.2 ⟨by linarith, ξ1⟩
  obtain ⟨af, ae⟩ := prod_near M xf xf xe xe xa1 xa1 (by rw [ue]; norm_num) (by rw [ue]; norm_num) (by norm_num)
  have ae' : |(M.mul_rn x x).val - ξ ^ 2| ≤ 11 / 10 ^ 11 := by
    rw [sq]; exact le_trans ae (by rw [ue]; norm_num)
  have z1 : 1 - ξ ^ 2 ≤ 1 := by linarith [sq_nonneg ξ]
  have p := abs_le.1 ae'
  have a : |1 - (M.mul_rn x x).val| ≤ 2 := abs_le.2 ⟨by linarith [p.2], by linarith [p.1]⟩
  obtain ⟨f, v⟩ := sub_fin M isFin_float64One af (by rw [one]; exact le_trans a (by norm_num))
  rw [one] at v
  have b := abs_le.1 (crude M (le_trans a (by norm_num : (2 : ℝ) ≤ 100000)))
  refine ⟨f, ?_⟩
  rw [v, abs_le]
  constructor <;> linarith [b.1, b.2, p.1, p.2]

/-- The term `p3 * lq / 2` of line 1541. -/
lemma half_term (M : ArithModel) {p3 v : Float64Val} (pf : p3.IsFin) (vf : v.IsFin) (pb : |p3.val| ≤ 40)
    (vb : |v.val| ≤ 60) :
    (M.div_rn (M.mul_rn p3 v) float64Two).IsFin ∧
      |(M.div_rn (M.mul_rn p3 v) float64Two).val - p3.val * (v.val / 2)| ≤ 1 / 10 ^ 11 ∧
      |(M.div_rn (M.mul_rn p3 v) float64Two).val| ≤ 1300 := by
  have pv : |p3.val * v.val| ≤ 2400 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul pb vb (abs_nonneg _) (by norm_num)) (by norm_num)
  obtain ⟨gf, gv⟩ := mul_fin M pf vf (le_trans pv (by norm_num))
  have ge2 := abs_le.1 (crude2 M (le_trans pv (by norm_num : (2400 : ℝ) ≤ 10000)))
  rw [← gv] at ge2
  have pv' := abs_le.1 pv
  have tiny : (1 : ℝ) / (2 * 10 ^ 11) ≤ 1 := by norm_num
  have half : |(M.mul_rn p3 v).val / float64Two.val| ≤ 1201 := by
    rw [val_float64Two, abs_le]
    constructor <;> linarith [ge2.1, ge2.2, pv'.1, pv'.2]
  obtain ⟨hf, hv'⟩ := div_fin M gf isFin_float64Two (by rw [val_float64Two]; norm_num)
    (le_trans half (by norm_num))
  have he2 := abs_le.1 (crude2 M (le_trans half (by norm_num : (1201 : ℝ) ≤ 10000)))
  rw [← hv', val_float64Two] at he2
  have twice : (1 : ℝ) / 10 ^ 11 = 1 / (2 * 10 ^ 11) + 1 / (2 * 10 ^ 11) := by ring
  have e : p3.val * (v.val / 2) = p3.val * v.val / 2 := by ring
  have close : |(M.div_rn (M.mul_rn p3 v) float64Two).val - p3.val * (v.val / 2)| ≤ 1 / 10 ^ 11 := by
    rw [e, abs_le]
    constructor <;> linarith [ge2.1, ge2.2, he2.1, he2.2]
  refine ⟨hf, close, ?_⟩
  have c := abs_le.1 close
  rw [e] at c
  have : (1 : ℝ) / 10 ^ 11 ≤ 1 := by norm_num
  rw [abs_le]
  constructor <;> linarith [c.1, c.2, pv'.1, pv'.2]

end checks.data_conditions
