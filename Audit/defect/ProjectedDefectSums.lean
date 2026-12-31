import Audit.defect.ProjectedBoundJoin
import Audit.Common.Sum
import Audit.orbit.SupremaL3Help

/-!
# `defect/projected.py`, `projected_defect`: the three raised sums

Page: `projected.md`, `projected_defect`, *Computes* 6 and 7, *Why*, items 2 to 4. Lines 600, 638-642, 675-677: the numbers
under the square (`residual`, or `|V| + Rd`), squared, times the weight of the node, added over nodes and components; times
the weight `W_c` of the label, added over the labels; added over the polar cells of a part; times `UP`.

`projected_defect.short`: the three sums of the 8 parts satisfy the hypothesis `Short` of `projected_bound.contract_joined`.
By hand: that the sum `Σ w |F - G|²` is at least the integral (contract of `CellGrid.weights`), the lists of labels.
-/

open NSOrbit NSOrbit.KitFloat Common Real
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)

namespace defect.projected.projected_defect

/-- `torch.sum` in an unknown order; without a term it is 0. -/
def Total (M : ArithModel) {n : ℕ} (x : Fin n → Float64Val) (r : Float64Val) : Prop :=
  IsSumTreeResult M x r ∨ n = 0 ∧ r = float64Zero

theorem exists_total (M : ArithModel) {n : ℕ} (x : Fin n → Float64Val) : ∃ r, Total M x r := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  · obtain ⟨r, hr⟩ := exists_sum M h x
    exact ⟨r, Or.inl hr⟩

/-- One polar cell: `n` places (component, node) and `L` labels. `r` is the number under the square, `w` the stored weight,
`th` the stored `W_c` of a label. -/
structure NodeSum where
  n : ℕ
  L : ℕ
  r : Fin n → Fin L → Float64Val
  w : Fin n → Float64Val
  th : Fin L → Float64Val

/-- Line 600 or 638, one term. -/
noncomputable def node_term (M : ArithModel) (A : NodeSum) (l : Fin A.L) (i : Fin A.n) : Float64Val :=
  M.mul_rn (M.mul_rn (A.r i l) (A.r i l)) (A.w i)

/-- Lines 638, 640-642 for one polar cell. -/
noncomputable def cell_sum (M : ArithModel) (A : NodeSum) : Prog Float64Val := do
  let s ← Prog.each fun l => Prog.any fun r => Total M (node_term M A l) r
  Prog.any fun r => Total M (fun l => M.mul_rn (s l) (A.th l)) r

/-- Lines 640-642, 675-677 for one part. -/
noncomputable def raised_sum (M : ArithModel) {N : ℕ} (A : Fin N → NodeSum) : Prog Float64Val := do
  let t ← Prog.each fun c => cell_sum M (A c)
  pure (M.mul_rn ((List.ofFn t).foldl M.add_rn float64Zero) (lit M (1 + 1 / 10 ^ 9)))

theorem exists_raised_sum (M : ArithModel) {N : ℕ} (A : Fin N → NodeSum) : ∃ r, r ∈ raised_sum M A :=
  Prog.exists_bind (Prog.exists_each fun c => Prog.exists_bind (Prog.exists_each fun _ => exists_total M _)
    fun _ _ => exists_total M _) fun _ _ => Prog.exists_pure _

/-! ### Lower bounds -/

lemma sq_nni (M : ArithModel) (y : Float64Val) : NonNegOrInf (M.mul_rn y y) := by
  cases y with
  | finite v hv =>
    have av : IsFloat64 |v| := isFloat64_abs hv
    have e : M.mul_rn (.finite v hv) (.finite v hv) = M.mul_rn (.finite |v| av) (.finite |v| av) := by
      rw [mul_rn_finite M (a := .finite v hv) (b := .finite v hv) trivial trivial,
        mul_rn_finite M (a := .finite |v| av) (b := .finite |v| av) trivial trivial]
      simp [Float64Val.val, abs_mul_abs_self]
    rw [e]
    have n : NonNegOrInf (.finite |v| av) := nonNegOrInf_of_fin trivial (abs_nonneg v)
    exact nonNegOrInf_mul_rn M n n
  | posInf => rw [M.mul_rn_eq]; simp [ieeeMul, NonNegOrInf, Float64Val.IsFin]
  | negInf => rw [M.mul_rn_eq]; simp [ieeeMul, NonNegOrInf, Float64Val.IsFin]
  | nan => rw [M.mul_rn_eq]; simp [ieeeMul, NonNegOrInf, Float64Val.IsFin]

lemma total_low (M : ArithModel) {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val} (h : Total M x r)
    (hx : ∀ i, NonNegOrInf (x i)) :
    NonNegOrInf r ∧ (r.IsFin → (∀ i, (x i).IsFin) ∧ (1 - u) ^ n * ∑ i, (x i).val ≤ r.val) := by
  rcases h with h | ⟨rfl, rfl⟩
  · obtain ⟨a, b⟩ := sum_lower M h hx
    refine ⟨a, fun f => ⟨(b f).1, le_trans (mul_le_mul_of_nonneg_right (one_sub_u_pow_anti (by omega)) ?_) (b f).2⟩⟩
    exact Finset.sum_nonneg fun i _ => (hx i).2 ((b f).1 i)
  · exact ⟨nonNegOrInf_zero, fun _ => ⟨fun i => i.elim0, by simp [val_float64Zero]⟩⟩

lemma h_eq : etaMin / 2 = ProjectedLoss.h := by
  unfold ProjectedLoss.h
  rw [etaMin_eq, show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add₀ two_ne_zero]
  norm_num

/-- The product of two numbers `≥ 0`: `x y ≤ (1 + 2u) (p + h)`. -/
lemma mul_back (M : ArithModel) {a b : Float64Val} (f : (M.mul_rn a b).IsFin) (p : 0 ≤ a.val * b.val) :
    0 ≤ (M.mul_rn a b).val ∧ a.val * b.val ≤ (1 + 2 * u) * ((M.mul_rn a b).val + ProjectedLoss.h) := by
  rw [mul_rn_val M f, ← h_eq]
  refine ⟨rn_nonneg M p, ?_⟩
  have r := rn_ge M p
  have u0 := u_nonneg
  have us := u_le
  have a1 := mul_le_mul_of_nonneg_left (show (1 - u) * (a.val * b.val) ≤ M.rn (a.val * b.val) + etaMin / 2 by linarith)
    (show 0 ≤ 1 + 2 * u by linarith)
  have : 0 ≤ u * (1 - 2 * u) * (a.val * b.val) := mul_nonneg (mul_nonneg u0 (by linarith)) p
  linarith

lemma pow_back {k : ℕ} (hk : (k : ℝ) ≤ 170000) : 1 ≤ (1 + 2 / 10 ^ 11) * (1 - u) ^ k := by
  have h := one_add_mul_le_pow (a := -u) (by have := u_lt_one; linarith) k
  rw [← sub_eq_add_neg] at h
  have v : (170000 : ℝ) * u ≤ 19 / 10 ^ 12 := by unfold u; norm_num
  have w := mul_le_mul_of_nonneg_right hk u_nonneg
  have n : (1 : ℝ) ≤ (1 + 2 / 10 ^ 11) * (1 - 19 / 10 ^ 12) := by norm_num
  exact n.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))

/-- One place and one label: the exact term, less the loss of the two products, against the stored term. -/
lemma node_low (M : ArithModel) {r w : Float64Val} {v F t : ℝ} (f : (M.mul_rn (M.mul_rn r r) w).IsFin) (w0 : 0 ≤ w.val)
    (v0 : 0 ≤ v) (hv : v ≤ (1 + 40 * u) * r.val) (F0 : 0 ≤ F) (Ft : F ≤ (1 + 4 * u) * t) :
    v ^ 2 * (w.val * F) - 101 / 100 * (ProjectedLoss.h * (F * w.val + F + 1)) ≤
      (1 + 1 / 10 ^ 12) * (t * (M.mul_rn (M.mul_rn r r) w).val) := by
  obtain ⟨f1, -⟩ := mul_rn_isFin_args M f
  have h0 := ProjectedLoss.h_pos
  have u0 := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨p0, p1⟩ := mul_back M f1 (mul_self_nonneg _)
  obtain ⟨q0, q1⟩ := mul_back M f (mul_nonneg p0 w0)
  set P := (M.mul_rn r r).val
  set Q := (M.mul_rn (M.mul_rn r r) w).val
  set h := ProjectedLoss.h
  have r0 : 0 ≤ r.val := by
    by_contra n
    have : (1 + 40 * u) * r.val < 0 := mul_neg_of_pos_of_neg (by linarith) (not_le.1 n)
    linarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 1 + 2 / 10 ^ 13 := ⟨_, rfl⟩
  have g1 : (1 + 40 * u) ^ 2 * (1 + 2 * u) ≤ g := by rw [hg]; unfold u; norm_num
  have g2 : (1 + 2 * u) * (1 + 4 * u) ≤ 1 + 1 / 10 ^ 14 := by unfold u; norm_num
  have gg : g * (1 + 2 * u) ≤ 101 / 100 := by rw [hg]; unfold u; norm_num
  have gp : 0 ≤ g := by rw [hg]; norm_num
  have v2 : v ^ 2 ≤ g * (P + h) := by
    have a := pow_le_pow_left₀ v0 hv 2
    have b := mul_le_mul_of_nonneg_left p1 (sq_nonneg (1 + 40 * u))
    have c := mul_le_mul_of_nonneg_right g1 (show 0 ≤ P + h by linarith)
    calc v ^ 2 ≤ (1 + 40 * u) ^ 2 * (r.val * r.val) := by rw [← sq, ← mul_pow]; exact a
      _ ≤ _ := b
      _ = (1 + 40 * u) ^ 2 * (1 + 2 * u) * (P + h) := by ring
      _ ≤ _ := c
  have vw : v ^ 2 * w.val ≤ g * ((1 + 2 * u) * (Q + h)) + g * (h * w.val) := by
    have a := mul_le_mul_of_nonneg_right v2 w0
    have b := mul_le_mul_of_nonneg_left q1 gp
    calc v ^ 2 * w.val ≤ g * (P * w.val) + g * (h * w.val) := le_trans a (le_of_eq (by ring))
      _ ≤ _ := by linarith
  have vF := mul_le_mul_of_nonneg_right vw F0
  have hw := mul_nonneg (mul_nonneg h0.le w0) F0
  have hF := mul_nonneg h0.le F0
  have k1 : g * (h * w.val) * F ≤ 101 / 100 * (h * w.val * F) := by
    have := mul_le_mul_of_nonneg_right (show g ≤ 101 / 100 by rw [hg]; norm_num) hw
    linarith
  have k2 : g * ((1 + 2 * u) * h) * F ≤ 101 / 100 * (h * F) := by
    have := mul_le_mul_of_nonneg_right gg hF
    linarith
  have t0 : 0 ≤ t := by
    by_contra n
    have : (1 + 4 * u) * t < 0 := mul_neg_of_pos_of_neg (by linarith) (not_le.1 n)
    linarith
  have k3 : g * ((1 + 2 * u) * Q) * F ≤ (1 + 1 / 10 ^ 12) * (t * Q) := by
    have a := mul_le_mul_of_nonneg_left Ft (show 0 ≤ g * ((1 + 2 * u) * Q) by positivity)
    have b := mul_le_mul_of_nonneg_left g2 (show 0 ≤ g * (t * Q) by positivity)
    have c := mul_le_mul_of_nonneg_right (show g * (1 + 1 / 10 ^ 14) ≤ 1 + 1 / 10 ^ 12 by rw [hg]; norm_num)
      (show 0 ≤ t * Q by positivity)
    linarith
  linarith

/-- One polar cell. -/
lemma cell_low (M : ArithModel) {A : NodeSum} (hn : (A.n : ℝ) ≤ 60000) (hL : (A.L : ℝ) ≤ 170000) (w0 : ∀ i, NonNegOrInf (A.w i))
    (th0 : ∀ l, NonNegOrInf (A.th l)) {s : Float64Val} (hs : s ∈ cell_sum M A) :
    NonNegOrInf s ∧ (s.IsFin → ((∀ i l, (node_term M A l i).IsFin) ∧ ∀ l, (A.th l).IsFin) ∧
      ∑ l, ∑ i, (A.th l).val * (node_term M A l i).val ≤ (1 + 5 / 10 ^ 11) * (s.val + A.L * ProjectedLoss.h)) := by
  obtain ⟨t, ht, hs⟩ := hs
  have nn : ∀ l i, NonNegOrInf (node_term M A l i) := fun l i =>
    nonNegOrInf_mul_rn M (sq_nni M _) (w0 i)
  have T := fun l => total_low M (ht l) (nn l)
  obtain ⟨s0, S⟩ := total_low M hs (fun l => nonNegOrInf_mul_rn M (T l).1 (th0 l))
  refine ⟨s0, fun f => ?_⟩
  obtain ⟨S1, S2⟩ := S f
  have ft : ∀ l, (t l).IsFin ∧ (A.th l).IsFin := fun l => mul_rn_isFin_args M (S1 l)
  refine ⟨⟨fun i l => ((T l).2 (ft l).1).1 i, fun l => (ft l).2⟩, ?_⟩
  have each : ∀ l, ∑ i, (A.th l).val * (node_term M A l i).val ≤
      (1 + 21 / 10 ^ 12) * ((M.mul_rn (t l) (A.th l)).val + ProjectedLoss.h) := by
    intro l
    obtain ⟨T1, T2⟩ := (T l).2 (ft l).1
    have a0 := (th0 l).2 (ft l).2
    have S0 : 0 ≤ ∑ i, (node_term M A l i).val := Finset.sum_nonneg fun i _ => (nn l i).2 (T1 i)
    have t0 := (T l).1.2 (ft l).1
    obtain ⟨P0, P1⟩ := mul_back M (S1 l) (mul_nonneg t0 a0)
    have b : ∑ i, (node_term M A l i).val ≤ (1 + 2 / 10 ^ 11) * (t l).val := by
      have k := mul_le_mul_of_nonneg_right (pow_back (show (A.n : ℝ) ≤ 170000 by linarith)) S0
      have k2 := mul_le_mul_of_nonneg_left T2 (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 11 by norm_num)
      linarith
    rw [← Finset.mul_sum]
    have c := mul_le_mul_of_nonneg_left b a0
    have d := mul_le_mul_of_nonneg_left P1 (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 11 by norm_num)
    have e := mul_le_mul_of_nonneg_right (show (1 + 2 / 10 ^ 11) * (1 + 2 * u) ≤ 1 + 21 / 10 ^ 12 by unfold u; norm_num)
      (add_nonneg P0 ProjectedLoss.h_pos.le)
    linarith
  have sm := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => each l
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sm
  refine sm.trans ?_
  have P0 : 0 ≤ ∑ l, (M.mul_rn (t l) (A.th l)).val :=
    Finset.sum_nonneg fun l _ => (nonNegOrInf_mul_rn M (T l).1 (th0 l)).2 (S1 l)
  have k := mul_le_mul_of_nonneg_right (pow_back hL) P0
  have k2 := mul_le_mul_of_nonneg_left S2 (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 11 by norm_num)
  have Lh : 0 ≤ (A.L : ℝ) * ProjectedLoss.h := mul_nonneg (by positivity) ProjectedLoss.h_pos.le
  have z := s0.2 f
  have k3 : ∑ l, (M.mul_rn (t l) (A.th l)).val ≤ (1 + 2 / 10 ^ 11) * s.val := by linarith
  linarith

/-- One part. -/
lemma part_low (M : ArithModel) {N : ℕ} {A : Fin N → NodeSum} (hN : (N : ℝ) ≤ 40000) (hn : ∀ c, ((A c).n : ℝ) ≤ 60000)
    (hL : ∀ c, ((A c).L : ℝ) ≤ 170000) (w0 : ∀ c i, NonNegOrInf ((A c).w i)) (th0 : ∀ c l, NonNegOrInf ((A c).th l))
    {R : Float64Val} (hR : R ∈ raised_sum M A) (f : R.IsFin) :
    0 ≤ R.val ∧ ((∀ c i l, (node_term M (A c) l i).IsFin) ∧ ∀ c l, ((A c).th l).IsFin) ∧
    (1 + 1 / 10 ^ 12) * ∑ c, ∑ l, ∑ i, ((A c).th l).val * (node_term M (A c) l i).val ≤
      R.val + 2 * ProjectedLoss.h + 2 * ∑ c, ((A c).L : ℝ) * ProjectedLoss.h := by
  obtain ⟨t, ht, hR⟩ := hR
  rw [Prog.mem_pure] at hR
  subst hR
  have C := fun c => cell_low M (hn c) (hL c) (w0 c) (th0 c) (ht c)
  obtain ⟨f1, -⟩ := mul_rn_isFin_args M f
  obtain ⟨a, b⟩ := orbit.suprema.foldl_add_lower M (List.ofFn t) float64Zero nonNegOrInf_zero (fun v hv => by
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hv; exact (C c).1)
  obtain ⟨-, b2, b3⟩ := b f1
  have z := a.2 f1
  set Z := ((List.ofFn t).foldl M.add_rn float64Zero).val
  have fin : ∀ c, (t c).IsFin := fun c => b2 _ (List.mem_ofFn.2 ⟨c, rfl⟩)
  rw [val_float64Zero, zero_add, List.length_ofFn, List.map_ofFn, List.sum_ofFn] at b3
  simp only [Function.comp_def] at b3
  have up := lit_val M (x := 1 + 1 / 10 ^ 9) (by
    rw [abs_of_nonneg (by norm_num)]
    have b1 := Rel.big_le
    have b2 : (1 + 1 / 10 ^ 9 : ℝ) ≤ 2 := by norm_num
    have h2 : (2 : ℝ) ≤ 10 ^ 306 := by
      refine le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have b3 := omegaMax_nonneg
    have h3 := h2.trans b1
    clear h2 b1
    linarith only [b2, b3, h3])
  have up1 : (1 - u) * (1 + 1 / 10 ^ 9) ≤ (lit M (1 + 1 / 10 ^ 9)).val := by
    rw [up.2]
    exact rn_ge_of_normal M (Rel.small_one.trans (by norm_num))
  have up0 : 0 ≤ (lit M (1 + 1 / 10 ^ 9)).val := le_trans (mul_nonneg one_sub_u_nonneg (by norm_num)) up1
  obtain ⟨R0, R1⟩ := mul_back M f (mul_nonneg z up0)
  refine ⟨R0, ⟨fun c i l => ((C c).2 (fin c)).1.1 i l, fun c l => ((C c).2 (fin c)).1.2 l⟩, ?_⟩
  set R := (M.mul_rn ((List.ofFn t).foldl M.add_rn float64Zero) (lit M (1 + 1 / 10 ^ 9))).val
  have h0 := ProjectedLoss.h_pos
  set h := ProjectedLoss.h
  have s1 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => ((C c).2 (fin c)).2
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at s1
  have t0 : 0 ≤ ∑ c, (t c).val := Finset.sum_nonneg fun c _ => (C c).1.2 (fin c)
  have L0 : 0 ≤ ∑ c, ((A c).L : ℝ) * h := Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) h0.le
  have k := mul_le_mul_of_nonneg_right (pow_back (show (N : ℝ) ≤ 170000 by linarith)) t0
  have k2 := mul_le_mul_of_nonneg_left b3 (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 11 by norm_num)
  have k3 : ∑ c, (t c).val ≤ (1 + 2 / 10 ^ 11) * Z := by linarith
  -- the factor `UP`
  have m1 := mul_le_mul_of_nonneg_left up1 z
  have m2 : (1 + 1 / 10 ^ 12) * ((1 + 5 / 10 ^ 11) * ((1 + 2 / 10 ^ 11) * Z)) ≤ (1 - 2 * u) * (Z * ((1 - u) * (1 + 1 / 10 ^ 9))) := by
    have := mul_le_mul_of_nonneg_left (show (1 + 1 / 10 ^ 12) * ((1 + 5 / 10 ^ 11) * (1 + 2 / 10 ^ 11)) ≤
      (1 - 2 * u) * ((1 - u) * (1 + 1 / 10 ^ 9)) by unfold u; norm_num) z
    linarith
  have us := u_le
  have u0 := u_nonneg
  have m3 : (1 - 2 * u) * (Z * (lit M (1 + 1 / 10 ^ 9)).val) ≤ R + h := by
    have a1 := mul_le_mul_of_nonneg_left R1 (show 0 ≤ 1 - 2 * u by linarith)
    have a2 : 0 ≤ 4 * u ^ 2 * (R + h) := by positivity
    linarith
  have m4 := mul_le_mul_of_nonneg_left m1 (show 0 ≤ 1 - 2 * u by linarith)
  have n1 := mul_le_mul_of_nonneg_left s1 (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 12 by norm_num)
  have n2 := mul_le_mul_of_nonneg_left k3 (show (0 : ℝ) ≤ (1 + 1 / 10 ^ 12) * (1 + 5 / 10 ^ 11) by norm_num)
  linarith

/-- *Items 2 to 4.* `A k` are the polar cells of part `k`, `R k` its stored number. At a place `x ≤ v + 3e-309` with
`v ≤ r (1 + 40u)` is the exact size (`fit_residual.contract`, `centre_harmonics.contract`); `F` is the exact factor
`τ mult fac` of the label, one rounding below the stored one. If all parts are finite, `Short` holds for every number below
the exact sum. -/
theorem short (M : ArithModel) {N : Fin 8 → ℕ} (A : ∀ k, Fin (N k) → NodeSum) (hN : ∑ k, (N k : ℝ) ≤ 40000)
    (hn : ∀ k c, ((A k c).n : ℝ) ≤ 60000) (hL : ∀ k c, ((A k c).L : ℝ) ≤ 170000)
    (places : ∑ k, ∑ c, (((A k c).L * (A k c).n : ℕ) : ℝ) ≤ 3.1e14)
    (w0 : ∀ k c i, NonNegOrInf ((A k c).w i)) (w1 : ∀ k c i, ((A k c).w i).val ≤ 1e180)
    (th0 : ∀ k c l, NonNegOrInf ((A k c).th l))
    (x v : ∀ k (c : Fin (N k)), Fin (A k c).L → Fin (A k c).n → ℝ) (F : ∀ k (c : Fin (N k)), Fin (A k c).L → ℝ) {τ : ℝ}
    (x0 : ∀ k c l i, 0 ≤ x k c l i) (v0 : ∀ k c l i, 0 ≤ v k c l i)
    (xv : ∀ k c l i, x k c l i ≤ v k c l i + 3 * (1e-103) ^ 3)
    (vr : ∀ k c l i, ((A k c).r i l).IsFin → v k c l i ≤ (1 + 40 * u) * ((A k c).r i l).val)
    (F0 : ∀ k c l, 0 ≤ F k c l) (Fτ : ∀ k c l, F k c l ≤ 2.01 * τ)
    (Fth : ∀ k c l, ((A k c).th l).IsFin → F k c l ≤ (1 + 4 * u) * ((A k c).th l).val)
    {R : Fin 8 → Float64Val} (hR : ∀ k, R k ∈ raised_sum M (A k)) (f : ∀ k, (R k).IsFin) {exact : ℝ}
    (he : exact ≤ ∑ k, ∑ c, ∑ l, ∑ i, x k c l i ^ 2 * (((A k c).w i).val * F k c l)) :
    Short exact (∑ k, (R k).val) τ := by
  have h0 := ProjectedLoss.h_pos
  have Nk : ∀ k, (N k : ℝ) ≤ 40000 := fun k =>
    (Finset.single_le_sum (f := fun k => (N k : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ k)).trans hN
  have P := fun k => part_low M (Nk k) (hn k) (hL k) (w0 k) (th0 k) (hR k) (f k)
  have thf : ∀ k c l, ((A k c).th l).IsFin := fun k => (P k).2.1.2
  let ι := Σ k : Fin 8, Σ c : Fin (N k), Fin (A k c).L × Fin (A k c).n
  have fins : ∀ k c l i, ((A k c).r i l).IsFin ∧ ((A k c).w i).IsFin := fun k c l i => by
    have a := mul_rn_isFin_args M ((P k).2.1.1 c i l)
    exact ⟨(mul_rn_isFin_args M a.1).1, a.2⟩
  let W : ι → ℝ := fun j => ((A j.1 j.2.1).w j.2.2.2).val
  let G : ι → ℝ := fun j => F j.1 j.2.1 j.2.2.1
  let V : ι → ℝ := fun j => v j.1 j.2.1 j.2.2.1 j.2.2.2
  let Y : ι → ℝ := fun j => x j.1 j.2.1 j.2.2.1 j.2.2.2
  let C : ι → ℝ := fun j => max 0 (V j ^ 2 * (W j * G j) - 101 / 100 * (ProjectedLoss.h * (G j * W j + G j + 1)))
  have split : ∀ g : ι → ℝ, ∑ j, g j = ∑ k, ∑ c, ∑ l, ∑ i, g ⟨k, c, l, i⟩ := by
    intro g
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type]
  have W0 : ∀ j, 0 ≤ W j := fun j => (w0 _ _ _).2 (fins _ _ j.2.2.1 _).2
  let e := Fintype.equivFin ι
  have re : ∀ g : ι → ℝ, ∑ i, g (e.symm i) = ∑ j, g j := fun g => Equiv.sum_comp e.symm g
  refine ⟨Fintype.card ι, fun i => Y (e.symm i), fun i => V (e.symm i), fun i => W (e.symm i), fun i => G (e.symm i),
    fun i => C (e.symm i), ?_, fun i => ⟨x0 _ _ _ _, W0 _, w1 _ _ _, F0 _ _ _, Fτ _ _ _, le_max_left _ _⟩,
    fun i => xv _ _ _ _, fun i => ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) places
    have := split fun _ => 1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin] at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
    push_cast; ring
  · have := le_max_right 0 (V (e.symm i) ^ 2 * (W (e.symm i) * G (e.symm i)) -
      101 / 100 * (ProjectedLoss.h * (G (e.symm i) * W (e.symm i) + G (e.symm i) + 1)))
    change _ ≤ C (e.symm i) + _
    linarith
  · rw [re fun j => Y j ^ 2 * (W j * G j), split]
    exact he
  · rw [re C, split]
    have node : ∀ k c l i, C ⟨k, c, l, i⟩ ≤ (1 + 1 / 10 ^ 12) * (((A k c).th l).val * (node_term M (A k c) l i).val) := by
      intro k c l i
      have t0 := (th0 k c l).2 (thf k c l)
      have q0 : 0 ≤ (node_term M (A k c) l i).val :=
        (nonNegOrInf_mul_rn M (sq_nni M _) (w0 k c i)).2 ((P k).2.1.1 c i l)
      refine max_le (mul_nonneg (by norm_num) (mul_nonneg t0 q0)) ?_
      exact node_low M ((P k).2.1.1 c i l) ((w0 k c i).2 (fins k c l i).2) (v0 k c l i) (vr k c l i (fins k c l i).1)
        (F0 k c l) (Fth k c l (thf k c l))
    have part : ∀ k, ∑ c, ∑ l, ∑ i, C ⟨k, c, l, i⟩ ≤
        (R k).val + 2 * ProjectedLoss.h + 340000 * ((N k : ℝ) * ProjectedLoss.h) := by
      intro k
      have a := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => node k c l i
      simp only [← Finset.mul_sum] at a
      have b := (P k).2.2
      simp only [← Finset.mul_sum] at b
      have L : ∑ c, ((A k c).L : ℝ) * ProjectedLoss.h ≤ (N k : ℝ) * (170000 * ProjectedLoss.h) := by
        refine (Finset.sum_le_card_nsmul _ _ (170000 * ProjectedLoss.h) fun c _ =>
          mul_le_mul_of_nonneg_right (hL k c) h0.le).trans (le_of_eq ?_)
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [← Finset.sum_mul] at b L
      linarith
    have t := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => part k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t
    have n1 := mul_le_mul_of_nonneg_right hN h0.le
    push_cast at t
    linarith

end defect.projected.projected_defect

#print axioms defect.projected.projected_defect.short
