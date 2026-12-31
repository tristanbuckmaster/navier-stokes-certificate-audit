import Audit.defect.ProjectedPiecesBase

/-!
# `defect/projected.py`, `ring_pieces`: the cell, its sides and the tests at the two ends

Page: `projected.md`, `ring_pieces`. A box is `r0 ≤ ρ ≤ r1`, `z0 ≤ z ≤ z1` (lines 77-80); `BoxOk` says what the
hand proof uses of it. Suppliers: `defect/projected_stage.py:34-35` and the test (L), `projected.py:558`.
`below` and `above` are the two lists of sides. `Extremal` is the three tests of lines 125-127.
-/

open NSOrbit NSOrbit.KitFloat Common Real

namespace defect.projected.Pieces

/-! ### The cell and its sides -/

structure Box where
  r0 : Float64Val
  r1 : Float64Val
  z0 : Float64Val
  z1 : Float64Val

/-- The box numbers: `defect/projected_stage.py:34-35`, and (L) (`:558`): half sides at least `0.625`, numbers at
most `6e4`, numbers that are not 0 at least `1e-12`. -/
structure BoxOk (B : Box) : Prop where
  r0 : RadOk B.r0
  z0 : RadOk B.z0
  r1f : B.r1.IsFin
  z1f : B.z1.IsFin
  wr : B.r0.val + 6 / 5 ≤ B.r1.val
  wz : B.z0.val + 6 / 5 ≤ B.z1.val
  r1le : B.r1.val ≤ 60000
  z1le : B.z1.val ≤ 60000

/-- The exact distance of the far corner from the origin. -/
noncomputable def Box.far (B : Box) : ℝ := Real.sqrt (B.r1.val ^ 2 + B.z1.val ^ 2)

/-- `far[K]` as held. -/
noncomputable def farH (H : Host) (B : Box) : Float64Val := H.hyp B.r1.val B.z1.val

/-- `margin = TOL * far[K]`, line 107. -/
noncomputable def margin (M : ArithModel) (H : Host) (B : Box) : Float64Val :=
  M.mul_rn (lit M (1 / 10 ^ 12)) (farH H B)

/-- Line 105. -/
noncomputable def below (B : Box) (inner : Float64Val) : List Side :=
  ⟨.const, inner⟩ :: ((if 0 < B.r0.val then [⟨.rho, B.r0⟩] else []) ++
    (if 0 < B.z0.val then [⟨.zed, B.z0⟩] else []))

/-- Line 106; `none` is an outer radius `+∞`. -/
def above (B : Box) (outer : Option Float64Val) : List Side :=
  (match outer with | some o => [⟨.const, o⟩] | none => []) ++ [⟨.rho, B.r1⟩, ⟨.zed, B.z1⟩]

lemma mem_below {B : Box} {inner : Float64Val} {s : Side} :
    s ∈ below B inner ↔ s = ⟨.const, inner⟩ ∨ (0 < B.r0.val ∧ s = ⟨.rho, B.r0⟩) ∨
      (0 < B.z0.val ∧ s = ⟨.zed, B.z0⟩) := by
  unfold below
  by_cases h1 : 0 < B.r0.val <;> by_cases h2 : 0 < B.z0.val <;> simp [h1, h2]

lemma mem_above {B : Box} {outer : Option Float64Val} {s : Side} :
    s ∈ above B outer ↔ (∃ o, outer = some o ∧ s = ⟨.const, o⟩) ∨ s = ⟨.rho, B.r1⟩ ∨ s = ⟨.zed, B.z1⟩ := by
  unfold above
  cases outer <;> simp

lemma BoxOk.r1_ge {B} (h : BoxOk B) : 6 / 5 ≤ B.r1.val := le_trans (by linarith [h.r0.nonneg]) h.wr

lemma BoxOk.z1_ge {B} (h : BoxOk B) : 6 / 5 ≤ B.z1.val := le_trans (by linarith [h.z0.nonneg]) h.wz

lemma r1_far (B : Box) : B.r1.val ≤ B.far :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma z1_far (B : Box) : B.z1.val ≤ B.far :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

lemma far_nonneg (B : Box) : 0 ≤ B.far := Real.sqrt_nonneg _

lemma far_sq (B : Box) : B.far ^ 2 = B.r1.val ^ 2 + B.z1.val ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma BoxOk.far_ge {B} (h : BoxOk B) : 6 / 5 ≤ B.far := h.r1_ge.trans (r1_far B)

lemma BoxOk.far_sq_le {B} (h : BoxOk B) : B.far ^ 2 ≤ 7200000000 := by
  rw [far_sq]
  have a := pow_le_pow_left₀ (le_trans (by norm_num) h.r1_ge) h.r1le 2
  have b := pow_le_pow_left₀ (le_trans (by norm_num) h.z1_ge) h.z1le 2
  exact (add_le_add a b).trans (by norm_num)

lemma BoxOk.far_le {B} (h : BoxOk B) : B.far ≤ 85000 :=
  le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (h.far_sq_le.trans (by norm_num))

lemma BoxOk.ok_r1 {B} (h : BoxOk B) : RadOk B.r1 :=
  ⟨h.r1f, Or.inr (le_trans (by norm_num) h.r1_ge), h.r1le.trans (by norm_num)⟩

lemma BoxOk.ok_z1 {B} (h : BoxOk B) : RadOk B.z1 :=
  ⟨h.z1f, Or.inr (le_trans (by norm_num) h.z1_ge), h.z1le.trans (by norm_num)⟩

lemma below_ok {B} (h : BoxOk B) {inner} (hi : RadOk inner) {s} (hs : s ∈ below B inner) : RadOk s.v := by
  rcases mem_below.1 hs with rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [hi, h.r0, h.z0]

lemma above_ok {B} (h : BoxOk B) {outer} (ho : ∀ o, outer = some o → RadOk o) {s} (hs : s ∈ above B outer) :
    RadOk s.v := by
  rcases mem_above.1 hs with ⟨o, e, rfl⟩ | rfl | rfl
  exacts [ho o e, h.ok_r1, h.ok_z1]

lemma farH_spec {H} (hH : HostOk H) {B} (hB : BoxOk B) :
    (farH H B).IsFin ∧ B.far * (1 - 5 * u) ≤ (farH H B).val ∧ (farH H B).val ≤ B.far * (1 + 5 * u) := by
  have r := hB.ok_r1
  have z := hB.ok_z1
  have h := hH.hyp B.r1.val B.z1.val (by rw [abs_of_nonneg r.nonneg]; exact r.2.2)
    (by rw [abs_of_nonneg z.nonneg]; exact z.2.2)
  refine ⟨h.1, ?_⟩
  have h2 : |(farH H B).val - B.far| ≤ 4 * u * B.far + etaMin := h.2
  have f1 : 1 ≤ B.far := le_trans (by norm_num) hB.far_ge
  have tiny : etaMin ≤ u * B.far := by
    have a : (1 : ℝ) / 10 ^ 250 ≤ 1110 / 10 ^ 19 := by norm_num
    exact eta_small.trans (a.trans (u_lo.trans (le_mul_of_one_le_right u_nonneg f1)))
  have l := (abs_le.1 h2).1
  have g := (abs_le.1 h2).2
  constructor <;> linarith

lemma margin_spec (M : ArithModel) {H} (hH : HostOk H) {B} (hB : BoxOk B) :
    (margin M H B).IsFin ∧ 0 ≤ (margin M H B).val ∧ (margin M H B).val ≤ B.far * (1 / 10 ^ 12 + u / 10 ^ 9) := by
  have hu := u_nonneg
  have hu1 := u_hi
  obtain ⟨hf, lo, hi⟩ := farH_spec hH hB
  have t := litv M (x := 1 / 10 ^ 12) (by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)))
  have tr := rn_two M (x := 1 / 10 ^ 12) (by norm_num)
  rw [← t.2] at tr
  have f1 : 1 ≤ B.far := le_trans (by norm_num) hB.far_ge
  have f2 := hB.far_le
  have h1 : 1 / 2 ≤ (farH H B).val := by
    have a : (1 : ℝ) * (1 / 2) ≤ B.far * (1 - 5 * u) := mul_le_mul f1 (by linarith) (by norm_num) (by linarith)
    linarith
  have h3 : (farH H B).val ≤ 100000 := by
    have a : B.far * (1 + 5 * u) ≤ 85000 * (11 / 10) := mul_le_mul f2 (by linarith) (by linarith) (by norm_num)
    exact hi.trans (a.trans (by norm_num))
  have t0 : 1 / 10 ^ 13 ≤ (lit M (1 / 10 ^ 12)).val := by
    refine le_trans ?_ tr.1
    have a : (1 : ℝ) / 10 ^ 12 * (1 / 2) ≤ 1 / 10 ^ 12 * (1 - u) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact le_trans (by norm_num) a
  have t1 : (lit M (1 / 10 ^ 12)).val ≤ 1 := by
    refine tr.2.trans ?_
    have a : (1 : ℝ) / 10 ^ 12 * (1 + u) ≤ 1 / 10 ^ 12 * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact a.trans (by norm_num)
  have tp : 0 ≤ (lit M (1 / 10 ^ 12)).val := le_trans (by positivity) t0
  have plo : 1 / 10 ^ 13 * (1 / 2) ≤ (lit M (1 / 10 ^ 12)).val * (farH H B).val :=
    mul_le_mul t0 h1 (by norm_num) tp
  have phi : (lit M (1 / 10 ^ 12)).val * (farH H B).val ≤ 1 * 100000 := mul_le_mul t1 h3 (by linarith) zero_le_one
  have p0 : 0 ≤ (lit M (1 / 10 ^ 12)).val * (farH H B).val := mul_nonneg tp (by linarith)
  have q := litv M (x := (lit M (1 / 10 ^ 12)).val * (farH H B).val) (by
    rw [abs_of_nonneg p0]
    exact phi.trans (le_trans (by norm_num : (1 : ℝ) * 100000 ≤ 10 ^ 5) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have r := rn_two M (x := (lit M (1 / 10 ^ 12)).val * (farH H B).val) (le_trans (by norm_num) plo)
  have e : margin M H B = lit M ((lit M (1 / 10 ^ 12)).val * (farH H B).val) := mul_lit M t.1 hf
  rw [e]
  refine ⟨q.1, ?_, ?_⟩
  · rw [q.2]
    exact rn_nonneg M p0
  rw [q.2]
  have a : (lit M (1 / 10 ^ 12)).val * (farH H B).val ≤ (1 / 10 ^ 12 * (1 + u)) * (B.far * (1 + 5 * u)) :=
    mul_le_mul tr.2 hi (by linarith) (mul_nonneg (by positivity) (by linarith))
  have b : (1 + u) * (1 + 5 * u) * (1 + u) ≤ 1 + 1000 * u := by
    have uu : u * u ≤ u * (1 / 10 ^ 6) := mul_le_mul_of_nonneg_left (by linarith) hu
    have uuu : u * u * u ≤ u * u * 1 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hu hu)
    linarith [show (1 + u) * (1 + 5 * u) * (1 + u) = 1 + 7 * u + 11 * (u * u) + 5 * (u * u * u) by ring]
  have c : (1 / 10 ^ 12 * (1 + u)) * (B.far * (1 + 5 * u)) * (1 + u) ≤ B.far * (1 / 10 ^ 12 + u / 10 ^ 9) := by
    have d := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ B.far * (1 / 10 ^ 12) from
      mul_nonneg (far_nonneg B) (by positivity))
    linarith [show (1 / 10 ^ 12 * (1 + u)) * (B.far * (1 + 5 * u)) * (1 + u) =
        B.far * (1 / 10 ^ 12) * ((1 + u) * (1 + 5 * u) * (1 + u)) by ring,
      show B.far * (1 / 10 ^ 12) * (1 + 1000 * u) = B.far * (1 / 10 ^ 12 + u / 10 ^ 9) by ring]
  exact r.2.trans ((mul_le_mul_of_nonneg_right a (by linarith)).trans c)

/-! ### The tests at the two ends -/

/-- Lines 125-127. -/
def Extremal (M : ArithModel) (H : Host) (B : Box) (inner : Float64Val) (outer : Option Float64Val) (lo hi : Side)
    (t0 t1 : ℝ) : Prop :=
  (∀ s ∈ below B inner, ∀ e, e = t0 ∨ e = t1 → (M.sub_rn (edge M H s e) (margin M H B)).le (edge M H lo e)) ∧
  (∀ s ∈ above B outer, ∀ e, e = t0 ∨ e = t1 → (edge M H hi e).le (M.add_rn (edge M H s e) (margin M H B))) ∧
  (∀ e, e = t0 ∨ e = t1 → (M.sub_rn (edge M H lo e) (margin M H B)).le (edge M H hi e))

/-- An end angle of a kept piece. -/
def EndOk (e : ℝ) : Prop := (e = 0 ∨ 1 / 10 ^ 100 ≤ e) ∧ e < π / 2

lemma EndOk.nonneg {e} (h : EndOk e) : 0 ≤ e := by
  rcases h.1 with h | h
  · exact h.symm.le
  · exact le_trans (by positivity) h

/-- `edge_spec` below `π/2`. -/
lemma edge_end (M : ArithModel) {H} (hH : HostOk H) (s : Side) (hs : RadOk s.v) {e : ℝ} (he : EndOk e) :
    (edge M H s e = .posInf ∧ ((s.kind = .rho ∧ e = 0) ∨ (s.kind = .zed ∧ Real.cos e ≤ 2 / 10 ^ 15))) ∨
    ((edge M H s e).IsFin ∧ (1 - 7 * u) * sv s e ≤ (edge M H s e).val ∧
      (edge M H s e).val ≤ (1 + 7 * u) * sv s e ∧ 0 ≤ sv s e ∧ 0 ≤ (edge M H s e).val ∧
      (edge M H s e).val ≤ 10 ^ 250 ∧ (s.kind = .rho → 0 < e)) := by
  have h := edge_spec M hH s hs e he.1 (le_trans he.2.le (le_add_of_nonneg_right (by positivity)))
  rcases h with h | ⟨f, a, b, c, d, g, -⟩
  · exact Or.inl h
  rw [min_eq_left he.2.le] at a b c
  have u1 := u_hi
  exact Or.inr ⟨f, a, b, c, le_trans (mul_nonneg (by linarith) c) a, d, g⟩

/-- `edge + margin` of a finite side. -/
lemma add_held (M : ArithModel) {a m : Float64Val} (ha : a.IsFin) (hm : m.IsFin) (a0 : 0 ≤ a.val)
    (a1 : a.val ≤ 10 ^ 250) (m0 : 0 ≤ m.val) (m1 : m.val ≤ 1) :
    (M.add_rn a m).IsFin ∧ (M.add_rn a m).val ≤ (a.val + m.val) * (1 + u) + etaMin := by
  have big := big_add
  have q := litv M (x := a.val + m.val) (by
    rw [abs_of_nonneg (add_nonneg a0 m0)]
    exact (add_le_add a1 m1).trans big)
  rw [add_lit M ha hm]
  exact ⟨q.1, q.2 ▸ rn_hi M (add_nonneg a0 m0)⟩

lemma margin_le_one (M : ArithModel) {H} (hH : HostOk H) {B} (hB : BoxOk B) : (margin M H B).val ≤ 1 := by
  refine (margin_spec M hH hB).2.2.trans ?_
  have a : (1 : ℝ) / 10 ^ 12 + u / 10 ^ 9 ≤ 1 / 100000 := by
    have h : u / 10 ^ 9 ≤ (1112 / 10 ^ 19) / 10 ^ 9 := div_le_div_of_nonneg_right u_hi (by positivity)
    have h' : (1 : ℝ) / 10 ^ 12 + (1112 / 10 ^ 19) / 10 ^ 9 ≤ 1 / 100000 := by norm_num
    linarith
  have h := mul_le_mul hB.far_le a (add_nonneg (by positivity) (div_nonneg u_nonneg (by positivity)))
    (by norm_num : (0 : ℝ) ≤ 85000)
  exact h.trans (by norm_num)

lemma grow {x m : ℝ} (hx : 0 ≤ x) : (x * (1 + 7 * u) + m) * (1 + u) ≤ x * (1 + 9 * u) + m * (1 + u) := by
  have hu := u_nonneg
  have h : u * u ≤ u * (1 / 7) := mul_le_mul_of_nonneg_left (le_trans u_hi (by norm_num)) hu
  have h2 := mul_le_mul_of_nonneg_left h hx
  linarith [show (x * (1 + 7 * u) + m) * (1 + u) = x * (1 + 8 * u) + 7 * (x * (u * u)) + m * (1 + u) by ring,
    show x * (u * (1 / 7)) = x * u / 7 by ring, show x * (1 + 9 * u) = x * (1 + 8 * u) + x * u by ring]

/-- One of the two sides of the cell beyond the far corner is not farther than the corner. -/
lemma near_side {B : Box} (hB : BoxOk B) {e : ℝ} (he : EndOk e) :
    B.z1.val ≤ B.far * Real.cos e ∨ B.r1.val ≤ B.far * Real.sin e := by
  by_contra h
  rw [not_or, not_le, not_le] at h
  have pi0 := Real.pi_pos
  have c0 : 0 ≤ Real.cos e := Real.cos_nonneg_of_mem_Icc ⟨by linarith [he.nonneg], he.2.le⟩
  have s0 : 0 ≤ Real.sin e := Real.sin_nonneg_of_nonneg_of_le_pi he.nonneg (by linarith [he.2])
  have a := pow_lt_pow_left₀ h.1 (mul_nonneg (far_nonneg B) c0) two_ne_zero
  have b := pow_lt_pow_left₀ h.2 (mul_nonneg (far_nonneg B) s0) two_ne_zero
  have e1 : (B.far * Real.cos e) ^ 2 + (B.far * Real.sin e) ^ 2 = B.far ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  rw [far_sq B] at e1
  linarith

/-- The test of line 126 at one end. -/
lemma above_test (M : ArithModel) {H} (hH : HostOk H) {B} (hB : BoxOk B) {outer}
    (hout : ∀ o, outer = some o → RadOk o) {hi : Side} (hhi : hi ∈ above B outer) {e : ℝ} (he : EndOk e)
    (t : ∀ s ∈ above B outer, (edge M H hi e).le (M.add_rn (edge M H s e) (margin M H B))) :
    (edge M H hi e).IsFin ∧ sv hi e ≤ B.far * (1 + 103 / 10 ^ 14) ∧
      ∀ s ∈ above B outer, (s.kind = .rho → 0 < e) → sv hi e ≤ sv s e + B.far * (1 / 10 ^ 12 + 17 * u) := by
  have hu := u_nonneg
  have hu1 := u_hi
  have pi0 := Real.pi_pos
  have e0 := he.nonneg
  have c0 : 0 < Real.cos e := Real.cos_pos_of_mem_Ioo ⟨by linarith, he.2⟩
  have f1 : 1 ≤ B.far := le_trans (by norm_num) hB.far_ge
  have f0 := far_nonneg B
  obtain ⟨mf, m0, m1⟩ := margin_spec M hH hB
  have m2 := margin_le_one M hH hB
  have tiny : etaMin ≤ u * B.far / 10 ^ 9 := by
    have a : (1 : ℝ) / 10 ^ 250 ≤ (1110 / 10 ^ 19) / 10 ^ 9 := by norm_num
    exact eta_small.trans (a.trans (div_le_div_of_nonneg_right
      (u_lo.trans (le_mul_of_one_le_right hu f1)) (by positivity)))
  have uf : u * B.far ≤ (1112 / 10 ^ 19) * B.far := mul_le_mul_of_nonneg_right hu1 f0
  have uf0 : 0 ≤ u * B.far := mul_nonneg hu f0
  have m3 : (margin M H B).val * (1 + u) ≤ B.far * (1 / 10 ^ 12 + u / 10 ^ 8) := by
    have a := mul_le_mul_of_nonneg_right m1 (show (0 : ℝ) ≤ 1 + u by linarith)
    refine a.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ f0
    have b : u * u ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (by linarith) hu
    linarith [show (1 / 10 ^ 12 + u / 10 ^ 9) * (1 + u) =
      1 / 10 ^ 12 + u / 10 ^ 12 + u / 10 ^ 9 + (u * u) / 10 ^ 9 by ring]
  -- a side that is not farther than the far corner
  obtain ⟨s', hs', sf, sb⟩ : ∃ s' ∈ above B outer, (edge M H s' e).IsFin ∧ sv s' e ≤ B.far := by
    rcases near_side hB he with h | h
    · have mem : (⟨.zed, B.z1⟩ : Side) ∈ above B outer := mem_above.2 (Or.inr (Or.inr rfl))
      refine ⟨_, mem, ?_, ?_⟩
      · rcases edge_end M hH _ (above_ok hB hout mem) he with ⟨-, k | ⟨-, k⟩⟩ | k
        · exact absurd k.1 (by simp)
        · exfalso
          have a := mul_le_mul hB.far_le k c0.le (by norm_num : (0 : ℝ) ≤ 85000)
          have b : (85000 : ℝ) * (2 / 10 ^ 15) < 6 / 5 := by norm_num
          linarith [hB.z1_ge]
        · exact k.1
      · show B.z1.val / Real.cos e ≤ B.far
        rw [div_le_iff₀ c0]
        exact h
    · have mem : (⟨.rho, B.r1⟩ : Side) ∈ above B outer := mem_above.2 (Or.inr (Or.inl rfl))
      have s0 : 0 < Real.sin e := by
        have a : 0 < B.far * Real.sin e := lt_of_lt_of_le (by linarith [hB.r1_ge]) h
        exact pos_of_mul_pos_right a f0
      have en : e ≠ 0 := by
        intro k
        rw [k, Real.sin_zero] at s0
        exact lt_irrefl _ s0
      refine ⟨_, mem, ?_, ?_⟩
      · rcases edge_end M hH _ (above_ok hB hout mem) he with ⟨-, k | ⟨k, -⟩⟩ | k
        · exact absurd k.2 en
        · exact absurd k (by simp)
        · exact k.1
      · show B.r1.val / Real.sin e ≤ B.far
        rw [div_le_iff₀ s0]
        exact h
  -- the chosen side is finite and not much farther than that
  have step : ∀ s ∈ above B outer, (edge M H s e).IsFin → 0 ≤ sv s e →
      (edge M H hi e).IsFin ∧ (1 - 7 * u) * sv hi e ≤
        sv s e * (1 + 9 * u) + (margin M H B).val * (1 + u) + etaMin := by
    intro s hs hf s0
    rcases edge_end M hH s (above_ok hB hout hs) he with ⟨k, -⟩ | ⟨-, -, vb, -, v0, v1, -⟩
    · rw [k] at hf
      exact hf.elim
    have ad := add_held M hf mf v0 v1 m0 m2
    have th := t s hs
    rcases edge_end M hH hi (above_ok hB hout hhi) he with ⟨k, -⟩ | ⟨hf', va, -, -, -, -, -⟩
    · rw [k] at th
      exact absurd th (not_posInf_le ad.1)
    refine ⟨hf', ?_⟩
    have th' := (le_fin hf' ad.1).1 th
    have a : (edge M H s e).val + (margin M H B).val ≤ sv s e * (1 + 7 * u) + (margin M H B).val :=
      add_le_add (by linarith) le_rfl
    have b := mul_le_mul_of_nonneg_right a (show (0 : ℝ) ≤ 1 + u by linarith)
    have c := grow (m := (margin M H B).val) s0
    linarith [ad.2]
  have s'0 : 0 ≤ sv s' e := by
    rcases edge_end M hH s' (above_ok hB hout hs') he with ⟨k, -⟩ | ⟨-, -, -, k, -⟩
    · rw [k] at sf
      exact sf.elim
    · exact k
  obtain ⟨hf, h1⟩ := step s' hs' sf s'0
  have hib : sv hi e ≤ B.far * (1 + 103 / 10 ^ 14) := by
    have a : sv s' e * (1 + 9 * u) ≤ B.far * (1 + 9 * u) := mul_le_mul_of_nonneg_right sb (by linarith)
    have b : (1 - 7 * u) * sv hi e ≤ (1 - 7 * u) * (B.far * (1 + 103 / 10 ^ 14)) := by
      linarith [show (1 - 7 * u) * (B.far * (1 + 103 / 10 ^ 14)) =
        B.far + 103 / 10 ^ 14 * B.far - 7 * (u * B.far) - 721 / 10 ^ 14 * (u * B.far) by ring]
    exact le_of_mul_le_mul_left b (by linarith)
  refine ⟨hf, hib, fun s hs hr => ?_⟩
  have E0 : 0 ≤ B.far * (1 / 10 ^ 12 + 17 * u) := mul_nonneg f0 (add_nonneg (by positivity) (by linarith))
  by_cases hc : sv hi e ≤ sv s e
  · linarith
  have hc' : sv s e < sv hi e := lt_of_not_ge hc
  have s101 : sv s e ≤ B.far * (101 / 100) := by
    have a : B.far * (1 + 103 / 10 ^ 14) ≤ B.far * (101 / 100) := mul_le_mul_of_nonneg_left (by norm_num) f0
    linarith
  have h101 : sv hi e ≤ B.far * (101 / 100) := by
    have a : B.far * (1 + 103 / 10 ^ 14) ≤ B.far * (101 / 100) := mul_le_mul_of_nonneg_left (by norm_num) f0
    linarith
  rcases edge_end M hH s (above_ok hB hout hs) he with ⟨-, ⟨k, k0⟩ | ⟨k, kc⟩⟩ | ⟨sf2, -, -, s0, -⟩
  · exact absurd (hr k) (by rw [k0]; exact lt_irrefl _)
  · exfalso
    have es : s = ⟨.zed, B.z1⟩ := by
      rcases mem_above.1 hs with ⟨o, -, rfl⟩ | rfl | rfl
      · cases k
      · cases k
      · rfl
    have a : (1 : ℝ) * 100000 < sv s e := by
      rw [es]
      show 1 * 100000 < B.z1.val / Real.cos e
      rw [lt_div_iff₀ c0]
      have b : (1 : ℝ) * 100000 * Real.cos e ≤ 1 * 100000 * (2 / 10 ^ 15) :=
        mul_le_mul_of_nonneg_left kc (by norm_num)
      have c : (1 : ℝ) * 100000 * (2 / 10 ^ 15) < 6 / 5 := by norm_num
      linarith [hB.z1_ge]
    have d : B.far * (101 / 100) ≤ 85000 * (101 / 100) := mul_le_mul_of_nonneg_right hB.far_le (by norm_num)
    have d2 : (85000 : ℝ) * (101 / 100) < 1 * 100000 := by norm_num
    linarith
  obtain ⟨-, h2⟩ := step s hs sf2 s0
  have a : u * sv s e ≤ u * (B.far * (101 / 100)) := mul_le_mul_of_nonneg_left s101 hu
  have b : u * sv hi e ≤ u * (B.far * (101 / 100)) := mul_le_mul_of_nonneg_left h101 hu
  linarith

/-- The tests of lines 125 and 127 at one end. -/
lemma ge_test (M : ArithModel) {H} (hH : HostOk H) {B} (hB : BoxOk B) {a b : Side} (ha : RadOk a.v) {e : ℝ}
    (he : EndOk e) (bf : (edge M H b e).IsFin) (bb : (edge M H b e).val ≤ (1 + 7 * u) * sv b e)
    (b0 : 0 ≤ sv b e) (b1 : sv b e ≤ B.far * (102 / 100))
    (t : (M.sub_rn (edge M H a e) (margin M H B)).le (edge M H b e)) :
    (edge M H a e).IsFin ∧ sv a e ≤ sv b e + B.far * (1 / 10 ^ 12 + 17 * u) := by
  have hu := u_nonneg
  have hu1 := u_hi
  have f1 : 1 ≤ B.far := le_trans (by norm_num) hB.far_ge
  have f0 := far_nonneg B
  obtain ⟨mf, m0, m1⟩ := margin_spec M hH hB
  have m2 := margin_le_one M hH hB
  have tiny : etaMin ≤ u * B.far / 10 ^ 9 := by
    have c : (1 : ℝ) / 10 ^ 250 ≤ (1110 / 10 ^ 19) / 10 ^ 9 := by norm_num
    exact eta_small.trans (c.trans (div_le_div_of_nonneg_right
      (u_lo.trans (le_mul_of_one_le_right hu f1)) (by positivity)))
  have uf : u * B.far ≤ (1112 / 10 ^ 19) * B.far := mul_le_mul_of_nonneg_right hu1 f0
  have uf0 : 0 ≤ u * B.far := mul_nonneg hu f0
  have m3 : (margin M H B).val * (1 + u) ≤ B.far * (1 / 10 ^ 12 + u / 10 ^ 8) := by
    have c := mul_le_mul_of_nonneg_right m1 (show (0 : ℝ) ≤ 1 + u by linarith)
    refine c.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ f0
    have d : u * u ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (by linarith) hu
    linarith [show (1 / 10 ^ 12 + u / 10 ^ 9) * (1 + u) =
      1 / 10 ^ 12 + u / 10 ^ 12 + u / 10 ^ 9 + (u * u) / 10 ^ 9 by ring]
  have E0 : 0 ≤ B.far * (1 / 10 ^ 12 + 17 * u) := mul_nonneg f0 (add_nonneg (by positivity) (by linarith))
  rcases edge_end M hH a ha he with ⟨k, -⟩ | ⟨af, av, -, a0, v0, v1, -⟩
  · rw [k, sub_posInf_left M mf] at t
    exact absurd t (not_posInf_le bf)
  refine ⟨af, ?_⟩
  have big := big_add
  have q := litv M (x := (edge M H a e).val - (margin M H B).val) (by
    refine le_trans (abs_sub _ _) ?_
    rw [abs_of_nonneg v0, abs_of_nonneg m0]
    exact (add_le_add v1 m2).trans big)
  rw [sub_lit M af mf] at t
  have t' := (le_fin q.1 bf).1 t
  rw [q.2] at t'
  have r := (abs_le.1 (rn_near M ((edge M H a e).val - (margin M H B).val))).1
  have ab : |(edge M H a e).val - (margin M H B).val| ≤ (edge M H a e).val + (margin M H B).val := by
    refine le_trans (abs_sub _ _) ?_
    rw [abs_of_nonneg v0, abs_of_nonneg m0]
  have r2 := mul_le_mul_of_nonneg_left ab hu
  have key : (1 - 8 * u) * sv a e ≤ sv b e * (1 + 7 * u) + (margin M H B).val * (1 + u) + etaMin := by
    have c : (1 - u) * ((1 - 7 * u) * sv a e) ≤ (1 - u) * (edge M H a e).val :=
      mul_le_mul_of_nonneg_left av (by linarith)
    have d : (1 - 8 * u) * sv a e ≤ (1 - u) * ((1 - 7 * u) * sv a e) := by
      have g := mul_nonneg (mul_nonneg hu hu) a0
      linarith [show (1 - u) * ((1 - 7 * u) * sv a e) = (1 - 8 * u) * sv a e + 7 * (u * u * sv a e) by ring]
    linarith
  by_cases hc : sv a e ≤ sv b e
  · linarith
  have a103 : sv a e ≤ B.far * (103 / 100) := by
    have c : sv b e * (1 + 7 * u) ≤ B.far * (102 / 100) * (1 + 7 * u) := mul_le_mul_of_nonneg_right b1 (by linarith)
    have d : (1 - 8 * u) * sv a e ≤ (1 - 8 * u) * (B.far * (103 / 100)) := by
      linarith [show (1 - 8 * u) * (B.far * (103 / 100)) = 103 / 100 * B.far - 824 / 100 * (u * B.far) by ring,
        show B.far * (102 / 100) * (1 + 7 * u) = 102 / 100 * B.far + 714 / 100 * (u * B.far) by ring]
    exact le_of_mul_le_mul_left d (by linarith)
  have c : u * sv a e ≤ u * (B.far * (103 / 100)) := mul_le_mul_of_nonneg_left a103 hu
  have d : u * sv b e ≤ u * (B.far * (102 / 100)) := mul_le_mul_of_nonneg_left b1 hu
  linarith

end defect.projected.Pieces
