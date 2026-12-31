import Audit.defect.ProjectedPiecesTests

/-!
# `defect/projected.py`, `ring_pieces`: a kept piece, and the program for one interval

Page: `projected.md`, `ring_pieces`. `kept` is conclusion 2. `interval_step` is lines 108-130 for one pair of
neighbouring marks, in the order of the program.

`max(below, key=..)` and `min(above, key=..)` are modelled as **any** side of the list. So nothing here rests on the
choice at the middle: only on the tests. This covers the program. A raised error is "no result".

Outside Lean: the loops over the polar cells and the cells; the set of marks and its sorting (its use stands in
`ProjectedPiecesArea.lean`); the indices of a row.
-/

open NSOrbit NSOrbit.KitFloat Common Real

namespace defect.projected.Pieces

/-! ### The angles of the corners -/

lemma angle_held {H} (hH : HostOk H) {a b : ℝ} (h : 1 / 10 ^ 20 ≤ angle a b) :
    angle a b * (1 - 5 * u) ≤ (H.atan2 a b).val ∧ (H.atan2 a b).val ≤ angle a b * (1 + 5 * u) := by
  have p : 0 ≤ angle a b := le_trans (by positivity) h
  have e := (hH.atan2 a b).2
  rw [abs_of_nonneg p] at e
  have tiny : etaMin ≤ u * angle a b := by
    have c : (1 : ℝ) / 10 ^ 250 ≤ (1110 / 10 ^ 19) * (1 / 10 ^ 20) := by norm_num
    exact eta_small.trans (c.trans (mul_le_mul u_lo h (by positivity) u_nonneg))
  have l := (abs_le.1 e).1
  have g := (abs_le.1 e).2
  constructor <;> linarith

/-- The first angle of a cell with `ρ₀ > 0` is not tiny. -/
lemma first_big {B} (hB : BoxOk B) (r : 0 < B.r0.val) : 1 / 10 ^ 20 ≤ angle B.r0.val B.z1.val := by
  have r12 : 1 / 10 ^ 12 ≤ B.r0.val := by
    rcases hB.r0.2.1 with h | h
    · rw [h] at r
      exact absurd r (lt_irrefl _)
    · exact h
  have z0 : 0 ≤ B.z1.val := le_trans (by norm_num) hB.z1_ge
  obtain ⟨a0, -, s, -⟩ := angle_facts r.le z0 (Or.inl r)
  have h := Real.sin_le a0
  rw [s] at h
  refine le_trans ?_ h
  have d0 : 0 < Real.sqrt (B.r0.val ^ 2 + B.z1.val ^ 2) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos r 2) (sq_nonneg _))
  have d1 : Real.sqrt (B.r0.val ^ 2 + B.z1.val ^ 2) ≤ 85000 := by
    refine le_trans (Real.sqrt_le_sqrt (add_le_add ?_ le_rfl)) hB.far_le
    exact pow_le_pow_left₀ r.le (le_trans (le_add_of_nonneg_right (by norm_num)) hB.wr) 2
  exact le_trans (by norm_num : (1 : ℝ) / 10 ^ 20 ≤ 1 / 10 ^ 12 / 85000) (div_le_div₀ r.le r12 d0 d1)

lemma first_pos {H} (hH : HostOk H) {B} (hB : BoxOk B) (r : 0 < B.r0.val) :
    0 < (H.atan2 B.r0.val B.z1.val).val := by
  have h := first_big hB r
  refine lt_of_lt_of_le (mul_pos (lt_of_lt_of_le (by positivity) h) ?_) (angle_held hH h).1
  have := u_hi
  linarith

/-- (*) of the page: the corners `(ρ₀, z₁)` and `(ρ₁, z₀)` are clearly nearer than the far corner. -/
lemma corner_near {B} (hB : BoxOk B) {p q : ℝ} (h : p ^ 2 + q ^ 2 + 36 / 25 ≤ B.far ^ 2) :
    Real.sqrt (p ^ 2 + q ^ 2) ≤ B.far * (1 - 9 / 10 ^ 11) := by
  have f0 := far_nonneg B
  rw [Real.sqrt_le_left (mul_nonneg f0 (by norm_num))]
  have a := hB.far_sq_le
  have e : (B.far * (1 - 9 / 10 ^ 11)) ^ 2 = B.far ^ 2 * (1 - 9 / 10 ^ 11) ^ 2 := by ring
  rw [e]
  have b : (1 : ℝ) - 18 / 10 ^ 11 ≤ (1 - 9 / 10 ^ 11) ^ 2 := by norm_num
  have c := mul_le_mul_of_nonneg_left b (sq_nonneg B.far)
  have d : B.far ^ 2 * (18 / 10 ^ 11) ≤ 7200000000 * (18 / 10 ^ 11) := mul_le_mul_of_nonneg_right a (by positivity)
  have d' : (7200000000 : ℝ) * (18 / 10 ^ 11) ≤ 36 / 25 := by norm_num
  linarith

lemma corner_r {B} (hB : BoxOk B) : Real.sqrt (B.r0.val ^ 2 + B.z1.val ^ 2) ≤ B.far * (1 - 9 / 10 ^ 11) := by
  refine corner_near hB ?_
  rw [far_sq]
  have a := mul_le_mul (show (6 : ℝ) / 5 ≤ B.r1.val - B.r0.val by linarith [hB.wr])
    (show (6 : ℝ) / 5 ≤ B.r1.val + B.r0.val by linarith [hB.wr, hB.r0.nonneg]) (by norm_num)
    (show (0 : ℝ) ≤ B.r1.val - B.r0.val by linarith [hB.wr])
  linarith [show (B.r1.val - B.r0.val) * (B.r1.val + B.r0.val) = B.r1.val ^ 2 - B.r0.val ^ 2 by ring,
    show (6 : ℝ) / 5 * (6 / 5) = 36 / 25 by norm_num]

lemma corner_z {B} (hB : BoxOk B) : Real.sqrt (B.r1.val ^ 2 + B.z0.val ^ 2) ≤ B.far * (1 - 9 / 10 ^ 11) := by
  refine corner_near hB ?_
  rw [far_sq]
  have a := mul_le_mul (show (6 : ℝ) / 5 ≤ B.z1.val - B.z0.val by linarith [hB.wz])
    (show (6 : ℝ) / 5 ≤ B.z1.val + B.z0.val by linarith [hB.wz, hB.z0.nonneg]) (by norm_num)
    (show (0 : ℝ) ≤ B.z1.val - B.z0.val by linarith [hB.wz])
  linarith [show (B.z1.val - B.z0.val) * (B.z1.val + B.z0.val) = B.z1.val ^ 2 - B.z0.val ^ 2 by ring,
    show (6 : ℝ) / 5 * (6 / 5) = 36 / 25 by norm_num]

/-- A lower side of kind 1 at an angle past the first angle of the cell. -/
lemma rho_low {H} (hH : HostOk H) {B} (hB : BoxOk B) (r : 0 < B.r0.val) {θ : ℝ}
    (h : (H.atan2 B.r0.val B.z1.val).val ≤ θ) (hθ : θ ≤ π / 2) : B.r0.val / Real.sin θ ≤ B.far := by
  have hu := u_nonneg
  have hu1 := u_hi
  have big := first_big hB r
  have z0 : 0 ≤ B.z1.val := le_trans (by norm_num) hB.z1_ge
  obtain ⟨a0, a1, s, -⟩ := angle_facts r.le z0 (Or.inl r)
  have lo := (angle_held hH big).1
  have cn := corner_r hB
  have d0 : 0 < Real.sqrt (B.r0.val ^ 2 + B.z1.val ^ 2) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos r 2) (sq_nonneg _))
  generalize angle B.r0.val B.z1.val = α at big a0 a1 s lo
  have α0 : 0 < α := lt_of_lt_of_le (by positivity) big
  have y0 : 0 ≤ α * (1 - 5 * u) := mul_nonneg a0 (by linarith)
  have y1 : α * (1 - 5 * u) ≤ α := mul_le_of_le_one_right a0 (by linarith)
  have m : Real.sin (α * (1 - 5 * u)) ≤ Real.sin θ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ (lo.trans h)
  have l : Real.sin α - Real.sin (α * (1 - 5 * u)) ≤ α * (5 * u) := by
    have k := Real.lipschitzWith_sin.dist_le_mul α (α * (1 - 5 * u))
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at k
    have e : α - α * (1 - 5 * u) = α * (5 * u) := by ring
    rw [e, abs_of_nonneg (mul_nonneg a0 (by linarith))] at k
    exact (le_abs_self _).trans k
  have sa : α ≤ 8 / 5 * Real.sin α := by
    have k := Real.mul_le_sin a0 a1
    have k2 : (5 : ℝ) / 8 ≤ 2 / π := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_d2]
    have k3 := mul_le_mul_of_nonneg_right k2 a0
    linarith
  have sp : 0 < Real.sin α := by linarith
  have sθ : Real.sin α * (1 - 8 * u) ≤ Real.sin θ := by
    have k := mul_le_mul_of_nonneg_right sa (show (0 : ℝ) ≤ 5 * u by linarith)
    linarith
  have s0 : 0 < Real.sin θ := lt_of_lt_of_le (mul_pos sp (by linarith)) sθ
  have er : B.r0.val = Real.sin α * Real.sqrt (B.r0.val ^ 2 + B.z1.val ^ 2) := by
    rw [s, div_mul_cancel₀ _ d0.ne']
  rw [div_le_iff₀ s0]
  generalize Real.sqrt (B.r0.val ^ 2 + B.z1.val ^ 2) = d at er cn d0
  have f0 := far_nonneg B
  have k : d ≤ B.far * (1 - 8 * u) :=
    cn.trans (mul_le_mul_of_nonneg_left (by
      have : 8 * u ≤ 9 / 10 ^ 11 := le_trans (by linarith) (by norm_num : (8 : ℝ) * (1112 / 10 ^ 19) ≤ 9 / 10 ^ 11)
      linarith) f0)
  rw [er]
  calc Real.sin α * d ≤ Real.sin α * (B.far * (1 - 8 * u)) := mul_le_mul_of_nonneg_left k sp.le
    _ = B.far * (Real.sin α * (1 - 8 * u)) := by ring
    _ ≤ B.far * Real.sin θ := mul_le_mul_of_nonneg_left sθ f0

/-- A lower side of kind 2 at an angle before the last angle of the cell. Past the exact angle the bound of
`tan`, the number `T₁` of a used piece, is needed. -/
lemma zed_low {H} (hH : HostOk H) {B} (hB : BoxOk B) (z : 0 < B.z0.val) {θ : ℝ}
    (h : θ ≤ (H.atan2 B.r1.val B.z0.val).val) (hθ0 : 0 ≤ θ) (hθ : θ < π / 2)
    (ht : angle B.r1.val B.z0.val < θ → Real.tan θ ≤ 4000) : B.z0.val / Real.cos θ ≤ B.far := by
  have hu := u_nonneg
  have hu1 := u_hi
  have r0 : 0 < B.r1.val := lt_of_lt_of_le (by norm_num) hB.r1_ge
  have z12 : 1 / 10 ^ 12 ≤ B.z0.val := by
    rcases hB.z0.2.1 with k | k
    · rw [k] at z
      exact absurd z (lt_irrefl _)
    · exact k
  obtain ⟨a0, a1, s, c⟩ := angle_facts r0.le z.le (Or.inl r0)
  have big : 1 / 10 ^ 20 ≤ angle B.r1.val B.z0.val := by
    have k := Real.sin_le a0
    rw [s] at k
    refine le_trans ?_ k
    have d0 : 0 < Real.sqrt (B.r1.val ^ 2 + B.z0.val ^ 2) :=
      Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos r0 2) (sq_nonneg _))
    have d1 : Real.sqrt (B.r1.val ^ 2 + B.z0.val ^ 2) ≤ 85000 := by
      refine le_trans (Real.sqrt_le_sqrt (add_le_add le_rfl ?_)) hB.far_le
      exact pow_le_pow_left₀ z.le (le_trans (le_add_of_nonneg_right (by norm_num)) hB.wz) 2
    exact le_trans (by norm_num : (1 : ℝ) / 10 ^ 20 ≤ (6 / 5) / 85000) (div_le_div₀ r0.le hB.r1_ge d0 d1)
  have hi := (angle_held hH big).2
  have cn := corner_z hB
  have d0 : 0 < Real.sqrt (B.r1.val ^ 2 + B.z0.val ^ 2) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos r0 2) (sq_nonneg _))
  generalize angle B.r1.val B.z0.val = α at a0 a1 s c hi ht
  generalize Real.sqrt (B.r1.val ^ 2 + B.z0.val ^ 2) = d at cn d0 c
  have f0 := far_nonneg B
  have cθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  have key : Real.cos α ≤ Real.cos θ * (1 + 40000 * u) := by
    have c0 : 0 ≤ Real.cos θ * (40000 * u) := mul_nonneg cθ.le (by linarith)
    by_cases hc : θ ≤ α
    · have k : Real.cos α ≤ Real.cos θ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hc
      linarith
    have hc' : α < θ := lt_of_not_ge hc
    have t4 := ht hc'
    have dl0 : 0 ≤ θ - α := by linarith
    have dl1 : θ - α ≤ 8 * u := by
      have k : α * (5 * u) ≤ 8 / 5 * (5 * u) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (by linarith)
      linarith
    have s0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
    have e : Real.cos α = Real.cos θ * Real.cos (θ - α) + Real.sin θ * Real.sin (θ - α) := by
      rw [← Real.cos_sub]
      congr 1
      ring
    have k1 : Real.cos θ * Real.cos (θ - α) ≤ Real.cos θ := mul_le_of_le_one_right cθ.le (Real.cos_le_one _)
    have k2 : Real.sin θ * Real.sin (θ - α) ≤ Real.sin θ * (8 * u) :=
      mul_le_mul_of_nonneg_left ((Real.sin_le dl0).trans dl1) s0
    have k3 : Real.sin θ ≤ Real.cos θ * 4000 := by
      rw [Real.tan_eq_sin_div_cos, div_le_iff₀ cθ] at t4
      linarith
    have k4 := mul_le_mul_of_nonneg_right k3 (show (0 : ℝ) ≤ 8 * u by linarith)
    linarith
  rw [div_le_iff₀ cθ]
  have er : B.z0.val = Real.cos α * d := by rw [c, div_mul_cancel₀ _ d0.ne']
  have cα : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], a1⟩
  have fac : (1 - 9 / 10 ^ 11) * (1 + 40000 * u) ≤ 1 := by
    have k : 40000 * u ≤ 5 / 10 ^ 12 :=
      le_trans (mul_le_mul_of_nonneg_left hu1 (by norm_num)) (by norm_num)
    have k' : (1 - 9 / 10 ^ 11) * (1 + 5 / 10 ^ 12) ≤ (1 : ℝ) := by norm_num
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) k'
  rw [er]
  calc Real.cos α * d ≤ (Real.cos θ * (1 + 40000 * u)) * (B.far * (1 - 9 / 10 ^ 11)) :=
        mul_le_mul key cn d0.le (mul_nonneg cθ.le (by linarith))
    _ = B.far * Real.cos θ * ((1 - 9 / 10 ^ 11) * (1 + 40000 * u)) := by ring
    _ ≤ B.far * Real.cos θ := mul_le_of_le_one_right (mul_nonneg f0 cθ.le) fac

/-! ### Conclusion 2: a kept piece -/

/-- The kept piece, side by side: at each angle of it the chosen sides are the largest lower and the smallest upper
side up to `E = far (1e-12 + 17u)`, and neither is past the far corner. -/
theorem kept (M : ArithModel) {H} (hH : HostOk H) {B} (hB : BoxOk B) {inner} (hin : RadOk inner)
    {outer} (hout : ∀ o, outer = some o → RadOk o) {lo hi : Side} (hlo : lo ∈ below B inner)
    (hhi : hi ∈ above B outer) {t0 t1 : ℝ} (h0 : EndOk t0) (h1 : EndOk t1) (wide : t0 ≤ t1)
    (first : (H.atan2 B.r0.val B.z1.val).val ≤ t0) (last : t1 ≤ (H.atan2 B.r1.val B.z0.val).val)
    (hinner : inner.val ≤ B.far * (1 + 101 / 10 ^ 14))
    (hT : lo.kind = .zed → Real.tan t1 ≤ 4000)
    (ht : Extremal M H B inner outer lo hi t0 t1) {θ : ℝ} (θ0 : t0 ≤ θ) (θ1 : θ ≤ t1) :
    (∀ s ∈ below B inner, sv s θ ≤ sv lo θ + B.far * (1 / 10 ^ 12 + 17 * u)) ∧
    (∀ s ∈ above B outer, (s.kind = .rho → 0 < θ) → sv hi θ ≤ sv s θ + B.far * (1 / 10 ^ 12 + 17 * u)) ∧
    sv lo θ ≤ sv hi θ + B.far * (1 / 10 ^ 12 + 17 * u) ∧
    sv lo θ ≤ B.far * (1 + 11 / 10 ^ 13) ∧ sv hi θ ≤ B.far * (1 + 11 / 10 ^ 13) ∧ 0 ≤ sv lo θ ∧ 0 ≤ sv hi θ := by
  have hu := u_nonneg
  have hu1 := u_hi
  have pi0 := Real.pi_pos
  have f0 := far_nonneg B
  have lok := below_ok hB hin hlo
  have hok := above_ok hB hout hhi
  have t00 := h0.nonneg
  have rpos : 0 < B.r0.val → 0 < t0 := fun r => lt_of_lt_of_le (first_pos hH hB r) first
  have brho : ∀ s ∈ below B inner, s.kind = .rho → 0 < B.r0.val := by
    intro s hs k
    rcases mem_below.1 hs with rfl | ⟨r, rfl⟩ | ⟨-, rfl⟩
    · cases k
    · exact r
    · cases k
  -- the lower side is not past the far corner
  have lofar : ∀ θ, t0 ≤ θ → θ ≤ t1 → sv lo θ ≤ B.far * (1 + 101 / 10 ^ 14) ∧ 0 ≤ sv lo θ := by
    intro θ a b
    have hθ : θ < π / 2 := lt_of_le_of_lt b h1.2
    have θnn : 0 ≤ θ := t00.trans a
    have cθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
    have sθ : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi θnn (by linarith)
    have up : B.far ≤ B.far * (1 + 101 / 10 ^ 14) := le_mul_of_one_le_right f0 (by norm_num)
    rcases mem_below.1 hlo with e | ⟨r, e⟩ | ⟨z, e⟩
    · rw [e]
      exact ⟨hinner, hin.nonneg⟩
    · rw [e]
      exact ⟨(rho_low hH hB r (first.trans a) hθ.le).trans up, div_nonneg r.le sθ⟩
    · have zk : lo.kind = .zed := by rw [e]
      rw [e]
      refine ⟨?_, div_nonneg z.le cθ.le⟩
      have c1 : 0 < Real.cos t1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [h1.nonneg], h1.2⟩
      have zl := zed_low hH hB z last h1.nonneg h1.2 (fun _ => hT zk)
      have mono : Real.cos t1 ≤ Real.cos θ := Real.cos_le_cos_of_nonneg_of_le_pi θnn (by linarith [h1.2]) b
      exact ((div_le_div_of_nonneg_left z.le c1 mono).trans zl).trans up
  have lofar2 : ∀ θ, t0 ≤ θ → θ ≤ t1 → sv lo θ ≤ B.far * (102 / 100) := fun θ a b =>
    (lofar θ a b).1.trans (mul_le_mul_of_nonneg_left (by norm_num) f0)
  -- the two ends
  have ends : ∀ e, e = t0 ∨ e = t1 → EndOk e ∧ (edge M H hi e).IsFin ∧ (edge M H lo e).IsFin ∧
      sv hi e ≤ B.far * (1 + 103 / 10 ^ 14) ∧
      (∀ s ∈ above B outer, (s.kind = .rho → 0 < e) → sv hi e ≤ sv s e + B.far * (1 / 10 ^ 12 + 17 * u)) ∧
      sv lo e ≤ sv hi e + B.far * (1 / 10 ^ 12 + 17 * u) ∧
      (∀ s ∈ below B inner, sv s e ≤ sv lo e + B.far * (1 / 10 ^ 12 + 17 * u)) := by
    intro e he
    have ok : EndOk e := by
      rcases he with rfl | rfl
      exacts [h0, h1]
    have mid : t0 ≤ e ∧ e ≤ t1 := by
      rcases he with rfl | rfl
      exacts [⟨le_rfl, wide⟩, ⟨wide, le_rfl⟩]
    obtain ⟨hf, hfar, hs⟩ := above_test M hH hB hout hhi ok (fun s s_in => ht.2.1 s s_in e he)
    rcases edge_end M hH hi hok ok with ⟨k, -⟩ | ⟨-, -, hv, h00, -⟩
    · rw [k] at hf
      exact hf.elim
    have h102 : sv hi e ≤ B.far * (102 / 100) := hfar.trans (mul_le_mul_of_nonneg_left (by norm_num) f0)
    have c := ge_test M hH hB lok ok hf hv h00 h102 (ht.2.2 e he)
    rcases edge_end M hH lo lok ok with ⟨k, -⟩ | ⟨-, -, lv, l00, -⟩
    · rw [k] at c
      exact c.1.elim
    refine ⟨ok, hf, c.1, hfar, hs, c.2, fun s s_in => ?_⟩
    exact (ge_test M hH hB (below_ok hB hin s_in) ok c.1 lv l00 (lofar2 e mid.1 mid.2) (ht.1 s s_in e he)).2
  obtain ⟨-, hf0, -, far0, ab0, c0, be0⟩ := ends t0 (Or.inl rfl)
  obtain ⟨-, -, -, far1, ab1, c1, be1⟩ := ends t1 (Or.inr rfl)
  have hrho : hi.kind = .rho → 0 < t0 := by
    intro k
    rcases edge_end M hH hi hok h0 with ⟨e, -⟩ | ⟨-, -, -, -, -, -, p⟩
    · rw [e] at hf0
      exact hf0.elim
    · exact p k
  have lrho : lo.kind = .rho → 0 < t0 := fun k => rpos (brho lo hlo k)
  have θfar := lofar θ θ0 θ1
  have hθ : θ < π / 2 := lt_of_le_of_lt θ1 h1.2
  have θnn : 0 ≤ θ := t00.trans θ0
  have cθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  have c1p : 0 < Real.cos t1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [h1.nonneg], h1.2⟩
  have cmono : Real.cos t1 ≤ Real.cos θ := Real.cos_le_cos_of_nonneg_of_le_pi θnn (by linarith [h1.2]) θ1
  have hi0 : 0 ≤ sv hi θ := by
    have v0 := hok.nonneg
    have sθ : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi θnn (by linarith)
    obtain ⟨k, v⟩ := hi
    cases k
    exacts [v0, div_nonneg v0 sθ, div_nonneg v0 cθ.le]
  have zero : (0 : ℝ) ≤ (⟨.const, float64Zero⟩ : Side).v.val := le_rfl
  have zsv : ∀ x, sv ⟨.const, float64Zero⟩ x = 0 := fun _ => rfl
  have hifar : sv hi θ ≤ B.far * (1 + 103 / 10 ^ 14) := by
    have k := diff_le hi ⟨.const, float64Zero⟩ hok.nonneg zero t00 h1.2
      (c := B.far * (1 + 103 / 10 ^ 14))
      (fun k => k.elim hrho (fun k => by cases k)) θ0 θ1 (by rw [zsv, sub_zero]; exact far0)
      (by rw [zsv, sub_zero]; exact far1)
    rwa [zsv, sub_zero] at k
  have up : B.far * (1 + 103 / 10 ^ 14) ≤ B.far * (1 + 11 / 10 ^ 13) := mul_le_mul_of_nonneg_left (by norm_num) f0
  refine ⟨fun s s_in => ?_, fun s s_in sr => ?_, ?_,
    θfar.1.trans (mul_le_mul_of_nonneg_left (by norm_num) f0), hifar.trans up, θfar.2, hi0⟩
  · have k := diff_le s lo (below_ok hB hin s_in).nonneg lok.nonneg t00 h1.2
      (c := B.far * (1 / 10 ^ 12 + 17 * u))
      (fun k => k.elim (fun k => rpos (brho s s_in k)) lrho) θ0 θ1
      (by linarith [be0 s s_in]) (by linarith [be1 s s_in])
    linarith
  · have sok := above_ok hB hout s_in
    by_cases hz : s.kind = .rho ∧ t0 = 0
    · have θp := sr hz.1
      have es : s = ⟨.rho, B.r1⟩ := by
        rcases mem_above.1 s_in with ⟨o, -, rfl⟩ | rfl | rfl
        · exact absurd hz.1 (by simp)
        · rfl
        · exact absurd hz.1 (by simp)
      have up1 : sv hi θ ≤ sv hi t1 := by
        have v0 := hok.nonneg
        have nr : hi.kind ≠ .rho := fun k => absurd (hrho k) (by rw [hz.2]; exact lt_irrefl _)
        obtain ⟨k, v⟩ := hi
        cases k
        · exact le_rfl
        · exact absurd rfl nr
        · exact div_le_div_of_nonneg_left v0 c1p cmono
      have dn : sv s t1 ≤ sv s θ := by
        rw [es]
        show B.r1.val / Real.sin t1 ≤ B.r1.val / Real.sin θ
        have st : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi θp (by linarith)
        exact div_le_div_of_nonneg_left hB.ok_r1.nonneg st
          (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1.2.le θ1)
      have k := ab1 s s_in (fun _ => lt_of_lt_of_le θp θ1)
      linarith
    · have pos : s.kind = .rho → 0 < t0 := fun k =>
        lt_of_le_of_ne t00 (fun e => hz ⟨k, e.symm⟩)
      have k := diff_le hi s hok.nonneg sok.nonneg t00 h1.2 (c := B.far * (1 / 10 ^ 12 + 17 * u))
        (fun k => k.elim hrho pos) θ0 θ1
        (by linarith [ab0 s s_in pos]) (by linarith [ab1 s s_in (fun k => lt_of_lt_of_le (pos k) wide)])
      linarith
  · have k := diff_le lo hi lok.nonneg hok.nonneg t00 h1.2 (c := B.far * (1 / 10 ^ 12 + 17 * u))
      (fun k => k.elim lrho hrho) θ0 θ1 (by linarith) (by linarith)
    linarith

/-! ### The program for one interval -/

structure Row where
  t0 : Float64Val
  t1 : Float64Val
  lo : Side
  hi : Side

/-- Python's `max(a, b)`: the second if it is larger, else the first. -/
noncomputable def pymax (a b : Float64Val) : Float64Val := open Classical in if a.lt b then b else a

/-- Python's `min(a, b)`. -/
noncomputable def pymin (a b : Float64Val) : Float64Val := open Classical in if b.lt a then b else a

/-- The rounded middle of an interval, line 111. -/
noncomputable def middle (M : ArithModel) (t0 t1 : Float64Val) : Float64Val :=
  M.div_rn (M.add_rn t0 t1) float64Two

/-- `gap`, line 118. -/
noncomputable def gap (M : ArithModel) (H : Host) (lo hi : Side) (t0 t1 : Float64Val) : Float64Val :=
  pymax (pymax (M.sub_rn (edge M H hi t0.val) (edge M H lo t0.val))
    (M.sub_rn (edge M H hi t1.val) (edge M H lo t1.val))) float64Zero

/-- `tilt`, lines 119-120. -/
noncomputable def tiltH (M : ArithModel) (H : Host) (lo hi : Side) (t0 t1 : Float64Val) : Float64Val :=
  M.add_rn (M.add_rn float64One (if lo.kind = .zed ∨ hi.kind = .zed then (H.tan t1.val).abs else float64Zero))
    (if lo.kind = .rho ∨ hi.kind = .rho then M.div_rn float64One (H.tan t0.val).abs else float64Zero)

/-- `span`, line 121. -/
noncomputable def spanH (M : ArithModel) (B : Box) (inner : Float64Val) (outer : Option Float64Val) : Float64Val :=
  let w := M.mul_rn float64Two (pymax (M.sub_rn B.r1 B.r0) (M.sub_rn B.z1 B.z0))
  match outer with
  | some o => pymin (M.sub_rn o inner) w
  | none => w

/-- The number of line 122. -/
noncomputable def candidate (M : ArithModel) (H : Host) (B : Box) (inner : Float64Val) (outer : Option Float64Val)
    (lo hi : Side) (t0 t1 : Float64Val) : Float64Val :=
  M.div_rn (M.mul_rn (M.add_rn (gap M H lo hi t0 t1)
    (M.mul_rn (M.mul_rn (lit M (64 * u)) (farH H B)) (tiltH M H lo hi t0 t1))) (M.sub_rn t1 t0))
    (spanH M B inner outer)

/-- Lines 108-130 for one pair of neighbouring marks. The result is the new row, if there is one, and `drop`. -/
noncomputable def interval_step (M : ArithModel) (H : Host) (B : Box) (inner : Float64Val)
    (outer : Option Float64Val) (t0 t1 drop : Float64Val) : Prog (Option Row × Float64Val) :=
  Prog.any fun r =>
    ((M.sub_rn t1 t0).lt (lit M (1 / 10 ^ 14)) → r = (none, drop)) ∧
    (¬ (M.sub_rn t1 t0).lt (lit M (1 / 10 ^ 14)) →
      ∃ lo ∈ below B inner, ∃ hi ∈ above B outer,
        ((edge M H hi (middle M t0 t1).val).le (edge M H lo (middle M t0 t1).val) →
          (∀ e, e = t0 ∨ e = t1 →
            (edge M H hi e.val).le (M.add_rn (edge M H lo e.val) (margin M H B))) ∧
          ((lo.kind = .rho ∨ hi.kind = .rho) → (H.tan t0.val).val ≠ 0) ∧
          r = (none, pymax drop (candidate M H B inner outer lo hi t0 t1))) ∧
        (¬ (edge M H hi (middle M t0 t1).val).le (edge M H lo (middle M t0 t1).val) →
          Extremal M H B inner outer lo hi t0.val t1.val ∧ r = (some ⟨t0, t1, lo, hi⟩, drop)))

/-- A new row comes from the branch of lines 124-130. -/
lemma row_of {M H B inner outer t0 t1 drop r} (h : r ∈ interval_step M H B inner outer t0 t1 drop) {row : Row}
    (hr : r.1 = some row) :
    row.t0 = t0 ∧ row.t1 = t1 ∧ row.lo ∈ below B inner ∧ row.hi ∈ above B outer ∧
      ¬ (M.sub_rn t1 t0).lt (lit M (1 / 10 ^ 14)) ∧
      Extremal M H B inner outer row.lo row.hi t0.val t1.val ∧ r.2 = drop := by
  have h : _ ∧ _ := h
  by_cases w : (M.sub_rn t1 t0).lt (lit M (1 / 10 ^ 14))
  · rw [h.1 w] at hr
    cases hr
  obtain ⟨lo, lo_in, hi, hi_in, a, b⟩ := h.2 w
  by_cases c : (edge M H hi (middle M t0 t1).val).le (edge M H lo (middle M t0 t1).val)
  · rw [(a c).2.2] at hr
    cases hr
  obtain ⟨ex, e⟩ := b c
  rw [e] at hr
  have er : (⟨t0, t1, lo, hi⟩ : Row) = row := Option.some.inj hr
  subst er
  exact ⟨rfl, rfl, lo_in, hi_in, w, ex, by rw [e]⟩

/-- Conclusion 4: `drop` does not go down. -/
lemma drop_up {M H B inner outer t0 t1 drop r} (h : r ∈ interval_step M H B inner outer t0 t1 drop)
    (hd : drop.le drop) : drop.le r.2 := by
  have h : _ ∧ _ := h
  by_cases w : (M.sub_rn t1 t0).lt (lit M (1 / 10 ^ 14))
  · rw [h.1 w]
    exact hd
  obtain ⟨lo, -, hi, -, a, b⟩ := h.2 w
  by_cases c : (edge M H hi (middle M t0 t1).val).le (edge M H lo (middle M t0 t1).val)
  · rw [(a c).2.2]
    show drop.le (pymax drop _)
    unfold pymax
    split_ifs with k
    · generalize candidate M H B inner outer lo hi t0 t1 = x at k
      cases drop <;> cases x <;> first | exact k.elim | trivial | exact le_of_lt k
    · exact hd
  · rw [(b c).2]
    exact hd

/-- The test `th1 - th0 < 1e-14` not met: the exact width is at least `1e-15`. -/
lemma width_of (M : ArithModel) {t0 t1 : Float64Val} (f0 : t0.IsFin) (f1 : t1.IsFin) (a0 : |t0.val| ≤ 4)
    (a1 : |t1.val| ≤ 4) (h : ¬ (M.sub_rn t1 t0).lt (lit M (1 / 10 ^ 14))) : t0.val + 9995 / 10 ^ 18 ≤ t1.val := by
  have hu := u_nonneg
  have hu1 := u_hi
  have thr := litv M (x := 1 / 10 ^ 14) (by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)))
  have tr := rn_two M (x := 1 / 10 ^ 14) (by norm_num)
  have d := litv M (x := t1.val - t0.val) (by
    refine le_trans (abs_sub _ _) ?_
    exact (add_le_add a1 a0).trans (le_trans (by norm_num : (4 : ℝ) + 4 ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  rw [sub_lit M f1 f0] at h
  have h' : (lit M (1 / 10 ^ 14)).val ≤ (lit M (t1.val - t0.val)).val := by
    obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin d.1
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin thr.1
    rw [ex, ey] at h ⊢
    exact le_of_not_gt h
  rw [thr.2, d.2] at h'
  by_contra hc
  have k : M.rn (t1.val - t0.val) ≤ M.rn (9995 / 10 ^ 18) := rn_mono M (by linarith [lt_of_not_ge hc])
  have k2 := rn_two M (x := 9995 / 10 ^ 18) (by norm_num)
  have k5 : (9995 : ℝ) / 10 ^ 18 * (1 + u) < 1 / 10 ^ 14 * (1 - u) := by
    have c : (20000 : ℝ) * (1112 / 10 ^ 19) < 4 := by norm_num
    linarith
  linarith [tr.1, k2.2]

end defect.projected.Pieces
