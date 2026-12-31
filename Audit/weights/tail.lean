import Audit.Common.Float
import NSOrbit.Proofs.Rnd419Main
import NSOrbit.Proofs.Rnd420Main
import Audit.weights.functions
import Audit.Common.Sum

/-!
# `weights/tail.py`: `certificate_cells`, the methods of `TailEnclosures`, `coefficient_bounds`, `tail_enclosures`

Page: `Audit/weights/tail.md`. `tail_enclosures` stands only as `contract_of_finite_doubles` (not the whole page);
`tail_tests` is not here. The first part is `certificate_cells`, lines 288-298 and 313-320. The parts `corners` and `extremes` are for one mesh cell
`Z` and one certificate cell `K` each. The whole step, `certificate_cells` at the end, is for one mesh cell and the
list of all certificate cells. The matching of keys (lines 267-285, 299-306) is not here.
-/


open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a Common

namespace weights.tail

/-! ## Corners and which cells meet (lines 288-298) -/

/-- Lines 289-295: `rho_low`, `rho_high`, `z_low`, `z_high` of the mesh cell `[bi, bnext] × [xj, xnext]`;
`top` marks the last ring, where `r_hi` is `+∞` (line 287). -/
noncomputable def certificate_cells.corners (M : ArithModel) (L0 bi bnext xj xnext : Float64Val) (top : Bool) :
    Float64Val × Float64Val × Float64Val × Float64Val :=
  meshCorners M L0 bi bnext xj xnext top

/-- The hypotheses of the range monitor for lines 289-295: nothing is lost by underflow, and nothing overflows (the
monitor of NumPy reports both). The clauses for `rHi` are not needed in the last ring. -/
structure certificate_cells.CornersKept (M : ArithModel) (L0 bi bnext xj xnext : Float64Val) (top : Bool) : Prop where
  low_fin : (certificate_cells.corners M L0 bi bnext xj xnext top).1.IsFin ∧
    (certificate_cells.corners M L0 bi bnext xj xnext top).2.2.1.IsFin
  high : top = false →
    (certificate_cells.corners M L0 bi bnext xj xnext top).2.1.IsFin ∧
    (certificate_cells.corners M L0 bi bnext xj xnext top).2.2.2.IsFin ∧
    Rnd5aB.InNormRange (L0.val * bnext.val) ∧
    Rnd5aB.InNormRange ((M.mul_rn L0 bnext).val / (M.sub_rn float64One bnext).val) ∧
    Rnd5aB.InNormRange ((M.div_rn (M.mul_rn L0 bnext) (M.sub_rn float64One bnext)).val
      * (M.sqrt_rn (M.sub_rn float64One (M.mul_rn xj xj))).val) ∧
    Rnd5aB.InNormRange ((M.mul_rn (M.div_rn (M.mul_rn L0 bnext) (M.sub_rn float64One bnext))
      (M.sqrt_rn (M.sub_rn float64One (M.mul_rn xj xj)))).val * (oneAdd1e12 M).val) ∧
    Rnd5aB.InNormRange ((M.div_rn (M.mul_rn L0 bnext) (M.sub_rn float64One bnext)).val * xnext.val) ∧
    Rnd5aB.InNormRange ((M.mul_rn (M.div_rn (M.mul_rn L0 bnext) (M.sub_rn float64One bnext)) xnext).val
      * (oneAdd1e12 M).val)
  r_num : Rnd5aB.InNormRange (L0.val * bi.val)
  r_quot : Rnd5aB.InNormRange ((M.mul_rn L0 bi).val / (M.sub_rn float64One bi).val)
  sq_next : Rnd5aB.InNormRange (xnext.val * xnext.val)
  sq_low : Rnd5aB.InNormRange (xj.val * xj.val)
  root_next : Rnd5aB.InNormRange (Real.sqrt (M.sub_rn float64One (M.mul_rn xnext xnext)).val)
  root_low : Rnd5aB.InNormRange (Real.sqrt (M.sub_rn float64One (M.mul_rn xj xj)).val)
  rho_1 : Rnd5aB.InNormRange ((M.div_rn (M.mul_rn L0 bi) (M.sub_rn float64One bi)).val
    * (M.sqrt_rn (M.sub_rn float64One (M.mul_rn xnext xnext))).val)
  rho_2 : Rnd5aB.InNormRange ((M.mul_rn (M.div_rn (M.mul_rn L0 bi) (M.sub_rn float64One bi))
    (M.sqrt_rn (M.sub_rn float64One (M.mul_rn xnext xnext)))).val * (M.sub_rn float64One (c12 M)).val)
  z_1 : Rnd5aB.InNormRange ((M.div_rn (M.mul_rn L0 bi) (M.sub_rn float64One bi)).val * xj.val)
  z_2 : Rnd5aB.InNormRange ((M.mul_rn (M.div_rn (M.mul_rn L0 bi) (M.sub_rn float64One bi)) xj).val
    * (M.sub_rn float64One (c12 M)).val)

/-- In the last ring the two upper corners are `+∞` (lines 287, 293, 295). -/
private lemma corners_top (M : ArithModel) (L0 bi bnext xj : Float64Val) {xnext : Float64Val} (xnext_fin : xnext.IsFin)
    (xnext_pos : 0 < xnext.val) :
    (certificate_cells.corners M L0 bi bnext xj xnext true).2.1 = .posInf ∧
    (certificate_cells.corners M L0 bi bnext xj xnext true).2.2.2 = .posInf := by
  have h12 : (oneAdd1e12 M).IsFin ∧ 0 < (oneAdd1e12 M).val := by
    have hc : (c12 M).IsFin ∧ 0 ≤ (c12 M).val ∧ (c12 M).val ≤ 1 := by
      have h := lit_val M (x := 1 / 10 ^ 12) (by
        rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) one_le_omegaMax)
      have e : c12 M = lit M (1 / 10 ^ 12) := rfl
      rw [e]
      exact ⟨h.1, by rw [h.2]; exact rn_nonneg M (by positivity),
        by rw [h.2]; exact rn_le_of_le M isFloat64Unbounded_one (by norm_num)⟩
    have hfin : (oneAdd1e12 M).IsFin := by
      unfold oneAdd1e12
      rw [add_rn_finite M isFin_float64One hc.1, val_float64One, roundRNVal_isFin_iff]
      refine abs_rn_le_omegaMax M ?_
      rw [abs_of_nonneg (by linarith [hc.2.1])]
      exact le_trans (by linarith [hc.2.2]) two_le_omegaMax
    refine ⟨hfin, ?_⟩
    have hv : (oneAdd1e12 M).val = M.rn (1 + (c12 M).val) := by
      unfold oneAdd1e12 at hfin ⊢
      rw [add_rn_val M hfin, val_float64One]
    rw [hv]
    exact lt_of_lt_of_le one_pos (le_rn_of_le M isFloat64Unbounded_one (by linarith [hc.2.1]))
  have inf_mul : ∀ a : Float64Val, a.IsFin → 0 < a.val → M.mul_rn .posInf a = .posInf := by
    intro a ha h0
    obtain ⟨y, hy, hye⟩ := exists_finite_of_isFin ha
    have hy0 : 0 < y := by rw [hye] at h0; exact h0
    rw [hye, M.mul_rn_eq]
    simp [ieeeMul, hy0, hy0.ne']
  -- a square root is never negative, so `+∞` times it is `+∞` or "not a number"
  have inf_root : ∀ w : Float64Val, nanToInfPos (M.mul_rn .posInf (M.sqrt_rn w)) = .posInf := by
    intro w
    have h1 : M.sqrt_rn w ≠ .negInf ∧ ((M.sqrt_rn w).IsFin → 0 ≤ (M.sqrt_rn w).val) := by
      refine ⟨fun h => ?_, fun h => by rw [sqrt_rn_val M h]; exact rn_nonneg M (Real.sqrt_nonneg _)⟩
      rw [M.sqrt_rn_eq] at h
      rcases w with ⟨x, hx⟩ | _ | _ | _
      · dsimp only at h
        split at h
        · unfold roundRNVal at h
          split at h
          · cases h
          rename_i h3'
          split at h
          · cases h
          rename_i h4'
          have h5 : Real.sqrt x = 0 := le_antisymm (not_lt.1 h4') (Real.sqrt_nonneg _)
          exact h3' (by rw [h5, rn_zero, abs_zero]; exact omegaMax_nonneg)
        · cases h
      all_goals simp at h
    rw [M.mul_rn_eq]
    generalize M.sqrt_rn w = r at h1
    rcases r with ⟨y, hy⟩ | _ | _ | _
    · have hy0 : 0 ≤ y := h1.2 trivial
      rcases hy0.lt_or_eq with h | h
      · simp [ieeeMul, h, h.ne', nanToInfPos]
      · simp [ieeeMul, ← h, nanToInfPos]
    · simp [ieeeMul, nanToInfPos]
    · exact absurd rfl h1.1
    · simp [ieeeMul, nanToInfPos]
  constructor
  · change M.mul_rn (nanToInfPos (M.mul_rn .posInf (M.sqrt_rn (M.sub_rn float64One (M.mul_rn xj xj)))))
      (oneAdd1e12 M) = .posInf
    rw [inf_root]
    exact inf_mul _ h12.1 h12.2
  · change M.mul_rn (nanToInfZero (M.mul_rn .posInf xnext)) (oneAdd1e12 M) = .posInf
    rw [inf_mul _ xnext_fin xnext_pos]
    exact inf_mul _ h12.1 h12.2

/-- `certificate_cells`, conclusions 2, 3, 4 of the page. For a point `(t, x)` of the mesh cell, with
`R = L0 t / (1 - t)`, `rQ = R sqrt(1 - x^2)` and height `R x`: the corners are bounds; if the point lies in the box
`[r1, r2] × [z1, z2]`, the two "meet" (lines 297-298); if `rQ ≥ H` or `R x ≥ H`, `outside` is true (line 296); in the last ring the two upper corners are `+∞`. -/
theorem certificate_cells.corners.contract (M : ArithModel) {L0 bi bnext xj xnext r1 r2 z1 z2 H : Float64Val}
    {top : Bool} {R x : ℝ}
    -- the mesh and the data are finite (tests: `weights/tail.py:82, 268-271`)
    (L0_fin : L0.IsFin) (bi_fin : bi.IsFin) (bnext_fin : bnext.IsFin) (xj_fin : xj.IsFin) (xnext_fin : xnext.IsFin)
    (r1_fin : r1.IsFin) (r2_fin : r2.IsFin) (z1_fin : z1.IsFin) (z2_fin : z2.IsFin) (H_fin : H.IsFin)
    (L0_pos : 0 < L0.val)
    -- contract of `tail_enclosures` / test at line 82: the mesh
    (bi_nonneg : 0 ≤ bi.val) (bi_lt : bi.val < bnext.val) (bnext_le : bnext.val ≤ 1) (top_iff : top = true ↔ bnext.val = 1)
    (xj_nonneg : 0 ≤ xj.val) (xj_lt : xj.val < xnext.val) (xnext_le : xnext.val ≤ 1)
    -- page, Assumes: `1 - x ≥ 1e-4` for mesh points `x < 1` (`_check_potentials`, conclusion 4)
    (xj_far : 0 < xj.val → 1 / 10 ^ 4 ≤ 1 - xj.val) (xnext_far : xnext.val < 1 → 1 / 10 ^ 4 ≤ 1 - xnext.val)
    -- the point lies in the mesh cell
    (R_low : L0.val * bi.val / (1 - bi.val) ≤ R) (R_high : top = false → R ≤ L0.val * bnext.val / (1 - bnext.val))
    (x_low : xj.val ≤ x) (x_high : x ≤ xnext.val)
    -- page, Assumes: underflow (test: range monitor); overflow is reported by the same monitor
    (kept : certificate_cells.CornersKept M L0 bi bnext xj xnext top) :
    let mc := certificate_cells.corners M L0 bi bnext xj xnext top
    let rho := R * Real.sqrt (1 - x ^ 2)
    let z := R * x
    mc.1.val ≤ rho ∧ (mc.2.1 = .posInf ∨ (mc.2.1.IsFin ∧ rho ≤ mc.2.1.val)) ∧
    mc.2.2.1.val ≤ z ∧ (mc.2.2.2 = .posInf ∨ (mc.2.2.2.IsFin ∧ z ≤ mc.2.2.2.val)) ∧
    (r1.val ≤ rho → rho ≤ r2.val → z1.val ≤ z → z ≤ z2.val →
      meshMeetsRect mc.1 mc.2.1 mc.2.2.1 mc.2.2.2 r1 r2 z1 z2 = true) ∧
    ((H.val ≤ rho ∨ H.val ≤ z) → meshOutside mc.2.1 mc.2.2.2 H = true) ∧
    (top = true → mc.2.1 = .posInf ∧ mc.2.2.2 = .posInf) := by
  intro mc rho z
  have h := rnd_419 M L0 bi bnext xj xnext r1 r2 z1 z2 H top R x L0_fin bi_fin bnext_fin xj_fin xnext_fin r1_fin r2_fin
    z1_fin z2_fin H_fin L0_pos bi_nonneg bi_lt bnext_le top_iff xj_nonneg xj_lt xnext_le xj_far xnext_far R_low R_high
    x_low x_high kept.low_fin.1 kept.low_fin.2 kept.high kept.r_num kept.r_quot kept.sq_next kept.sq_low kept.root_next
    kept.root_low kept.rho_1 kept.rho_2 kept.z_1 kept.z_2
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, fun ht => ?_⟩
  subst ht
  exact corners_top M L0 bi bnext xj xnext_fin (lt_of_le_of_lt xj_nonneg xj_lt)

/-! ## Extremes over the lists, raised (lines 307-320) -/

/-- `np.maximum.at` into an array that starts with 0 (lines 308-311). -/
noncomputable def listMax (l : List Float64Val) : Float64Val := l.foldl pyMax float64Zero

/-- `np.minimum.at` into an array that starts with `+∞`. -/
noncomputable def listMin (l : List Float64Val) : Float64Val := l.foldl pyMin .posInf

/-- Line 316: `np.maximum(enc.s_lo, L0 / (1.5 * H + L0))`. -/
noncomputable def certificate_cells.far (M : ArithModel) (sLo L0 H : Float64Val) : Float64Val := meshFar M sLo L0 H

/-- Lines 315 and 317, one mesh cell. `ells` are the lengths of the certificate cells in the list of `Z`. -/
noncomputable def certificate_cells.ell_hi (M : ArithModel) (outside : Bool) (ells : List Float64Val)
    (sUp cex : Float64Val) : Float64Val :=
  meshEllHi M outside (listMax ells) sUp cex

/-- Lines 316 and 318. -/
noncomputable def certificate_cells.ell_lo (M : ArithModel) (outside : Bool) (ells : List Float64Val)
    (sLo L0 H cex : Float64Val) : Float64Val :=
  meshEllLo M outside (listMin ells) (certificate_cells.far M sLo L0 H) cex

/-- Line 319, one of the three charges. -/
noncomputable def certificate_cells.charge (M : ArithModel) (chs : List Float64Val) : Float64Val :=
  meshChargeOut M (listMax chs)

private lemma pyMax_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    (pyMax a b).IsFin ∧ a.val ≤ (pyMax a b).val ∧ b.val ≤ (pyMax a b).val ∧ (pyMax a b = a ∨ pyMax a b = b) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  unfold pyMax
  split
  · rename_i h
    exact ⟨trivial, le_of_lt h, le_rfl, Or.inr rfl⟩
  · rename_i h
    exact ⟨trivial, le_rfl, not_lt.1 h, Or.inl rfl⟩

private lemma pyMin_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    (pyMin a b).IsFin ∧ (pyMin a b).val ≤ a.val ∧ (pyMin a b).val ≤ b.val ∧ (pyMin a b = a ∨ pyMin a b = b) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  unfold pyMin
  split
  · rename_i h
    exact ⟨trivial, le_of_lt h, le_rfl, Or.inr rfl⟩
  · rename_i h
    exact ⟨trivial, le_rfl, not_lt.1 h, Or.inl rfl⟩

private lemma foldl_max : ∀ (l : List Float64Val) (a : Float64Val), a.IsFin → (∀ b ∈ l, b.IsFin) →
    (l.foldl pyMax a).IsFin ∧ a.val ≤ (l.foldl pyMax a).val ∧ ∀ b ∈ l, b.val ≤ (l.foldl pyMax a).val
  | [], a, ha, _ => ⟨ha, le_rfl, by simp⟩
  | c :: l, a, ha, h => by
    have hc := h c (by simp)
    have h1 := pyMax_fin ha hc
    have ih := foldl_max l (pyMax a c) h1.1 fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨ih.1, h1.2.1.trans ih.2.1, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1.2.2.1.trans ih.2.1
    · exact ih.2.2 b hb

private lemma foldl_min : ∀ (l : List Float64Val) (a : Float64Val), a.IsFin → (∀ b ∈ l, b.IsFin) →
    (l.foldl pyMin a).IsFin ∧ (l.foldl pyMin a).val ≤ a.val ∧ (∀ b ∈ l, (l.foldl pyMin a).val ≤ b.val) ∧
    (l.foldl pyMin a = a ∨ l.foldl pyMin a ∈ l)
  | [], a, ha, _ => ⟨ha, le_rfl, by simp, Or.inl rfl⟩
  | c :: l, a, ha, h => by
    have hc := h c (by simp)
    have h1 := pyMin_fin ha hc
    have ih := foldl_min l (pyMin a c) h1.1 fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨ih.1, ih.2.1.trans h1.2.1, fun b hb => ?_, ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ih.2.1.trans h1.2.2.1
      · exact ih.2.2.1 b hb
    · rcases ih.2.2.2 with e | e
      · change l.foldl pyMin (pyMin a c) = a ∨ l.foldl pyMin (pyMin a c) ∈ c :: l
        rcases h1.2.2.2 with e' | e'
        · exact Or.inl (e.trans e')
        · exact Or.inr (List.mem_cons.2 (Or.inl (e.trans e')))
      · exact Or.inr (List.mem_cons_of_mem _ e)

private lemma listMin_spec {l : List Float64Val} (h : ∀ b ∈ l, b.IsFin) (hne : l ≠ []) :
    (listMin l).IsFin ∧ (∀ b ∈ l, (listMin l).val ≤ b.val) ∧ listMin l ∈ l := by
  match l, h, hne with
  | c :: l, h, _ =>
    have hc := h c (by simp)
    have h0 : pyMin .posInf c = c := by
      obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin hc
      unfold pyMin
      rw [if_pos (show flt (.finite x hx) .posInf from trivial)]
    have ih := foldl_min l c hc fun b hb => h b (List.mem_cons_of_mem _ hb)
    have e : listMin (c :: l) = l.foldl pyMin c := by
      unfold listMin
      rw [List.foldl_cons, h0]
    rw [e]
    refine ⟨ih.1, fun b hb => ?_, ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ih.2.1
      · exact ih.2.2.1 b hb
    · rcases ih.2.2.2 with e' | e'
      · rw [e']; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ e'

private lemma margin_pos (M : ArithModel) : (margin M).IsFin ∧ 0 < (margin M).val := by
  have hc : (c11 M).IsFin ∧ 0 ≤ (c11 M).val ∧ (c11 M).val ≤ 1 := by
    have h := Common.lit_val M (x := 1 / 10 ^ 11) (by
      rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) one_le_omegaMax)
    have e : c11 M = lit M (1 / 10 ^ 11) := rfl
    rw [e]
    refine ⟨h.1, by rw [h.2]; exact rn_nonneg M (by positivity), by
      rw [h.2]; exact rn_le_of_le M isFloat64Unbounded_one (by norm_num)⟩
  have hfin : (margin M).IsFin := by
    unfold margin
    rw [add_rn_finite M isFin_float64One hc.1, val_float64One, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M ?_
    rw [abs_of_nonneg (by linarith [hc.2.1])]
    exact le_trans (by linarith [hc.2.2]) two_le_omegaMax
  refine ⟨hfin, ?_⟩
  have hv : (margin M).val = M.rn (1 + (c11 M).val) := by
    unfold margin at hfin ⊢
    rw [add_rn_val M hfin, val_float64One]
  rw [hv]
  exact lt_of_lt_of_le one_pos (le_rn_of_le M isFloat64Unbounded_one (by linarith [hc.2.1]))

/-- A product or quotient in the normal range of a positive number stays positive after rounding. -/
private lemma rn_pos_of_inRange (M : ArithModel) {x : ℝ} (hx : 0 < x) (h : Rnd5aB.InNormRange x) :
    0 < M.rn x ∧ |M.rn x| ≤ omegaMax := by
  refine ⟨?_, abs_rn_le_omegaMax M h.2⟩
  have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := by
    rcases h.1 with h0 | h0
    · exact absurd h0 hx.ne'
    · rwa [abs_of_pos hx] at h0
  exact lt_of_lt_of_le (zpow_pos (by norm_num) _) (le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) h1)

/-- Lines 316 and 318: the lower length is positive. -/
private lemma ell_lo_pos (M : ArithModel) (outside : Bool) {a far cex : Float64Val} (a_fin : a.IsFin)
    (a_pos : 0 < a.val) (far_fin : far.IsFin) (far_pos : 0 < far.val) (cex_fin : cex.IsFin) (cex_pos : 0 < cex.val)
    (kept_1 : Rnd5aB.InNormRange (a.val * far.val))
    (kept_2 : Rnd5aB.InNormRange ((M.mul_rn a far).val / (margin M).val)) :
    (meshEllLo M outside a far cex).IsFin ∧ 0 < (meshEllLo M outside a far cex).val := by
  have hm := margin_pos M
  have h1 := rn_pos_of_inRange M (mul_pos a_pos far_pos) kept_1
  have e1 := mul_rn_finite M a_fin far_fin
  have f1 : (M.mul_rn a far).IsFin := by rw [e1, roundRNVal_isFin_iff]; exact h1.2
  have v1 : (M.mul_rn a far).val = M.rn (a.val * far.val) := by
    rw [e1] at f1 ⊢; exact roundRNVal_val M f1
  have h2 := rn_pos_of_inRange M (div_pos (v1 ▸ h1.1) hm.2) kept_2
  have e2 := div_rn_finite M f1 hm.1 hm.2.ne'
  have f2 : (M.div_rn (M.mul_rn a far) (margin M)).IsFin := by rw [e2, roundRNVal_isFin_iff]; exact h2.2
  have v2 : 0 < (M.div_rn (M.mul_rn a far) (margin M)).val := by
    rw [e2] at f2 ⊢; rw [roundRNVal_val M f2]; exact h2.1
  unfold meshEllLo
  dsimp only
  split
  · refine ⟨(pyMin_fin f2 cex_fin).1, ?_⟩
    rcases (pyMin_fin f2 cex_fin).2.2.2 with e | e <;> rw [e]
    · exact v2
    · exact cex_pos
  · exact ⟨f2, v2⟩

/-- `certificate_cells`, conclusions 5 and 6 of the page, for one mesh cell and one certificate cell `K` of its list:
`ell_lo ≤ ell_K s ≤ ell_hi` and `charges ≥ (1 + 90000 u) ch_K` for one of the three charges. `(r, z)` is a point of
`K`, `s = L0 / (R + L0)` with `R = sqrt(r^2 + z^2)` its value of `1 - t`. Both lengths are > 0; that they are finite
is the test at line 321, a hypothesis here. -/
theorem certificate_cells.extremes.contract (M : ArithModel) (outside : Bool) {ells chs : List Float64Val}
    {sLo sUp L0 H cex ellK chK : Float64Val} {sLoE sUpE r z : ℝ}
    -- the data are finite (test: `weights/tail.py:268-269`)
    (ells_fin : ∀ l ∈ ells, l.IsFin) (chs_fin : ∀ c ∈ chs, c.IsFin)
    -- page, Assumes: lengths > 0, charges ≥ 0 (test: line 269)
    (ells_pos : ∀ l ∈ ells, 0 < l.val) (chs_nonneg : ∀ c ∈ chs, 0 ≤ c.val)
    -- `K` is in the list of `Z` (line 297)
    (ellK_mem : ellK ∈ ells) (chK_mem : chK ∈ chs)
    -- `enc`: `s_lo`, `s_up` are finite and within one rounding (contract of `tail_enclosures`)
    (sLo_fin : sLo.IsFin) (sUp_fin : sUp.IsFin) (sLoE_nonneg : 0 ≤ sLoE) (sLoE_le : sLoE ≤ sUpE)
    (sLo_count : HasCount 1 sLoE sLo.val) (sUp_count : HasCount 1 sUpE sUp.val)
    (L0_fin : L0.IsFin) (H_fin : H.IsFin) (cex_fin : cex.IsFin) (L0_pos : 0 < L0.val) (H_pos : 0 < H.val)
    -- page, Assumes: `cex > 0` (test: line 315)
    (cex_pos : 0 < cex.val)
    -- the point lies in `K`, inside `[0, H]^2`, and in the mesh cell
    (r_nonneg : 0 ≤ r) (r_le : r ≤ H.val) (z_nonneg : 0 ≤ z) (z_le : z ≤ H.val)
    (s_low : sLoE ≤ L0.val / (Real.sqrt (r ^ 2 + z ^ 2) + L0.val))
    (s_high : L0.val / (Real.sqrt (r ^ 2 + z ^ 2) + L0.val) ≤ sUpE)
    -- the test at line 321
    (ell_hi_fin : (certificate_cells.ell_hi M outside ells sUp cex).IsFin)
    (ell_lo_fin : (certificate_cells.ell_lo M outside ells sLo L0 H cex).IsFin)
    -- page, Assumes: underflow (test: range monitor); with no overflow (reported by the same monitor)
    (kept_H : Rnd5aB.InNormRange ((3 / 2) * H.val))
    (sum_fin : (M.add_rn (M.mul_rn (toFloat M (3 / 2)) H) L0).IsFin)
    (kept_far : Rnd5aB.InNormRange (L0.val / (M.add_rn (M.mul_rn (toFloat M (3 / 2)) H) L0).val))
    (kept_hi_1 : Rnd5aB.InNormRange ((listMax ells).val * sUp.val))
    (kept_hi_2 : Rnd5aB.InNormRange ((M.mul_rn (listMax ells) sUp).val * (margin M).val))
    (kept_lo_1 : Rnd5aB.InNormRange ((listMin ells).val * (certificate_cells.far M sLo L0 H).val))
    (kept_lo_2 : Rnd5aB.InNormRange
      ((M.mul_rn (listMin ells) (certificate_cells.far M sLo L0 H)).val / (margin M).val))
    (kept_ch : Rnd5aB.InNormRange ((listMax chs).val * (margin M).val)) :
    let s := L0.val / (Real.sqrt (r ^ 2 + z ^ 2) + L0.val)
    let hi := certificate_cells.ell_hi M outside ells sUp cex
    let lo := certificate_cells.ell_lo M outside ells sLo L0 H cex
    lo.val ≤ ellK.val * s ∧ ellK.val * s ≤ hi.val ∧
    (outside = true → lo.val ≤ cex.val ∧ cex.val ≤ hi.val) ∧
    (1 + 90000 * u) * chK.val ≤ (certificate_cells.charge M chs).val ∧
    0 < lo.val ∧ 0 < hi.val := by
  intro s hi lo
  have hne : ells ≠ [] := List.ne_nil_of_mem ellK_mem
  have hmin := listMin_spec ells_fin hne
  have hmax := foldl_max ells float64Zero isFin_float64Zero ells_fin
  have hch := foldl_max chs float64Zero isFin_float64Zero chs_fin
  have charge_fin : (certificate_cells.charge M chs).IsFin := by
    change (M.mul_rn (listMax chs) (margin M)).IsFin
    rw [mul_rn_finite M (a := listMax chs) hch.1 (margin_pos M).1, roundRNVal_isFin_iff]
    exact abs_rn_le_omegaMax M kept_ch.2
  have far_fin : (certificate_cells.far M sLo L0 H).IsFin := by
    have hsum := add_rn_isFin_args M sum_fin
    have ht : (toFloat M (3 / 2)).IsFin ∧ 0 ≤ (toFloat M (3 / 2)).val := by
      have h := lit_val M (x := 3 / 2) (by
        rw [abs_of_nonneg (by norm_num)]
        exact le_trans (by norm_num : (3 / 2 : ℝ) ≤ 10 ^ 100) ten_pow_100_le_omegaMax)
      have e : toFloat M (3 / 2) = lit M (3 / 2) := rfl
      rw [e]
      exact ⟨h.1, by rw [h.2]; exact rn_nonneg M (by norm_num)⟩
    have hm0 : 0 ≤ (M.mul_rn (toFloat M (3 / 2)) H).val := by
      rw [mul_rn_val M hsum.1]
      exact rn_nonneg M (mul_nonneg ht.2 H_pos.le)
    have hge : L0.val ≤ (M.add_rn (M.mul_rn (toFloat M (3 / 2)) H) L0).val := by
      rw [add_rn_val M sum_fin]
      exact le_rn_of_le M (isFloat64Unbounded_val L0_fin) (le_add_of_nonneg_left hm0)
    have hq : (M.div_rn L0 (M.add_rn (M.mul_rn (toFloat M (3 / 2)) H) L0)).IsFin := by
      rw [div_rn_finite M L0_fin sum_fin (lt_of_lt_of_le L0_pos hge).ne', roundRNVal_isFin_iff]
      exact abs_rn_le_omegaMax M kept_far.2
    exact (pyMax_fin sLo_fin hq).1
  have h := rnd_420 M outside sLo sUp L0 H (listMin ells) (listMax ells) cex (listMax chs) sLoE sUpE ellK.val chK.val
    r z sLo_fin sUp_fin L0_fin H_fin hmin.1 hmax.1 cex_fin hch.1 L0_pos H_pos cex_pos (ells_pos _ hmin.2.2)
    (hmin.2.1 _ ellK_mem) (hmax.2.2 _ ellK_mem) (chs_nonneg _ chK_mem) (hch.2.2 _ chK_mem) sLoE_nonneg sLoE_le
    sLo_count sUp_count r_nonneg r_le z_nonneg z_le s_low s_high far_fin ell_hi_fin ell_lo_fin charge_fin kept_H
    sum_fin kept_far kept_hi_1 kept_hi_2 kept_lo_1 kept_lo_2 kept_ch
  have hL := L0_pos
  have hfarE : 0 < max sLoE (L0.val / ((3 / 2) * H.val + L0.val)) :=
    lt_max_of_lt_right (div_pos hL (by linarith))
  have hfar : 0 < (certificate_cells.far M sLo L0 H).val := by
    obtain ⟨ρ, hρ, _, e⟩ := h.2.2.2.2.1
    change (meshFar M sLo L0 H).val = _ at e
    unfold certificate_cells.far
    rw [e]
    exact mul_pos hfarE (lt_of_lt_of_le (pow_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (by have := u_le; linarith)) 3) hρ)
  have hlo : 0 < lo.val := (ell_lo_pos M outside hmin.1 (ells_pos _ hmin.2.2) far_fin hfar cex_fin cex_pos kept_lo_1
    kept_lo_2).2
  have hs : 0 < s := div_pos hL (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hL)
  have hK : 0 < ellK.val * s := mul_pos (ells_pos _ ellK_mem) hs
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hlo, lt_of_lt_of_le hK h.2.1⟩

/-- Conclusion 5 for a mesh cell outside the square whose list is empty: the start values 0 and `+∞` leave `cex`. -/
theorem certificate_cells.extremes.contract_empty (M : ArithModel) {sLo sUp L0 H cex : Float64Val}
    (sUp_fin : sUp.IsFin) (sUp_nonneg : 0 ≤ sUp.val) (cex_fin : cex.IsFin) (cex_pos : 0 < cex.val)
    (far_pos : (certificate_cells.far M sLo L0 H).IsFin ∧ 0 < (certificate_cells.far M sLo L0 H).val) :
    certificate_cells.ell_hi M true [] sUp cex = cex ∧
    certificate_cells.ell_lo M true [] sLo L0 H cex = cex ∧
    (certificate_cells.charge M []).val = 0 := by
  have hm := margin_pos M
  obtain ⟨m, hm', hme⟩ := exists_finite_of_isFin hm.1
  have hm0 : 0 < m := by have := hm.2; rwa [hme] at this
  obtain ⟨c, hc', hce⟩ := exists_finite_of_isFin cex_fin
  have hc0 : 0 < c := by rw [hce] at cex_pos; exact cex_pos
  obtain ⟨s, hs', hse⟩ := exists_finite_of_isFin sUp_fin
  obtain ⟨f, hf', hfe⟩ := exists_finite_of_isFin far_pos.1
  have hf0 : 0 < f := by have := far_pos.2; rwa [hfe] at this
  have h0 : ∀ a : Float64Val, a.IsFin → M.mul_rn float64Zero a = float64Zero := by
    intro a ha
    have h1 : (M.mul_rn float64Zero a) = roundRNVal M.rn M.rn_mem 0 := by
      rw [mul_rn_finite M isFin_float64Zero ha]
      simp [float64Zero, Float64Val.val]
    rw [h1]
    unfold roundRNVal
    rw [dif_pos (by rw [rn_zero, abs_zero]; exact omegaMax_nonneg)]
    simp only [rn_zero]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have e1 : listMax [] = float64Zero := rfl
    unfold certificate_cells.ell_hi meshEllHi
    rw [if_pos rfl, e1, h0 _ sUp_fin, h0 _ hm.1, hce]
    unfold pyMax
    rw [if_pos (show flt float64Zero (.finite c hc') from hc0)]
  · have e1 : listMin [] = .posInf := rfl
    unfold certificate_cells.ell_lo meshEllLo
    have h2 : M.mul_rn .posInf (certificate_cells.far M sLo L0 H) = .posInf := by
      rw [hfe, M.mul_rn_eq]
      simp [ieeeMul, hf0, hf0.ne']
    have h3 : M.div_rn .posInf (margin M) = .posInf := by
      rw [hme, M.div_rn_posInf_fin_ne m hm' hm0.ne', if_pos hm0]
    rw [if_pos rfl, e1, h2, h3, hce]
    unfold pyMin
    rw [if_pos (show flt (.finite c hc') .posInf from trivial)]
  · have e1 : listMax [] = float64Zero := rfl
    unfold certificate_cells.charge meshChargeOut
    rw [e1, h0 _ hm.1]
    rfl

/-! ## The whole step (lines 288-298 and 313-320), one mesh cell -/

/-- One certificate cell `K` as the step reads it: its box `[r1, r2] × [z1, z2]`, its length, its zone (the number as
a double) and its three charges. -/
structure certificate_cells.Cell where
  r1 : Float64Val
  r2 : Float64Val
  z1 : Float64Val
  z2 : Float64Val
  ell : Float64Val
  zone : Float64Val
  ch : Fin 3 → Float64Val

/-- What the step stores for one mesh cell `Z`; `met` is the list of the certificate cells that meet `Z`. -/
structure certificate_cells.Out where
  rho_low : Float64Val
  rho_high : Float64Val
  z_low : Float64Val
  z_high : Float64Val
  outside : Bool
  met : List certificate_cells.Cell
  zone_min : Float64Val
  ell_hi : Float64Val
  ell_lo : Float64Val
  charges : Fin 3 → Float64Val

/-- `certificate_cells`, only the step that `LEAN_SCOPE.md` names: lines 288-298 and 313-320, for one mesh cell
`[bi, bnext] × [xj, xnext]` and the list `cells` of all certificate cells. First the corners (288-295) and `outside`
(296); then the list of the cells that meet the mesh cell (297-298); then over this list the extremes, raised
(313, 316-320). With an empty list the extremes are the start values 99, 0 and `+∞`. That the arrays of lines 299-312
give each mesh cell exactly the cells of this list is glue, `Assumptions.md` N27. `cex` is line 314. The tests of
lines 304-306, 315 and 321 are hypotheses of the contract. -/
noncomputable def certificate_cells (M : ArithModel) (L0 bi bnext xj xnext : Float64Val) (top : Bool)
    (sLo sUp H cex : Float64Val) (cells : List certificate_cells.Cell) : certificate_cells.Out :=
  let mc := certificate_cells.corners M L0 bi bnext xj xnext top
  let outside := meshOutside mc.2.1 mc.2.2.2 H
  let met := cells.filter fun K => meshMeetsRect mc.1 mc.2.1 mc.2.2.1 mc.2.2.2 K.r1 K.r2 K.z1 K.z2
  { rho_low := mc.1
    rho_high := mc.2.1
    z_low := mc.2.2.1
    z_high := mc.2.2.2
    outside := outside
    met := met
    zone_min := if outside then float64One else (met.map fun K => K.zone).foldl pyMin (toFloat M 99)
    ell_hi := certificate_cells.ell_hi M outside (met.map fun K => K.ell) sUp cex
    ell_lo := certificate_cells.ell_lo M outside (met.map fun K => K.ell) sLo L0 H cex
    charges := fun q => certificate_cells.charge M (met.map fun K => K.ch q) }

/-- The hypotheses of the range monitor for lines 316-320, as in `extremes.contract`. The clauses about the list are
needed only if the list is not empty. -/
structure certificate_cells.ExtremesKept (M : ArithModel) (L0 H sLo sUp : Float64Val)
    (met : List certificate_cells.Cell) : Prop where
  kept_H : Rnd5aB.InNormRange ((3 / 2) * H.val)
  sum_fin : (M.add_rn (M.mul_rn (toFloat M (3 / 2)) H) L0).IsFin
  kept_far : Rnd5aB.InNormRange (L0.val / (M.add_rn (M.mul_rn (toFloat M (3 / 2)) H) L0).val)
  lists : met ≠ [] →
    Rnd5aB.InNormRange ((listMax (met.map fun K => K.ell)).val * sUp.val) ∧
    Rnd5aB.InNormRange ((M.mul_rn (listMax (met.map fun K => K.ell)) sUp).val * (margin M).val) ∧
    Rnd5aB.InNormRange ((listMin (met.map fun K => K.ell)).val * (certificate_cells.far M sLo L0 H).val) ∧
    Rnd5aB.InNormRange
      ((M.mul_rn (listMin (met.map fun K => K.ell)) (certificate_cells.far M sLo L0 H)).val / (margin M).val) ∧
    ∀ q : Fin 3, Rnd5aB.InNormRange ((listMax (met.map fun K => K.ch q)).val * (margin M).val)

/-- Line 316: the lower bound of `s` in the square is finite and positive. -/
private lemma far_pos_of (M : ArithModel) {sLo L0 H : Float64Val} (sLo_fin : sLo.IsFin) (L0_fin : L0.IsFin)
    (L0_pos : 0 < L0.val) (H_pos : 0 < H.val)
    (sum_fin : (M.add_rn (M.mul_rn (toFloat M (3 / 2)) H) L0).IsFin)
    (kept_far : Rnd5aB.InNormRange (L0.val / (M.add_rn (M.mul_rn (toFloat M (3 / 2)) H) L0).val)) :
    (certificate_cells.far M sLo L0 H).IsFin ∧ 0 < (certificate_cells.far M sLo L0 H).val := by
  have hsum := add_rn_isFin_args M sum_fin
  have ht : (toFloat M (3 / 2)).IsFin ∧ 0 ≤ (toFloat M (3 / 2)).val := by
    have h := lit_val M (x := 3 / 2) (by
      rw [abs_of_nonneg (by norm_num)]
      exact le_trans (by norm_num : (3 / 2 : ℝ) ≤ 10 ^ 100) ten_pow_100_le_omegaMax)
    have e : toFloat M (3 / 2) = lit M (3 / 2) := rfl
    rw [e]
    exact ⟨h.1, by rw [h.2]; exact rn_nonneg M (by norm_num)⟩
  have hm0 : 0 ≤ (M.mul_rn (toFloat M (3 / 2)) H).val := by
    rw [mul_rn_val M hsum.1]
    exact rn_nonneg M (mul_nonneg ht.2 H_pos.le)
  have hge : L0.val ≤ (M.add_rn (M.mul_rn (toFloat M (3 / 2)) H) L0).val := by
    rw [add_rn_val M sum_fin]
    exact le_rn_of_le M (isFloat64Unbounded_val L0_fin) (le_add_of_nonneg_left hm0)
  have hpos := lt_of_lt_of_le L0_pos hge
  have h1 := rn_pos_of_inRange M (div_pos L0_pos hpos) kept_far
  have e := div_rn_finite M L0_fin sum_fin hpos.ne'
  have hq : (M.div_rn L0 (M.add_rn (M.mul_rn (toFloat M (3 / 2)) H) L0)).IsFin := by
    rw [e, roundRNVal_isFin_iff]; exact h1.2
  have hv : 0 < (M.div_rn L0 (M.add_rn (M.mul_rn (toFloat M (3 / 2)) H) L0)).val := by
    have hq' := hq
    rw [e] at hq' ⊢; rw [roundRNVal_val M hq']; exact h1.1
  have hmax := pyMax_fin sLo_fin hq
  exact ⟨hmax.1, lt_of_lt_of_le hv hmax.2.2.1⟩

/-- Lines 316 and 318 of the upper length: finite and positive. -/
private lemma ell_hi_pos (M : ArithModel) (outside : Bool) {a sUp cex : Float64Val} (a_fin : a.IsFin)
    (a_pos : 0 < a.val) (sUp_fin : sUp.IsFin) (sUp_pos : 0 < sUp.val) (cex_fin : cex.IsFin)
    (kept_1 : Rnd5aB.InNormRange (a.val * sUp.val))
    (kept_2 : Rnd5aB.InNormRange ((M.mul_rn a sUp).val * (margin M).val)) :
    (meshEllHi M outside a sUp cex).IsFin ∧ 0 < (meshEllHi M outside a sUp cex).val := by
  have hm := margin_pos M
  have h1 := rn_pos_of_inRange M (mul_pos a_pos sUp_pos) kept_1
  have e1 := mul_rn_finite M a_fin sUp_fin
  have f1 : (M.mul_rn a sUp).IsFin := by rw [e1, roundRNVal_isFin_iff]; exact h1.2
  have v1 : (M.mul_rn a sUp).val = M.rn (a.val * sUp.val) := by
    rw [e1] at f1 ⊢; exact roundRNVal_val M f1
  have h2 := rn_pos_of_inRange M (mul_pos (v1 ▸ h1.1) hm.2) kept_2
  have e2 := mul_rn_finite M f1 hm.1
  have f2 : (M.mul_rn (M.mul_rn a sUp) (margin M)).IsFin := by rw [e2, roundRNVal_isFin_iff]; exact h2.2
  have v2 : 0 < (M.mul_rn (M.mul_rn a sUp) (margin M)).val := by
    rw [e2] at f2 ⊢; rw [roundRNVal_val M f2]; exact h2.1
  unfold meshEllHi
  dsimp only
  split
  · refine ⟨(pyMax_fin f2 cex_fin).1, ?_⟩
    exact lt_of_lt_of_le v2 (pyMax_fin f2 cex_fin).2.1
  · exact ⟨f2, v2⟩

/-- Line 320, one charge: the raised maximum pays for `1 + 90000 u`. It needs no point of the cell. -/
private lemma charge_ge (M : ArithModel) {chs : List Float64Val} {chK : Float64Val} (chs_fin : ∀ c ∈ chs, c.IsFin)
    (chK_nonneg : 0 ≤ chK.val) (chK_mem : chK ∈ chs)
    (kept : Rnd5aB.InNormRange ((listMax chs).val * (margin M).val)) :
    (1 + 90000 * u) * chK.val ≤ (certificate_cells.charge M chs).val := by
  have hch := foldl_max chs float64Zero isFin_float64Zero chs_fin
  have hle : chK.val ≤ (listMax chs).val := hch.2.2 _ chK_mem
  have hm := margin_pos M
  have hu0 := u_nonneg
  have h1u := one_sub_u_nonneg
  have fin : (M.mul_rn (listMax chs) (margin M)).IsFin := by
    rw [mul_rn_finite M (a := listMax chs) hch.1 hm.1, roundRNVal_isFin_iff]
    exact abs_rn_le_omegaMax M kept.2
  have val : (certificate_cells.charge M chs).val = M.rn ((listMax chs).val * (margin M).val) :=
    mul_rn_val M fin
  have hc : (1 - u) * (1 / 10 ^ 11) ≤ (c11 M).val := by
    have h := lit_val M (x := 1 / 10 ^ 11) (by
      rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) one_le_omegaMax)
    have e : c11 M = lit M (1 / 10 ^ 11) := rfl
    rw [e, h.2]
    have r := NSOrbit.KitFloat.rn_rel_err M (x := 1 / 10 ^ 11) (Or.inr (by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -40)) (by norm_num)))
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 11)] at r
    have := (abs_le.1 r).1
    linarith
  have hc0 : 0 ≤ (c11 M).val := le_trans (mul_nonneg h1u (by norm_num)) hc
  have hmg : (1 - u) * (1 + (1 - u) * (1 / 10 ^ 11)) ≤ (margin M).val := by
    have hfin := hm.1
    have hv : (margin M).val = M.rn (1 + (c11 M).val) := by
      unfold margin at hfin ⊢
      rw [add_rn_val M hfin, val_float64One]
    have r := NSOrbit.KitFloat.rn_rel_err M (x := 1 + (c11 M).val) (Or.inr (by
      rw [abs_of_nonneg (by linarith)]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ 0))
        (by rw [zpow_zero]; linarith)))
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + (c11 M).val)] at r
    have h2 := (abs_le.1 r).1
    rw [hv]
    refine le_trans (mul_le_mul_of_nonneg_left
      (show 1 + (1 - u) * (1 / 10 ^ 11) ≤ 1 + (c11 M).val by linarith) h1u) ?_
    linarith
  have hnum : 1 + 90000 * u ≤ (1 - u) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 11))) := by
    unfold u; norm_num
  have hL : 0 ≤ (listMax chs).val := le_trans chK_nonneg hle
  have hP : 0 ≤ (listMax chs).val * (margin M).val := mul_nonneg hL hm.2.le
  have r := NSOrbit.KitFloat.rn_rel_err M kept.1
  rw [abs_of_nonneg hP] at r
  have h3 := (abs_le.1 r).1
  rw [val]
  calc (1 + 90000 * u) * chK.val
      ≤ ((1 - u) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 11)))) * (listMax chs).val :=
        mul_le_mul hnum hle chK_nonneg (le_trans (by linarith) hnum)
    _ = (1 - u) * ((listMax chs).val * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 11)))) := by ring
    _ ≤ (1 - u) * ((listMax chs).val * (margin M).val) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmg hL) h1u
    _ ≤ M.rn ((listMax chs).val * (margin M).val) := by linarith

/-- The whole step, conclusions 2 to 7 of the page, for one mesh cell `Z`. A point of `Z` is given by `R = L0 t/(1-t)`
and `x`; its distance to the axis is `R sqrt(1 - x^2)`, its height `R x`, and `s = 1 - t = L0 / (R + L0)`.
In this order: the corners are bounds; a point with distance or height `≥ H` makes `outside` true; in the last ring the
upper corners are `+∞`; if a point of `Z` lies in the box of `K`, then `K` is in the list and `ell_lo ≤ ell_K s ≤
ell_hi`; every `K` of the list has its charges paid, with the factor `1 + 90000 u`; an empty list gives charges 0,
both lengths `cex`, and occurs only outside; outside, `cex` lies between the lengths; both lengths are positive;
`zone_min` is 1. -/
theorem certificate_cells.contract (M : ArithModel) {L0 bi bnext xj xnext sLo sUp H cex : Float64Val}
    {top : Bool} {cells : List certificate_cells.Cell}
    -- the mesh and the data are finite (tests: `weights/tail.py:82, 268-271`)
    (L0_fin : L0.IsFin) (bi_fin : bi.IsFin) (bnext_fin : bnext.IsFin) (xj_fin : xj.IsFin) (xnext_fin : xnext.IsFin)
    (H_fin : H.IsFin) (L0_pos : 0 < L0.val)
    (cells_fin : ∀ K ∈ cells, K.r1.IsFin ∧ K.r2.IsFin ∧ K.z1.IsFin ∧ K.z2.IsFin ∧ K.ell.IsFin ∧ ∀ q, (K.ch q).IsFin)
    -- page, Assumes: lengths > 0, charges ≥ 0 (test: line 269)
    (ell_pos : ∀ K ∈ cells, 0 < K.ell.val) (ch_nonneg : ∀ K ∈ cells, ∀ q, 0 ≤ (K.ch q).val)
    -- `H` is the largest `r2` and the largest `z2` of the boxes (lines 270-271). `H > 0`: line 269 passes only if
    -- every length is > 0 and every box is >= 0, and the length is made from `r2 - r1` (`cells/suprema_stage.py:69-70`)
    (boxes_le : ∀ K ∈ cells, K.r2.val ≤ H.val ∧ K.z2.val ≤ H.val) (H_pos : 0 < H.val)
    -- there is one level (`weights/functions.py:73`), so every zone is 1 (test: lines 283-285)
    (zone_one : ∀ K ∈ cells, K.zone = float64One)
    -- contract of `tail_enclosures` / test at line 82: the mesh
    (bi_nonneg : 0 ≤ bi.val) (bi_lt : bi.val < bnext.val) (bnext_le : bnext.val ≤ 1) (top_iff : top = true ↔ bnext.val = 1)
    (xj_nonneg : 0 ≤ xj.val) (xj_lt : xj.val < xnext.val) (xnext_le : xnext.val ≤ 1)
    -- page, Assumes: `1 - x ≥ 1e-4` for mesh points `x < 1` (`_check_potentials`, conclusion 4)
    (xj_far : 0 < xj.val → 1 / 10 ^ 4 ≤ 1 - xj.val) (xnext_far : xnext.val < 1 → 1 / 10 ^ 4 ≤ 1 - xnext.val)
    -- contract of `tail_enclosures`: `s_lo`, `s_up` of this ring are finite and within one rounding
    (sLo_fin : sLo.IsFin) (sUp_fin : sUp.IsFin) (sLo_count : HasCount 1 (1 - bnext.val) sLo.val)
    (sUp_count : HasCount 1 (1 - bi.val) sUp.val)
    -- page, Assumes: `cex > 0` (test: line 315)
    (cex_fin : cex.IsFin) (cex_pos : 0 < cex.val)
    -- page, Assumes: underflow (test: range monitor); overflow is reported by the same monitor
    (corners_kept : certificate_cells.CornersKept M L0 bi bnext xj xnext top)
    (kept : certificate_cells.ExtremesKept M L0 H sLo sUp
      (certificate_cells M L0 bi bnext xj xnext top sLo sUp H cex cells).met)
    -- the test at lines 304-306: a mesh cell inside the square is met
    (inside_met : (certificate_cells M L0 bi bnext xj xnext top sLo sUp H cex cells).outside = false →
      (certificate_cells M L0 bi bnext xj xnext top sLo sUp H cex cells).met ≠ [])
    -- the test at line 321
    (ell_hi_fin : (certificate_cells M L0 bi bnext xj xnext top sLo sUp H cex cells).ell_hi.IsFin)
    (ell_lo_fin : (certificate_cells M L0 bi bnext xj xnext top sLo sUp H cex cells).ell_lo.IsFin) :
    let Z := certificate_cells M L0 bi bnext xj xnext top sLo sUp H cex cells
    (∀ R x : ℝ, L0.val * bi.val / (1 - bi.val) ≤ R → (top = false → R ≤ L0.val * bnext.val / (1 - bnext.val)) →
      xj.val ≤ x → x ≤ xnext.val →
      let rho := R * Real.sqrt (1 - x ^ 2)
      let z := R * x
      let s := L0.val / (R + L0.val)
      (Z.rho_low.val ≤ rho ∧ (Z.rho_high = .posInf ∨ (Z.rho_high.IsFin ∧ rho ≤ Z.rho_high.val)) ∧
        Z.z_low.val ≤ z ∧ (Z.z_high = .posInf ∨ (Z.z_high.IsFin ∧ z ≤ Z.z_high.val))) ∧
      ((H.val ≤ rho ∨ H.val ≤ z) → Z.outside = true) ∧
      (∀ K ∈ cells, K.r1.val ≤ rho → rho ≤ K.r2.val → K.z1.val ≤ z → z ≤ K.z2.val →
        K ∈ Z.met ∧ Z.ell_lo.val ≤ K.ell.val * s ∧ K.ell.val * s ≤ Z.ell_hi.val)) ∧
    (top = true → Z.rho_high = .posInf ∧ Z.z_high = .posInf) ∧
    (∀ K ∈ Z.met, ∀ q, (1 + 90000 * u) * (K.ch q).val ≤ (Z.charges q).val) ∧
    (Z.met = [] → Z.outside = true ∧ Z.ell_hi = cex ∧ Z.ell_lo = cex ∧ ∀ q, (Z.charges q).val = 0) ∧
    (Z.outside = true → Z.ell_lo.val ≤ cex.val ∧ cex.val ≤ Z.ell_hi.val) ∧
    0 < Z.ell_lo.val ∧ 0 < Z.ell_hi.val ∧
    Z.zone_min = float64One := by
  intro Z
  have mem_cells : ∀ K ∈ Z.met, K ∈ cells := fun K hK => (List.mem_filter.1 hK).1
  have far := far_pos_of M sLo_fin L0_fin L0_pos H_pos kept.sum_fin kept.kept_far
  have one_bi : 0 < 1 - bi.val := by linarith
  have sLoE_nonneg : 0 ≤ 1 - bnext.val := by linarith
  have sUp_pos : 0 < sUp.val := by
    obtain ⟨ρ, h1, _, e⟩ := sUp_count
    rw [e]
    exact mul_pos one_bi (lt_of_lt_of_le (pow_pos one_sub_u_pos _) h1)
  have sUp_nonneg := sUp_pos.le
  -- the list and each of its columns
  have ells_fin : ∀ l ∈ Z.met.map (fun K => K.ell), l.IsFin := by
    intro l hl
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hl
    exact (cells_fin K (mem_cells K hK)).2.2.2.2.1
  have ells_pos : ∀ l ∈ Z.met.map (fun K => K.ell), 0 < l.val := by
    intro l hl
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hl
    exact ell_pos K (mem_cells K hK)
  have chs_fin : ∀ q, ∀ c ∈ Z.met.map (fun K => K.ch q), c.IsFin := by
    intro q c hc
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hc
    exact (cells_fin K (mem_cells K hK)).2.2.2.2.2 q
  have chs_nonneg : ∀ q, ∀ c ∈ Z.met.map (fun K => K.ch q), 0 ≤ c.val := by
    intro q c hc
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hc
    exact ch_nonneg K (mem_cells K hK) q
  have empty : Z.met = [] → Z.outside = true ∧ Z.ell_hi = cex ∧ Z.ell_lo = cex ∧ ∀ q, (Z.charges q).val = 0 := by
    intro he
    have ho : Z.outside = true := by
      cases h : Z.outside with
      | true => rfl
      | false => exact absurd he (inside_met h)
    have h := certificate_cells.extremes.contract_empty M (sLo := sLo) (L0 := L0) (H := H) sUp_fin sUp_nonneg cex_fin
      cex_pos far
    refine ⟨ho, ?_, ?_, fun q => ?_⟩
    · change certificate_cells.ell_hi M Z.outside (Z.met.map fun K => K.ell) sUp cex = cex
      rw [ho, he]; exact h.1
    · change certificate_cells.ell_lo M Z.outside (Z.met.map fun K => K.ell) sLo L0 H cex = cex
      rw [ho, he]; exact h.2.1
    · change (certificate_cells.charge M (Z.met.map fun K => K.ch q)).val = 0
      rw [he]; exact h.2.2
  refine ⟨?_, ?_, ?_, empty, ?_, ?_⟩
  · intro R x R_low R_high x_low x_high rho z s
    have corners := fun (r1 r2 z1 z2 : Float64Val) (h1 : r1.IsFin) (h2 : r2.IsFin) (h3 : z1.IsFin) (h4 : z2.IsFin) =>
      certificate_cells.corners.contract M (r1 := r1) (r2 := r2) (z1 := z1) (z2 := z2) (H := H) (top := top)
        (R := R) (x := x) L0_fin bi_fin bnext_fin xj_fin xnext_fin h1 h2 h3 h4 H_fin L0_pos bi_nonneg bi_lt bnext_le
        top_iff xj_nonneg xj_lt xnext_le xj_far xnext_far R_low R_high x_low x_high corners_kept
    have c := corners float64Zero float64Zero float64Zero float64Zero isFin_float64Zero isFin_float64Zero
      isFin_float64Zero isFin_float64Zero
    refine ⟨⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩, c.2.2.2.2.2.1, fun K hK k1 k2 k3 k4 => ?_⟩
    have fin := cells_fin K hK
    have hmet : K ∈ Z.met := List.mem_filter.2
      ⟨hK, (corners K.r1 K.r2 K.z1 K.z2 fin.1 fin.2.1 fin.2.2.1 fin.2.2.2.1).2.2.2.2.1 k1 k2 k3 k4⟩
    refine ⟨hmet, ?_⟩
    have R_nonneg : 0 ≤ R := le_trans (div_nonneg (mul_nonneg L0_pos.le bi_nonneg) one_bi.le) R_low
    have x_nonneg : 0 ≤ x := le_trans xj_nonneg x_low
    have x_le : x ≤ 1 := le_trans x_high xnext_le
    have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hR : Real.sqrt (rho ^ 2 + z ^ 2) = R := by
      have e : rho ^ 2 + z ^ 2 = R ^ 2 := by
        change (R * Real.sqrt (1 - x ^ 2)) ^ 2 + (R * x) ^ 2 = R ^ 2
        rw [mul_pow, Real.sq_sqrt hx2]; ring
      rw [e, Real.sqrt_sq R_nonneg]
    have hden : 0 < R + L0.val := add_pos_of_nonneg_of_pos R_nonneg L0_pos
    have s_high : L0.val / (R + L0.val) ≤ 1 - bi.val := by
      rw [div_le_iff₀ hden]
      have h := (div_le_iff₀ one_bi).1 R_low
      nlinarith
    have s_low : 1 - bnext.val ≤ L0.val / (R + L0.val) := by
      rcases bnext_le.lt_or_eq with h | h
      · have ht : top = false := by
          cases e : top with
          | false => rfl
          | true => exact absurd (top_iff.1 e) h.ne
        have h1 := (le_div_iff₀ (by linarith : 0 < 1 - bnext.val)).1 (R_high ht)
        rw [le_div_iff₀ hden]
        nlinarith
      · rw [h, sub_self]; exact div_nonneg L0_pos.le hden.le
    have hne : Z.met ≠ [] := List.ne_nil_of_mem hmet
    have k := kept.lists hne
    have ext := certificate_cells.extremes.contract M Z.outside (ells := Z.met.map fun K => K.ell)
      (chs := Z.met.map fun K => K.ch 0) (sLo := sLo) (sUp := sUp) (L0 := L0) (H := H) (cex := cex) (ellK := K.ell)
      (chK := K.ch 0) (sLoE := 1 - bnext.val) (sUpE := 1 - bi.val) (r := rho) (z := z)
      ells_fin (chs_fin 0) ells_pos (chs_nonneg 0) (List.mem_map.2 ⟨K, hmet, rfl⟩) (List.mem_map.2 ⟨K, hmet, rfl⟩)
      sLo_fin sUp_fin sLoE_nonneg (by linarith) sLo_count sUp_count L0_fin H_fin cex_fin L0_pos H_pos cex_pos
      (mul_nonneg R_nonneg (Real.sqrt_nonneg _)) (le_trans k2 (boxes_le K hK).1) (mul_nonneg R_nonneg x_nonneg)
      (le_trans k4 (boxes_le K hK).2) (by rw [hR]; exact s_low) (by rw [hR]; exact s_high) ell_hi_fin ell_lo_fin
      kept.kept_H kept.sum_fin kept.kept_far k.1 k.2.1 k.2.2.1 k.2.2.2.1 (k.2.2.2.2 0)
    rw [hR] at ext
    exact ⟨ext.1, ext.2.1⟩
  · intro ht
    have h := corners_top M L0 bi bnext xj xnext_fin (lt_of_le_of_lt xj_nonneg xj_lt)
    subst ht
    exact h
  · intro K hK q
    have k := kept.lists (List.ne_nil_of_mem hK)
    exact charge_ge M (chs_fin q) (ch_nonneg K (mem_cells K hK) q) (List.mem_map.2 ⟨K, hK, rfl⟩) (k.2.2.2.2 q)
  · intro ho
    have hm := margin_pos M
    constructor
    · have e : Z.ell_lo = pyMin (M.div_rn (M.mul_rn (listMin (Z.met.map fun K => K.ell))
          (certificate_cells.far M sLo L0 H)) (margin M)) cex := by
        change meshEllLo M Z.outside _ _ cex = _
        rw [ho]; rfl
      have f : Z.ell_lo.IsFin := ell_lo_fin
      rw [e] at f ⊢
      unfold pyMin at f ⊢
      split at f
      · rename_i h
        rw [if_pos h]
      · rename_i h
        rw [if_neg h]
        obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin f
        obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin cex_fin
        rw [ea, eb] at h ⊢
        exact not_lt.1 h
    · have e : Z.ell_hi = pyMax (M.mul_rn (M.mul_rn (listMax (Z.met.map fun K => K.ell)) sUp) (margin M)) cex := by
        change meshEllHi M Z.outside _ sUp cex = _
        rw [ho]; rfl
      have f : Z.ell_hi.IsFin := ell_hi_fin
      rw [e] at f ⊢
      unfold pyMax at f ⊢
      split at f
      · rename_i h
        rw [if_pos h]
      · rename_i h
        rw [if_neg h]
        obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin f
        obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin cex_fin
        rw [ea, eb] at h ⊢
        exact not_lt.1 h
  · have pos : 0 < Z.ell_lo.val ∧ 0 < Z.ell_hi.val := by
      by_cases he : Z.met = []
      · have h := empty he
        rw [h.2.1, h.2.2.1]; exact ⟨cex_pos, cex_pos⟩
      · have k := kept.lists he
        have ne : Z.met.map (fun K => K.ell) ≠ [] := fun h => he (List.map_eq_nil_iff.1 h)
        have hmin := listMin_spec ells_fin ne
        have hmax := foldl_max _ float64Zero isFin_float64Zero ells_fin
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ ne
        have max_pos : 0 < (listMax (Z.met.map fun K => K.ell)).val := lt_of_lt_of_le (ells_pos l hl) (hmax.2.2 l hl)
        exact ⟨(ell_lo_pos M Z.outside hmin.1 (ells_pos _ hmin.2.2) far.1 far.2 cex_fin cex_pos k.2.2.1 k.2.2.2.1).2,
          (ell_hi_pos M Z.outside hmax.1 max_pos sUp_fin sUp_pos cex_fin k.1 k.2.1).2⟩
    refine ⟨pos.1, pos.2, ?_⟩
    change (if Z.outside then float64One else (Z.met.map fun K => K.zone).foldl pyMin (toFloat M 99)) = float64One
    cases ho : Z.outside with
    | true => rfl
    | false =>
      have h99 : (toFloat M 99).IsFin ∧ 2 ≤ (toFloat M 99).val := by
        have h := lit_val M (x := 99) (by
          rw [abs_of_nonneg (by norm_num)]
          exact le_trans (by norm_num : (99 : ℝ) ≤ 10 ^ 100) ten_pow_100_le_omegaMax)
        have e : toFloat M 99 = lit M 99 := rfl
        rw [e]
        refine ⟨h.1, ?_⟩
        rw [h.2]
        refine le_rn_of_le M ?_ (by norm_num)
        have := isFloat64Unbounded_zpow (e := 1) (by norm_num)
        simpa using this
      have ones : ∀ b ∈ Z.met.map (fun K => K.zone), b = float64One := by
        intro b hb
        obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hb
        exact zone_one K (mem_cells K hK)
      have h := foldl_min (Z.met.map fun K => K.zone) (toFloat M 99) h99.1
        (fun b hb => by rw [ones b hb]; exact isFin_float64One)
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil (Z.met.map fun K => K.zone)
        (fun e => inside_met ho (List.map_eq_nil_iff.1 e))
      have hb1 := h.2.2.1 b hb
      rw [ones b hb, val_float64One] at hb1
      rcases h.2.2.2 with e | e
      · rw [e] at hb1; linarith [h99.2]
      · exact ones _ e

/-! ### The assumptions can hold together -/

private lemma inRange_zero : Rnd5aB.InNormRange 0 := ⟨Or.inl rfl, by rw [abs_zero]; exact omegaMax_nonneg⟩

private lemma inRange_of {x : ℝ} (h1 : (2 : ℝ) ^ (-10 : ℤ) ≤ x) (h2 : x ≤ 4) : Rnd5aB.InNormRange x := by
  have h0 : 0 ≤ x := le_trans (zpow_nonneg (by norm_num) _) h1
  refine ⟨Or.inr ?_, ?_⟩
  · rw [abs_of_nonneg h0]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -10)) h1
  · rw [abs_of_nonneg h0]
    exact le_trans h2 (le_trans (by norm_num : (4 : ℝ) ≤ 10 ^ 100) ten_pow_100_le_omegaMax)

private lemma inRange_one : Rnd5aB.InNormRange 1 := inRange_of (by norm_num) (by norm_num)

private lemma exact_of {x : ℝ} (h : IsFloat64 x) (M : ArithModel) : roundRNVal M.rn M.rn_mem x = .finite x h :=
  roundRNVal_eq_self M h

private lemma rounded_zero (M : ArithModel) : roundRNVal M.rn M.rn_mem 0 = float64Zero :=
  exact_of isFloat64_zero M

private lemma rounded_one (M : ArithModel) : roundRNVal M.rn M.rn_mem 1 = float64One :=
  exact_of isFloat64_one M

/-- `corners.contract`: the only ring `[0, 1]` in `t`, the only interval `[0, 1]` in `x`, the point `(0, 0)`. -/
private lemma corners_example (M : ArithModel) :
    certificate_cells.CornersKept M float64One float64Zero float64One float64Zero float64One true ∧
    (certificate_cells.corners M float64One float64Zero float64One float64Zero float64One true).1.val
      ≤ 0 * Real.sqrt (1 - 0 ^ 2) := by
  have s10 : M.sub_rn float64One float64Zero = float64One := by
    rw [sub_rn_finite M isFin_float64One isFin_float64Zero, val_float64One, val_float64Zero, sub_zero, rounded_one]
  have s11 : M.sub_rn float64One float64One = float64Zero := by
    rw [sub_rn_finite M isFin_float64One isFin_float64One, sub_self, rounded_zero]
  have m10 : M.mul_rn float64One float64Zero = float64Zero := mul_rn_zero_right M isFin_float64One
  have m00 : M.mul_rn float64Zero float64Zero = float64Zero := mul_rn_zero_left M isFin_float64Zero
  have m01 : M.mul_rn float64Zero float64One = float64Zero := mul_rn_zero_left M isFin_float64One
  have m11 : M.mul_rn float64One float64One = float64One := by
    rw [mul_rn_finite M isFin_float64One isFin_float64One, val_float64One, mul_one, rounded_one]
  have d01 : M.div_rn float64Zero float64One = float64Zero := by
    rw [div_rn_finite M isFin_float64Zero isFin_float64One (by rw [val_float64One]; exact one_ne_zero),
      val_float64Zero, zero_div, rounded_zero]
  have q0 : M.sqrt_rn float64Zero = float64Zero := by
    rw [M.sqrt_rn_eq]
    simp [float64Zero, rounded_zero]
  have q1 : M.sqrt_rn float64One = float64One := by
    rw [M.sqrt_rn_eq]
    simp [float64One, roundRNVal_eq_self M isFloat64_one]
  have h12 : (c12 M).IsFin ∧ 0 ≤ (c12 M).val ∧ (c12 M).val ≤ 1 := by
    have h := lit_val M (x := 1 / 10 ^ 12) (by
      rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) one_le_omegaMax)
    have e : c12 M = lit M (1 / 10 ^ 12) := rfl
    rw [e]
    exact ⟨h.1, by rw [h.2]; exact rn_nonneg M (by positivity),
      by rw [h.2]; exact rn_le_of_le M isFloat64Unbounded_one (by norm_num)⟩
  have lo : (M.sub_rn float64One (c12 M)).IsFin := by
    rw [sub_rn_finite M isFin_float64One h12.1, val_float64One, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M ?_
    rw [abs_of_nonneg (by linarith [h12.2.2])]
    exact le_trans (by linarith [h12.2.1]) one_le_omegaMax
  have mlo : M.mul_rn float64Zero (M.sub_rn float64One (c12 M)) = float64Zero := mul_rn_zero_left M lo
  have c1 : (certificate_cells.corners M float64One float64Zero float64One float64Zero float64One true).1
      = float64Zero := by
    change M.mul_rn (M.mul_rn (M.div_rn (M.mul_rn float64One float64Zero) (M.sub_rn float64One float64Zero))
      (M.sqrt_rn (M.sub_rn float64One (M.mul_rn float64One float64One)))) (M.sub_rn float64One (c12 M)) = _
    rw [m10, s10, d01, m11, s11, q0, m00, mlo]
  have c3 : (certificate_cells.corners M float64One float64Zero float64One float64Zero float64One true).2.2.1
      = float64Zero := by
    change M.mul_rn (M.mul_rn (M.div_rn (M.mul_rn float64One float64Zero) (M.sub_rn float64One float64Zero))
      float64Zero) (M.sub_rn float64One (c12 M)) = _
    rw [m10, s10, d01, m00, mlo]
  have kept : certificate_cells.CornersKept M float64One float64Zero float64One float64Zero float64One true := by
    refine ⟨⟨by rw [c1]; exact isFin_float64Zero, by rw [c3]; exact isFin_float64Zero⟩, fun h => (by cases h),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [val_float64One, val_float64Zero, mul_zero]; exact inRange_zero
    · rw [m10, val_float64Zero, zero_div]; exact inRange_zero
    · rw [val_float64One, mul_one]; exact inRange_one
    · rw [val_float64Zero, mul_zero]; exact inRange_zero
    · rw [m11, s11, val_float64Zero, Real.sqrt_zero]; exact inRange_zero
    · rw [m00, s10, val_float64One, Real.sqrt_one]; exact inRange_one
    · rw [m10, s10, d01, val_float64Zero, zero_mul]; exact inRange_zero
    · rw [m10, s10, d01, m11, s11, q0, m00, val_float64Zero, zero_mul]; exact inRange_zero
    · rw [m10, s10, d01, val_float64Zero, zero_mul]; exact inRange_zero
    · rw [m10, s10, d01, m00, val_float64Zero, zero_mul]; exact inRange_zero
  refine ⟨kept, ?_⟩
  exact (certificate_cells.corners.contract M (L0 := float64One) (bi := float64Zero) (bnext := float64One)
    (xj := float64Zero) (xnext := float64One) (r1 := float64Zero) (r2 := float64Zero) (z1 := float64Zero)
    (z2 := float64Zero) (H := float64One) (top := true) (R := 0) (x := 0)
    isFin_float64One isFin_float64Zero isFin_float64One isFin_float64Zero isFin_float64One isFin_float64Zero
    isFin_float64Zero isFin_float64Zero isFin_float64Zero isFin_float64One (by simp [val_float64One])
    (by simp [val_float64Zero]) (by simp [val_float64Zero, val_float64One]) (by simp [val_float64One])
    (by simp [val_float64One]) (by simp [val_float64Zero]) (by simp [val_float64Zero, val_float64One])
    (by simp [val_float64One]) (fun h => absurd h (by simp [val_float64Zero]))
    (fun h => absurd h (by simp [val_float64One])) (by simp [val_float64Zero]) (fun h => by cases h)
    (by simp [val_float64Zero]) (by simp [val_float64One]) kept).1

/-- `margin` is finite and lies in `[1, 2]`. -/
private lemma margin_bounds (M : ArithModel) : (margin M).IsFin ∧ 1 ≤ (margin M).val ∧ (margin M).val ≤ 2 := by
  have hc : (c11 M).IsFin ∧ 0 ≤ (c11 M).val ∧ (c11 M).val ≤ 1 := by
    have h := lit_val M (x := 1 / 10 ^ 11) (by
      rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) one_le_omegaMax)
    have e : c11 M = lit M (1 / 10 ^ 11) := rfl
    rw [e]
    exact ⟨h.1, by rw [h.2]; exact rn_nonneg M (by positivity),
      by rw [h.2]; exact rn_le_of_le M isFloat64Unbounded_one (by norm_num)⟩
  have hfin : (margin M).IsFin := by
    unfold margin
    rw [add_rn_finite M isFin_float64One hc.1, val_float64One, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M ?_
    rw [abs_of_nonneg (by linarith [hc.2.1])]
    exact le_trans (by linarith [hc.2.2]) two_le_omegaMax
  have hv : (margin M).val = M.rn (1 + (c11 M).val) := by
    unfold margin at hfin ⊢
    rw [add_rn_val M hfin, val_float64One]
  refine ⟨hfin, ?_, ?_⟩
  · rw [hv]; exact le_rn_of_le M isFloat64Unbounded_one (by linarith [hc.2.1])
  · rw [hv]
    refine rn_le_of_le M ?_ (by linarith [hc.2.2])
    have := isFloat64Unbounded_zpow (e := 1) (by norm_num)
    simpa using this

/-- With `L0 = H = s_lo = 1` the lower bound far outside is 1. -/
private lemma far_one (M : ArithModel) :
    certificate_cells.far M float64One float64One float64One = float64One ∧
    (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One).IsFin ∧
    (2 : ℝ) ^ (-10 : ℤ) ≤ 1 / (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One).val ∧
    1 / (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One).val ≤ 1 := by
  have h32 : IsFloat64 (3 / 2) := by
    refine ⟨?_, ?_⟩
    · have := isFloat64Unbounded_of_mul_zpow (k := -1) (m := 3) (by norm_num) (by norm_num)
      norm_num at this ⊢; exact this
    · rw [abs_of_nonneg (by norm_num)]
      exact le_trans (by norm_num) two_le_omegaMax
  have h52 : IsFloat64 (5 / 2) := by
    refine ⟨?_, ?_⟩
    · have := isFloat64Unbounded_of_mul_zpow (k := -1) (m := 5) (by norm_num) (by norm_num)
      norm_num at this ⊢; exact this
    · rw [abs_of_nonneg (by norm_num)]
      exact le_trans (by norm_num : (5 / 2 : ℝ) ≤ 10 ^ 100) ten_pow_100_le_omegaMax
  have e1 : toFloat M (3 / 2) = .finite (3 / 2) h32 := exact_of h32 M
  have e2 : M.mul_rn (toFloat M (3 / 2)) float64One = .finite (3 / 2) h32 := by
    rw [e1, mul_rn_finite M (a := .finite (3 / 2) h32) trivial isFin_float64One, val_float64One, mul_one]
    exact exact_of h32 M
  have e3 : M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One = .finite (5 / 2) h52 := by
    rw [e2, add_rn_finite M (a := .finite (3 / 2) h32) trivial isFin_float64One, val_float64One]
    have : (Float64Val.finite (3 / 2) h32).val + 1 = 5 / 2 := by
      change (3 / 2 : ℝ) + 1 = 5 / 2
      norm_num
    rw [this]; exact exact_of h52 M
  have v3 : (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One).val = 5 / 2 := by rw [e3]; rfl
  have q : (M.div_rn float64One (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One)).IsFin ∧
      (M.div_rn float64One (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One)).val ≤ 1 := by
    have h0 : (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One).val ≠ 0 := by
      rw [v3]; norm_num
    have hf : (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One).IsFin := by rw [e3]; trivial
    have hr : |M.rn (1 / (5 / 2))| ≤ omegaMax := abs_rn_le_omegaMax M (by
      rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax)
    have h : (M.div_rn float64One (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One)).IsFin := by
      rw [div_rn_finite M isFin_float64One hf h0, val_float64One, v3, roundRNVal_isFin_iff]; exact hr
    refine ⟨h, ?_⟩
    have h' := h
    rw [div_rn_finite M isFin_float64One hf h0] at h' ⊢
    rw [roundRNVal_val M h', val_float64One, v3]
    exact rn_le_of_le M isFloat64Unbounded_one (by norm_num)
  refine ⟨?_, by rw [e3]; trivial, by rw [v3]; norm_num, by rw [v3]; norm_num⟩
  unfold certificate_cells.far meshFar pyMax
  rw [if_neg]
  intro h
  obtain ⟨y, hy, hey⟩ := exists_finite_of_isFin q.1
  rw [hey] at h
  have h1 : (1 : ℝ) < y := h
  have h2 := q.2
  rw [hey] at h2
  change y ≤ 1 at h2
  linarith

/-- `extremes.contract`: one certificate cell of length 1 with charges 0, the point `(0, 0)`, all other data 1. -/
example (M : ArithModel) :
    (certificate_cells.ell_lo M false [float64One] float64One float64One float64One float64One).val
      ≤ float64One.val * (float64One.val / (Real.sqrt (0 ^ 2 + 0 ^ 2) + float64One.val)) := by
  have hm := margin_bounds M
  have hfar := far_one M
  have m11 : M.mul_rn float64One float64One = float64One := by
    rw [mul_rn_finite M isFin_float64One isFin_float64One, val_float64One, mul_one, rounded_one]
  have mm : M.mul_rn float64One (margin M) = margin M := by
    have h := mul_rn_of_exact M (a := float64One) (b := margin M) isFin_float64One hm.1
      (by rw [val_float64One, one_mul]; exact isFloat64_val hm.1)
    exact eq_of_isFin_val (by rw [h]; trivial) hm.1 (by rw [h]; change float64One.val * _ = _; rw [val_float64One, one_mul])
  have emax : listMax [float64One] = float64One := by
    unfold listMax
    rw [List.foldl_cons, List.foldl_nil]
    unfold pyMax
    rw [if_pos (show flt float64Zero float64One from zero_lt_one' ℝ)]
  have emin : listMin [float64One] = float64One := by
    unfold listMin
    rw [List.foldl_cons, List.foldl_nil]
    unfold pyMin
    rw [if_pos (show flt float64One .posInf from trivial)]
  have ech : listMax [float64Zero] = float64Zero := by
    unfold listMax
    rw [List.foldl_cons, List.foldl_nil]
    unfold pyMax
    split <;> rfl
  have ehi : certificate_cells.ell_hi M false [float64One] float64One float64One = margin M := by
    unfold certificate_cells.ell_hi meshEllHi
    rw [emax, m11, mm]
    rfl
  have elo : certificate_cells.ell_lo M false [float64One] float64One float64One float64One float64One
      = M.div_rn float64One (margin M) := by
    unfold certificate_cells.ell_lo meshEllLo
    rw [emin, hfar.1, m11]
    rfl
  have hm0 : (margin M).val ≠ 0 := by
    intro h; have := hm.2.1; rw [h] at this; linarith
  have hinv : (2 : ℝ) ^ (-10 : ℤ) ≤ 1 / (margin M).val ∧ 1 / (margin M).val ≤ 4 := by
    have h0 : 0 < (margin M).val := lt_of_lt_of_le one_pos hm.2.1
    refine ⟨le_trans (by norm_num : (2 : ℝ) ^ (-10 : ℤ) ≤ 1 / 2) (one_div_le_one_div_of_le h0 hm.2.2), ?_⟩
    exact le_trans ((div_le_one h0).2 hm.2.1) (by norm_num)
  have elof : (M.div_rn float64One (margin M)).IsFin := by
    rw [div_rn_finite M isFin_float64One hm.1 hm0, val_float64One, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M ?_
    rw [abs_of_nonneg (le_trans (zpow_nonneg (by norm_num) _) hinv.1)]
    exact le_trans hinv.2 (le_trans (by norm_num : (4 : ℝ) ≤ 10 ^ 100) ten_pow_100_le_omegaMax)
  have count : HasCount 1 (1 : ℝ) float64One.val := by
    refine ⟨1, ?_, ?_, by rw [val_float64One, mul_one]⟩
    · simpa using one_sub_u_le_one
    · rw [pow_one]
      have h : 0 < 1 - u := one_sub_u_pos
      exact (one_le_inv₀ h).2 one_sub_u_le_one
  have s1 : float64One.val / (Real.sqrt (0 ^ 2 + 0 ^ 2) + float64One.val) = 1 := by
    rw [val_float64One]; norm_num
  exact (certificate_cells.extremes.contract M false (ells := [float64One]) (chs := [float64Zero])
    (sLo := float64One) (sUp := float64One) (L0 := float64One) (H := float64One) (cex := float64One)
    (ellK := float64One) (chK := float64Zero) (sLoE := 1) (sUpE := 1) (r := 0) (z := 0)
    (by simp [isFin_float64One]) (by simp [isFin_float64Zero]) (by simp [val_float64One])
    (by simp [val_float64Zero]) List.mem_cons_self List.mem_cons_self isFin_float64One isFin_float64One
    zero_le_one le_rfl count count isFin_float64One isFin_float64One isFin_float64One (by simp [val_float64One])
    (by simp [val_float64One]) (by simp [val_float64One]) le_rfl (by simp [val_float64One]) le_rfl
    (by simp [val_float64One]) s1.ge s1.le
    (by rw [ehi]; exact hm.1) (by rw [elo]; exact elof)
    (by rw [val_float64One, mul_one]; exact inRange_of (by norm_num) (by norm_num))
    hfar.2.1
    (by rw [val_float64One]; exact inRange_of hfar.2.2.1 (le_trans hfar.2.2.2 (by norm_num)))
    (by rw [emax, val_float64One, mul_one]; exact inRange_one)
    (by rw [emax, m11, val_float64One, one_mul]
        exact inRange_of (le_trans (by norm_num) hm.2.1) (le_trans hm.2.2 (by norm_num)))
    (by rw [emin, hfar.1, val_float64One, mul_one]; exact inRange_one)
    (by rw [emin, hfar.1, m11, val_float64One]; exact inRange_of hinv.1 hinv.2)
    (by rw [ech, val_float64Zero, zero_mul]; exact inRange_zero)).1

/-- `extremes.contract_empty`: all data 1. -/
example (M : ArithModel) := certificate_cells.extremes.contract_empty M (sLo := float64One) (sUp := float64One)
  (L0 := float64One) (H := float64One) (cex := float64One) isFin_float64One (by simp [val_float64One])
  isFin_float64One (by simp [val_float64One])
  (by rw [(far_one M).1]; exact ⟨isFin_float64One, by simp [val_float64One]⟩)

/-- `certificate_cells.contract`: the data of `corners_example`, one certificate cell `[0, 1] × [0, 1]` of length 1
and zone 1 with charges 0, `H = cex = 1`, `s_lo = 0` and `s_up = 1` (the only ring). -/
example (M : ArithModel) :
    let K : certificate_cells.Cell :=
      ⟨float64Zero, float64One, float64Zero, float64One, float64One, float64One, fun _ => float64Zero⟩
    0 < (certificate_cells M float64One float64Zero float64One float64Zero float64One true float64Zero float64One
      float64One float64One [K]).ell_lo.val := by
  intro K
  have hc := corners_example M
  have hm := margin_bounds M
  have hfar1 := far_one M
  have m11 : M.mul_rn float64One float64One = float64One := by
    rw [mul_rn_finite M isFin_float64One isFin_float64One, val_float64One, mul_one, rounded_one]
  have far := far_pos_of M (sLo := float64Zero) (L0 := float64One) (H := float64One) isFin_float64Zero
    isFin_float64One (by simp [val_float64One]) (by simp [val_float64One]) hfar1.2.1
    (by rw [val_float64One]; exact inRange_of hfar1.2.2.1 (le_trans hfar1.2.2.2 (by norm_num)))
  -- the lower bound of `s` is `1 / 2.5` rounded, so it lies in `[1/4, 1]`
  have far_range : 1 / 4 ≤ (certificate_cells.far M float64Zero float64One float64One).val ∧
      (certificate_cells.far M float64Zero float64One float64One).val ≤ 1 := by
    have hsum := add_rn_isFin_args M hfar1.2.1
    have h32 : (toFloat M (3 / 2)).val ≤ 2 := by
      have h := lit_val M (x := 3 / 2) (by
        rw [abs_of_nonneg (by norm_num)]
        exact le_trans (by norm_num : (3 / 2 : ℝ) ≤ 10 ^ 100) ten_pow_100_le_omegaMax)
      have e : toFloat M (3 / 2) = lit M (3 / 2) := rfl
      rw [e, h.2]
      refine rn_le_of_le M ?_ (by norm_num)
      have := isFloat64Unbounded_zpow (e := 1) (by norm_num)
      simpa using this
    have hmul : (M.mul_rn (toFloat M (3 / 2)) float64One).val ≤ 2 := by
      rw [mul_rn_val M hsum.1, val_float64One, mul_one]
      refine rn_le_of_le M ?_ h32
      have := isFloat64Unbounded_zpow (e := 1) (by norm_num)
      simpa using this
    have hs : (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One).val ≤ 4 := by
      rw [add_rn_val M hfar1.2.1, val_float64One]
      refine rn_le_of_le M ?_ (by linarith)
      have h := isFloat64Unbounded_zpow (e := 2) (by norm_num)
      have e : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
      rwa [e] at h
    have hs0 : 0 < (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One).val :=
      one_div_pos.1 (lt_of_lt_of_le (zpow_pos (by norm_num) _) hfar1.2.2.1)
    have hq : (M.div_rn float64One (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One)).IsFin := by
      rw [div_rn_finite M isFin_float64One hfar1.2.1 hs0.ne', val_float64One, roundRNVal_isFin_iff]
      refine abs_rn_le_omegaMax M ?_
      rw [abs_of_nonneg (one_div_nonneg.2 hs0.le)]
      exact le_trans hfar1.2.2.2 one_le_omegaMax
    have hv : (M.div_rn float64One (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One)).val
        = M.rn (1 / (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One).val) := by
      have hq' := hq
      rw [div_rn_finite M isFin_float64One hfar1.2.1 hs0.ne', val_float64One] at hq' ⊢
      exact roundRNVal_val M hq'
    have hq4 : 1 / 4 ≤ (M.div_rn float64One
        (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One)).val := by
      rw [hv]
      refine le_rn_of_le M ?_ (one_div_le_one_div_of_le hs0 hs)
      have h := isFloat64Unbounded_zpow (e := -2) (by norm_num)
      have e : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
      rwa [e] at h
    have hq1 : (M.div_rn float64One (M.add_rn (M.mul_rn (toFloat M (3 / 2)) float64One) float64One)).val ≤ 1 := by
      rw [hv]; exact rn_le_of_le M isFloat64Unbounded_one hfar1.2.2.2
    have h := pyMax_fin isFin_float64Zero hq
    change 1 / 4 ≤ (pyMax float64Zero _).val ∧ (pyMax float64Zero _).val ≤ 1
    refine ⟨le_trans hq4 h.2.2.1, ?_⟩
    rcases h.2.2.2 with e | e <;> rw [e]
    · rw [val_float64Zero]; exact zero_le_one
    · exact hq1
  have pt := certificate_cells.corners.contract M (L0 := float64One) (bi := float64Zero) (bnext := float64One)
    (xj := float64Zero) (xnext := float64One) (r1 := float64Zero) (r2 := float64One) (z1 := float64Zero)
    (z2 := float64One) (H := float64One) (top := true) (R := 0) (x := 0)
    isFin_float64One isFin_float64Zero isFin_float64One isFin_float64Zero isFin_float64One isFin_float64Zero
    isFin_float64One isFin_float64Zero isFin_float64One isFin_float64One (by simp [val_float64One])
    (by simp [val_float64Zero]) (by simp [val_float64Zero, val_float64One]) (by simp [val_float64One])
    (by simp [val_float64One]) (by simp [val_float64Zero]) (by simp [val_float64Zero, val_float64One])
    (by simp [val_float64One]) (fun h => absurd h (by simp [val_float64Zero]))
    (fun h => absurd h (by simp [val_float64One])) (by simp [val_float64Zero]) (fun h => by cases h)
    (by simp [val_float64Zero]) (by simp [val_float64One]) hc.1
  have meets := pt.2.2.2.2.1 (by simp [val_float64Zero]) (by simp [val_float64One]) (by simp [val_float64Zero])
    (by simp [val_float64One])
  have hmet : (certificate_cells M float64One float64Zero float64One float64Zero float64One true float64Zero
      float64One float64One float64One [K]).met = [K] := by
    dsimp only [certificate_cells]
    exact List.filter_eq_self.2 fun J hJ => by rw [List.mem_singleton.1 hJ]; exact meets
  have emax : listMax [float64One] = float64One := by
    unfold listMax
    rw [List.foldl_cons, List.foldl_nil]
    unfold pyMax
    rw [if_pos (show flt float64Zero float64One from zero_lt_one' ℝ)]
  have emin : listMin [float64One] = float64One := by
    unfold listMin
    rw [List.foldl_cons, List.foldl_nil]
    unfold pyMin
    rw [if_pos (show flt float64One .posInf from trivial)]
  have ech : listMax [float64Zero] = float64Zero := by
    unfold listMax
    rw [List.foldl_cons, List.foldl_nil]
    unfold pyMax
    split <;> rfl
  have hi_1 : Rnd5aB.InNormRange (float64One.val * float64One.val) := by
    rw [val_float64One, mul_one]; exact inRange_one
  have hi_2 : Rnd5aB.InNormRange ((M.mul_rn float64One float64One).val * (margin M).val) := by
    rw [m11, val_float64One, one_mul]
    exact inRange_of (le_trans (by norm_num) hm.2.1) (le_trans hm.2.2 (by norm_num))
  have lo_1 : Rnd5aB.InNormRange (float64One.val * (certificate_cells.far M float64Zero float64One float64One).val) := by
    rw [val_float64One, one_mul]
    exact inRange_of (le_trans (by norm_num) far_range.1) (le_trans far_range.2 (by norm_num))
  have lo_2 : Rnd5aB.InNormRange
      ((M.mul_rn float64One (certificate_cells.far M float64Zero float64One float64One)).val / (margin M).val) := by
    have e : M.mul_rn float64One (certificate_cells.far M float64Zero float64One float64One)
        = certificate_cells.far M float64Zero float64One float64One := by
      have h := mul_rn_of_exact M (a := float64One) (b := certificate_cells.far M float64Zero float64One float64One)
        isFin_float64One far.1 (by rw [val_float64One, one_mul]; exact isFloat64_val far.1)
      exact eq_of_isFin_val (by rw [h]; trivial) far.1
        (by rw [h]; change float64One.val * _ = _; rw [val_float64One, one_mul])
    rw [e]
    have h0 : 0 < (margin M).val := lt_of_lt_of_le one_pos hm.2.1
    refine inRange_of ?_ ?_
    · rw [le_div_iff₀ h0]
      exact le_trans (mul_le_mul_of_nonneg_left hm.2.2 (zpow_nonneg (by norm_num) _))
        (le_trans (by norm_num) far_range.1)
    · rw [div_le_iff₀ h0]
      linarith [far_range.2, hm.2.1]
  have kept : certificate_cells.ExtremesKept M float64One float64One float64Zero float64One [K] := by
    refine ⟨by rw [val_float64One, mul_one]; exact inRange_of (by norm_num) (by norm_num), hfar1.2.1,
      by rw [val_float64One]; exact inRange_of hfar1.2.2.1 (le_trans hfar1.2.2.2 (by norm_num)), fun _ => ?_⟩
    change Rnd5aB.InNormRange ((listMax [float64One]).val * float64One.val) ∧
      Rnd5aB.InNormRange ((M.mul_rn (listMax [float64One]) float64One).val * (margin M).val) ∧
      Rnd5aB.InNormRange ((listMin [float64One]).val * (certificate_cells.far M float64Zero float64One float64One).val) ∧
      Rnd5aB.InNormRange ((M.mul_rn (listMin [float64One])
        (certificate_cells.far M float64Zero float64One float64One)).val / (margin M).val) ∧
      ∀ _ : Fin 3, Rnd5aB.InNormRange ((listMax [float64Zero]).val * (margin M).val)
    rw [emax, emin, ech]
    exact ⟨hi_1, hi_2, lo_1, lo_2, fun _ => by rw [val_float64Zero, zero_mul]; exact inRange_zero⟩
  have hi_fin : (certificate_cells M float64One float64Zero float64One float64Zero float64One true float64Zero
      float64One float64One float64One [K]).ell_hi.IsFin := by
    change (certificate_cells.ell_hi M _ ((certificate_cells M float64One float64Zero float64One float64Zero float64One
      true float64Zero float64One float64One float64One [K]).met.map fun K => K.ell) float64One float64One).IsFin
    rw [hmet]
    change (meshEllHi M _ (listMax [float64One]) float64One float64One).IsFin
    rw [emax]
    exact (ell_hi_pos M _ isFin_float64One (by simp [val_float64One]) isFin_float64One (by simp [val_float64One])
      isFin_float64One hi_1 hi_2).1
  have lo_fin : (certificate_cells M float64One float64Zero float64One float64Zero float64One true float64Zero
      float64One float64One float64One [K]).ell_lo.IsFin := by
    change (certificate_cells.ell_lo M _ ((certificate_cells M float64One float64Zero float64One float64Zero float64One
      true float64Zero float64One float64One float64One [K]).met.map fun K => K.ell) float64Zero float64One float64One
      float64One).IsFin
    rw [hmet]
    change (meshEllLo M _ (listMin [float64One]) _ float64One).IsFin
    rw [emin]
    exact (ell_lo_pos M _ isFin_float64One (by simp [val_float64One]) far.1 far.2 isFin_float64One
      (by simp [val_float64One]) lo_1 lo_2).1
  have mem : ∀ J ∈ [K], J = K := fun J hJ => List.mem_singleton.1 hJ
  have c0 : HasCount 1 (1 - float64One.val) float64Zero.val := by
    refine ⟨1, ?_, ?_, by rw [val_float64One, val_float64Zero, sub_self, zero_mul]⟩
    · simpa using one_sub_u_le_one
    · rw [pow_one]; exact (one_le_inv₀ one_sub_u_pos).2 one_sub_u_le_one
  have c1 : HasCount 1 (1 - float64Zero.val) float64One.val := by
    refine ⟨1, ?_, ?_, by rw [val_float64One, val_float64Zero, sub_zero, mul_one]⟩
    · simpa using one_sub_u_le_one
    · rw [pow_one]; exact (one_le_inv₀ one_sub_u_pos).2 one_sub_u_le_one
  exact (certificate_cells.contract M (L0 := float64One) (bi := float64Zero) (bnext := float64One)
    (xj := float64Zero) (xnext := float64One) (sLo := float64Zero) (sUp := float64One) (H := float64One)
    (cex := float64One) (top := true) (cells := [K])
    isFin_float64One isFin_float64Zero isFin_float64One isFin_float64Zero isFin_float64One isFin_float64One
    (by simp [val_float64One])
    (fun J hJ => by
      rw [mem J hJ]
      exact ⟨isFin_float64Zero, isFin_float64One, isFin_float64Zero, isFin_float64One, isFin_float64One,
        fun _ => isFin_float64Zero⟩)
    (fun J hJ => by rw [mem J hJ]; change 0 < float64One.val; simp [val_float64One])
    (fun J hJ _ => by rw [mem J hJ]; change 0 ≤ float64Zero.val; simp [val_float64Zero])
    (fun J hJ => by rw [mem J hJ]; exact ⟨le_rfl, le_rfl⟩) (by simp [val_float64One])
    (fun J hJ => by rw [mem J hJ])
    (by simp [val_float64Zero]) (by simp [val_float64Zero, val_float64One]) (by simp [val_float64One])
    (by simp [val_float64One]) (by simp [val_float64Zero]) (by simp [val_float64Zero, val_float64One])
    (by simp [val_float64One]) (fun h => absurd h (by simp [val_float64Zero]))
    (fun h => absurd h (by simp [val_float64One])) isFin_float64Zero isFin_float64One c0 c1 isFin_float64One
    (by simp [val_float64One]) hc.1 (by rw [hmet]; exact kept) (fun _ => by rw [hmet]; simp) hi_fin
    lo_fin).2.2.2.2.2.1

end weights.tail

/-!
## The rest of the file: `TailEnclosures`, `coefficient_bounds`, `tail_enclosures`

`tail_enclosures` is proved only for data in which the six doubled constants of the weights that divide terms of the
rows are finite doubles. The page claims this case and the other one (its step 1a), so the theorem has the name
`contract_of_finite_doubles` and is not the contract of the function.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a Common
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult)

namespace weights.tail

noncomputable section

/-! ## Expressions of rounded operations -/

/-- An expression of rounded operations, one node for each operation of NumPy or Python. -/
inductive FE where
  | f (x : Float64Val)
  | add (a b : FE)
  | sub (a b : FE)
  | mul (a b : FE)
  | div (a b : FE)
  | min0 (a : FE)
  | abs (a : FE)

open Classical in
/-- The library minimum of `a` and zero: `a` if it is below 0 or not a number, otherwise 0. -/
noncomputable def minZero (a : Float64Val) : Float64Val := if a = .nan ∨ a.lt float64Zero then a else float64Zero

/-- The stored value. -/
noncomputable def FE.ev (M : ArithModel) : FE → Float64Val
  | .f x => x
  | .add a b => M.add_rn (a.ev M) (b.ev M)
  | .sub a b => M.sub_rn (a.ev M) (b.ev M)
  | .mul a b => M.mul_rn (a.ev M) (b.ev M)
  | .div a b => M.div_rn (a.ev M) (b.ev M)
  | .min0 a => minZero (a.ev M)
  | .abs a => (a.ev M).abs

/-- The range monitor counted nothing: no product and no quotient of the expression is a number below `2^-1000`
although the exact one is not 0. -/
def FE.Kept (M : ArithModel) : FE → Prop
  | .f _ => True
  | .add a b => a.Kept M ∧ b.Kept M
  | .sub a b => a.Kept M ∧ b.Kept M
  | .mul a b => a.Kept M ∧ b.Kept M ∧
      Monitor.small ((a.ev M).val * (b.ev M).val) (M.mul_rn (a.ev M) (b.ev M)) = false
  | .div a b => a.Kept M ∧ b.Kept M ∧
      Monitor.small ((a.ev M).val / (b.ev M).val) (M.div_rn (a.ev M) (b.ev M)) = false
  | .min0 a => a.Kept M
  | .abs a => a.Kept M

/-! ### Facts on one operation -/

lemma quiet_rn (M : ArithModel) {x : ℝ} {r : Float64Val} (hr : r = roundRNVal M.rn M.rn_mem x) (hf : r.IsFin)
    (quiet : Monitor.small x r = false) : |r.val - x| ≤ u * |x| := by
  subst hr
  have hv := roundRNVal_val M hf
  rw [Monitor.small_eq_false] at quiet
  rw [hv]
  refine rn_rel_err M ?_
  by_cases h0 : x = 0
  · exact Or.inl h0
  refine Or.inr (le_of_lt (lt_of_not_ge fun hc => h0 (quiet hf ?_)))
  have hsmall : |M.rn x| ≤ (2 : ℝ) ^ (-1022 : ℤ) :=
    abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num)) hc
  rw [hv]
  exact lt_of_le_of_lt hsmall (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))

lemma mul_quiet (M : ArithModel) {a b : Float64Val} (hf : (M.mul_rn a b).IsFin)
    (quiet : Monitor.small (a.val * b.val) (M.mul_rn a b) = false) :
    |(M.mul_rn a b).val - a.val * b.val| ≤ u * |a.val * b.val| := by
  have h := mul_rn_isFin_args M hf
  exact quiet_rn M (mul_rn_finite M h.1 h.2) hf quiet

lemma div_quiet (M : ArithModel) {a b : Float64Val} (hb : b.IsFin) (hf : (M.div_rn a b).IsFin)
    (quiet : Monitor.small (a.val / b.val) (M.div_rn a b) = false) :
    |(M.div_rn a b).val - a.val / b.val| ≤ u * |a.val / b.val| := by
  have ha := div_rn_isFin_left M hf
  have hb0 := div_rn_ne_zero M ha hb hf
  exact quiet_rn M (div_rn_finite M ha hb hb0) hf quiet

/-! ### Numbers within `k` roundings -/

/-- `v` is `X ≥ 0` within `k` roundings. -/
def Within (k : ℕ) (X v : ℝ) : Prop := (1 - u) ^ k * X ≤ v ∧ v * (1 - u) ^ k ≤ X

lemma q_pos (k : ℕ) : 0 < (1 - u) ^ k := pow_pos one_sub_u_pos k
lemma q_le_one (k : ℕ) : (1 - u) ^ k ≤ 1 := pow_le_one₀ one_sub_u_nonneg one_sub_u_le_one
lemma q_anti {j k : ℕ} (h : j ≤ k) : (1 - u) ^ k ≤ (1 - u) ^ j :=
  pow_le_pow_of_le_one one_sub_u_nonneg one_sub_u_le_one h
lemma q_bernoulli (k : ℕ) : 1 - k * u ≤ (1 - u) ^ k := by
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) k
  have e : (1 : ℝ) + -u = 1 - u := by ring
  rw [e] at h
  linarith

lemma Within.nonneg {k : ℕ} {X v : ℝ} (h : Within k X v) (hX : 0 ≤ X) : 0 ≤ v :=
  le_trans (mul_nonneg (q_pos k).le hX) h.1

lemma Within.mono {j k : ℕ} {X v : ℝ} (h : Within j X v) (hX : 0 ≤ X) (hjk : j ≤ k) : Within k X v :=
  ⟨le_trans (mul_le_mul_of_nonneg_right (q_anti hjk) hX) h.1,
    le_trans (mul_le_mul_of_nonneg_left (q_anti hjk) (h.nonneg hX)) h.2⟩

lemma Within.zero (x : ℝ) : Within 0 x x := ⟨by simp, by simp⟩

/-- A lower and an upper bound that are linear in `u`. -/
lemma Within.ge {k : ℕ} {X v : ℝ} (h : Within k X v) (hX : 0 ≤ X) : (1 - k * u) * X ≤ v :=
  le_trans (mul_le_mul_of_nonneg_right (q_bernoulli k) hX) h.1

lemma Within.le {k : ℕ} {X v : ℝ} (h : Within k X v) (hX : 0 ≤ X) (hk : k ≤ 1000) : v ≤ (1 + (k + 1) * u) * X := by
  have hv := h.nonneg hX
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have h1 := le_trans (mul_le_mul_of_nonneg_left (q_bernoulli k) hv) h.2
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : (k : ℝ) * u ≤ 1 / 100000 := by
    have := mul_le_mul hk' hu hu0 (by norm_num : (0 : ℝ) ≤ 1000)
    linarith
  have h3 : 1 ≤ (1 - k * u) * (1 + (k + 1) * u) := by
    have h4 : (k : ℝ) * u * ((k + 1) * u) ≤ u := by
      have h5 : (k : ℝ) * ((k + 1) * u) ≤ 1 := by
        have h6 : ((k : ℝ) + 1) * u ≤ 1001 * (1 / 100000000) :=
          mul_le_mul (by linarith) hu hu0 (by norm_num)
        have := mul_le_mul hk' h6 (mul_nonneg (by linarith) hu0) (by norm_num : (0 : ℝ) ≤ 1000)
        linarith
      have := mul_le_mul_of_nonneg_right h5 hu0
      nlinarith
    nlinarith
  have h7 : v * 1 ≤ v * ((1 - k * u) * (1 + (k + 1) * u)) := mul_le_mul_of_nonneg_left h3 hv
  have h8 : v * (1 - k * u) * (1 + (k + 1) * u) ≤ X * (1 + (k + 1) * u) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  nlinarith

/-- The stored value of `e` is `X ≥ 0` within `k` roundings, if it is finite and the monitor counted nothing. -/
def Gd (M : ArithModel) (k : ℕ) (X : ℝ) (e : FE) : Prop :=
  0 ≤ X ∧ (e.Kept M → (e.ev M).IsFin → Within k X (e.ev M).val)

lemma Gd.leaf {M : ArithModel} {k : ℕ} {X : ℝ} {x : Float64Val} (hX : 0 ≤ X) (h : x.IsFin → Within k X x.val) :
    Gd M k X (.f x) := ⟨hX, fun _ hf => h hf⟩

lemma Gd.exact {M : ArithModel} {x : Float64Val} (hx : 0 ≤ x.val) : Gd M 0 x.val (.f x) :=
  ⟨hx, fun _ _ => Within.zero _⟩

lemma Gd.mono {M : ArithModel} {j k : ℕ} {X : ℝ} {e : FE} (h : Gd M j X e) (hjk : j ≤ k) : Gd M k X e :=
  ⟨h.1, fun hk hf => (h.2 hk hf).mono h.1 hjk⟩

lemma Gd.mul {M : ArithModel} {j k : ℕ} {X Y : ℝ} {a b : FE} (ha : Gd M j X a) (hb : Gd M k Y b) :
    Gd M (j + k + 1) (X * Y) (.mul a b) := by
  refine ⟨mul_nonneg ha.1 hb.1, fun hk hf => ?_⟩
  have hab := mul_rn_isFin_args M (a := a.ev M) (b := b.ev M) hf
  have wa := ha.2 hk.1 hab.1
  have wb := hb.2 hk.2.1 hab.2
  have va := wa.nonneg ha.1
  have vb := wb.nonneg hb.1
  have h := abs_le.1 (mul_quiet M hf hk.2.2)
  have p0 : 0 ≤ (a.ev M).val * (b.ev M).val := mul_nonneg va vb
  rw [abs_of_nonneg p0] at h
  change Within _ _ (M.mul_rn (a.ev M) (b.ev M)).val
  have hq : (1 - u) ^ (j + k + 1) = (1 - u) ^ j * (1 - u) ^ k * (1 - u) := by rw [pow_succ, pow_add]
  constructor
  · rw [hq]
    have h1 := mul_le_mul wa.1 wb.1 (mul_nonneg (q_pos k).le hb.1) va
    have h2 := mul_le_mul_of_nonneg_right h1 one_sub_u_nonneg
    nlinarith [h.1]
  · rw [hq]
    have h1 := mul_le_mul wa.2 wb.2 (mul_nonneg vb (q_pos k).le) ha.1
    have h3 : (M.mul_rn (a.ev M) (b.ev M)).val ≤ (1 + u) * ((a.ev M).val * (b.ev M).val) := by
      linarith [h.2]
    have h4 : (1 + u) * (1 - u) ≤ 1 := by nlinarith [u_nonneg]
    have h5 := mul_le_mul_of_nonneg_right h3
      (mul_nonneg (mul_nonneg (q_pos j).le (q_pos k).le) one_sub_u_nonneg)
    refine h5.trans ?_
    have e : (1 + u) * ((a.ev M).val * (b.ev M).val) * ((1 - u) ^ j * (1 - u) ^ k * (1 - u))
        = ((1 + u) * (1 - u)) * (((a.ev M).val * (1 - u) ^ j) * ((b.ev M).val * (1 - u) ^ k)) := by ring
    rw [e]
    have h6 : 0 ≤ ((a.ev M).val * (1 - u) ^ j) * ((b.ev M).val * (1 - u) ^ k) :=
      mul_nonneg (mul_nonneg va (q_pos j).le) (mul_nonneg vb (q_pos k).le)
    calc _ ≤ 1 * (((a.ev M).val * (1 - u) ^ j) * ((b.ev M).val * (1 - u) ^ k)) :=
          mul_le_mul_of_nonneg_right h4 h6
      _ ≤ X * Y := by rw [one_mul]; exact h1

lemma Gd.div {M : ArithModel} {j k : ℕ} {X Y : ℝ} {a b : FE} (ha : Gd M j X a) (hb : Gd M k Y b)
    (hY : 0 < Y) (hbf : (b.ev M).IsFin) : Gd M (j + k + 1) (X / Y) (.div a b) := by
  refine ⟨div_nonneg ha.1 hY.le, fun hk hf => ?_⟩
  have haf := div_rn_isFin_left M (a := a.ev M) (b := b.ev M) hf
  have wa := ha.2 hk.1 haf
  have wb := hb.2 hk.2.1 hbf
  have va := wa.nonneg ha.1
  have vb : 0 < (b.ev M).val := lt_of_lt_of_le (mul_pos (q_pos k) hY) wb.1
  have h := abs_le.1 (div_quiet M hbf hf hk.2.2)
  have p0 : 0 ≤ (a.ev M).val / (b.ev M).val := div_nonneg va vb.le
  rw [abs_of_nonneg p0] at h
  change Within _ _ (M.div_rn (a.ev M) (b.ev M)).val
  have hq : (1 - u) ^ (j + k + 1) = (1 - u) ^ j * (1 - u) ^ k * (1 - u) := by rw [pow_succ, pow_add]
  have low : (1 - u) ^ j * (1 - u) ^ k * (X / Y) ≤ (a.ev M).val / (b.ev M).val := by
    rw [le_div_iff₀ vb]
    have e : (1 - u) ^ j * (1 - u) ^ k * (X / Y) * (b.ev M).val
        = ((1 - u) ^ j * X) * (((b.ev M).val * (1 - u) ^ k) / Y) := by ring
    rw [e]
    have h1 : ((b.ev M).val * (1 - u) ^ k) / Y ≤ 1 := by rw [div_le_one hY]; exact wb.2
    calc _ ≤ (a.ev M).val * 1 :=
          mul_le_mul wa.1 h1 (div_nonneg (mul_nonneg vb.le (q_pos k).le) hY.le) va
      _ = _ := mul_one _
  have up : (a.ev M).val / (b.ev M).val * ((1 - u) ^ j * (1 - u) ^ k) ≤ X / Y := by
    rw [le_div_iff₀ hY]
    have e : (a.ev M).val / (b.ev M).val * ((1 - u) ^ j * (1 - u) ^ k) * Y
        = ((a.ev M).val * (1 - u) ^ j) * (((1 - u) ^ k * Y) / (b.ev M).val) := by ring
    rw [e]
    have h1 : ((1 - u) ^ k * Y) / (b.ev M).val ≤ 1 := by rw [div_le_one vb]; exact wb.1
    calc _ ≤ X * 1 :=
          mul_le_mul wa.2 h1 (div_nonneg (mul_nonneg (q_pos k).le hY.le) vb.le) ha.1
      _ = _ := mul_one _
  constructor
  · rw [hq]
    have h2 := mul_le_mul_of_nonneg_right low one_sub_u_nonneg
    nlinarith [h.1]
  · rw [hq]
    have h3 : (M.div_rn (a.ev M) (b.ev M)).val ≤ (1 + u) * ((a.ev M).val / (b.ev M).val) := by linarith [h.2]
    have h4 : (1 + u) * (1 - u) ≤ 1 := by nlinarith [u_nonneg]
    have h5 := mul_le_mul_of_nonneg_right h3
      (mul_nonneg (mul_nonneg (q_pos j).le (q_pos k).le) one_sub_u_nonneg)
    refine h5.trans ?_
    have e : (1 + u) * ((a.ev M).val / (b.ev M).val) * ((1 - u) ^ j * (1 - u) ^ k * (1 - u))
        = ((1 + u) * (1 - u)) * ((a.ev M).val / (b.ev M).val * ((1 - u) ^ j * (1 - u) ^ k)) := by ring
    rw [e]
    calc _ ≤ 1 * ((a.ev M).val / (b.ev M).val * ((1 - u) ^ j * (1 - u) ^ k)) :=
          mul_le_mul_of_nonneg_right h4
            (mul_nonneg p0 (mul_nonneg (q_pos j).le (q_pos k).le))
      _ ≤ X / Y := by rw [one_mul]; exact up

lemma Gd.add {M : ArithModel} {j k : ℕ} {X Y : ℝ} {a b : FE} (ha : Gd M j X a) (hb : Gd M k Y b) :
    Gd M (max j k + 1) (X + Y) (.add a b) := by
  refine ⟨add_nonneg ha.1 hb.1, fun hk hf => ?_⟩
  have hab := add_rn_isFin_args M (a := a.ev M) (b := b.ev M) hf
  have wa := (ha.2 hk.1 hab.1).mono ha.1 (le_max_left j k)
  have wb := (hb.2 hk.2 hab.2).mono hb.1 (le_max_right j k)
  have va := wa.nonneg ha.1
  have vb := wb.nonneg hb.1
  have h := abs_le.1 (add_rn_rel_err M hf)
  rw [abs_of_nonneg (add_nonneg va vb)] at h
  change Within _ _ (M.add_rn (a.ev M) (b.ev M)).val
  set m := max j k
  constructor
  · rw [pow_succ]
    have h1 := add_le_add wa.1 wb.1
    have h2 := mul_le_mul_of_nonneg_right h1 one_sub_u_nonneg
    nlinarith [h.1]
  · rw [pow_succ]
    have h3 : (M.add_rn (a.ev M) (b.ev M)).val ≤ (1 + u) * ((a.ev M).val + (b.ev M).val) := by linarith [h.2]
    have h4 : (1 + u) * (1 - u) ≤ 1 := by nlinarith [u_nonneg]
    refine (mul_le_mul_of_nonneg_right h3 (mul_nonneg (q_pos m).le one_sub_u_nonneg)).trans ?_
    have e : (1 + u) * ((a.ev M).val + (b.ev M).val) * ((1 - u) ^ m * (1 - u))
        = ((1 + u) * (1 - u)) * ((a.ev M).val * (1 - u) ^ m + (b.ev M).val * (1 - u) ^ m) := by ring
    rw [e]
    calc _ ≤ 1 * ((a.ev M).val * (1 - u) ^ m + (b.ev M).val * (1 - u) ^ m) :=
          mul_le_mul_of_nonneg_right h4
            (add_nonneg (mul_nonneg va (q_pos m).le) (mul_nonneg vb (q_pos m).le))
      _ ≤ X + Y := by rw [one_mul]; exact add_le_add wa.2 wb.2

/-! ### Signed sums -/

/-- The stored value of `e` is the signed number `X` within `k` roundings of terms whose moduli add up to `A`. -/
def Sg (M : ArithModel) (k : ℕ) (X A : ℝ) (e : FE) : Prop :=
  |X| ≤ A ∧ (e.Kept M → (e.ev M).IsFin → |(e.ev M).val - X| * (1 - u) ^ k ≤ (1 - (1 - u) ^ k) * A)

lemma Sg.nonneg {M : ArithModel} {k : ℕ} {X A : ℝ} {e : FE} (h : Sg M k X A e) : 0 ≤ A :=
  le_trans (abs_nonneg _) h.1

lemma Sg.mono {M : ArithModel} {j k : ℕ} {X A : ℝ} {e : FE} (h : Sg M j X A e) (hjk : j ≤ k) : Sg M k X A e := by
  refine ⟨h.1, fun hk hf => ?_⟩
  have h1 := h.2 hk hf
  have h2 := q_anti hjk
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg ((e.ev M).val - X))
  have h4 := mul_le_mul_of_nonneg_right (show 1 - (1 - u) ^ j ≤ 1 - (1 - u) ^ k by linarith) h.nonneg
  linarith

lemma Sg.float {M : ArithModel} (x : Float64Val) : Sg M 0 x.val |x.val| (.f x) := by
  refine ⟨le_rfl, fun _ _ => ?_⟩
  simp [FE.ev]

lemma Sg.ofGd {M : ArithModel} {k : ℕ} {X : ℝ} {e : FE} (h : Gd M k X e) : Sg M k X X e := by
  refine ⟨(abs_of_nonneg h.1).le, fun hk hf => ?_⟩
  have w := h.2 hk hf
  have q1 := q_le_one k
  have q0 := (q_pos k).le
  rcases le_total X (e.ev M).val with c | c
  · rw [abs_of_nonneg (by linarith)]
    have := w.2
    nlinarith
  · rw [abs_of_nonpos (by linarith)]
    have h1 := w.1
    have h2 := mul_le_mul_of_nonneg_right h1 q0
    have h3 := mul_le_mul_of_nonneg_left q1 (mul_nonneg q0 h.1)
    have h4 := mul_le_mul_of_nonneg_left q1 (w.nonneg h.1)
    nlinarith

private lemma Sg.step {M : ArithModel} {m : ℕ} {X Y A B va vb v : ℝ} (hA : |X| ≤ A) (hB : |Y| ≤ B)
    (ha : |va - X| * (1 - u) ^ m ≤ (1 - (1 - u) ^ m) * A)
    (hb : |vb - Y| * (1 - u) ^ m ≤ (1 - (1 - u) ^ m) * B)
    (hv : |v - (va + vb)| ≤ u * |va + vb|) :
    |v - (X + Y)| * (1 - u) ^ (m + 1) ≤ (1 - (1 - u) ^ (m + 1)) * (A + B) := by
  have hu0 := u_nonneg
  set p := (1 - u) ^ m with hp
  have p0 : 0 < p := q_pos m
  have p1 : p ≤ 1 := q_le_one m
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) hA
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hB
  have size : ∀ (w Z C : ℝ), |Z| ≤ C → |w - Z| * p ≤ (1 - p) * C → |w| * p ≤ C := by
    intro w Z C h1 h2
    have h3 : |w| ≤ |w - Z| + |Z| := by
      have := abs_add_le (w - Z) Z
      simpa using this
    have h4 := mul_le_mul_of_nonneg_right h3 p0.le
    have h5 := mul_le_mul_of_nonneg_right h1 p0.le
    nlinarith
  have s1 := size va X A hA ha
  have s2 := size vb Y B hB hb
  have t : |v - (X + Y)| ≤ u * (|va| + |vb|) + |va - X| + |vb - Y| := by
    have h1 : v - (X + Y) = (v - (va + vb)) + ((va - X) + (vb - Y)) := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    have h2 := abs_add_le (va - X) (vb - Y)
    have h3 := mul_le_mul_of_nonneg_left (abs_add_le va vb) hu0
    linarith
  have h4 := mul_le_mul_of_nonneg_right t p0.le
  have h5 : |v - (X + Y)| * p ≤ (u + 1 - p) * (A + B) := by
    have h6 := mul_le_mul_of_nonneg_left (add_le_add s1 s2) hu0
    nlinarith
  rw [pow_succ, ← hp]
  have h7 := mul_le_mul_of_nonneg_right h5 one_sub_u_nonneg
  have h8 : (u + 1 - p) * (1 - u) ≤ 1 - p * (1 - u) := by nlinarith [mul_nonneg hu0 hu0]
  have h9 := mul_le_mul_of_nonneg_right h8 (add_nonneg hA0 hB0)
  calc |v - (X + Y)| * (p * (1 - u)) = |v - (X + Y)| * p * (1 - u) := by ring
    _ ≤ (u + 1 - p) * (A + B) * (1 - u) := h7
    _ = (u + 1 - p) * (1 - u) * (A + B) := by ring
    _ ≤ _ := h9

lemma Sg.add {M : ArithModel} {j k : ℕ} {X Y A B : ℝ} {a b : FE} (ha : Sg M j X A a) (hb : Sg M k Y B b) :
    Sg M (max j k + 1) (X + Y) (A + B) (.add a b) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add ha.1 hb.1), fun hk hf => ?_⟩
  have hab := add_rn_isFin_args M (a := a.ev M) (b := b.ev M) hf
  have wa := (ha.mono (le_max_left j k)).2 hk.1 hab.1
  have wb := (hb.mono (le_max_right j k)).2 hk.2 hab.2
  exact Sg.step (M := M) ha.1 hb.1 wa wb (add_rn_rel_err M hf)

lemma Sg.sub {M : ArithModel} {j k : ℕ} {X Y A B : ℝ} {a b : FE} (ha : Sg M j X A a) (hb : Sg M k Y B b) :
    Sg M (max j k + 1) (X - Y) (A + B) (.sub a b) := by
  refine ⟨(abs_sub _ _).trans (add_le_add ha.1 hb.1), fun hk hf => ?_⟩
  have hab := sub_rn_isFin_args M (a := a.ev M) (b := b.ev M) hf
  have wa := (ha.mono (le_max_left j k)).2 hk.1 hab.1
  have wb := (hb.mono (le_max_right j k)).2 hk.2 hab.2
  have wb' : |-(b.ev M).val - -Y| * (1 - u) ^ (max j k) ≤ (1 - (1 - u) ^ (max j k)) * B := by
    rw [neg_sub_neg, abs_sub_comm]; exact wb
  have h := Sg.step (M := M) (X := X) (Y := -Y) (A := A) (B := B) (va := (a.ev M).val) (vb := -(b.ev M).val)
    (v := (M.sub_rn (a.ev M) (b.ev M)).val) ha.1 (by rw [abs_neg]; exact hb.1) wa wb'
    (by rw [← sub_eq_add_neg]; exact sub_rn_rel_err M hf)
  rw [← sub_eq_add_neg] at h
  exact h

/-- The error in a form that is linear in `u`. -/
lemma Sg.lin {M : ArithModel} {k : ℕ} {X A : ℝ} {e : FE} (h : Sg M k X A e) (hk : k ≤ 1000)
    (kept : e.Kept M) (hf : (e.ev M).IsFin) : |(e.ev M).val - X| ≤ (k + 1) * u * A := by
  have h1 := h.2 kept hf
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hA := h.nonneg
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have b := q_bernoulli k
  have h2 : (k : ℝ) * u ≤ 1 / 100000 := by
    have := mul_le_mul hk' hu hu0 (by norm_num : (0 : ℝ) ≤ 1000)
    linarith
  have h3 : |(e.ev M).val - X| * (1 - k * u) ≤ k * u * A := by
    have h4 := mul_le_mul_of_nonneg_left b (abs_nonneg ((e.ev M).val - X))
    have h5 := mul_le_mul_of_nonneg_right (show 1 - (1 - u) ^ k ≤ (k : ℝ) * u by linarith) hA
    linarith
  have h6 : (k : ℝ) * u ≤ (k + 1) * u * (1 - k * u) := by
    have h7 : (k : ℝ) * ((k + 1) * u) ≤ 1 := by
      have h8 : ((k : ℝ) + 1) * u ≤ 1001 * (1 / 100000000) := mul_le_mul (by linarith) hu hu0 (by norm_num)
      have := mul_le_mul hk' h8 (mul_nonneg (by linarith) hu0) (by norm_num : (0 : ℝ) ≤ 1000)
      linarith
    have := mul_le_mul_of_nonneg_right h7 hu0
    nlinarith
  have h9 : 0 < 1 - (k : ℝ) * u := by linarith
  refine le_of_mul_le_mul_right ?_ h9
  have := mul_le_mul_of_nonneg_right h6 hA
  nlinarith

lemma minZero_fin {a : Float64Val} (h : a.IsFin) : (minZero a).IsFin ∧ (minZero a).val = min a.val 0 := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin h
  unfold minZero
  split_ifs with c
  · rcases c with c | c
    · exact absurd c (by simp)
    · have c' : x < 0 := c
      exact ⟨trivial, (min_eq_left c'.le).symm⟩
  · have c' : ¬ x < 0 := fun hc => c (Or.inr hc)
    exact ⟨trivial, (min_eq_right (not_lt.1 c')).symm⟩

/-- Twice the minimum with zero. -/
lemma Sg.twoMin0 {M : ArithModel} {k : ℕ} {X A : ℝ} {e : FE} (h : Sg M k X A e) (hef : (e.ev M).IsFin) :
    Sg M k (2 * min X 0) (2 * A) (.mul (.f float64Two) (.min0 e)) := by
  have hXA : |min X 0| ≤ A := by
    rcases le_total X 0 with c | c
    · rw [min_eq_left c]; exact h.1
    · rw [min_eq_right c, abs_zero]; exact h.nonneg
  refine ⟨by rw [abs_mul, abs_two]; linarith, fun hk hf => ?_⟩
  have hab := mul_rn_isFin_args M (a := float64Two) (b := minZero (e.ev M)) hf
  have hm := minZero_fin hef
  have w := h.2 hk.2.1 hef
  have hf' : (M.mul_rn float64Two (minZero (e.ev M))).IsFin := hf
  have val : (M.mul_rn float64Two (minZero (e.ev M))).val = 2 * min (e.ev M).val 0 := by
    rw [mul_rn_val M hf', val_float64Two, hm.2]
    refine rn_of_unbounded M ?_
    rcases le_total (e.ev M).val 0 with c | c
    · rw [min_eq_left c]
      obtain ⟨m, k', hm', hk', hv'⟩ := isFloat64Unbounded_val hef
      refine ⟨m, k' + 1, hm', by omega, ?_⟩
      rw [hv', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    · rw [min_eq_right c, mul_zero]; exact isFloat64Unbounded_zero
  change |(M.mul_rn float64Two (minZero (e.ev M))).val - 2 * min X 0| * (1 - u) ^ k ≤ _
  rw [val, ← mul_sub, abs_mul, abs_two]
  have c : |min (e.ev M).val 0 - min X 0| ≤ |(e.ev M).val - X| := by
    have := abs_min_sub_min_le_max (e.ev M).val 0 X 0
    simpa using this
  have := mul_le_mul_of_nonneg_right c (q_pos k).le
  nlinarith

/-! ## `TailEnclosures` (lines 47-62), one entry each -/

/-- The distance of `t` from 1 as line 125 forms it. -/
noncomputable def sOf (M : ArithModel) (t : Float64Val) : Float64Val := M.sub_rn float64One t

lemma sOf_facts (M : ArithModel) {t : Float64Val} (ht : t.IsFin) (h0 : 0 ≤ t.val) (h1 : t.val ≤ 1) :
    (sOf M t).IsFin ∧ Within 1 (1 - t.val) (sOf M t).val ∧ 0 ≤ (sOf M t).val ∧ (sOf M t).val ≤ 1 := by
  have e : sOf M t = roundRNVal M.rn M.rn_mem (1 - t.val) := sub_rn_finite M (a := float64One) trivial ht
  have x0 : 0 ≤ 1 - t.val := by linarith
  have x1 : 1 - t.val ≤ 1 := by linarith
  have le1 : M.rn (1 - t.val) ≤ 1 := rn_le_of_le M isFloat64Unbounded_one x1
  have ge0 : 0 ≤ M.rn (1 - t.val) := rn_nonneg M x0
  have f : (sOf M t).IsFin := by
    rw [e, roundRNVal_isFin_iff, abs_of_nonneg ge0]
    exact le1.trans one_le_omegaMax
  have v : (sOf M t).val = M.rn (1 - t.val) := by
    rw [e] at f ⊢; exact roundRNVal_val M f
  have err : |(sOf M t).val - (1 - t.val)| ≤ u * |1 - t.val| := sub_rn_rel_err M (a := float64One) f
  rw [abs_of_nonneg x0] at err
  have h := abs_le.1 err
  refine ⟨f, ⟨?_, ?_⟩, by rw [v]; exact ge0, by rw [v]; exact le1⟩
  · rw [pow_one]; nlinarith [h.1]
  · rw [pow_one]
    have h2 : (sOf M t).val ≤ (1 + u) * (1 - t.val) := by linarith [h.2]
    have h3 := mul_le_mul_of_nonneg_right h2 one_sub_u_nonneg
    nlinarith [mul_nonneg (mul_nonneg u_nonneg u_nonneg) x0]

/-- A float below 1 is at most `1 - 2^-53`. -/
lemma float_lt_one {t : Float64Val} (ht : t.IsFin) (h : t.val < 1) : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 - t.val := by
  obtain ⟨m, e, hm, _, hv⟩ := isFloat64Unbounded_val ht
  have h53 : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 := by norm_num
  rcases le_total t.val (1 / 2) with c | c
  · exact h53.trans (by linarith)
  have p : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
  have he : -53 ≤ e := by
    by_contra hc
    have h1 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ 53 - 1 := by
      have : m ≤ (2 : ℤ) ^ 53 - 1 := (le_abs_self m).trans hm
      exact_mod_cast this
    have h3 : (m : ℝ) * (2 : ℝ) ^ e ≤ ((2 : ℝ) ^ 53 - 1) * (2 : ℝ) ^ (-54 : ℤ) :=
      mul_le_mul h2 h1 p.le (by norm_num)
    have h4 : ((2 : ℝ) ^ 53 - 1) * (2 : ℝ) ^ (-54 : ℤ) < 1 / 2 := by norm_num
    have h5 : t.val ≤ ((2 : ℝ) ^ 53 - 1) * (2 : ℝ) ^ (-54 : ℤ) := hv.le.trans h3
    exact absurd (c.trans h5) (not_le.2 h4)
  rcases le_or_gt 0 e with c0 | c0
  · have i : t.val = ((m * 2 ^ e.toNat : ℤ) : ℝ) := by
      rw [hv]; push_cast; rw [← zpow_natCast, Int.toNat_of_nonneg c0]
    have j : (m * 2 ^ e.toNat : ℤ) < 1 := by
      have h' := h
      rw [i] at h'
      exact_mod_cast h'
    have j' : (m * 2 ^ e.toNat : ℤ) ≤ 0 := Int.le_of_lt_add_one (by rwa [zero_add])
    have k : t.val ≤ 0 := by rw [i]; exact_mod_cast j'
    linarith
  · have n : ((-e).toNat : ℤ) = -e := Int.toNat_of_nonneg (by omega)
    have two : (2 : ℝ) ^ (-e).toNat * (2 : ℝ) ^ e = 1 := by
      rw [← zpow_natCast, n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
    have d : 1 - t.val = (((2 : ℤ) ^ (-e).toNat - m : ℤ) : ℝ) * (2 : ℝ) ^ e := by
      rw [hv]; push_cast; rw [sub_mul, two]
    have pos : (0 : ℝ) < (((2 : ℤ) ^ (-e).toNat - m : ℤ) : ℝ) := by
      have q : 0 < 1 - t.val := by linarith
      rw [d] at q
      exact (pos_iff_pos_of_mul_pos q).2 p
    have one : (1 : ℝ) ≤ (((2 : ℤ) ^ (-e).toNat - m : ℤ) : ℝ) := by
      have h0 : (0 : ℤ) < (2 : ℤ) ^ (-e).toNat - m := by exact_mod_cast pos
      have h1 := Int.add_one_le_iff.2 h0
      rw [zero_add] at h1
      exact_mod_cast h1
    rw [d]
    exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left p.le one)

/-- Line 49: the square of the upper `s`, times `h`, over `L0`. The square of a NumPy array is one rounded product. -/
def areaE (s_up h L0 : Float64Val) : FE := .div (.mul (.mul (.f s_up) (.f s_up)) (.f h)) (.f L0)

noncomputable def TailEnclosures.area (M : ArithModel) (s_up h L0 : Float64Val) : Float64Val := (areaE s_up h L0).ev M

/-- Line 53: the product of the two upper ends and `h`. -/
def velocityE (t_up s_up h : Float64Val) : FE := .mul (.mul (.f t_up) (.f s_up)) (.f h)

noncomputable def TailEnclosures.velocity (M : ArithModel) (t_up s_up h : Float64Val) : Float64Val :=
  (velocityE t_up s_up h).ev M

/-- Line 57, the branch off the first ring; `cube` is the third power of the upper `s`. -/
def gradientE (cube h inv_t L0sq : Float64Val) : FE := .div (.mul (.mul (.f cube) (.f h)) (.f inv_t)) (.f L0sq)

/-- Lines 55-57. The cube is a library power. On a pass of the range monitor. -/
noncomputable def TailEnclosures.gradient (M : ArithModel) (first : Bool) (g s_up h inv_t L0sq : Float64Val) :
    Prog Float64Val := do
  let cube ← Lib.rel s_up.IsFin (8 * u) (s_up.val ^ 3)
  Prog.require (first = false → (gradientE cube h inv_t L0sq).Kept M)
  pure (if first then g else (gradientE cube h inv_t L0sq).ev M)

/-- Lines 59-62, the selected branch. -/
def scaledE (first : Bool) (g s_up s_lo h inv_t L0sq : Float64Val) : FE :=
  if first then .div (.mul (.f g) (.f L0sq)) (.mul (.f s_lo) (.f s_lo))
  else .mul (.mul (.f s_up) (.f h)) (.f inv_t)

noncomputable def TailEnclosures.scaled_gradient (M : ArithModel) (first : Bool)
    (g s_up s_lo h inv_t L0sq : Float64Val) : Float64Val := (scaledE first g s_up s_lo h inv_t L0sq).ev M

lemma roundRNVal_ne_nan (M : ArithModel) (x : ℝ) : roundRNVal M.rn M.rn_mem x ≠ .nan := by
  unfold roundRNVal; split_ifs <;> simp

/-- A rounded product of a factor in `[0,1]` and a float `h ≥ 0`. -/
lemma mul_le_one_fin (M : ArithModel) {a h : Float64Val} (ha : a.IsFin) (a0 : 0 ≤ a.val) (a1 : a.val ≤ 1)
    (hh : h.IsFin) (h0 : 0 ≤ h.val) :
    (M.mul_rn a h).IsFin ∧ 0 ≤ (M.mul_rn a h).val ∧ (M.mul_rn a h).val ≤ h.val := by
  have e := mul_rn_finite M ha hh
  have p0 : 0 ≤ a.val * h.val := mul_nonneg a0 h0
  have le : M.rn (a.val * h.val) ≤ h.val :=
    rn_le_of_le M (isFloat64Unbounded_val hh) (mul_le_of_le_one_left h0 a1)
  have ge := rn_nonneg M p0
  have f : (M.mul_rn a h).IsFin := by
    rw [e, roundRNVal_isFin_iff, abs_of_nonneg ge]
    exact le.trans ((le_abs_self _).trans (abs_val_le_omegaMax hh))
  have v := mul_rn_val M f
  exact ⟨f, by rw [v]; exact ge, by rw [v]; exact le⟩

/-! ### Sign of a result that may overflow -/

/-- `v` is a finite number `≥ 0` or `+∞`: not negative, not `-∞`, not "not a number". -/
def NonNegNumber (v : Float64Val) : Prop := NonNegOrInf v ∧ v ≠ .nan

private lemma nonNeg_round (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : NonNegNumber (roundRNVal M.rn M.rn_mem x) := by
  refine ⟨?_, roundRNVal_ne_nan M x⟩
  unfold roundRNVal
  split_ifs with h1 h2
  · exact ⟨by simp, fun _ => rn_nonneg M hx⟩
  · exact ⟨by simp, fun h => h.elim⟩
  · refine absurd (lt_of_le_of_ne hx (fun e => h1 ?_)) h2
    rw [← e, rn_zero, abs_zero]; exact omegaMax_nonneg

private lemma nonNeg_mul_fin (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (a0 : 0 ≤ a.val) (hb : b.IsFin)
    (b0 : 0 ≤ b.val) : NonNegNumber (M.mul_rn a b) := by
  rw [mul_rn_finite M ha hb]; exact nonNeg_round M (mul_nonneg a0 b0)

/-- A nonnegative number times a finite factor `> 0` (an infinite first factor stays `+∞`). -/
private lemma nonNeg_mul (M : ArithModel) {a b : Float64Val} (ha : NonNegNumber a) (hb : b.IsFin) (b0 : 0 < b.val) :
    NonNegNumber (M.mul_rn a b) := by
  rcases a with ⟨x, hx⟩ | _ | _ | _
  · exact nonNeg_mul_fin M trivial (ha.1.2 trivial) hb b0.le
  · obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
    change 0 < y at b0
    have e : M.mul_rn .posInf (.finite y hy) = .posInf := by
      rw [M.mul_rn_eq]; simp [ieeeMul, b0, ne_of_gt b0]
    rw [e]; exact ⟨⟨by simp, fun h => h.elim⟩, by simp⟩
  · exact absurd rfl ha.1.1
  · exact absurd rfl ha.2

/-- A nonnegative number over a finite divisor `> 0`. -/
private lemma nonNeg_div (M : ArithModel) {a b : Float64Val} (ha : NonNegNumber a) (hb : b.IsFin) (b0 : 0 < b.val) :
    NonNegNumber (M.div_rn a b) := by
  rcases a with ⟨x, hx⟩ | _ | _ | _
  · rw [div_rn_finite M (a := .finite x hx) trivial hb (ne_of_gt b0)]
    exact nonNeg_round M (div_nonneg (ha.1.2 trivial) b0.le)
  · obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
    change 0 < y at b0
    rw [M.div_rn_posInf_fin_ne y hy (ne_of_gt b0), if_pos b0]
    exact ⟨⟨by simp, fun h => h.elim⟩, by simp⟩
  · exact absurd rfl ha.1.1
  · exact absurd rfl ha.2

/-- **Contract of `TailEnclosures.area`.** `h ≥ 0` finite (callers: sums of tested numbers), `L0 > 0` (test of
the weights), `t_lo` in `[0,1]` (test of the mesh), nothing lost by underflow (range monitor). The bound is for every
`s` of the cell. It is not rounded upwards. In every case the result is a number `≥ 0` or `+∞` (an overflow). -/
theorem TailEnclosures.area.contract (M : ArithModel) {t_lo h L0 : Float64Val}
    (ht : t_lo.IsFin ∧ 0 ≤ t_lo.val ∧ t_lo.val ≤ 1) (hh : h.IsFin ∧ 0 ≤ h.val) (hL : L0.IsFin ∧ 0 < L0.val)
    (quiet : (areaE (sOf M t_lo) h L0).Kept M) :
    let v := TailEnclosures.area M (sOf M t_lo) h L0
    (v ≠ .nan ∧ (v.IsFin → 0 ≤ v.val ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 - t_lo.val →
      (1 - 12 * u) * (s ^ 2 * h.val / L0.val) ≤ v.val)) ∧ NonNegNumber v := by
  intro v
  obtain ⟨sf, sw, s0, s1⟩ := sOf_facts M ht.1 ht.2.1 ht.2.2
  set a := sOf M t_lo with ha
  have S0 : 0 ≤ 1 - t_lo.val := by linarith [ht.2.2]
  have m1 := mul_le_one_fin M sf s0 s1 sf s0
  have m2 := mul_le_one_fin M m1.1 m1.2.1 (m1.2.2.trans s1) hh.1 hh.2
  have ev : v = M.div_rn (M.mul_rn (M.mul_rn a a) h) L0 := rfl
  have nn : v ≠ .nan := by
    rw [ev, div_rn_finite M m2.1 hL.1 (ne_of_gt hL.2)]; exact roundRNVal_ne_nan M _
  have sgn : NonNegNumber v := by
    rw [ev, div_rn_finite M m2.1 hL.1 (ne_of_gt hL.2)]; exact nonNeg_round M (div_nonneg m2.2.1 hL.2.le)
  refine ⟨⟨nn, fun hf => ?_⟩, sgn⟩
  have g0 : Gd M 1 (1 - t_lo.val) (.f a) := Gd.leaf S0 fun _ => sw
  have g := ((g0.mul g0).mul (Gd.exact (M := M) (x := h) hh.2)).div (Gd.exact (x := L0) hL.2.le) hL.2 hL.1
  have w := g.2 quiet hf
  have X0 := g.1
  change Within _ _ v.val at w
  refine ⟨w.nonneg X0, fun s hs hs1 => ?_⟩
  have h1 := w.ge X0
  have h2 : s ^ 2 * h.val / L0.val ≤ (1 - t_lo.val) * (1 - t_lo.val) * h.val / L0.val := by
    rw [sq]
    have h3 := mul_le_mul hs1 hs1 hs S0
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hh.2) hL.2.le
  have h4 : 0 ≤ s ^ 2 * h.val / L0.val := div_nonneg (mul_nonneg (sq_nonneg s) hh.2) hL.2.le
  have h5 : (1 : ℝ) - 12 * u ≤ 1 - ((1 + 1 + 1 + 0 + 1 + 0 + 1 : ℕ) : ℝ) * u := by
    push_cast; linarith [u_nonneg]
  have h6 : (0 : ℝ) ≤ 1 - ((1 + 1 + 1 + 0 + 1 + 0 + 1 : ℕ) : ℝ) * u := by
    have : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
    push_cast; linarith
  exact (mul_le_mul_of_nonneg_right h5 h4).trans ((mul_le_mul_of_nonneg_left h2 h6).trans h1)

/-- **Contract of `TailEnclosures.velocity`.** As `area`, with `t_up` in `[0,1]`. -/
theorem TailEnclosures.velocity.contract (M : ArithModel) {t_lo t_up h : Float64Val}
    (ht : t_lo.IsFin ∧ 0 ≤ t_lo.val ∧ t_lo.val ≤ 1) (htu : t_up.IsFin ∧ 0 ≤ t_up.val ∧ t_up.val ≤ 1)
    (hh : h.IsFin ∧ 0 ≤ h.val) (quiet : (velocityE t_up (sOf M t_lo) h).Kept M) :
    let v := TailEnclosures.velocity M t_up (sOf M t_lo) h
    v.IsFin ∧ 0 ≤ v.val ∧ ∀ t s : ℝ, 0 ≤ t → t ≤ t_up.val → 0 ≤ s → s ≤ 1 - t_lo.val →
      (1 - 3 * u) * (t * s * h.val) ≤ v.val := by
  intro v
  obtain ⟨sf, sw, s0, s1⟩ := sOf_facts M ht.1 ht.2.1 ht.2.2
  set a := sOf M t_lo with ha
  have S0 : 0 ≤ 1 - t_lo.val := by linarith [ht.2.2]
  have m1 := mul_le_one_fin M htu.1 htu.2.1 htu.2.2 sf s0
  have m2 := mul_le_one_fin M m1.1 m1.2.1 (m1.2.2.trans s1) hh.1 hh.2
  have hf : v.IsFin := m2.1
  have g0 : Gd M 1 (1 - t_lo.val) (.f a) := Gd.leaf S0 fun _ => sw
  have g := ((Gd.exact (M := M) (x := t_up) htu.2.1).mul g0).mul (Gd.exact (x := h) hh.2)
  have w := g.2 quiet hf
  have X0 := g.1
  change Within _ _ v.val at w
  refine ⟨hf, w.nonneg X0, fun t s ht0 ht1 hs hs1 => ?_⟩
  have h1 := w.ge X0
  have h2 : t * s * h.val ≤ t_up.val * (1 - t_lo.val) * h.val :=
    mul_le_mul_of_nonneg_right (mul_le_mul ht1 hs1 hs htu.2.1) hh.2
  have h4 : 0 ≤ t * s * h.val := mul_nonneg (mul_nonneg ht0 hs) hh.2
  have h6 : (0 : ℝ) ≤ 1 - 3 * u := by
    have : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
    linarith
  have e : ((0 + 1 + 1 + 0 + 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [e] at h1
  exact (mul_le_mul_of_nonneg_left h2 h6).trans h1

/-- The reciprocal of line 127. -/
noncomputable def invT (M : ArithModel) (t : Float64Val) : Float64Val := M.div_rn float64One t

/-- The reciprocal of a `t` in `[2^-1022, 1]` is finite and at least 1. -/
private lemma invT_normal (M : ArithModel) {t : Float64Val} (ht : t.IsFin) (h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ t.val)
    (h1 : t.val ≤ 1) : (invT M t).IsFin ∧ 1 ≤ (invT M t).val := by
  have p : (0 : ℝ) < t.val := lt_of_lt_of_le (zpow_pos (by norm_num) _) h0
  have e : invT M t = roundRNVal M.rn M.rn_mem (1 / t.val) := by
    have := div_rn_finite M (a := float64One) (b := t) trivial ht (ne_of_gt p)
    simpa [invT, val_float64One] using this
  have x1 : (1 : ℝ) ≤ 1 / t.val := by rw [le_div_iff₀ p]; linarith
  have x2 : |1 / t.val| ≤ (2 : ℝ) ^ (1022 : ℤ) := by
    rw [abs_of_nonneg (by linarith), div_le_iff₀ p]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h0 (zpow_nonneg (by norm_num) _))
    rw [← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
  have le := abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (show (-1074 : ℤ) ≤ 1022 by norm_num)) x2
  have f : (invT M t).IsFin := by
    rw [e, roundRNVal_isFin_iff]
    refine le.trans ((le_of_lt ?_))
    unfold omegaMax
    have m : (2 : ℝ) ^ (971 : ℤ) ≤ 2 ^ (1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have q : (2 : ℝ) ^ (1024 : ℤ) = 4 * 2 ^ (1022 : ℤ) := by
      rw [show (1024 : ℤ) = 2 + 1022 by norm_num, zpow_add₀ (two_ne_zero' ℝ)]; norm_num
    have pos : (0 : ℝ) < 2 ^ (1022 : ℤ) := zpow_pos (by norm_num) _
    have gen : ∀ P Q R : ℝ, Q ≤ P → R = 4 * P → 0 < P → P < R - Q := fun P Q R a b c => by linarith
    exact gen _ _ _ m q pos
  refine ⟨f, ?_⟩
  rw [e] at f ⊢
  rw [roundRNVal_val M f]
  exact le_rn_of_le M isFloat64Unbounded_one x1

lemma invT_within (M : ArithModel) {t : Float64Val} (ht : t.IsFin) (h0 : 0 < t.val) (h1 : t.val ≤ 1)
    (hf : (invT M t).IsFin) : Within 1 (1 / t.val) (invT M t).val := by
  have v : (invT M t).val = M.rn (1 / t.val) := by
    have := div_rn_val M (a := float64One) trivial ht hf
    simpa [invT, val_float64One] using this
  have x1 : (1 : ℝ) ≤ 1 / t.val := by rw [le_div_iff₀ h0]; linarith
  have err := rn_rel_err M (x := 1 / t.val) (Or.inr (by
    rw [abs_of_nonneg (by linarith)]
    exact (zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 0)).trans x1))
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 / t.val), ← v] at err
  have h := abs_le.1 err
  have x0 : (0 : ℝ) ≤ 1 / t.val := by linarith
  refine ⟨?_, ?_⟩
  · rw [pow_one]; nlinarith [h.1]
  · rw [pow_one]
    have h2 : (invT M t).val ≤ (1 + u) * (1 / t.val) := by linarith [h.2]
    have h3 := mul_le_mul_of_nonneg_right h2 one_sub_u_nonneg
    nlinarith [mul_nonneg (mul_nonneg u_nonneg u_nonneg) x0]

private lemma grad_factor : 1 - 23 * u ≤ (1 - 3 * u) * ((1 - 8 * u) * (1 - u) ^ 4 / (1 + 8 * u)) := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have uu := mul_nonneg hu0 hu0
  have b : 1 - 4 * u ≤ (1 - u) ^ 4 := by simpa using q_bernoulli 4
  have d : 1 - 8 * u ≤ 1 / (1 + 8 * u) := by
    rw [le_div_iff₀ (by linarith)]
    have e : (1 - 8 * u) * (1 + 8 * u) = 1 - 64 * (u * u) := by ring
    linarith
  have e1 : (1 - 8 * u) * (1 - u) ^ 4 / (1 + 8 * u) = (1 - 8 * u) * (1 - u) ^ 4 * (1 / (1 + 8 * u)) := by ring
  have h2 : (1 - 8 * u) * (1 - 4 * u) * (1 - 8 * u) ≤ (1 - 8 * u) * (1 - u) ^ 4 * (1 / (1 + 8 * u)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left b (by linarith)) d (by linarith)
      (mul_nonneg (by linarith) (q_pos 4).le)
  rw [e1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - 3 * u))
  have a1 : 1 - 20 * u ≤ (1 - 8 * u) * (1 - 4 * u) * (1 - 8 * u) := by
    have e : (1 - 8 * u) * (1 - 4 * u) * (1 - 8 * u) = 1 - 20 * u + u * u * (128 - 256 * u) := by ring
    have := mul_nonneg uu (show (0 : ℝ) ≤ 128 - 256 * u by linarith)
    linarith
  have a2 := mul_le_mul_of_nonneg_left a1 (by linarith : (0 : ℝ) ≤ 1 - 3 * u)
  have e : (1 - 3 * u) * (1 - 20 * u) = 1 - 23 * u + 60 * (u * u) := by ring
  linarith

private lemma scaled_factor : 1 - 20 * u ≤ (1 - 2 * u) * ((1 - 8 * u) / ((1 + u) * (1 + 2 * u) ^ 2)) := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have uu := mul_nonneg hu0 hu0
  have h2 : (1 - 14 * u) ≤ (1 - 8 * u) / ((1 + u) * (1 + 2 * u) ^ 2) := by
    rw [le_div_iff₀ (mul_pos (show (0 : ℝ) < 1 + u by linarith) (pow_pos (show (0 : ℝ) < 1 + 2 * u by linarith) 2))]
    have h3 : (1 + u) * (1 + 2 * u) ^ 2 ≤ 1 + 6 * u := by
      have e : (1 + u) * (1 + 2 * u) ^ 2 = 1 + 5 * u + u * (u * (8 + 4 * u)) := by ring
      have h5 : u * (8 + 4 * u) ≤ 1 := by
        have := mul_le_mul hu (show 8 + 4 * u ≤ 9 by linarith) (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 100000000)
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hu0
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 - 14 * u)
    have e : (1 - 14 * u) * (1 + 6 * u) = 1 - 8 * u - 84 * (u * u) := by ring
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - 2 * u))
  have e : (1 - 2 * u) * (1 - 14 * u) = 1 - 16 * u + 28 * (u * u) := by ring
  linarith

/-- **Contract of `TailEnclosures.gradient`.** On the first ring the result is `g`, the argument `h` is not used.
Off it, `t_lo > 0`: the result bounds `s^3 h / (L0^2 t)` less `23u`, for every point of the cell. `L0sq` is `L0^2`
within `8u` (the library power of line 128). The result is a number `≥ 0` or `+∞`: on the first ring if `g` is one, off
it for `t_lo ≥ 2^-1022` (for a `t_lo` whose reciprocal overflows, `h = 0` gives "not a number"). -/
theorem TailEnclosures.gradient.contract (M : ArithModel) {first : Bool} {g t_lo h L0sq v : Float64Val} {L0 : ℝ}
    (ht : t_lo.IsFin ∧ 0 ≤ t_lo.val ∧ t_lo.val < 1) (hh : h.IsFin ∧ 0 ≤ h.val) (hL : 0 < L0)
    (hq : L0sq.IsFin ∧ |L0sq.val - L0 ^ 2| ≤ 8 * u * L0 ^ 2)
    (hv : v ∈ TailEnclosures.gradient M first g (sOf M t_lo) h (invT M t_lo) L0sq) :
    ((first = true → v = g) ∧ (first = false → 0 < t_lo.val → v.IsFin → 0 ≤ v.val ∧ ∀ s t : ℝ,
      0 ≤ s → s ≤ 1 - t_lo.val → t_lo.val ≤ t → (1 - 23 * u) * (s ^ 3 * h.val / (L0 ^ 2 * t)) ≤ v.val)) ∧
    (first = true → NonNegNumber g → NonNegNumber v) ∧
    (first = false → (2 : ℝ) ^ (-1022 : ℤ) ≤ t_lo.val → NonNegNumber v) := by
  have sign : (first = true → NonNegNumber g → NonNegNumber v) ∧
      (first = false → (2 : ℝ) ^ (-1022 : ℤ) ≤ t_lo.val → NonNegNumber v) := by
    obtain ⟨cube, hc, hv'⟩ := Prog.mem_bind.1 hv
    obtain ⟨_, _, hv'⟩ := Prog.mem_bind.1 hv'
    rw [Prog.mem_pure] at hv'
    refine ⟨fun e gg => by rw [hv', e]; exact gg, fun e tn => ?_⟩
    obtain ⟨sf, -, s0, s1⟩ := sOf_facts M ht.1 ht.2.1 ht.2.2.le
    have a3 : 0 ≤ (sOf M t_lo).val ^ 3 := pow_nonneg s0 3
    have c : cube.IsFin ∧ 0 ≤ cube.val := by
      have Slow := float_lt_one ht.1 ht.2.2
      obtain ⟨-, sw, -⟩ := sOf_facts M ht.1 ht.2.1 ht.2.2.le
      have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
      have alow : (2 : ℝ) ^ (-54 : ℤ) ≤ (sOf M t_lo).val := by
        have h1 := sw.1
        rw [pow_one] at h1
        have h2 : (1 - t_lo.val) / 2 ≤ (1 - u) * (1 - t_lo.val) := by
          nlinarith [zpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (-53 : ℤ)]
        have e2 : (2 : ℝ) ^ (-54 : ℤ) = (2 : ℝ) ^ (-53 : ℤ) / 2 := by
          rw [eq_div_iff (two_ne_zero' ℝ), ← zpow_add_one₀ (two_ne_zero' ℝ)]; rfl
        rw [e2]
        exact le_trans (le_trans (div_le_div_of_nonneg_right Slow (by norm_num)) h2) h1
      have a3low : (2 : ℝ) ^ (-1022 : ℤ) ≤ (sOf M t_lo).val ^ 3 := by
        refine le_trans ?_ (pow_le_pow_left₀ (zpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (-54 : ℤ)) alow 3)
        rw [← zpow_natCast, ← zpow_mul]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have a3le : |(sOf M t_lo).val ^ 3| ≤ omegaMax / 2 := by
        rw [abs_of_nonneg a3]
        exact (pow_le_one₀ s0 s1).trans (by linarith [two_le_omegaMax])
      have k := (Prog.mem_any.1 hc) sf (Or.inr (by rw [abs_of_nonneg a3]; exact a3low)) a3le
      refine ⟨k.1, ?_⟩
      have k2 := abs_le.1 k.2
      rw [abs_of_nonneg a3] at k2
      nlinarith [k2.1]
    have tpos : (0 : ℝ) < t_lo.val := lt_of_lt_of_le (zpow_pos (by norm_num) _) tn
    obtain ⟨i1, i2⟩ := invT_normal M ht.1 tn ht.2.2.le
    have L2 : 0 < L0 ^ 2 := pow_pos hL 2
    have q0 : 0 < L0sq.val := by
      have h1 := (abs_le.1 hq.2).1
      have hu : u ≤ 1 / 100 := le_trans u_le (by norm_num)
      nlinarith
    have ev : v = (gradientE cube h (invT M t_lo) L0sq).ev M := by rw [hv', e]; rfl
    rw [ev]
    change NonNegNumber (M.div_rn (M.mul_rn (M.mul_rn cube h) (invT M t_lo)) L0sq)
    exact nonNeg_div M (nonNeg_mul M (nonNeg_mul_fin M c.1 c.2 hh.1 hh.2) i1 (by linarith)) hq.1 q0
  refine ⟨?_, sign⟩
  obtain ⟨cube, hc, hv⟩ := Prog.mem_bind.1 hv
  obtain ⟨_, hk, hv⟩ := Prog.mem_bind.1 hv
  rw [Prog.mem_require] at hk
  rw [Prog.mem_pure] at hv
  refine ⟨fun e => by rw [hv, e]; rfl, fun e t0 hf => ?_⟩
  have ev : v = (gradientE cube h (invT M t_lo) L0sq).ev M := by rw [hv, e]; rfl
  have quiet := hk e
  obtain ⟨sf, sw, s0, s1⟩ := sOf_facts M ht.1 ht.2.1 ht.2.2.le
  set a := sOf M t_lo with ha
  set S := 1 - t_lo.val with hS
  have S0 : 0 < S := by rw [hS]; linarith [ht.2.2]
  have Slow : (2 : ℝ) ^ (-53 : ℤ) ≤ S := float_lt_one ht.1 ht.2.2
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have alow : S / 2 ≤ a.val := by
    have := sw.1
    rw [pow_one] at this
    refine le_trans ?_ this
    nlinarith
  have a3low : (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val ^ 3 := by
    have h1 : (2 : ℝ) ^ (-54 : ℤ) ≤ a.val := by
      have e : (2 : ℝ) ^ (-54 : ℤ) = (2 : ℝ) ^ (-53 : ℤ) / 2 := by
        rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; rfl
      rw [e]
      exact le_trans (div_le_div_of_nonneg_right Slow (by norm_num)) alow
    have h2 := pow_le_pow_left₀ (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-54 : ℤ)) h1 3
    refine le_trans ?_ h2
    rw [← zpow_natCast, ← zpow_mul]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have a3pos : 0 ≤ a.val ^ 3 := pow_nonneg s0 3
  have a3le : |a.val ^ 3| ≤ omegaMax / 2 := by
    rw [abs_of_nonneg a3pos]
    refine (pow_le_one₀ s0 s1).trans ?_
    linarith [two_le_omegaMax]
  obtain ⟨cf, cerr⟩ := (show cube.IsFin ∧ |cube.val - a.val ^ 3| ≤ 8 * u * |a.val ^ 3| from
    by
      have := Prog.mem_any.1 hc
      exact this sf (Or.inr (by rw [abs_of_nonneg a3pos]; exact a3low)) a3le)
  rw [abs_of_nonneg a3pos] at cerr
  have c := abs_le.1 cerr
  have c0 : 0 ≤ cube.val := le_trans (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 8 * u) a3pos) (by linarith [c.1])
  have L2 : 0 < L0 ^ 2 := pow_pos hL 2
  have q := abs_le.1 hq.2
  have q0 : 0 < L0sq.val := lt_of_lt_of_le (mul_pos (by linarith : (0 : ℝ) < 1 - 8 * u) L2) (by linarith [q.1])
  have f := hf
  rw [ev] at f
  have f1 := div_rn_isFin_left M f
  have f2 := (mul_rn_isFin_args M f1).2
  have iw := invT_within M ht.1 t0 ht.2.2.le f2
  have i0 : 0 ≤ (invT M t_lo).val := iw.nonneg (one_div_nonneg.2 t0.le)
  have g3 := (((Gd.exact (M := M) (x := cube) c0).mul (Gd.exact (x := h) hh.2)).mul
    (Gd.exact (x := invT M t_lo) i0)).div (Gd.exact (x := L0sq) q0.le) q0 hq.1
  have w := g3.2 quiet f
  have X0 := g3.1
  change Within _ _ ((gradientE cube h (invT M t_lo) L0sq).ev M).val at w
  rw [← ev] at w
  refine ⟨w.nonneg X0, fun s t hs hs1 htt => ?_⟩
  have h1 := w.ge X0
  have e3 : ((0 + 0 + 1 + 0 + 1 + 0 + 1 : ℕ) : ℝ) = 3 := by norm_num
  rw [e3] at h1
  have tpos : 0 < t := lt_of_lt_of_le t0 htt
  have cl : (1 - 8 * u) * ((1 - u) ^ 3 * S ^ 3) ≤ cube.val := by
    have h2 : (1 - u) * S ≤ a.val := by simpa using sw.1
    have h3 := pow_le_pow_left₀ (mul_nonneg one_sub_u_nonneg S0.le) h2 3
    rw [mul_pow] at h3
    exact (mul_le_mul_of_nonneg_left h3 (by linarith)).trans (by linarith [c.1])
  have il : (1 - u) * (1 / t_lo.val) ≤ (invT M t_lo).val := by simpa using iw.1
  have qu : L0sq.val ≤ (1 + 8 * u) * L0 ^ 2 := by linarith [q.2]
  have low : (1 - 8 * u) * ((1 - u) ^ 3 * S ^ 3) * h.val * ((1 - u) * (1 / t_lo.val)) / ((1 + 8 * u) * L0 ^ 2)
      ≤ cube.val * h.val * (invT M t_lo).val / L0sq.val := by
    have p1 : 0 ≤ (1 - 8 * u) * ((1 - u) ^ 3 * S ^ 3) :=
      mul_nonneg (by linarith) (mul_nonneg (q_pos 3).le (pow_nonneg S0.le 3))
    have p2 : 0 ≤ (1 - u) * (1 / t_lo.val) := mul_nonneg one_sub_u_nonneg (one_div_nonneg.2 t0.le)
    exact div_le_div₀ (mul_nonneg (mul_nonneg c0 hh.2) i0)
      (mul_le_mul (mul_le_mul_of_nonneg_right cl hh.2) il p2 (mul_nonneg c0 hh.2)) q0 qu
  have target : s ^ 3 * h.val / (L0 ^ 2 * t) ≤ S ^ 3 * h.val * (1 / t_lo.val) / L0 ^ 2 := by
    have h2 := pow_le_pow_left₀ hs hs1 3
    have h3 : s ^ 3 * h.val / (L0 ^ 2 * t) = s ^ 3 * h.val * (1 / t) / L0 ^ 2 := by
      rw [mul_one_div, div_div, mul_comm t]
    rw [h3]
    refine div_le_div_of_nonneg_right ?_ L2.le
    exact mul_le_mul (mul_le_mul_of_nonneg_right h2 hh.2) (one_div_le_one_div_of_le t0 htt)
      (one_div_nonneg.2 tpos.le) (mul_nonneg (pow_nonneg S0.le 3) hh.2)
  set Y := S ^ 3 * h.val * (1 / t_lo.val) / L0 ^ 2 with hY
  have Y0 : 0 ≤ Y :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg S0.le 3) hh.2) (one_div_nonneg.2 t0.le)) L2.le
  have factor := grad_factor
  have e2 : (1 - 8 * u) * ((1 - u) ^ 3 * S ^ 3) * h.val * ((1 - u) * (1 / t_lo.val)) / ((1 + 8 * u) * L0 ^ 2)
      = ((1 - 8 * u) * (1 - u) ^ 4 / (1 + 8 * u)) * Y := by
    rw [hY]; generalize 1 + 8 * u = k; ring
  rw [e2] at low
  have s3 : 0 ≤ (1 : ℝ) - 3 * u := by linarith
  have s23 : 0 ≤ (1 : ℝ) - 23 * u := by linarith
  calc (1 - 23 * u) * (s ^ 3 * h.val / (L0 ^ 2 * t)) ≤ (1 - 23 * u) * Y := mul_le_mul_of_nonneg_left target s23
    _ ≤ (1 - 3 * u) * ((1 - 8 * u) * (1 - u) ^ 4 / (1 + 8 * u)) * Y := mul_le_mul_of_nonneg_right factor Y0
    _ = (1 - 3 * u) * (((1 - 8 * u) * (1 - u) ^ 4 / (1 + 8 * u)) * Y) := by ring
    _ ≤ (1 - 3 * u) * (cube.val * h.val * (invT M t_lo).val / L0sq.val) := mul_le_mul_of_nonneg_left low s3
    _ ≤ v.val := h1

/-- **Contract of `TailEnclosures.scaled_gradient`.** Off the first ring the result bounds `s h / t` less `4u`; on it,
`L0^2 g / s^2` less `20u`, and `h` is not used. For every point of the cell. The result is a number `≥ 0` or `+∞`: off
the first ring for `t_lo ≥ 2^-1022`, on it for `t_up < 1`. -/
theorem TailEnclosures.scaled_gradient.contract (M : ArithModel) {first : Bool} {g t_lo t_up h L0sq : Float64Val}
    {L0 : ℝ} (ht : t_lo.IsFin ∧ 0 ≤ t_lo.val ∧ t_lo.val ≤ 1) (htu : t_up.IsFin ∧ 0 ≤ t_up.val ∧ t_up.val ≤ 1)
    (hg : g.IsFin ∧ 0 ≤ g.val) (hh : h.IsFin ∧ 0 ≤ h.val) (hL : 0 < L0)
    (hq : L0sq.IsFin ∧ |L0sq.val - L0 ^ 2| ≤ 8 * u * L0 ^ 2)
    (quiet : (scaledE first g (sOf M t_lo) (sOf M t_up) h (invT M t_lo) L0sq).Kept M) :
    let v := TailEnclosures.scaled_gradient M first g (sOf M t_lo) (sOf M t_up) h (invT M t_lo) L0sq
    (v.IsFin →
      (first = false → 0 < t_lo.val → 0 ≤ v.val ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ 1 - t_lo.val → t_lo.val ≤ t →
        (1 - 4 * u) * (s * h.val / t) ≤ v.val) ∧
      (first = true → t_up.val < 1 ∧ 0 ≤ v.val ∧ ∀ s : ℝ, 1 - t_up.val ≤ s →
        (1 - 20 * u) * (L0 ^ 2 * g.val / s ^ 2) ≤ v.val)) ∧
    (first = false → (2 : ℝ) ^ (-1022 : ℤ) ≤ t_lo.val → NonNegNumber v) ∧
    (first = true → t_up.val < 1 → NonNegNumber v) := by
  intro v
  have sign : (first = false → (2 : ℝ) ^ (-1022 : ℤ) ≤ t_lo.val → NonNegNumber v) ∧
      (first = true → t_up.val < 1 → NonNegNumber v) := by
    obtain ⟨sf, -, s0, s1⟩ := sOf_facts M ht.1 ht.2.1 ht.2.2
    refine ⟨fun e tn => ?_, fun e tu => ?_⟩
    · have ev : v = M.mul_rn (M.mul_rn (sOf M t_lo) h) (invT M t_lo) := by
        change (scaledE first g (sOf M t_lo) (sOf M t_up) h (invT M t_lo) L0sq).ev M = _
        rw [e]; rfl
      obtain ⟨i1, i2⟩ := invT_normal M ht.1 tn ht.2.2
      have m := mul_le_one_fin M sf s0 s1 hh.1 hh.2
      rw [ev]; exact nonNeg_mul_fin M m.1 m.2.1 i1 (by linarith)
    · obtain ⟨lf, lw, l0, l1⟩ := sOf_facts M htu.1 htu.2.1 htu.2.2
      have ev : v = M.div_rn (M.mul_rn g L0sq) (M.mul_rn (sOf M t_up) (sOf M t_up)) := by
        change (scaledE first g (sOf M t_lo) (sOf M t_up) h (invT M t_lo) L0sq).ev M = _
        rw [e]; rfl
      have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
      have q0 : 0 ≤ L0sq.val := by
        have h1 := (abs_le.1 hq.2).1
        nlinarith [pow_pos hL 2]
      have alow : (2 : ℝ) ^ (-54 : ℤ) ≤ (sOf M t_up).val := by
        have Slow := float_lt_one htu.1 tu
        have h1 := lw.1
        rw [pow_one] at h1
        have h2 : (1 - t_up.val) / 2 ≤ (1 - u) * (1 - t_up.val) := by
          nlinarith [zpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (-53 : ℤ)]
        have e2 : (2 : ℝ) ^ (-54 : ℤ) = (2 : ℝ) ^ (-53 : ℤ) / 2 := by
          rw [eq_div_iff (two_ne_zero' ℝ), ← zpow_add_one₀ (two_ne_zero' ℝ)]; rfl
        rw [e2]
        exact le_trans (le_trans (div_le_div_of_nonneg_right Slow (by norm_num)) h2) h1
      have m := mul_le_one_fin M lf l0 l1 lf l0
      have d0 : 0 < (M.mul_rn (sOf M t_up) (sOf M t_up)).val := by
        have h2 : (2 : ℝ) ^ (-108 : ℤ) ≤ (sOf M t_up).val * (sOf M t_up).val := by
          have e3 : (2 : ℝ) ^ (-108 : ℤ) = 2 ^ (-54 : ℤ) * 2 ^ (-54 : ℤ) := by
            rw [← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
          rw [e3]
          exact mul_le_mul alow alow (zpow_nonneg (by norm_num) _) l0
        rw [mul_rn_val M m.1]
        exact lt_of_lt_of_le (zpow_pos (by norm_num) (-108 : ℤ))
          (le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) h2)
      rw [ev]; exact nonNeg_div M (nonNeg_mul_fin M hg.1 hg.2 hq.1 q0) m.1 d0
  refine ⟨fun hf => ?_, sign⟩
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  obtain ⟨sf, sw, s0, s1⟩ := sOf_facts M ht.1 ht.2.1 ht.2.2
  obtain ⟨lf, lw, l0, l1⟩ := sOf_facts M htu.1 htu.2.1 htu.2.2
  have S0 : 0 ≤ 1 - t_lo.val := by linarith [ht.2.2]
  refine ⟨fun e t0 => ?_, fun e => ?_⟩
  · have ev : v = ((FE.mul (.mul (.f (sOf M t_lo)) (.f h)) (.f (invT M t_lo)))).ev M := by
      change (scaledE first g (sOf M t_lo) (sOf M t_up) h (invT M t_lo) L0sq).ev M = _
      rw [e]; rfl
    have k := quiet
    rw [e] at k
    change (FE.mul (.mul (.f (sOf M t_lo)) (.f h)) (.f (invT M t_lo))).Kept M at k
    have f := hf
    rw [ev] at f
    have f2 := (mul_rn_isFin_args M f).2
    have iw := invT_within M ht.1 t0 ht.2.2 f2
    have g0 : Gd M 1 (1 - t_lo.val) (.f (sOf M t_lo)) := Gd.leaf S0 fun _ => sw
    have gi : Gd M 1 (1 / t_lo.val) (.f (invT M t_lo)) := Gd.leaf (one_div_nonneg.2 t0.le) fun _ => iw
    have G := (g0.mul (Gd.exact (x := h) hh.2)).mul gi
    have w := G.2 k f
    have X0 := G.1
    rw [← ev] at w
    refine ⟨w.nonneg X0, fun s t hs hs1 htt => ?_⟩
    have h1 := w.ge X0
    have e4 : ((1 + 0 + 1 + 1 + 1 : ℕ) : ℝ) = 4 := by norm_num
    rw [e4] at h1
    refine (mul_le_mul_of_nonneg_left ?_ (by linarith : (0 : ℝ) ≤ 1 - 4 * u)).trans h1
    have e5 : s * h.val / t = s * h.val * (1 / t) := by ring
    rw [e5]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hs1 hh.2) (one_div_le_one_div_of_le t0 htt)
      (one_div_nonneg.2 (le_trans t0.le htt)) (mul_nonneg S0 hh.2)
  · set b := sOf M t_up with hb
    have ev : v = ((FE.div (.mul (.f g) (.f L0sq)) (.mul (.f b) (.f b)))).ev M := by
      change (scaledE first g (sOf M t_lo) b h (invT M t_lo) L0sq).ev M = _
      rw [e]; rfl
    have k := quiet
    rw [e] at k
    change (FE.div (.mul (.f g) (.f L0sq)) (.mul (.f b) (.f b))).Kept M at k
    have f := hf
    rw [ev] at f
    have m := mul_le_one_fin M lf l0 l1 lf l0
    have d0 : (M.mul_rn b b).val ≠ 0 :=
      div_rn_ne_zero M (div_rn_isFin_left M f) m.1 f
    have derr : |(M.mul_rn b b).val - b.val * b.val| ≤ u * |b.val * b.val| :=
      mul_quiet M m.1 k.2.1.2.2
    rw [abs_of_nonneg (mul_nonneg l0 l0)] at derr
    have d := abs_le.1 derr
    have bpos : 0 < b.val := by
      rcases lt_or_eq_of_le l0 with c | c
      · exact c
      · exfalso
        apply d0
        have h2 := m.2.2
        rw [← c] at h2
        exact le_antisymm h2 m.2.1
    have T0 : 0 < 1 - t_up.val := by
      by_contra c
      have h2 := lw.2
      rw [pow_one] at h2
      have h3 : 0 < b.val * (1 - u) := mul_pos bpos one_sub_u_pos
      linarith
    have L2 : 0 < L0 ^ 2 := pow_pos hL 2
    have q := abs_le.1 hq.2
    have q0 : 0 < L0sq.val := lt_of_lt_of_le (mul_pos (by linarith : (0 : ℝ) < 1 - 8 * u) L2) (by linarith [q.1])
    have dpos : 0 < (M.mul_rn b b).val := lt_of_le_of_ne m.2.1 (Ne.symm d0)
    have num : Gd M 1 (g.val * L0sq.val) (.mul (.f g) (.f L0sq)) :=
      (Gd.exact (x := g) hg.2).mul (Gd.exact (x := L0sq) q0.le)
    have den : Gd M 0 (M.mul_rn b b).val (.f (M.mul_rn b b)) := Gd.exact m.2.1
    have G := num.div den dpos m.1
    have kk : (FE.div (.mul (.f g) (.f L0sq)) (.f (M.mul_rn b b))).Kept M := ⟨k.1, trivial, k.2.2⟩
    have w := G.2 kk f
    have X0 := G.1
    change Within _ _ (((FE.div (.mul (.f g) (.f L0sq)) (.mul (.f b) (.f b)))).ev M).val at w
    rw [← ev] at w
    refine ⟨by linarith, w.nonneg X0, fun s hs => ?_⟩
    have h1 := w.ge X0
    have e2 : ((1 + 0 + 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [e2] at h1
    have spos : 0 < s := lt_of_lt_of_le T0 hs
    have bup : b.val ≤ (1 + 2 * u) * s := by
      have h2 := lw.2
      rw [pow_one] at h2
      have h3 : b.val * (1 - u) ≤ (1 + 2 * u) * s * (1 - u) := by
        refine h2.trans (hs.trans ?_)
        nlinarith [mul_nonneg hu0 spos.le, mul_nonneg (mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ 1 / 2 - u)) spos.le]
      exact le_of_mul_le_mul_right h3 one_sub_u_pos
    have dup : (M.mul_rn b b).val ≤ (1 + u) * ((1 + 2 * u) * s) ^ 2 := by
      have h2 := mul_le_mul bup bup l0 (le_trans l0 bup)
      have h3 : (M.mul_rn b b).val ≤ (1 + u) * (b.val * b.val) := by linarith [d.2]
      rw [sq]
      exact h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    have ql : (1 - 8 * u) * L0 ^ 2 ≤ L0sq.val := by linarith [q.1]
    have low : g.val * ((1 - 8 * u) * L0 ^ 2) / ((1 + u) * ((1 + 2 * u) * s) ^ 2)
        ≤ g.val * L0sq.val / (M.mul_rn b b).val :=
      div_le_div₀ (mul_nonneg hg.2 q0.le) (mul_le_mul_of_nonneg_left ql hg.2) dpos dup
    set Y := L0 ^ 2 * g.val / s ^ 2 with hY
    have Y0 : 0 ≤ Y := div_nonneg (mul_nonneg (sq_nonneg L0) hg.2) (sq_nonneg s)
    have e3 : g.val * ((1 - 8 * u) * L0 ^ 2) / ((1 + u) * ((1 + 2 * u) * s) ^ 2)
        = ((1 - 8 * u) / ((1 + u) * (1 + 2 * u) ^ 2)) * Y := by
      rw [hY, div_mul_div_comm, mul_pow]; congr 1 <;> ring
    rw [e3] at low
    have factor := scaled_factor
    have s2 : 0 ≤ (1 : ℝ) - 2 * u := by linarith
    calc (1 - 20 * u) * Y ≤ (1 - 2 * u) * ((1 - 8 * u) / ((1 + u) * (1 + 2 * u) ^ 2)) * Y :=
          mul_le_mul_of_nonneg_right factor Y0
      _ = (1 - 2 * u) * (((1 - 8 * u) / ((1 + u) * (1 + 2 * u) ^ 2)) * Y) := by ring
      _ ≤ (1 - 2 * u) * (g.val * L0sq.val / (M.mul_rn b b).val) := mul_le_mul_of_nonneg_left low s2
      _ ≤ v.val := h1

/-! ## `CertificateCells.coefficient_bounds` (lines 251-262), one mesh cell -/

/-- The constant `MARGIN` of line 20. -/
lemma margin_facts (M : ArithModel) :
    (margin M).IsFin ∧ 1 + 90060 * u ≤ (margin M).val ∧ (margin M).val ≤ 1 + 90100 * u := by
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have h11 : c11 M = lit M (1 / 10 ^ 11) := rfl
  have b11 : |(1 : ℝ) / 10 ^ 11| ≤ omegaMax := by
    rw [abs_of_nonneg (by norm_num)]
    exact le_trans (by norm_num) one_le_omegaMax
  obtain ⟨f11, v11⟩ := lit_val M b11
  have r11 := rn_rel_err M (x := (1 : ℝ) / 10 ^ 11) (Or.inr (by
    rw [abs_of_nonneg (by norm_num)]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ -40 by norm_num)) (by norm_num)))
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 11), ← v11] at r11
  have h := abs_le.1 r11
  have x0 : (0 : ℝ) ≤ 1 + (lit M (1 / 10 ^ 11)).val := by
    have : u * (1 / 10 ^ 11) ≤ 1 / 10 ^ 11 := by rw [hu]; norm_num
    linarith [h.1]
  have x2 : 1 + (lit M (1 / 10 ^ 11)).val ≤ 2 := by
    have : u * (1 / 10 ^ 11) + 1 / 10 ^ 11 ≤ 1 := by rw [hu]; norm_num
    linarith [h.2]
  have e : margin M = roundRNVal M.rn M.rn_mem (1 + (lit M (1 / 10 ^ 11)).val) := by
    unfold margin
    rw [h11, add_rn_finite M (a := float64One) trivial f11, val_float64One]
  have b2 : |M.rn (1 + (lit M (1 / 10 ^ 11)).val)| ≤ omegaMax := by
    refine abs_rn_le_omegaMax M ?_
    rw [abs_of_nonneg x0]
    exact x2.trans two_le_omegaMax
  have f : (margin M).IsFin := by rw [e, roundRNVal_isFin_iff]; exact b2
  have v : (margin M).val = M.rn (1 + (lit M (1 / 10 ^ 11)).val) := by
    rw [e] at f ⊢; exact roundRNVal_val M f
  have r := rn_rel_err M (x := 1 + (lit M (1 / 10 ^ 11)).val) (by
    rcases le_total 1 (1 + (lit M (1 / 10 ^ 11)).val) with c | c
    · refine Or.inr ?_
      rw [abs_of_nonneg x0]
      exact (zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 0)).trans c
    · refine Or.inr ?_
      rw [abs_of_nonneg x0]
      have : u * (1 / 10 ^ 11) ≤ 1 / 10 ^ 11 := by rw [hu]; norm_num
      have h3 : (1 : ℝ) ≤ 1 + (lit M (1 / 10 ^ 11)).val := by linarith [h.1]
      exact (zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 0)).trans h3)
  rw [abs_of_nonneg x0, ← v] at r
  have r' := abs_le.1 r
  refine ⟨f, ?_, ?_⟩
  · have l : (1 : ℝ) / 10 ^ 11 - u * (1 / 10 ^ 11) ≤ (lit M (1 / 10 ^ 11)).val := by linarith [h.1]
    have n : (1 + 90060 * u : ℝ) ≤ (1 - u) * (1 + (1 / 10 ^ 11 - u * (1 / 10 ^ 11))) := by
      rw [hu]; norm_num
    have := mul_le_mul_of_nonneg_left (show 1 + (1 / 10 ^ 11 - u * (1 / 10 ^ 11)) ≤ 1 + (lit M (1 / 10 ^ 11)).val by
      linarith) one_sub_u_nonneg
    linarith [r'.1]
  · have l : (lit M (1 / 10 ^ 11)).val ≤ 1 / 10 ^ 11 + u * (1 / 10 ^ 11) := by linarith [h.2]
    have n : (1 + u : ℝ) * (1 + (1 / 10 ^ 11 + u * (1 / 10 ^ 11))) ≤ 1 + 90100 * u := by
      rw [hu]; norm_num
    have := mul_le_mul_of_nonneg_left (show 1 + (lit M (1 / 10 ^ 11)).val ≤ 1 + (1 / 10 ^ 11 + u * (1 / 10 ^ 11)) by
      linarith) (by linarith [u_nonneg] : (0 : ℝ) ≤ 1 + u)
    linarith [r'.2]

/-- A rounded value is `x (1 + d)`. -/
lemma exists_delta {v x : ℝ} (h : |v - x| ≤ u * |x|) : ∃ d, |d| ≤ u ∧ v = x * (1 + d) := by
  by_cases hx : x = 0
  · subst hx
    simp only [abs_zero, mul_zero, sub_zero, abs_nonpos_iff] at h
    exact ⟨0, by simpa using u_nonneg, by simp [h]⟩
  · refine ⟨(v - x) / x, ?_, ?_⟩
    · rw [abs_div, div_le_iff₀ (abs_pos.2 hx)]; exact h
    · field_simp; ring

/-- Line 262, one of the two quotients: `B` times the square of `s0`, over the square of `L0`. -/
def hatE (B s0 L0sq : Float64Val) : FE := .div (.mul (.f B) (.mul (.f s0) (.f s0))) (.f L0sq)

/-- The six numbers of `coefficient_bounds` for one mesh cell. -/
structure Coeffs where
  h : Float64Val
  margin : Float64Val
  a_omega : Float64Val
  a_s : Float64Val
  B : Float64Val
  Bhat : Float64Val

open Classical in
/-- Lines 251-262 for one mesh cell. `U0 … U3` are the four rows of the class `v_l` on the side `+`, `M0 … M3` those
of `v_shift` on the side `-`; the six numbers after them are the entries of `class_functions[a, b]`. -/
noncomputable def CertificateCells.coefficient_bounds (M : ArithModel)
    (U0 U1 U2 U3 M0 M1 M2 M3 th_lo th_up th_d2 vp_lo vp_up vp_d2 c w0 s_up s_lo L0sq : Float64Val) : Coeffs :=
  let B := M.sub_rn (M.add_rn U3 M3) vp_d2
  { h := M.sub_rn th_lo c
    margin := M.sub_rn (M.sub_rn float64One (M.mul_rn (M.add_rn U0 M0) (NSOrbit.Rnd5a.margin M))) th_up
    a_omega := M.sub_rn (M.add_rn (M.add_rn (lit M (1 / 4)) U1) M1) vp_up
    a_s := M.add_rn (M.add_rn (M.sub_rn (M.sub_rn vp_lo th_d2) (M.mul_rn c w0)) U2) M2
    B := B
    Bhat := if B.lt float64Zero then (hatE B s_up L0sq).ev M else (hatE B s_lo L0sq).ev M }

/-- The range monitor counted nothing in the products and quotients of `coefficient_bounds`. -/
structure CoeffQuiet (M : ArithModel) (U0 M0 U3 M3 vp_d2 c w0 s_up s_lo L0sq : Float64Val) : Prop where
  rows : (FE.mul (.add (.f U0) (.f M0)) (.f (NSOrbit.Rnd5a.margin M))).Kept M
  cw : (FE.mul (.f c) (.f w0)).Kept M
  up : (hatE (M.sub_rn (M.add_rn U3 M3) vp_d2) s_up L0sq).Kept M
  lo : (hatE (M.sub_rn (M.add_rn U3 M3) vp_d2) s_lo L0sq).Kept M

lemma quarter_facts (M : ArithModel) : (lit M (1 / 4)).IsFin ∧ (lit M (1 / 4)).val = 1 / 4 := by
  have e : (1 : ℝ) / 4 = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
  have b : |(1 : ℝ) / 4| ≤ omegaMax := by
    rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax
  obtain ⟨f, v⟩ := lit_val M b
  refine ⟨f, ?_⟩
  rw [v]
  refine rn_of_unbounded M ?_
  rw [e]; exact isFloat64Unbounded_zpow (by norm_num)

private lemma pow5_up : (1 + u) ^ 5 ≤ 1 + 6 * u := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have p2 : u ^ 2 ≤ u * (1 / 100000000) := by rw [sq]; exact mul_le_mul_of_nonneg_left hu hu0
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have p3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0 u1 (by norm_num)
  have p4 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0 u1 (by norm_num)
  have p5 : u ^ 5 ≤ u ^ 2 := pow_le_pow_of_le_one hu0 u1 (by norm_num)
  have e : (1 + u) ^ 5 = 1 + 5 * u + 10 * u ^ 2 + 10 * u ^ 3 + 5 * u ^ 4 + u ^ 5 := by ring
  rw [e]; linarith

private lemma delta_bounds {d : ℝ} (h : |d| ≤ u) : 1 - u ≤ 1 + d ∧ 1 + d ≤ 1 + u := by
  have := abs_le.1 h
  exact ⟨by linarith, by linarith⟩

/-- The factor of line 262. -/
private lemma hat_value (M : ArithModel) {B t0 L0sq : Float64Val} {L0 : ℝ} (hL : 0 < L0)
    (ht : t0.IsFin ∧ 0 ≤ t0.val ∧ t0.val ≤ 1) (hq : L0sq.IsFin ∧ |L0sq.val - L0 ^ 2| ≤ 8 * u * L0 ^ 2)
    (quiet : (hatE B (sOf M t0) L0sq).Kept M) (hf : ((hatE B (sOf M t0) L0sq).ev M).IsFin) :
    B.IsFin ∧ ∃ th, 1 - 15 * u ≤ th ∧ th ≤ 1 + 15 * u ∧
      ((hatE B (sOf M t0) L0sq).ev M).val = B.val * th * (1 - t0.val) ^ 2 / L0 ^ 2 := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  obtain ⟨sf, -, s0, s1⟩ := sOf_facts M ht.1 ht.2.1 ht.2.2
  have serr : |(sOf M t0).val - (1 - t0.val)| ≤ u * |1 - t0.val| := sub_rn_rel_err M (a := float64One) sf
  obtain ⟨d0, hd0, es⟩ := exists_delta serr
  set a := sOf M t0 with ha
  have fp : (M.mul_rn B (M.mul_rn a a)).IsFin := div_rn_isFin_left M (b := L0sq) hf
  have hB := (mul_rn_isFin_args M fp).1
  have fq := (mul_rn_isFin_args M fp).2
  refine ⟨hB, ?_⟩
  obtain ⟨d1, hd1, eq1⟩ := exists_delta (mul_quiet M fq quiet.1.2.1.2.2)
  obtain ⟨d2, hd2, eq2⟩ := exists_delta (mul_quiet M fp quiet.1.2.2)
  have fr : (M.div_rn (M.mul_rn B (M.mul_rn a a)) L0sq).IsFin := hf
  obtain ⟨d3, hd3, eq3⟩ := exists_delta (div_quiet M hq.1 fr quiet.2.2)
  have L2 : 0 < L0 ^ 2 := pow_pos hL 2
  set e := (L0sq.val - L0 ^ 2) / L0 ^ 2 with he
  have ee : L0sq.val = L0 ^ 2 * (1 + e) := by rw [he]; field_simp; ring
  have eb : |e| ≤ 8 * u := by
    rw [he, abs_div, abs_of_pos L2, div_le_iff₀ L2]; exact hq.2
  have ebb := abs_le.1 eb
  have epos : 0 < 1 + e := by linarith [ebb.1]
  set N := (1 + d0) * (1 + d0) * (1 + d1) * (1 + d2) * (1 + d3) with hN
  have b0 := delta_bounds hd0
  have b1 := delta_bounds hd1
  have b2 := delta_bounds hd2
  have b3 := delta_bounds hd3
  have m0 : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  have n0 : ∀ {d : ℝ}, |d| ≤ u → 0 ≤ 1 + d := fun h => m0.trans (delta_bounds h).1
  have Nlo : (1 - u) ^ 5 ≤ N := by
    have e5 : (1 - u) ^ 5 = (1 - u) * (1 - u) * (1 - u) * (1 - u) * (1 - u) := by ring
    rw [e5, hN]
    have c2 := mul_le_mul b0.1 b0.1 m0 (n0 hd0)
    have c3 := mul_le_mul c2 b1.1 m0 (mul_nonneg (n0 hd0) (n0 hd0))
    have c4 := mul_le_mul c3 b2.1 m0 (mul_nonneg (mul_nonneg (n0 hd0) (n0 hd0)) (n0 hd1))
    exact mul_le_mul c4 b3.1 m0 (mul_nonneg (mul_nonneg (mul_nonneg (n0 hd0) (n0 hd0)) (n0 hd1)) (n0 hd2))
  have Nhi : N ≤ (1 + u) ^ 5 := by
    have e5 : (1 + u) ^ 5 = (1 + u) * (1 + u) * (1 + u) * (1 + u) * (1 + u) := by ring
    have p0 : (0 : ℝ) ≤ 1 + u := by linarith
    rw [e5, hN]
    have c2 := mul_le_mul b0.2 b0.2 (n0 hd0) p0
    have c3 := mul_le_mul c2 b1.2 (n0 hd1) (mul_nonneg p0 p0)
    have c4 := mul_le_mul c3 b2.2 (n0 hd2) (mul_nonneg (mul_nonneg p0 p0) p0)
    exact mul_le_mul c4 b3.2 (n0 hd3) (mul_nonneg (mul_nonneg (mul_nonneg p0 p0) p0) p0)
  refine ⟨N / (1 + e), ?_, ?_, ?_⟩
  · rw [le_div_iff₀ epos]
    have h1 : 1 - 5 * u ≤ (1 - u) ^ 5 := by simpa using q_bernoulli 5
    have h2 : (1 - 15 * u) * (1 + e) ≤ (1 - 15 * u) * (1 + 8 * u) :=
      mul_le_mul_of_nonneg_left (by linarith [ebb.2]) (by linarith)
    nlinarith [mul_nonneg hu0 hu0]
  · rw [div_le_iff₀ epos]
    have h1 := pow5_up
    have h2 : (1 + 15 * u) * (1 - 8 * u) ≤ (1 + 15 * u) * (1 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [ebb.1]) (by linarith)
    have h3 : u * u ≤ u * (1 / 100000000) := mul_le_mul_of_nonneg_left hu hu0
    nlinarith
  · have v : ((hatE B a L0sq).ev M).val = (M.div_rn (M.mul_rn B (M.mul_rn a a)) L0sq).val := rfl
    rw [v, eq3, eq2, eq1, es, ee, hN]
    generalize 1 + e = k
    ring

private lemma cb_h (M : ArithModel) {th_lo c : Float64Val} (hc : 0 ≤ c.val) (hf : (M.sub_rn th_lo c).IsFin)
    (th cform S : ℝ) (lo : th_lo.val ≤ th - 250 * u * S) (lom : |th_lo.val| ≤ (1 + 20 * u) * S) (cth : cform ≤ th)
    (thS : th ≤ S) (c0 : 0 ≤ cform) (cc : (1 + 7 * u) * cform ≤ c.val) : (M.sub_rn th_lo c).val ≤ th - cform := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have uu : u * u ≤ u * (1 / 100000000) := mul_le_mul_of_nonneg_left hu hu0
  have uuf : ∀ x : ℝ, 0 ≤ x → u * u * x ≤ u * (1 / 100000000) * x := fun x hx =>
    mul_le_mul_of_nonneg_right uu hx
  have err : |(M.sub_rn th_lo c).val - (th_lo.val - c.val)| ≤ u * |th_lo.val - c.val| := sub_rn_rel_err M hf
  have tri : |th_lo.val - c.val| ≤ |th_lo.val| + c.val := by
    have := abs_sub th_lo.val c.val
    rwa [abs_of_nonneg hc] at this
  have h1 := (abs_le.1 (err.trans (mul_le_mul_of_nonneg_left tri hu0))).2
  have S0 : 0 ≤ S := le_trans c0 (cth.trans thS)
  have h2 := mul_le_mul_of_nonneg_left lom hu0
  have h3 := mul_le_mul_of_nonneg_left cc (show (0 : ℝ) ≤ 1 - u by linarith)
  have h4 := uuf S S0
  have h5 := uuf cform c0
  have p1 : 0 ≤ u * S := mul_nonneg hu0 S0
  have p2 : 0 ≤ u * cform := mul_nonneg hu0 c0
  linarith

private lemma cb_margin (M : ArithModel) {U0 M0 th_up : Float64Val} (rows0 : 0 ≤ U0.val ∧ 0 ≤ M0.val)
    (quiet : (FE.mul (.add (.f U0) (.f M0)) (.f (margin M))).Kept M)
    (hf : (M.sub_rn (M.sub_rn float64One (M.mul_rn (M.add_rn U0 M0) (margin M))) th_up).IsFin)
    (e0 : 0 ≤ (M.sub_rn (M.sub_rn float64One (M.mul_rn (M.add_rn U0 M0) (margin M))) th_up).val)
    (th S Thp Thm : ℝ) (h0p : Thp ≤ U0.val) (h0m : Thm ≤ M0.val) (up : th + 240 * u * S ≤ th_up.val)
    (th20 : 1 / 20 ≤ th) (thS : th ≤ S) :
    (M.sub_rn (M.sub_rn float64One (M.mul_rn (M.add_rn U0 M0) (margin M))) th_up).val ≤ 1 - Thp - Thm - th := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have uu : u * u ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith) hu0
  set P := M.mul_rn (M.add_rn U0 M0) (margin M) with hP
  set d := M.sub_rn float64One P with hd
  have fd : d.IsFin := (sub_rn_isFin_args M hf).1
  have fP : P.IsFin := (sub_rn_isFin_args M fd).2
  have fa := (mul_rn_isFin_args M fP).1
  have mlo : 1 + 90000 * u ≤ (margin M).val := le_trans (by linarith) (margin_facts M).2.1
  have aerr := abs_le.1 (add_rn_rel_err M fa)
  rw [abs_of_nonneg (add_nonneg rows0.1 rows0.2)] at aerr
  have a0 : 0 ≤ (M.add_rn U0 M0).val := by
    have := mul_nonneg (show (0 : ℝ) ≤ 1 - u by linarith) (add_nonneg rows0.1 rows0.2)
    linarith [aerr.1]
  have perr := abs_le.1 (mul_quiet M fP quiet.2.2)
  have m0 : 0 ≤ (margin M).val := le_trans (by linarith) mlo
  rw [abs_of_nonneg (mul_nonneg a0 m0), ← hP] at perr
  have sum0 := add_nonneg rows0.1 rows0.2
  have Plow : U0.val + M0.val ≤ P.val := by
    have h1 : (1 - u) * (U0.val + M0.val) ≤ (M.add_rn U0 M0).val := by linarith [aerr.1]
    have h2 := mul_le_mul h1 mlo (by linarith) a0
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 1 - u by linarith)
    have h4 : 1 ≤ (1 - u) * (1 + 90000 * u) * (1 - u) := by nlinarith [mul_nonneg hu0 hu0]
    have h5 := mul_le_mul_of_nonneg_right h4 sum0
    have h6 : (M.add_rn U0 M0).val * (margin M).val * (1 - u) ≤ P.val := by linarith [perr.1]
    nlinarith
  have eerr : |(M.sub_rn d th_up).val - (d.val - th_up.val)| ≤ u * |d.val - th_up.val| := sub_rn_rel_err M hf
  have derr : |d.val - (1 - P.val)| ≤ u * |1 - P.val| := sub_rn_rel_err M (a := float64One) fd
  obtain ⟨d1, hd1, e1⟩ := exists_delta eerr
  obtain ⟨d2, hd2, e2⟩ := exists_delta derr
  have b1 := delta_bounds hd1
  have b2 := delta_bounds hd2
  have S0 : 1 / 20 ≤ S := th20.trans thS
  have uS : u * (1 / 20) ≤ u * S := mul_le_mul_of_nonneg_left S0 hu0
  have uppos : 0 < th_up.val := by linarith
  have q1 : 0 < 1 + d1 := by linarith [b1.1]
  have q2 : 0 < 1 + d2 := by linarith [b2.1]
  have dup : th_up.val ≤ d.val := by
    rw [e1] at e0
    have := nonneg_of_mul_nonneg_left e0 q1
    linarith
  have P1 : 0 < 1 - P.val := by
    have : 0 < (1 - P.val) * (1 + d2) := by rw [← e2]; linarith
    exact pos_of_mul_pos_left this q2.le
  have P0 : 0 ≤ P.val := le_trans sum0 Plow
  have dhi : d.val ≤ 1 - P.val + u := by
    rw [e2]
    have h1 := mul_le_mul_of_nonneg_left b2.2 P1.le
    have h2 : (1 - P.val) * u ≤ 1 * u := mul_le_mul_of_nonneg_right (by linarith) hu0
    linarith
  rw [e1]
  have h1 := mul_le_mul_of_nonneg_left b1.2 (show 0 ≤ d.val - th_up.val by linarith)
  have h2 : (d.val - th_up.val) * u ≤ (1 + u) * u := mul_le_mul_of_nonneg_right (by linarith) hu0
  linarith

private lemma cb_omega (M : ArithModel) {U1 M1 vp_up : Float64Val}
    (hf : (M.sub_rn (M.add_rn (M.add_rn (lit M (1 / 4)) U1) M1) vp_up).IsFin) (vp S Ap Am : ℝ)
    (r1 : U1.val ≤ Ap - 49000 * u * (|U1.val| + 1)) (r2 : M1.val ≤ Am - 49000 * u * (|M1.val| + 1))
    (up : vp + 240 * u * S ≤ vp_up.val) (upm : |vp_up.val| ≤ (1 + 20 * u) * S + 1 / 10 ^ 299) (S0 : 0 ≤ S) :
    (M.sub_rn (M.add_rn (M.add_rn (lit M (1 / 4)) U1) M1) vp_up).val
      ≤ 1 / 4 + Ap + Am - vp - (48900 * u * (2 + |U1.val| + |M1.val|) + 230 * u * S) := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have uu : u * u ≤ u * (1 / 100000000) := mul_le_mul_of_nonneg_left hu hu0
  have uuf : ∀ x : ℝ, 0 ≤ x → u * u * x ≤ u * (1 / 100000000) * x := fun x hx =>
    mul_le_mul_of_nonneg_right uu hx
  have uuuf : ∀ x : ℝ, 0 ≤ x → u * u * u * x ≤ u * (1 / 100000000) * x := fun x hx => by
    refine mul_le_mul_of_nonneg_right ?_ hx
    have h1 : u * u * u ≤ u * u * 1 := mul_le_mul_of_nonneg_left (hu.trans (by norm_num)) (mul_nonneg hu0 hu0)
    linarith
  obtain ⟨qf, qv⟩ := quarter_facts M
  set q := lit M (1 / 4) with hq4
  have f2 := (sub_rn_isFin_args M hf).1
  have f1 := (add_rn_isFin_args M f2).1
  have e1 := add_rn_rel_err M f1
  have e2 := add_rn_rel_err M f2
  have e3 := sub_rn_rel_err M hf
  set a1 := M.add_rn q U1
  set a2 := M.add_rn a1 M1
  set v := M.sub_rn a2 vp_up
  rw [qv] at e1
  have t1 : |(1 : ℝ) / 4 + U1.val| ≤ 1 / 4 + |U1.val| := by
    have := abs_add_le ((1 : ℝ) / 4) U1.val
    rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at this
  have E1 := e1.trans (mul_le_mul_of_nonneg_left t1 hu0)
  have s1 : |a1.val| ≤ (1 + u) * (1 / 4 + |U1.val|) := by
    have h1 := abs_sub_abs_le_abs_sub a1.val (1 / 4 + U1.val)
    linarith
  have t2 : |a1.val + M1.val| ≤ (1 + u) * (1 / 4 + |U1.val|) + |M1.val| :=
    (abs_add_le _ _).trans (by linarith)
  have E2 := e2.trans (mul_le_mul_of_nonneg_left t2 hu0)
  have s2 : |a2.val| ≤ (1 + u) * ((1 + u) * (1 / 4 + |U1.val|) + |M1.val|) := by
    have h1 := abs_sub_abs_le_abs_sub a2.val (a1.val + M1.val)
    linarith
  have t3 : |a2.val - vp_up.val| ≤ (1 + u) * ((1 + u) * (1 / 4 + |U1.val|) + |M1.val|) + |vp_up.val| :=
    (abs_sub _ _).trans (by linarith)
  have E3 := e3.trans (mul_le_mul_of_nonneg_left t3 hu0)
  have x1 := (abs_le.1 E1).2
  have x2 := (abs_le.1 E2).2
  have x3 := (abs_le.1 E3).2
  have m1 := abs_nonneg U1.val
  have m2 := abs_nonneg M1.val
  have m3 := abs_nonneg vp_up.val
  have z1 := mul_nonneg hu0 m1
  have z2 := mul_nonneg hu0 m2
  have z3 := mul_nonneg hu0 S0
  have z4 := uuf _ m1
  have z5 := uuf _ m2
  have z6 := uuuf _ m1
  have z7 := uuuf _ m2
  have z8 := uuf _ S0
  have z9 := mul_le_mul_of_nonneg_left upm hu0
  have tiny : (1 : ℝ) / 10 ^ 299 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have z10 := mul_le_mul_of_nonneg_left tiny hu0
  have z11 := uu
  have z12 := uuuf 1 zero_le_one
  linarith

private lemma near_abs {s x : ℝ} (h : |s - x| ≤ u * |x|) : |s| ≤ (1 + u) * |x| := by
  have := abs_sub_abs_le_abs_sub s x
  linarith

/-- The four additions of line 259. -/
private lemma cb_s_real {a t p U M N s1 s2 s3 v : ℝ} (N0 : 0 ≤ N) (p0 : 0 ≤ p)
    (E1 : |s1 - (a - t)| ≤ u * N) (t1 : |a - t| ≤ N) (E2 : |s2 - (s1 - p)| ≤ u * |s1 - p|)
    (E3 : |s3 - (s2 + U)| ≤ u * |s2 + U|) (E4 : |v - (s3 + M)| ≤ u * |s3 + M|) :
    v + u * |v| ≤ a - t - p + U + M + 51 / 10 * u * (N + |U| + |M|) + 41 / 10 * u * p := by
  have hu : u ≤ 1 / 1000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have C10 := abs_nonneg U
  have C20 := abs_nonneg M
  have grow : ∀ {s x y : ℝ}, |s - x| ≤ u * |x| → |x| ≤ y → |s| ≤ 1001 / 1000 * y := fun h hx =>
    (near_abs h).trans (mul_le_mul (by linarith) hx (abs_nonneg _) (by norm_num))
  have b1 : |s1| ≤ 1001 / 1000 * N := by
    have h1 := abs_sub_abs_le_abs_sub s1 (a - t)
    have h2 := mul_le_mul_of_nonneg_right hu N0
    linarith
  have t2 : |s1 - p| ≤ 1001 / 1000 * N + p := by
    have h1 := abs_sub s1 p
    rw [abs_of_nonneg p0] at h1
    linarith
  have b2 : |s2| ≤ 101 / 100 * (N + p) := by
    have h1 := grow E2 t2
    linarith
  have t3 : |s2 + U| ≤ 101 / 100 * (N + p) + |U| := (abs_add_le _ _).trans (by linarith)
  have b3 : |s3| ≤ 102 / 100 * (N + p + |U|) := by
    have h1 := grow E3 t3
    linarith
  have t4 : |s3 + M| ≤ |s3| + |M| := abs_add_le _ _
  have b4 : |v| ≤ 101 / 100 * (|s3| + |M|) := by
    have h1 := grow E4 t4
    have h2 := abs_nonneg s3
    linarith
  have x1 := (abs_le.1 E1).2
  have x2 := (abs_le.1 E2).2
  have x3 := (abs_le.1 E3).2
  have x4 := (abs_le.1 E4).2
  have y2 : u * |s1 - p| ≤ u * (1001 / 1000 * N + p) := mul_le_mul_of_nonneg_left t2 hu0
  have y3 : u * |s2 + U| ≤ u * (101 / 100 * (N + p) + |U|) := mul_le_mul_of_nonneg_left t3 hu0
  have y4 : u * |s3 + M| ≤ u * (102 / 100 * (N + p + |U|) + |M|) :=
    mul_le_mul_of_nonneg_left (t4.trans (by linarith)) hu0
  have y5 : u * |v| ≤ u * (101 / 100 * (102 / 100 * (N + p + |U|) + |M|)) :=
    mul_le_mul_of_nonneg_left (b4.trans (by linarith)) hu0
  linarith only [x1, x2, x3, x4, y2, y3, y4, y5, mul_nonneg hu0 N0, mul_nonneg hu0 p0, mul_nonneg hu0 C10,
    mul_nonneg hu0 C20]

private lemma cb_s_end {a t q U M p S D cform w' Cp Cm vp c w : ℝ} (S0 : 0 ≤ S) (D0 : 0 ≤ D) (c0 : 0 ≤ cform)
    (w0 : 0 ≤ w) (lo : a ≤ vp - 250 * u * S) (lom : |a| ≤ (1 + 20 * u) * S) (dD : (1 + 49 * u) * D ≤ t)
    (cc : (1 + 7 * u) * cform ≤ c) (ww : w' ≤ (1 + u) * w) (ep : (1 - u) * (c * w) ≤ p)
    (r1 : U ≤ Cp - 69000 * u * (|U| + 1)) (r2 : M ≤ Cm - 69000 * u * (|M| + 1))
    (key : q ≤ a - t - p + U + M + 51 / 10 * u * (|a| + t + |U| + |M|) + 41 / 10 * u * p) :
    q ≤ vp - D - cform * w' + Cp + Cm - 138000 * u := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have uu : u * u ≤ u * (1 / 100000000) := mul_le_mul_of_nonneg_left hu hu0
  have uuf : ∀ x : ℝ, 0 ≤ x → u * u * x ≤ u * (1 / 100000000) * x := fun x hx =>
    mul_le_mul_of_nonneg_right uu hx
  refine key.trans ?_
  have S1 := mul_le_mul_of_nonneg_left lom hu0
  have Dt : D ≤ (1 - 51 / 10 * u) * t := by
    have h1 := mul_le_mul_of_nonneg_left dD (show (0 : ℝ) ≤ 1 - 51 / 10 * u by linarith)
    have h2 : 1 ≤ (1 - 51 / 10 * u) * (1 + 49 * u) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 D0
    linarith
  have pt : cform * w' ≤ (1 - 41 / 10 * u) * p := by
    have h2 : (1 + 7 * u) * cform * w ≤ c * w := mul_le_mul_of_nonneg_right cc w0
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - u by linarith)
    have h4 := mul_le_mul_of_nonneg_left (h3.trans ep) (show (0 : ℝ) ≤ 1 - 41 / 10 * u by linarith)
    have h5 : 1 + u ≤ (1 - 41 / 10 * u) * (1 - u) * (1 + 7 * u) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg c0 w0)
    have h7 := mul_le_mul_of_nonneg_left ww c0
    linarith
  have r3 : U + 51 / 10 * u * |U| ≤ Cp - 69000 * u := by
    have := mul_nonneg hu0 (abs_nonneg U)
    linarith
  have r4 : M + 51 / 10 * u * |M| ≤ Cm - 69000 * u := by
    have := mul_nonneg hu0 (abs_nonneg M)
    linarith
  have z := uuf S S0
  have zz := mul_nonneg hu0 S0
  have la : a + 51 / 10 * u * |a| ≤ vp := by linarith
  linarith

private lemma cb_s (M : ArithModel) {U2 M2 th_d2 vp_lo c w0 : Float64Val} (hc : 0 ≤ c.val) (hw : 0 ≤ w0.val)
    (quiet : (FE.mul (.f c) (.f w0)).Kept M)
    (hf : (M.add_rn (M.add_rn (M.sub_rn (M.sub_rn vp_lo th_d2) (M.mul_rn c w0)) U2) M2).IsFin)
    (vp S D cform w' Cp Cm : ℝ) (lo : vp_lo.val ≤ vp - 250 * u * S) (lom : |vp_lo.val| ≤ (1 + 20 * u) * S)
    (S0 : 0 ≤ S) (D0 : 0 ≤ D) (dD : (1 + 49 * u) * D ≤ th_d2.val) (c0 : 0 ≤ cform)
    (cc : (1 + 7 * u) * cform ≤ c.val) (ww : w' ≤ (1 + u) * w0.val)
    (r1 : U2.val ≤ Cp - 69000 * u * (|U2.val| + 1)) (r2 : M2.val ≤ Cm - 69000 * u * (|M2.val| + 1)) :
    (M.add_rn (M.add_rn (M.sub_rn (M.sub_rn vp_lo th_d2) (M.mul_rn c w0)) U2) M2).val
      + u * |(M.add_rn (M.add_rn (M.sub_rn (M.sub_rn vp_lo th_d2) (M.mul_rn c w0)) U2) M2).val|
      ≤ vp - D - cform * w' + Cp + Cm - 138000 * u := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have f3 := (add_rn_isFin_args M hf).1
  have f2 := (add_rn_isFin_args M f3).1
  have f1 := (sub_rn_isFin_args M f2).1
  have fp := (sub_rn_isFin_args M f2).2
  have e1 := sub_rn_rel_err M f1
  have e2 := sub_rn_rel_err M f2
  have e3 := add_rn_rel_err M f3
  have e4 := add_rn_rel_err M hf
  have ep := abs_le.1 (mul_quiet M fp quiet.2.2)
  have cw0 : 0 ≤ c.val * w0.val := mul_nonneg hc hw
  rw [abs_of_nonneg cw0] at ep
  have d0 : 0 ≤ th_d2.val := le_trans (mul_nonneg (by linarith) D0) dD
  have p0 : 0 ≤ (M.mul_rn c w0).val := by
    have := mul_nonneg (show (0 : ℝ) ≤ 1 - u by linarith) cw0
    linarith [ep.1]
  have ep' : (1 - u) * (c.val * w0.val) ≤ (M.mul_rn c w0).val := by linarith [ep.1]
  have t1 : |vp_lo.val - th_d2.val| ≤ |vp_lo.val| + th_d2.val := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg d0]
  have E1 := e1.trans (mul_le_mul_of_nonneg_left t1 hu0)
  have key := cb_s_real (add_nonneg (abs_nonneg _) d0) p0 E1 t1 e2 e3 e4
  exact cb_s_end S0 D0 c0 hw lo lom dD cc ww ep' r1 r2 key

private lemma cb_B (M : ArithModel) {U3 M3 vp_d2 : Float64Val} {L0 : ℝ}
    (hf : (M.sub_rn (M.add_rn U3 M3) vp_d2).IsFin) (Bp Bm D2 : ℝ)
    (r1 : U3.val ≤ Bp - 51000 * u * (|U3.val| + L0 ^ 2)) (r2 : M3.val ≤ Bm - 51000 * u * (|M3.val| + L0 ^ 2))
    (D0 : 0 ≤ D2) (dD : (1 + 70 * u) * D2 ≤ vp_d2.val) :
    (M.sub_rn (M.add_rn U3 M3) vp_d2).val ≤ Bp + Bm - D2 - 50000 * u * (|U3.val| + |M3.val| + 2 * L0 ^ 2) := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have uu : u * u ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith) hu0
  have ft := (sub_rn_isFin_args M hf).1
  obtain ⟨d1, hd1, e1⟩ := exists_delta (add_rn_rel_err M ft)
  obtain ⟨d2, hd2, e2⟩ := exists_delta (sub_rn_rel_err M hf)
  have b1 := delta_bounds hd1
  have b2 := delta_bounds hd2
  have a1 := abs_le.1 hd1
  have a2 := abs_le.1 hd2
  have v0 : 0 ≤ vp_d2.val := le_trans (mul_nonneg (by linarith) D0) dD
  rw [e2, e1]
  have T : |U3.val + M3.val| ≤ |U3.val| + |M3.val| := abs_add_le _ _
  have prod : |(1 + d1) * (1 + d2) - 1| ≤ 3 * u := by
    have e : (1 + d1) * (1 + d2) - 1 = d1 + d2 + d1 * d2 := by ring
    rw [e]
    have h1 : |d1 * d2| ≤ u * u := by rw [abs_mul]; exact mul_le_mul hd1 hd2 (abs_nonneg _) hu0
    have h2 := abs_add_le (d1 + d2) (d1 * d2)
    have h3 := abs_add_le d1 d2
    linarith
  have m1 : (U3.val + M3.val) * ((1 + d1) * (1 + d2) - 1) ≤ 3 * u * (|U3.val| + |M3.val|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm (3 * u)]
    exact mul_le_mul T prod (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have m2 : D2 ≤ vp_d2.val * (1 + d2) := by
    have h1 := mul_le_mul_of_nonneg_left b2.1 v0
    have h2 := mul_le_mul_of_nonneg_right dD (show (0 : ℝ) ≤ 1 - u by linarith)
    have h3 : 1 ≤ (1 + 70 * u) * (1 - u) := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 D0
    linarith
  have z1 := mul_nonneg hu0 (abs_nonneg U3.val)
  have z2 := mul_nonneg hu0 (abs_nonneg M3.val)
  have z3 := mul_nonneg hu0 (sq_nonneg L0)
  linarith

open Classical in
private lemma cb_hat (M : ArithModel) {U3 M3 vp_d2 L0sq t_lo t_up : Float64Val} {L0 : ℝ}
    (ht : t_lo.IsFin ∧ 0 ≤ t_lo.val ∧ t_lo.val ≤ 1) (htu : t_up.IsFin ∧ 0 ≤ t_up.val ∧ t_up.val ≤ 1)
    (hL : 0 < L0) (hq : L0sq.IsFin ∧ |L0sq.val - L0 ^ 2| ≤ 8 * u * L0 ^ 2)
    (qup : (hatE (M.sub_rn (M.add_rn U3 M3) vp_d2) (sOf M t_lo) L0sq).Kept M)
    (qlo : (hatE (M.sub_rn (M.add_rn U3 M3) vp_d2) (sOf M t_up) L0sq).Kept M)
    (hf : (if (M.sub_rn (M.add_rn U3 M3) vp_d2).lt float64Zero
      then (hatE (M.sub_rn (M.add_rn U3 M3) vp_d2) (sOf M t_lo) L0sq).ev M
      else (hatE (M.sub_rn (M.add_rn U3 M3) vp_d2) (sOf M t_up) L0sq).ev M).IsFin)
    (Bp Bm D2 : ℝ) (r1 : U3.val ≤ Bp - 51000 * u * (|U3.val| + L0 ^ 2))
    (r2 : M3.val ≤ Bm - 51000 * u * (|M3.val| + L0 ^ 2)) (D0 : 0 ≤ D2) (dD : (1 + 70 * u) * D2 ≤ vp_d2.val)
    (s : ℝ) (slo : 1 - t_up.val ≤ s) (shi : s ≤ 1 - t_lo.val) :
    (if (M.sub_rn (M.add_rn U3 M3) vp_d2).lt float64Zero
      then (hatE (M.sub_rn (M.add_rn U3 M3) vp_d2) (sOf M t_lo) L0sq).ev M
      else (hatE (M.sub_rn (M.add_rn U3 M3) vp_d2) (sOf M t_up) L0sq).ev M).val
      ≤ s ^ 2 / L0 ^ 2 * (Bp + Bm - D2) := by
  classical
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have uu : u * u ≤ u * (1 / 100000000) := mul_le_mul_of_nonneg_left hu hu0
  have uuf : ∀ x : ℝ, 0 ≤ x → u * u * x ≤ u * (1 / 100000000) * x := fun x hx =>
    mul_le_mul_of_nonneg_right uu hx
  set B := M.sub_rn (M.add_rn U3 M3) vp_d2 with hB
  have T0 : 0 ≤ 1 - t_up.val := by linarith [htu.2.2]
  have s0 : 0 ≤ s := le_trans T0 slo
  have L2 : 0 < L0 ^ 2 := pow_pos hL 2
  have v0 : 0 ≤ vp_d2.val := le_trans (mul_nonneg (by linarith) D0) dD
  have yb : B.IsFin → ∀ th : ℝ, 1 - 15 * u ≤ th → th ≤ 1 + 15 * u → B.val * th ≤ Bp + Bm - D2 := by
    intro fB th t1 t2
    have ft := (sub_rn_isFin_args M fB).1
    obtain ⟨d1, hd1, e1⟩ := exists_delta (add_rn_rel_err M ft)
    obtain ⟨d2, hd2, e2⟩ := exists_delta (sub_rn_rel_err M (a := M.add_rn U3 M3) (b := vp_d2) fB)
    have b1 := delta_bounds hd1
    have b2 := delta_bounds hd2
    have q1 : 0 ≤ 1 + d1 := by linarith [b1.1]
    have q2 : 0 ≤ 1 + d2 := by linarith [b2.1]
    have th0 : 0 ≤ th := by linarith
    have hi : (1 + d1) * (1 + d2) * th ≤ 1 + 18 * u := by
      have h1 := mul_le_mul (mul_le_mul b1.2 b2.2 q2 (by linarith)) t2 th0
        (mul_nonneg (show (0 : ℝ) ≤ 1 + u by linarith) (show (0 : ℝ) ≤ 1 + u by linarith))
      refine h1.trans ?_
      nlinarith [uuf u hu0, mul_nonneg hu0 hu0]
    have lo : 1 - 18 * u ≤ (1 + d1) * (1 + d2) * th := by
      have h1 := mul_le_mul (mul_le_mul b1.1 b2.1 (show (0 : ℝ) ≤ 1 - u by linarith) q1) t1
        (show (0 : ℝ) ≤ 1 - 15 * u by linarith) (mul_nonneg q1 q2)
      refine le_trans ?_ h1
      nlinarith [mul_nonneg hu0 hu0]
    have lo2 : 1 - 17 * u ≤ (1 + d2) * th := by
      have h1 := mul_le_mul b2.1 t1 (show (0 : ℝ) ≤ 1 - 15 * u by linarith) q2
      refine le_trans ?_ h1
      nlinarith [mul_nonneg hu0 hu0]
    have e : B.val * th
        = (U3.val + M3.val) * ((1 + d1) * (1 + d2) * th) - vp_d2.val * ((1 + d2) * th) := by
      rw [hB, e2, e1]; ring
    have T : |U3.val + M3.val| ≤ |U3.val| + |M3.val| := abs_add_le _ _
    have m1 : (U3.val + M3.val) * ((1 + d1) * (1 + d2) * th - 1) ≤ 18 * u * (|U3.val| + |M3.val|) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm (18 * u)]
      refine mul_le_mul T ?_ (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have m2 : D2 ≤ vp_d2.val * ((1 + d2) * th) := by
      have h1 := mul_le_mul_of_nonneg_left lo2 v0
      have h2 := mul_le_mul_of_nonneg_right dD (show (0 : ℝ) ≤ 1 - 17 * u by linarith)
      have h3 : 1 ≤ (1 + 70 * u) * (1 - 17 * u) := by nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 D0
      linarith
    have z1 := mul_nonneg hu0 (abs_nonneg U3.val)
    have z2 := mul_nonneg hu0 (abs_nonneg M3.val)
    have z3 := mul_nonneg hu0 (sq_nonneg L0)
    rw [e]
    linarith
  have final : ∀ y s1 : ℝ, y ≤ Bp + Bm - D2 → y * s1 ^ 2 ≤ y * s ^ 2 → y * s1 ^ 2 / L0 ^ 2
      ≤ s ^ 2 / L0 ^ 2 * (Bp + Bm - D2) := by
    intro y s1 hy h
    have h1 := mul_le_mul_of_nonneg_right hy (sq_nonneg s)
    have e : s ^ 2 / L0 ^ 2 * (Bp + Bm - D2) = (Bp + Bm - D2) * s ^ 2 / L0 ^ 2 := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (h.trans h1) L2.le
  by_cases hlt : B.lt float64Zero
  · rw [if_pos hlt] at hf ⊢
    obtain ⟨fB, th, t1, t2, val⟩ := hat_value M hL ht hq qup hf
    rw [val]
    have neg : B.val < 0 := by
      obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin fB
      rw [ex] at hlt ⊢
      exact hlt
    refine final _ _ (yb fB th t1 t2) ?_
    have y0 : B.val * th ≤ 0 := mul_nonpos_of_nonpos_of_nonneg neg.le (by linarith)
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ s0 shi 2) y0
  · rw [if_neg hlt] at hf ⊢
    obtain ⟨fB, th, t1, t2, val⟩ := hat_value M hL htu hq qlo hf
    rw [val]
    have pos : 0 ≤ B.val := by
      obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin fB
      rw [ex] at hlt ⊢
      exact not_lt.1 hlt
    refine final _ _ (yb fB th t1 t2) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T0 slo 2) (mul_nonneg pos (by linarith))

/-- **Contract of `CertificateCells.coefficient_bounds`** for one mesh cell. `U0 … U3`, `M0 … M3` are rows of two
classes as `tail_enclosures` concludes them, the other six numbers the entries of `class_functions`. All are finite
(tests 224, 234), the rows 0 are not negative, nothing is lost by underflow (range monitor). The six conclusions are
those of the page; the numbers that they speak of are variables, so they hold at every point of the cell. -/
theorem CertificateCells.coefficient_bounds.contract (M : ArithModel)
    {U0 U1 U2 U3 M0 M1 M2 M3 th_lo th_up th_d2 vp_lo vp_up vp_d2 c w0 L0sq t_lo t_up : Float64Val} {L0 : ℝ}
    (ht : t_lo.IsFin ∧ 0 ≤ t_lo.val ∧ t_lo.val ≤ 1) (htu : t_up.IsFin ∧ 0 ≤ t_up.val ∧ t_up.val ≤ 1)
    (hL : 0 < L0) (hq : L0sq.IsFin ∧ |L0sq.val - L0 ^ 2| ≤ 8 * u * L0 ^ 2)
    (hU : U0.IsFin ∧ U1.IsFin ∧ U2.IsFin ∧ U3.IsFin) (hM : M0.IsFin ∧ M1.IsFin ∧ M2.IsFin ∧ M3.IsFin)
    (hfun : th_lo.IsFin ∧ th_up.IsFin ∧ th_d2.IsFin ∧ vp_lo.IsFin ∧ vp_up.IsFin ∧ vp_d2.IsFin)
    (hc : c.IsFin ∧ 0 ≤ c.val) (hw : w0.IsFin ∧ 0 ≤ w0.val) (rows0 : 0 ≤ U0.val ∧ 0 ≤ M0.val)
    (quiet : CoeffQuiet M U0 M0 U3 M3 vp_d2 c w0 (sOf M t_lo) (sOf M t_up) L0sq) :
    let o := CertificateCells.coefficient_bounds M U0 U1 U2 U3 M0 M1 M2 M3 th_lo th_up th_d2 vp_lo vp_up vp_d2 c w0
      (sOf M t_lo) (sOf M t_up) L0sq
    (o.h.IsFin → ∀ th cform S : ℝ, th_lo.val ≤ th - 250 * u * S → |th_lo.val| ≤ (1 + 20 * u) * S → cform ≤ th →
      th ≤ S → 0 ≤ cform → (1 + 7 * u) * cform ≤ c.val → o.h.val ≤ th - cform) ∧
    (o.margin.IsFin → 0 ≤ o.margin.val → ∀ th S Thp Thm : ℝ, Thp ≤ U0.val → Thm ≤ M0.val →
      th + 240 * u * S ≤ th_up.val → 1 / 20 ≤ th → th ≤ S → o.margin.val ≤ 1 - Thp - Thm - th) ∧
    (o.a_omega.IsFin → ∀ vp S Ap Am : ℝ, U1.val ≤ Ap - 49000 * u * (|U1.val| + 1) →
      M1.val ≤ Am - 49000 * u * (|M1.val| + 1) → vp + 240 * u * S ≤ vp_up.val →
      |vp_up.val| ≤ (1 + 20 * u) * S + 1 / 10 ^ 299 → 0 ≤ S →
      o.a_omega.val ≤ 1 / 4 + Ap + Am - vp - (48900 * u * (2 + |U1.val| + |M1.val|) + 230 * u * S)) ∧
    (o.a_s.IsFin → ∀ vp S D cform w' Cp Cm : ℝ, vp_lo.val ≤ vp - 250 * u * S → |vp_lo.val| ≤ (1 + 20 * u) * S →
      0 ≤ S → 0 ≤ D → (1 + 49 * u) * D ≤ th_d2.val → 0 ≤ cform → (1 + 7 * u) * cform ≤ c.val →
      w' ≤ (1 + u) * w0.val → U2.val ≤ Cp - 69000 * u * (|U2.val| + 1) →
      M2.val ≤ Cm - 69000 * u * (|M2.val| + 1) →
      o.a_s.val + u * |o.a_s.val| ≤ vp - D - cform * w' + Cp + Cm - 138000 * u) ∧
    (o.B.IsFin → ∀ Bp Bm D2 : ℝ, U3.val ≤ Bp - 51000 * u * (|U3.val| + L0 ^ 2) →
      M3.val ≤ Bm - 51000 * u * (|M3.val| + L0 ^ 2) → 0 ≤ D2 → (1 + 70 * u) * D2 ≤ vp_d2.val →
      o.B.val ≤ Bp + Bm - D2 - 50000 * u * (|U3.val| + |M3.val| + 2 * L0 ^ 2)) ∧
    (o.Bhat.IsFin → ∀ Bp Bm D2 : ℝ, U3.val ≤ Bp - 51000 * u * (|U3.val| + L0 ^ 2) →
      M3.val ≤ Bm - 51000 * u * (|M3.val| + L0 ^ 2) → 0 ≤ D2 → (1 + 70 * u) * D2 ≤ vp_d2.val →
      ∀ s : ℝ, 1 - t_up.val ≤ s → s ≤ 1 - t_lo.val → o.Bhat.val ≤ s ^ 2 / L0 ^ 2 * (Bp + Bm - D2)) := by
  intro o
  have hB := cb_B M (U3 := U3) (M3 := M3) (vp_d2 := vp_d2) (L0 := L0)
  refine ⟨fun hf th cform S a b c d e f => cb_h M hc.2 hf th cform S a b c d e f,
    fun hf e0 th S Thp Thm a b c d e => cb_margin M rows0 quiet.rows hf e0 th S Thp Thm a b c d e,
    fun hf vp S Ap Am a b c d e => cb_omega M hf vp S Ap Am a b c d e,
    fun hf vp S D cform w' Cp Cm a b c d e f g h i j => cb_s M hc.2 hw.2 quiet.cw hf vp S D cform w' Cp Cm
      a b c d e f g h i j,
    fun hf Bp Bm D2 a b c d => hB hf Bp Bm D2 a b c d,
    fun hf Bp Bm D2 a b c d s e f => cb_hat M ht htu hL hq quiet.up quiet.lo hf Bp Bm D2 a b c d s e f⟩


/-! ## `tail_enclosures` (lines 98-235): one mesh cell, one side, one class -/

/-- The numerator subexpressions of `e`: they are finite if `e` is. -/
def FE.subs : FE → List FE
  | .f x => [.f x]
  | .add a b => .add a b :: (a.subs ++ b.subs)
  | .sub a b => .sub a b :: (a.subs ++ b.subs)
  | .mul a b => .mul a b :: (a.subs ++ b.subs)
  | .div a b => .div a b :: a.subs
  | .min0 a => [.min0 a]
  | .abs a => .abs a :: a.subs

lemma fin_subs (M : ArithModel) : ∀ e : FE, (e.ev M).IsFin → ∀ a ∈ e.subs, (a.ev M).IsFin := by
  intro e
  induction e with
  | f x =>
    intro h a ha
    simp only [FE.subs, List.mem_singleton] at ha
    exact ha ▸ h
  | add a b iha ihb =>
    intro h c hc
    have hab := add_rn_isFin_args M (a := a.ev M) (b := b.ev M) h
    simp only [FE.subs, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | hc
    exacts [h, iha hab.1 c hc, ihb hab.2 c hc]
  | sub a b iha ihb =>
    intro h c hc
    have hab := sub_rn_isFin_args M (a := a.ev M) (b := b.ev M) h
    simp only [FE.subs, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | hc
    exacts [h, iha hab.1 c hc, ihb hab.2 c hc]
  | mul a b iha ihb =>
    intro h c hc
    have hab := mul_rn_isFin_args M (a := a.ev M) (b := b.ev M) h
    simp only [FE.subs, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hc | hc
    exacts [h, iha hab.1 c hc, ihb hab.2 c hc]
  | div a b iha _ =>
    intro h c hc
    have ha := div_rn_isFin_left M (a := a.ev M) (b := b.ev M) h
    simp only [FE.subs, List.mem_cons] at hc
    rcases hc with rfl | hc
    exacts [h, iha ha c hc]
  | min0 a _ =>
    intro h c hc
    simp only [FE.subs, List.mem_singleton] at hc
    exact hc ▸ h
  | abs a iha =>
    intro h c hc
    have ha : (a.ev M).IsFin := isFin_abs_iff.1 h
    simp only [FE.subs, List.mem_cons] at hc
    rcases hc with rfl | hc
    exacts [h, iha ha c hc]

/-! ### The graded sums of line 143 -/

/-- A factor of a graded sum: the whole number 0, 1 or 2. -/
def Factor (k : Float64Val) : Prop := k.IsFin ∧ (k.val = 0 ∨ k.val = 1 ∨ k.val = 2)

private lemma factor_float {k x : Float64Val} (hk : Factor k) (hx : x.IsFin) :
    IsFloat64Unbounded (k.val * x.val) ∧ 0 ≤ k.val := by
  obtain ⟨m, e, hm, he, hv⟩ := isFloat64Unbounded_val hx
  rcases hk.2 with h | h | h <;> rw [h]
  · rw [zero_mul]; exact ⟨isFloat64Unbounded_zero, le_rfl⟩
  · rw [one_mul]; exact ⟨isFloat64Unbounded_val hx, zero_le_one⟩
  · refine ⟨⟨m, e + 1, hm, by omega, ?_⟩, by norm_num⟩
    rw [hv, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring

/-- A tree of rounded sums of the products `K X`: at least `(1-u)^(leaves-1)` times the exact sum, and equal to it
if it is below the normal range. -/
private lemma graded_tree (M : ArithModel) : ∀ t : DotTree,
    (∀ p ∈ leafPairs t, Factor p.1 ∧ (p.2.IsFin ∧ 0 ≤ p.2.val)) → (t.evalRN M).IsFin →
    1 ≤ (leafPairs t).length ∧ 0 ≤ (t.evalRN M).val ∧
    (1 - u) ^ ((leafPairs t).length - 1) * ((leafPairs t).map fun p => p.1.val * p.2.val).sum ≤ (t.evalRN M).val ∧
    ((t.evalRN M).val < (2 : ℝ) ^ (-1022 : ℤ) →
      ((leafPairs t).map fun p => p.1.val * p.2.val).sum = (t.evalRN M).val) := by
  intro t
  induction t with
  | prod a b =>
    intro h hf
    have h' := h (a, b) (List.mem_singleton_self _)
    have ff := factor_float h'.1 h'.2.1
    have v : (M.mul_rn a b).val = a.val * b.val := by
      rw [mul_rn_val M hf, rn_of_unbounded M ff.1]
    have nn : 0 ≤ a.val * b.val := mul_nonneg ff.2 h'.2.2
    refine ⟨by simp [leafPairs], ?_, ?_, fun _ => ?_⟩
    · change 0 ≤ (M.mul_rn a b).val
      rw [v]; exact nn
    · change _ ≤ (M.mul_rn a b).val
      rw [v]; simp [leafPairs]
    · change _ = (M.mul_rn a b).val
      rw [v]; simp [leafPairs]
  | add t s iht ihs =>
    intro h hf
    change (M.add_rn (t.evalRN M) (s.evalRN M)).IsFin at hf
    have hab := add_rn_isFin_args M hf
    obtain ⟨l1, n1, b1, c1⟩ := iht (fun p hp => h p (List.mem_append_left _ hp)) hab.1
    obtain ⟨l2, n2, b2, c2⟩ := ihs (fun p hp => h p (List.mem_append_right _ hp)) hab.2
    have step := one_sub_mul_le_add_rn M hf (add_nonneg n1 n2)
    have e : leafPairs (.add t s) = leafPairs t ++ leafPairs s := rfl
    rw [e, List.map_append, List.sum_append, List.length_append]
    have vadd : (DotTree.evalRN M (.add t s)) = M.add_rn (t.evalRN M) (s.evalRN M) := rfl
    rw [vadd]
    set L1 := (leafPairs t).length
    set L2 := (leafPairs s).length
    set s1 := ((leafPairs t).map fun p => p.1.val * p.2.val).sum
    set s2 := ((leafPairs s).map fun p => p.1.val * p.2.val).sum
    have pos : ∀ (w : DotTree), (∀ p ∈ leafPairs w, Factor p.1 ∧ (p.2.IsFin ∧ 0 ≤ p.2.val)) →
        0 ≤ ((leafPairs w).map fun p => p.1.val * p.2.val).sum := by
      intro w hw
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (factor_float (hw p hp).1 (hw p hp).2.1).2 (hw p hp).2.2
    have s10 : 0 ≤ s1 := pos t fun p hp => h p (List.mem_append_left _ hp)
    have s20 : 0 ≤ s2 := pos s fun p hp => h p (List.mem_append_right _ hp)
    refine ⟨by omega, ?_, ?_, fun small => ?_⟩
    · exact le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg n1 n2)) step
    · have hs : L1 + L2 - 1 = (L1 + L2 - 2) + 1 := by omega
      rw [hs, pow_succ']
      have g1 := le_trans (mul_le_mul_of_nonneg_right (q_anti (show L1 - 1 ≤ L1 + L2 - 2 by omega)) s10) b1
      have g2 := le_trans (mul_le_mul_of_nonneg_right (q_anti (show L2 - 1 ≤ L1 + L2 - 2 by omega)) s20) b2
      refine le_trans ?_ step
      calc _ = (1 - u) * ((1 - u) ^ (L1 + L2 - 2) * s1 + (1 - u) ^ (L1 + L2 - 2) * s2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add g1 g2) one_sub_u_nonneg
    · have ex := add_rn_small M hf n1 n2 small
      have t1 : (t.evalRN M).val < (2 : ℝ) ^ (-1022 : ℤ) := lt_of_le_of_lt (by linarith) small
      have t2 : (s.evalRN M).val < (2 : ℝ) ^ (-1022 : ℤ) := lt_of_le_of_lt (by linarith) small
      rw [c1 t1, c2 t2, ex]
  | fma a b t ih =>
    intro h hf
    change (M.fma_rn a b (t.evalRN M)).IsFin at hf
    have h' := h (a, b) (List.mem_cons_self ..)
    have ff := factor_float h'.1 h'.2.1
    have hab := fma_rn_isFin_args M hf
    obtain ⟨l1, n1, b1, c1⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) hab.2.2
    have nn : 0 ≤ a.val * b.val := mul_nonneg ff.2 h'.2.2
    have fv : (M.fma_rn a b (t.evalRN M)).val = M.rn (a.val * b.val + (t.evalRN M).val) := fma_rn_val M hf
    have tu : IsFloat64Unbounded (t.evalRN M).val := isFloat64Unbounded_val hab.2.2
    have step : (1 - u) * (a.val * b.val + (t.evalRN M).val) ≤ (M.fma_rn a b (t.evalRN M)).val := by
      rw [fv]; exact rn_add_ge M ff.1 tu (add_nonneg nn n1)
    have e : leafPairs (.fma a b t) = (a, b) :: leafPairs t := rfl
    rw [e, List.map_cons, List.sum_cons, List.length_cons]
    have vf : (DotTree.evalRN M (.fma a b t)) = M.fma_rn a b (t.evalRN M) := rfl
    rw [vf]
    set L1 := (leafPairs t).length
    set s1 := ((leafPairs t).map fun p => p.1.val * p.2.val).sum
    have s10 : 0 ≤ s1 := by
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      have hw := h p (List.mem_cons_of_mem _ hp)
      exact mul_nonneg (factor_float hw.1 hw.2.1).2 hw.2.2
    refine ⟨by omega, ?_, ?_, fun small => ?_⟩
    · exact le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg nn n1)) step
    · have hs : L1 + 1 - 1 = (L1 - 1) + 1 := by omega
      rw [hs, pow_succ']
      refine le_trans ?_ step
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left nn (q_le_one _)) b1
    · have low : a.val * b.val + (t.evalRN M).val < (2 : ℝ) ^ (-1022 : ℤ) := by
        by_contra c
        rw [fv] at small
        exact absurd small (not_lt.2 (le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) (not_lt.1 c)))
      have ex : (M.fma_rn a b (t.evalRN M)).val = a.val * b.val + (t.evalRN M).val := by
        rw [fv]
        refine rn_of_unbounded M ?_
        obtain ⟨i, hi⟩ := exists_int_mul_etaMin ff.1
        obtain ⟨j, hj⟩ := exists_int_mul_etaMin tu
        have w : a.val * b.val + (t.evalRN M).val = ((i + j : ℤ) : ℝ) * etaMin := by
          rw [hi, hj]; push_cast; ring
        have eta0 : 0 < etaMin := etaMin_pos
        have bound : |((i + j : ℤ) : ℝ)| * etaMin < (2 : ℝ) ^ (-1022 : ℤ) := by
          have : |a.val * b.val + (t.evalRN M).val| < (2 : ℝ) ^ (-1022 : ℤ) := by
            rw [abs_of_nonneg (add_nonneg nn n1)]; exact low
          rwa [w, abs_mul, abs_of_pos eta0] at this
        have small_int : |i + j| ≤ (2 : ℤ) ^ 53 - 1 := by
          have h2 : (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (52 : ℕ) * etaMin := by
            unfold etaMin; rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          rw [h2] at bound
          have h3 := lt_of_mul_lt_mul_right bound eta0.le
          have h4 : |i + j| < (2 : ℤ) ^ 52 := by exact_mod_cast h3
          have h5 : (2 : ℤ) ^ 52 ≤ (2 : ℤ) ^ 53 - 1 := by norm_num
          omega
        refine ⟨i + j, -1074, small_int, le_rfl, ?_⟩
        rw [w]; unfold etaMin; rfl
      have t1 : (t.evalRN M).val < (2 : ℝ) ^ (-1022 : ℤ) := lt_of_le_of_lt (by linarith) low
      rw [c1 t1, ex]

/-- Line 143: the matrix product, raised. -/
noncomputable def graded (M : ArithModel) {n : ℕ} (k x : Fin n → Float64Val) : Prog Float64Val := do
  let r ← Prog.any fun r => IsMatmulRealResult M k x r
  pure (M.mul_rn r (margin M))

/-- A finite graded sum is at least the exact one: at most 1200 harmonics (data check), factors 0, 1, 2, entries
`≥ 0` and finite (test 92-94). Nothing is assumed on the product `@`. -/
lemma graded_ge (M : ArithModel) {n : ℕ} (hn : n ≤ 1200) {k x : Fin n → Float64Val} (hk : ∀ i, Factor (k i))
    (hx : ∀ i, (x i).IsFin ∧ 0 ≤ (x i).val) {v : Float64Val} (hv : v ∈ graded M k x) (hf : v.IsFin) :
    ∑ i, (k i).val * (x i).val ≤ v.val := by
  obtain ⟨r, hr, hv⟩ := Prog.mem_bind.1 hv
  rw [Prog.mem_pure] at hv
  obtain ⟨t, perm, rt⟩ := hr
  subst hv
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have fr := (mul_rn_isFin_args M hf).1
  obtain ⟨mf, mlo, -⟩ := margin_facts M
  have ft : (t.evalRN M).IsFin := rt ▸ fr
  have pairs : ∀ p ∈ leafPairs t, Factor p.1 ∧ (p.2.IsFin ∧ 0 ≤ p.2.val) := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (perm.mem_iff.1 hp)
    exact ⟨hk i, hx i⟩
  obtain ⟨-, r0, low, small⟩ := graded_tree M t pairs ft
  have hlen : (leafPairs t).length = n := by rw [perm.length_eq, List.length_ofFn]
  have hsum : ((leafPairs t).map fun p => p.1.val * p.2.val).sum = ∑ i, (k i).val * (x i).val := by
    rw [(perm.map _).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
  rw [hlen, hsum] at low
  rw [hsum] at small
  rw [← rt] at r0 low small
  have m1 : 1 ≤ (margin M).val := le_trans (by linarith) mlo
  have pv := mul_rn_val M hf
  by_cases c : r.val < (2 : ℝ) ^ (-1022 : ℤ)
  · rw [small c, pv]
    exact le_rn_of_le M (isFloat64Unbounded_val fr) (le_mul_of_one_le_right r0 m1)
  · have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ r.val * (margin M).val :=
      (not_lt.1 c).trans (le_mul_of_one_le_right r0 m1)
    have p0 : 0 ≤ r.val * (margin M).val := mul_nonneg r0 (le_trans zero_le_one m1)
    have err := rn_rel_err M (x := r.val * (margin M).val) (Or.inr (by rwa [abs_of_nonneg p0]))
    rw [abs_of_nonneg p0, ← pv] at err
    have h1 := (abs_le.1 err).1
    have S0 : 0 ≤ ∑ i, (k i).val * (x i).val :=
      Finset.sum_nonneg fun i _ => mul_nonneg (factor_float (hk i) (hx i).1).2 (hx i).2
    have h2 : (1 - 1200 * u) * ∑ i, (k i).val * (x i).val ≤ r.val := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ S0) low
      have b := q_bernoulli (n - 1)
      have : ((n - 1 : ℕ) : ℝ) ≤ 1200 := by exact_mod_cast (show n - 1 ≤ 1200 by omega)
      have := mul_le_mul_of_nonneg_right this hu0
      linarith
    have h3 : 1 ≤ (1 - u) * (1 + 90000 * u) * (1 - 1200 * u) := by nlinarith [mul_nonneg hu0 hu0]
    have h4 := mul_le_mul_of_nonneg_right h3 S0
    have h5 : (1 - u) * (1 + 90000 * u) * ((1 - 1200 * u) * ∑ i, (k i).val * (x i).val)
        ≤ (1 - u) * (r.val * (margin M).val) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg
      rw [mul_comm r.val]
      refine mul_le_mul (le_trans (by linarith) mlo) h2 ?_ (le_trans zero_le_one m1)
      exact mul_nonneg (by linarith) S0
    linarith

/-! ### The terms -/

/-- The held numbers of one mesh cell that enter the rows of one class and one side. -/
structure Held where
  (s_up s_lo t_up inv L0 L0sq : Float64Val)
  (eps_up eps_lo mu_up mu_lo gradE gradM eps_on mu_on : Float64Val)
  (th1 rho ell DD th2 t0 t1 t2 t3 t4 eta c_mu : Float64Val)
  (omega_sup g P cubeP cubeB frame a_up OmegaN : Float64Val)
  (Wf gWf oWf gGf Wb gWb oWb gGb gAll : Float64Val)
  (flagF flagB lam : Float64Val)
  (first member : Bool)

section Terms
variable (M : ArithModel) (h : Held)

private def two : FE := .f float64Two
private def four : FE := .f (lit M 4)
private noncomputable def half : FE := .f (lit M (1 / 2))
/-- Line 49. -/
private def areaF (x : Float64Val) : FE := .div (.mul (.mul (.f h.s_up) (.f h.s_up)) (.f x)) (.f h.L0)
/-- Line 53. -/
private def velF (x : Float64Val) : FE := .mul (.mul (.f h.t_up) (.f h.s_up)) (.f x)
/-- Line 57. -/
private def gradF (cube x : Float64Val) : FE := if h.first then .f h.g else gradientE cube x h.inv h.L0sq
/-- Lines 60-62. -/
private def scaledF (x : Float64Val) : FE := scaledE h.first h.g h.s_up h.s_lo x h.inv h.L0sq
private def sEps : FE := .mul (.f h.s_up) (.f h.eps_up)
private def sUp2 : FE := .mul (.f h.s_up) (.f h.s_up)

private def a1E : FE := .div (.mul (sEps h) (areaF h h.gWf)) (.mul two (.f h.t1))
private def a2E : FE := .div (.mul (sEps h) (areaF h h.oWf)) (.mul two (.f h.t3))
private def a3E : FE := .div (.mul (.mul (sUp2 h) (.f h.mu_up)) (velF h h.Wf)) (.mul two (.f h.t4))
private def b1E : FE := .div (.mul (.mul (sEps h) (scaledF h h.gGf)) (.f h.flagF)) (.mul two (.f h.t2))
private def b2E : FE := .div (.mul (.mul (sUp2 h) (.f h.gAll)) (.f h.gWf)) (.mul two (.f h.eta))
private def th2E : FE := .div (.mul (.mul (.mul (.f h.th2) (.f h.eps_on)) (.f h.t_up)) (.f h.Wf)) (.f h.DD)
private def th1E : FE := .mul (.f h.th1) (.f h.eps_on)
private noncomputable def innerE : FE :=
  .mul (sEps h) (.add (.add (.add (.add (.f h.a_up)
    (.mul (.mul (half M) (.add (.f float64One) (.f h.t0))) (areaF h h.omega_sup)))
    (.mul (.mul (half M) (.f h.t1)) (areaF h h.gWb)))
    (.mul (.mul (.mul (half M) (.f h.t2)) (gradF h h.cubeB h.gGb)) (.f h.flagB)))
    (.mul (.mul (half M) (.f h.t3)) (areaF h h.oWb)))
private def c1E : FE := .mul (.mul (.f h.s_lo) (.f h.eps_lo)) (.f h.OmegaN)
private def c2s : FE := .add (.mul (.f h.eps_up) (.f h.frame)) (.div (.mul (sUp2 h) (.f h.gradE)) (.f h.L0))
private def c2E : FE := .div (.mul (c2s h) (c2s h)) (.mul (four M) (.f h.th1))
private def c3E : FE :=
  .div (.mul (.mul (.mul (.mul (sEps h) (sEps h)) (.f h.DD)) (.f h.s_up)) (velF h h.Wb)) (.mul (four M) (.f h.th2))
private noncomputable def c4E : FE := .mul (.mul (.mul (half M) (.f h.eps_up)) (.f h.ell)) (gradF h h.cubeP h.P)
private def d1E : FE := .div (.mul (sEps h) (areaF h h.omega_sup)) (.mul two (.f h.t0))
private def d2E : FE := .mul (.f h.rho) (.f h.mu_on)
private def f1E : FE := .div (.mul (.mul (sEps h) (.f h.s_up)) (scaledF h h.P)) (.mul two (.f h.ell))
private def f2E : FE :=
  .mul (.mul (.mul (.sub (.f float64One) (.f h.c_mu)) (.f h.L0sq)) (.f h.mu_lo)) (.f h.OmegaN)
private def f3s : FE := .add (.mul (.mul (.f h.L0) (.f h.mu_up)) (.f h.frame)) (.mul (sUp2 h) (.f h.gradM))
private def f3E : FE := .div (.mul (f3s h) (f3s h)) (.mul (four M) (.f h.rho))
private noncomputable def f4E : FE :=
  .mul (.mul (.f h.L0sq) (.f h.mu_up)) (.add (.f h.a_up) (.mul (.mul (half M) (.f h.t4)) (velF h h.Wb)))
private noncomputable def f5E : FE :=
  .mul (.mul (.mul (.mul (half M) (.f h.eta)) (.f h.L0sq)) (sUp2 h)) (.mul (.f h.mu_up) (.f h.mu_up))
private def f6E : FE := .div (.mul (sUp2 h) (.mul (.f h.gAll) (.f h.gAll))) (.mul two (.f h.eta))

/-- `theta_hat` of line 219. -/
private def thetaE : FE :=
  let t0 : FE := .add (.f float64Zero) (th2E h)
  if h.member then .add t0 (th1E h) else t0
private noncomputable def AE : FE :=
  let x : FE := .sub (.f float64Zero) (a1E h)
  if h.member then .sub (.sub (.sub (.sub (.add x (c1E h)) (c2E M h)) (c3E M h)) (innerE M h)) (c4E M h) else x
private noncomputable def TAE : FE :=
  let x : FE := .add (.f float64Zero) (a1E h)
  if h.member then .add (.add (.add (.add (.add x (c1E h)) (c2E M h)) (c3E M h)) (innerE M h)) (c4E M h) else x
private def AAE : FE :=
  let x : FE := .sub (.sub (.f float64Zero) (a2E h)) (a3E h)
  if h.member then .sub (.sub x (d1E h)) (d2E h) else x
private def TAAE : FE :=
  let x : FE := .add (.add (.f float64Zero) (a2E h)) (a3E h)
  if h.member then .add (.add x (d1E h)) (d2E h) else x
private noncomputable def BE : FE :=
  let x : FE := .sub (.sub (.f float64Zero) (b1E h)) (b2E h)
  if h.member then .sub (.sub (.sub (.sub (.add (.sub x (f1E h)) (f2E h)) (f3E M h)) (f4E M h)) (f5E M h)) (f6E h)
  else x
private noncomputable def TBE : FE :=
  let x : FE := .add (.add (.f float64Zero) (b1E h)) (b2E h)
  if h.member then .add (.add (.add (.add (.add (.add x (f1E h)) (f2E h)) (f3E M h)) (f4E M h)) (f5E M h)) (f6E h)
  else x
/-- The array of zeros of the cell, formed from `lam` times zero. -/
private def zeroE : FE := .mul (.f float64Zero) (areaF h h.lam)
end Terms

/-- Lines 219-222, one of the rows 1 to 3. -/
noncomputable def rowE (M : ArithModel) (X Z : FE) (f : Float64Val) : FE :=
  .add (.sub X (.mul (.f (c11 M)) (.add (.abs X) (.f f)))) Z
/-- Line 221, one of the quotients. -/
noncomputable def quotE (M : ArithModel) (X T Z : FE) (f : Float64Val) : FE :=
  .div (.mul (.f (c14 M)) (.add T Z)) (.mul (.f (c11 M)) (.add (.abs (.add X Z)) (.f f)))

private lemma lit_near (M : ArithModel) {x : ℝ} (x0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ x) (x1 : x ≤ 1) :
    (lit M x).IsFin ∧ (1 - u) * x ≤ (lit M x).val ∧ (lit M x).val ≤ (1 + u) * x := by
  have p : (0 : ℝ) ≤ x := le_trans (by positivity) x0
  have b : |x| ≤ omegaMax := by rw [abs_of_nonneg p]; exact x1.trans one_le_omegaMax
  obtain ⟨f, v⟩ := lit_val M b
  have r := rn_rel_err M (x := x) (Or.inr (by rwa [abs_of_nonneg p]))
  rw [abs_of_nonneg p, ← v] at r
  have r' := abs_le.1 r
  exact ⟨f, by linarith [r'.1], by linarith [r'.2]⟩

private lemma c11_near (M : ArithModel) :
    (c11 M).IsFin ∧ (1 - u) * (1 / 10 ^ 11) ≤ (c11 M).val ∧ (c11 M).val ≤ (1 + u) * (1 / 10 ^ 11) :=
  lit_near M (le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ -40 by norm_num)) (by norm_num))
    (by norm_num)
private lemma c14_near (M : ArithModel) :
    (c14 M).IsFin ∧ (1 - u) * (1 / 10 ^ 14) ≤ (c14 M).val ∧ (c14 M).val ≤ (1 + u) * (1 / 10 ^ 14) :=
  lit_near M (le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ -50 by norm_num)) (by norm_num))
    (by norm_num)

/-- Line 222 in rounded operations: the row less a small multiple of its modulus plus `f`. -/
private lemma row_round (M : ArithModel) {x f : Float64Val} (hf : f.IsFin ∧ 1 ≤ f.val)
    (pf : (M.mul_rn (c11 M) (M.add_rn x.abs f)).IsFin)
    (vf : (M.sub_rn x (M.mul_rn (c11 M) (M.add_rn x.abs f))).IsFin)
    (pquiet : Monitor.small ((c11 M).val * (M.add_rn x.abs f).val) (M.mul_rn (c11 M) (M.add_rn x.abs f)) = false) :
    90070 * u * (|x.val| + f.val) ≤ (M.mul_rn (c11 M) (M.add_rn x.abs f)).val ∧
    (M.mul_rn (c11 M) (M.add_rn x.abs f)).val ≤ 90073 * u * (|x.val| + f.val) ∧
    (M.sub_rn x (M.mul_rn (c11 M) (M.add_rn x.abs f))).val ≤ x.val - 90068 * u * (|x.val| + f.val) ∧
    |x.val - (M.sub_rn x (M.mul_rn (c11 M) (M.add_rn x.abs f))).val| ≤ 90100 * u * (|x.val| + f.val) := by
  have hu : u ≤ 1 / 1000000000000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have gf := (mul_rn_isFin_args M pf).2
  set g := M.add_rn x.abs f with hg
  set W := |x.val| + f.val with hW
  have W1 : 1 ≤ W := by rw [hW]; linarith only [abs_nonneg x.val, hf.2]
  have W0 : 0 ≤ W := le_trans zero_le_one W1
  have gerr : |g.val - W| ≤ u * W := by
    have := add_rn_rel_err M (a := x.abs) (b := f) gf
    rwa [val_abs, ← hW, abs_of_nonneg W0] at this
  have ge := abs_le.1 gerr
  have g0 : 0 ≤ g.val :=
    le_trans (mul_nonneg (show (0 : ℝ) ≤ 1 - u by linarith only [hu]) W0) (by linarith only [ge.1])
  obtain ⟨cf, clo, chi⟩ := c11_near M
  have c0 : 0 ≤ (c11 M).val :=
    le_trans (mul_nonneg (show (0 : ℝ) ≤ 1 - u by linarith only [hu]) (by norm_num)) clo
  have perr := mul_quiet M pf pquiet
  rw [abs_of_nonneg (mul_nonneg c0 g0)] at perr
  set p := M.mul_rn (c11 M) g with hp
  have pe := abs_le.1 perr
  have plo : 90070 * u * W ≤ p.val := by
    have a1 : (1 - u) * W ≤ g.val := by linarith only [ge.1]
    have a2 := mul_le_mul clo a1 (mul_nonneg (show (0 : ℝ) ≤ 1 - u by linarith only [hu]) W0) c0
    have a3 := mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ 1 - u by linarith only [hu])
    have a4 : 90070 * u ≤ (1 - u) * ((1 - u) * (1 / 10 ^ 11) * (1 - u)) := by
      have e : u = 1 / 2 ^ 53 := by unfold u; norm_num
      rw [e]; norm_num
    have a5 := mul_le_mul_of_nonneg_right a4 W0
    linarith only [pe.1, a3, a5]
  have phi : p.val ≤ 90073 * u * W := by
    have a1 : g.val ≤ (1 + u) * W := by linarith only [ge.2]
    have a2 := mul_le_mul chi a1 g0 (mul_nonneg (show (0 : ℝ) ≤ 1 + u by linarith only [hu0]) (by norm_num))
    have a3 := mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ 1 + u by linarith only [hu0])
    have a4 : (1 + u) * ((1 + u) * (1 / 10 ^ 11) * (1 + u)) ≤ 90073 * u := by
      have e : u = 1 / 2 ^ 53 := by unfold u; norm_num
      rw [e]; norm_num
    have a5 := mul_le_mul_of_nonneg_right a4 W0
    linarith only [pe.2, a3, a5]
  have p0 : 0 ≤ p.val := le_trans (mul_nonneg (mul_nonneg (by norm_num) hu0) W0) plo
  have xW : |x.val| ≤ W := by rw [hW]; linarith only [hf.2]
  have verr : |(M.sub_rn x p).val - (x.val - p.val)| ≤ u * (W + p.val) := by
    refine (sub_rn_rel_err M vf).trans (mul_le_mul_of_nonneg_left ?_ hu0)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg p0]; linarith only [xW]
  set v := M.sub_rn x p with hv
  have ve := abs_le.1 verr
  have uW : 0 ≤ u * W := mul_nonneg hu0 W0
  have up : u * p.val ≤ u * (90073 * u * W) := mul_le_mul_of_nonneg_left phi hu0
  have uu : u * u * W ≤ u * (1 / 1000000000000000) * W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hu0) W0
  have vx : v.val ≤ x.val - 90068 * u * W := by linarith only [ve.2, up, uu, plo, uW]
  have dist : |x.val - v.val| ≤ 90100 * u * W := by
    rw [abs_le]
    exact ⟨by linarith only [ve.2, up, uu, plo, uW], by linarith only [ve.1, up, uu, phi, uW]⟩
  exact ⟨plo, phi, vx, dist⟩

/-- Lines 221 and 226: a quotient that passes the test bounds the held sum of the moduli. -/
private lemma row_test (M : ArithModel) {t p : Float64Val} {W : ℝ} (W1 : 1 ≤ W) (tn : NonNegOrInf t) (pf : p.IsFin)
    (plo : 90070 * u * W ≤ p.val) (phi : p.val ≤ 90073 * u * W)
    (test : (M.div_rn (M.mul_rn (c14 M) t) p).le float64One)
    (nquiet : Monitor.small ((c14 M).val * t.val) (M.mul_rn (c14 M) t) = false)
    (qquiet : Monitor.small ((M.mul_rn (c14 M) t).val / p.val) (M.div_rn (M.mul_rn (c14 M) t) p) = false) :
    t.IsFin ∧ t.val ≤ 10001 / 10 * W := by
  have hu : u ≤ 1 / 1000000000000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have W0 : 0 ≤ W := le_trans zero_le_one W1
  obtain ⟨c4f, c4lo, -⟩ := c14_near M
  have c40 : 0 ≤ (c14 M).val :=
    le_trans (mul_nonneg (show (0 : ℝ) ≤ 1 - u by linarith only [hu]) (by norm_num)) c4lo
  have nn : NonNegOrInf (M.mul_rn (c14 M) t) := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin c4f c40) tn
  have pp : 0 < p.val := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) u_pos) (lt_of_lt_of_le one_pos W1)) plo
  set num := M.mul_rn (c14 M) t with hnum
  have numf : num.IsFin ∧ (M.div_rn num p).IsFin := by
    obtain ⟨pv, pvm, pe'⟩ := exists_finite_of_isFin pf
    cases hn : num with
    | finite a ha =>
      have nf : (Float64Val.finite a ha).IsFin := trivial
      have a0 : 0 ≤ a := by
        have := nn.2 (by rw [hn]; trivial)
        rwa [hn] at this
      have e : M.div_rn (.finite a ha) p = roundRNVal M.rn M.rn_mem (a / p.val) :=
        div_rn_finite M (a := .finite a ha) (b := p) nf pf (ne_of_gt pp)
      refine ⟨nf, ?_⟩
      rw [hn] at test
      rw [e] at test ⊢
      have q0 : 0 ≤ M.rn (a / p.val) := rn_nonneg M (div_nonneg a0 pp.le)
      unfold roundRNVal at test ⊢
      split_ifs with c1 c2
      · trivial
      · rw [dif_neg c1, if_pos c2] at test
        exact False.elim (by
          change Float64Val.le .posInf float64One at test
          exact test)
      · have z : a / p.val = 0 := le_antisymm (not_lt.1 c2) (div_nonneg a0 pp.le)
        exact absurd (show |M.rn (a / p.val)| ≤ omegaMax by
          rw [z, rn_zero, abs_zero]; exact omegaMax_nonneg) c1
    | posInf =>
      have pos : 0 < pv := by
        have := pp
        rw [pe'] at this
        exact this
      rw [hn, pe', M.div_rn_posInf_fin_ne pv pvm (ne_of_gt pos), if_pos pos] at test
      exact False.elim test
    | negInf => exact absurd hn nn.1
    | nan =>
      rw [hn, M.div_rn_nan_left] at test
      exact False.elim test
  have qf := numf.2
  have qval : (M.div_rn num p).val ≤ 1 := by
    obtain ⟨a, ha, e⟩ := exists_finite_of_isFin qf
    rw [e] at test ⊢
    exact test
  have tf : t.IsFin := (mul_rn_isFin_args M numf.1).2
  have T0 : 0 ≤ t.val := tn.2 tf
  have nerr := mul_quiet M numf.1 nquiet
  rw [← hnum, abs_of_nonneg (mul_nonneg c40 T0)] at nerr
  have nlo := (abs_le.1 nerr).1
  have derr := div_quiet M pf qf qquiet
  have num0 : 0 ≤ num.val := nn.2 numf.1
  rw [abs_of_nonneg (div_nonneg num0 pp.le)] at derr
  have dlo := (abs_le.1 derr).1
  have r1 : (1 - u) * (num.val / p.val) ≤ 1 := le_trans (by linarith only [dlo]) qval
  have r2 : (1 - u) * num.val ≤ p.val := by
    have := mul_le_mul_of_nonneg_right r1 pp.le
    have e : (1 - u) * (num.val / p.val) * p.val = (1 - u) * num.val := by
      field_simp
    linarith only [this, e]
  have r3 : (1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 14) * t.val)) ≤ 90073 * u * W := by
    have a1 := mul_le_mul_of_nonneg_right c4lo T0
    have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 1 - u by linarith only [hu])
    have a3 : (1 - u) * ((c14 M).val * t.val) ≤ num.val := by linarith only [nlo]
    have a4 := mul_le_mul_of_nonneg_left (a2.trans a3) (show (0 : ℝ) ≤ 1 - u by linarith only [hu])
    exact a4.trans (r2.trans phi)
  refine ⟨tf, ?_⟩
  have a4 : 90073 * u ≤ 10001 / 10 * ((1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 14)))) := by
    have e : u = 1 / 2 ^ 53 := by unfold u; norm_num
    rw [e]; norm_num
  have a5 := mul_le_mul_of_nonneg_right a4 W0
  have k : 0 < (1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 14))) := by
    have : (0 : ℝ) < 1 - u := by linarith only [hu]
    positivity
  refine le_of_mul_le_mul_left ?_ k
  have e1 : (1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 14))) * t.val
      = (1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 14) * t.val)) := by ring
  have e2 : (1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 14))) * (10001 / 10 * W)
      = 10001 / 10 * ((1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 14)))) * W := by ring
  rw [e1, e2]
  exact r3.trans a5

/-- Lines 219-225 for one row: with the test of the margin, the held row is below the exact sum of the held terms,
less what line 222 takes. -/
private lemma row_lemma (M : ArithModel) (X T Z : FE) (f : Float64Val) {Xs Ts : ℝ} {K : ℕ} (hK : K ≤ 37)
    (sx : Sg M K Xs Ts X) (gt : Gd M K Ts T) (tnn : (X.ev M).IsFin → NonNegOrInf (T.ev M) ∧ T.Kept M)
    (hz : (Z.ev M).IsFin → (Z.ev M).val = 0) (hf : f.IsFin ∧ 1 ≤ f.val) (kx : X.Kept M)
    (k1 : (rowE M X Z f).Kept M) (k2 : (quotE M X T Z f).Kept M) (fin : ((rowE M X Z f).ev M).IsFin)
    (test : ((quotE M X T Z f).ev M).le float64One) :
    ((rowE M X Z f).ev M).val ≤ Xs - (90060 - 1002 * (K + 1)) * u * (|(X.ev M).val| + f.val) ∧
    |((rowE M X Z f).ev M).val| + f.val ≤ (1 + 1 / 10 ^ 9) * (|(X.ev M).val| + f.val) ∧
    Ts ≤ 10002 / 10 * (|(X.ev M).val| + f.val) ∧
    |(X.ev M).val| + f.val ≤ (1 + 1 / 10 ^ 9) * (|((rowE M X Z f).ev M).val| + f.val) := by
  have hu : u ≤ 1 / 1000000000000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have fin' : (M.add_rn (M.sub_rn (X.ev M) (M.mul_rn (c11 M) (M.add_rn (X.ev M).abs f))) (Z.ev M)).IsFin := fin
  have h1 := add_rn_isFin_args M fin'
  have zf := h1.2
  have z0 := hz zf
  have h2 := sub_rn_isFin_args M h1.1
  have xf := h2.1
  have pf := h2.2
  have pquiet : Monitor.small ((c11 M).val * (M.add_rn (X.ev M).abs f).val)
      (M.mul_rn (c11 M) (M.add_rn (X.ev M).abs f)) = false := k1.1.2.2.2
  obtain ⟨plo, phi, vx, dist⟩ := row_round M hf pf h1.1 pquiet
  have yv : ((rowE M X Z f).ev M).val = (M.sub_rn (X.ev M) (M.mul_rn (c11 M) (M.add_rn (X.ev M).abs f))).val := by
    change (M.add_rn (M.sub_rn (X.ev M) (M.mul_rn (c11 M) (M.add_rn (X.ev M).abs f))) (Z.ev M)).val = _
    rw [add_rn_val M fin', z0, add_zero, rn_of_unbounded M (isFloat64Unbounded_val h1.1)]
  have xz : M.add_rn (X.ev M) (Z.ev M) = X.ev M := by
    have e : M.add_rn (X.ev M) (Z.ev M) = roundRNVal M.rn M.rn_mem (X.ev M).val := by
      rw [add_rn_finite M xf zf, z0, add_zero]
    have f1 : (M.add_rn (X.ev M) (Z.ev M)).IsFin := by
      rw [e, roundRNVal_isFin_iff, rn_of_unbounded M (isFloat64Unbounded_val xf)]
      exact abs_val_le_omegaMax xf
    refine eq_of_isFin_val f1 xf ?_
    rw [e] at f1 ⊢
    rw [roundRNVal_val M f1, rn_of_unbounded M (isFloat64Unbounded_val xf)]
  have W1 : 1 ≤ |(X.ev M).val| + f.val := by linarith only [abs_nonneg (X.ev M).val, hf.2]
  obtain ⟨tn, tk⟩ := tnn xf
  have tz : NonNegOrInf (M.add_rn (T.ev M) (Z.ev M)) :=
    nonNegOrInf_add_rn M tn (nonNegOrInf_of_fin zf (by rw [z0]))
  have qe : (quotE M X T Z f).ev M = M.div_rn (M.mul_rn (c14 M) (M.add_rn (T.ev M) (Z.ev M)))
      (M.mul_rn (c11 M) (M.add_rn (X.ev M).abs f)) := by
    change M.div_rn _ (M.mul_rn (c11 M) (M.add_rn (M.add_rn (X.ev M) (Z.ev M)).abs f)) = _
    rw [xz]
    rfl
  rw [qe] at test
  have nquiet : Monitor.small ((c14 M).val * (M.add_rn (T.ev M) (Z.ev M)).val)
      (M.mul_rn (c14 M) (M.add_rn (T.ev M) (Z.ev M))) = false := k2.1.2.2
  have qquiet : Monitor.small ((M.mul_rn (c14 M) (M.add_rn (T.ev M) (Z.ev M))).val
        / (M.mul_rn (c11 M) (M.add_rn (X.ev M).abs f)).val)
      (M.div_rn (M.mul_rn (c14 M) (M.add_rn (T.ev M) (Z.ev M)))
        (M.mul_rn (c11 M) (M.add_rn (X.ev M).abs f))) = false := by
    have h := k2.2.2
    change Monitor.small ((M.mul_rn (c14 M) (M.add_rn (T.ev M) (Z.ev M))).val
        / (M.mul_rn (c11 M) (M.add_rn (M.add_rn (X.ev M) (Z.ev M)).abs f)).val)
      (M.div_rn (M.mul_rn (c14 M) (M.add_rn (T.ev M) (Z.ev M)))
        (M.mul_rn (c11 M) (M.add_rn (M.add_rn (X.ev M) (Z.ev M)).abs f))) = false at h
    rwa [xz] at h
  obtain ⟨tf, TW⟩ := row_test M W1 tz pf plo phi test nquiet qquiet
  have Tf := (add_rn_isFin_args M tf).1
  have tv : (M.add_rn (T.ev M) (Z.ev M)).val = (T.ev M).val := by
    rw [add_rn_val M tf, z0, add_zero, rn_of_unbounded M (isFloat64Unbounded_val Tf)]
  rw [tv] at TW
  have w := gt.2 tk Tf
  have Ts0 := gt.1
  have xe := sx.lin (le_trans hK (by norm_num)) kx xf
  rw [yv]
  set x := (X.ev M).val with hx
  set v := (M.sub_rn (X.ev M) (M.mul_rn (c11 M) (M.add_rn (X.ev M).abs f))).val with hv
  set W := |x| + f.val with hW
  have W0 : 0 ≤ W := le_trans zero_le_one W1
  have uW : 0 ≤ u * W := mul_nonneg hu0 W0
  have uW2 : 90100 * u * W ≤ 1 / 10 ^ 10 * W :=
    mul_le_mul_of_nonneg_right (by linarith only [hu]) W0
  have near : |v| + f.val ≤ (1 + 1 / 10 ^ 9) * W := by
    have t := abs_sub_abs_le_abs_sub v x
    rw [abs_sub_comm] at t
    linarith only [t, dist, uW2, hW, W0]
  have far : W ≤ (1 + 1 / 10 ^ 9) * (|v| + f.val) := by
    have t := abs_sub_abs_le_abs_sub x v
    have h3 : W - 1 / 10 ^ 10 * W ≤ |v| + f.val := by linarith only [t, dist, uW2, hW]
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 9 by norm_num)
    refine le_trans ?_ h4
    have e : (1 + 1 / 10 ^ 9) * (W - 1 / 10 ^ 10 * W) = ((1 + 1 / 10 ^ 9) * (1 - 1 / 10 ^ 10)) * W := by ring
    rw [e]
    exact le_mul_of_one_le_left W0 (by norm_num)
  have TsW' : Ts ≤ 10002 / 10 * W := by
    have a1 := w.ge Ts0
    have hk : (K : ℝ) ≤ 37 := by exact_mod_cast hK
    have a2 : (1 - 37 * u) * Ts ≤ (T.ev M).val := le_trans (mul_le_mul_of_nonneg_right
      (by have := mul_le_mul_of_nonneg_right hk hu0; linarith only [this]) Ts0) a1
    have a3 : 10001 / 10 * W ≤ (1 - 37 * u) * (10002 / 10 * W) := by
      have : (10001 : ℝ) / 10 ≤ (1 - 37 * u) * (10002 / 10) := by linarith only [hu]
      have := mul_le_mul_of_nonneg_right this W0
      linarith only [this]
    exact le_of_mul_le_mul_left (a2.trans (TW.trans a3)) (show (0 : ℝ) < 1 - 37 * u by linarith only [hu])
  have TsW : Ts ≤ 1002 * W := TsW'.trans (mul_le_mul_of_nonneg_right (by norm_num) W0)
  have xe2 := (abs_le.1 (xe.trans (mul_le_mul_of_nonneg_left TsW
    (mul_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1) hu0)))).2
  have e : (90068 - 1002 * ((K : ℝ) + 1)) * u * W = 90068 * u * W - ((K : ℝ) + 1) * u * (1002 * W) := by ring
  have le : (90060 - 1002 * ((K : ℝ) + 1)) * u * W ≤ (90068 - 1002 * ((K : ℝ) + 1)) * u * W := by
    have e2 : (90068 - 1002 * ((K : ℝ) + 1)) * u * W - (90060 - 1002 * ((K : ℝ) + 1)) * u * W = 8 * (u * W) := by
      ring
    linarith only [e2, uW]
  exact ⟨by linarith only [le, e, xe2, vx], near, TsW', far⟩

/-! ### The program's step for one entry -/

/-- What enters the rows of one mesh cell `Z`, one side and one class: the mesh, the constants and step values of the
weights, the pairs and numbers of the spline functions, the potentials of the cell, the stored arrays `X` and the
factors of `tail_classes` (one entry for each listed harmonic), the two speeds, and the pairs for one pair of
levels `(a, b)`. -/
structure Cell (n : ℕ) where
  (t_lo t_up L0 c_mu th2 t0 t1 t2 t3 t4 eta th1 rho ell DD : Float64Val)
  (eps mu : _root_.MidRad .real)
  (G G' eps_on mu_on : Float64Val)
  (lam omega_sup P g V : Float64Val)
  (XW Xg Xo XG conj fwd bwd : Fin n → Float64Val)
  (member : Bool)
  (N a_lo a_hi a_pot mF c0 cw : Float64Val)
  (thp vpp : _root_.MidRad .real)
  (thN vpN : Float64Val)

/-- The library maximum of `x` and zero. -/
noncomputable def max0 (a : Float64Val) : Float64Val :=
  open Classical in if a.lt float64Zero then float64Zero else a
/-- The larger of two Python numbers. -/
noncomputable def pyMax (a b : Float64Val) : Float64Val := open Classical in if a.lt b then b else a
/-- One if some factor is positive, otherwise zero. -/
noncomputable def flag {n : ℕ} (k : Fin n → Float64Val) : Float64Val :=
  open Classical in if ∃ i, 0 < (k i).val then float64One else float64Zero

section Scalars
variable (M : ArithModel) {n : ℕ} (C : Cell n)
/-- Line 113. -/
noncomputable def aUp : Float64Val := M.mul_rn C.a_hi (margin M)
/-- Line 114. -/
noncomputable def omega1 : Float64Val := M.div_rn (M.mul_rn C.mF C.a_lo) (margin M)
noncomputable def omegaN : Float64Val := M.mul_rn C.N (omega1 M C)
noncomputable def shiftMax : Float64Val := pyMax (M.sub_rn C.a_hi C.a_pot) (M.sub_rn C.a_pot C.a_lo)
/-- Line 148. -/
noncomputable def shift : Float64Val := M.mul_rn (M.mul_rn (shiftMax M C) C.L0) (margin M)
/-- Line 149. -/
noncomputable def frameOf : Float64Val := M.add_rn C.V (shift M C)
/-- Line 105. -/
noncomputable def cTest : Float64Val := M.mul_rn C.c0 (M.add_rn float64One (lit M (1 / 10 ^ 15)))

/-- The held numbers of the cell, from the library values and the matrix products. -/
noncomputable def heldOf (L0sq cubeP cubeB Wf gWf oWf gGf Wb gWb oWb gGb gAll : Float64Val) : Held where
  s_up := sOf M C.t_lo
  s_lo := sOf M C.t_up
  t_up := C.t_up
  inv := open Classical in if C.t_lo.val = 0 then float64Zero else invT M C.t_lo
  L0 := C.L0
  L0sq := L0sq
  eps_up := M.mul_rn (weights.functions.real_upper M C.eps) C.eps_on
  eps_lo := max0 (weights.functions.real_lower M C.eps)
  mu_up := M.mul_rn (weights.functions.real_upper M C.mu) C.mu_on
  mu_lo := max0 (weights.functions.real_lower M C.mu)
  gradE := M.mul_rn C.G C.eps_on
  gradM := M.mul_rn C.G' C.mu_on
  eps_on := C.eps_on
  mu_on := C.mu_on
  th1 := C.th1
  rho := C.rho
  ell := C.ell
  DD := C.DD
  th2 := C.th2
  t0 := C.t0
  t1 := C.t1
  t2 := C.t2
  t3 := C.t3
  t4 := C.t4
  eta := C.eta
  c_mu := C.c_mu
  omega_sup := C.omega_sup
  g := C.g
  P := C.P
  cubeP := cubeP
  cubeB := cubeB
  frame := frameOf M C
  a_up := aUp M C
  OmegaN := omegaN M C
  Wf := Wf
  gWf := gWf
  oWf := oWf
  gGf := gGf
  Wb := Wb
  gWb := gWb
  oWb := oWb
  gGb := gGb
  gAll := gAll
  flagF := flag C.fwd
  flagB := flag C.bwd
  lam := C.lam
  first := open Classical in decide (C.t_lo.val = 0)
  member := C.member
end Scalars

/-- The library values and matrix products of one entry. -/
structure Run (M : ArithModel) {n : ℕ} (C : Cell n) (h : Held) : Prop where
  held : h = heldOf M C h.L0sq h.cubeP h.cubeB h.Wf h.gWf h.oWf h.gGf h.Wb h.gWb h.oWb h.gGb h.gAll
  sq : h.L0sq ∈ Lib.rel C.L0.IsFin (8 * u) (C.L0.val ^ 2)
  cubeP : h.cubeP ∈ Lib.rel (sOf M C.t_lo).IsFin (8 * u) ((sOf M C.t_lo).val ^ 3)
  cubeB : h.cubeB ∈ Lib.rel (sOf M C.t_lo).IsFin (8 * u) ((sOf M C.t_lo).val ^ 3)
  Wf : h.Wf ∈ graded M C.fwd C.XW
  gWf : h.gWf ∈ graded M C.fwd C.Xg
  oWf : h.oWf ∈ graded M C.fwd C.Xo
  gGf : h.gGf ∈ graded M C.fwd C.XG
  Wb : h.Wb ∈ graded M C.bwd C.XW
  gWb : h.gWb ∈ graded M C.bwd C.Xg
  oWb : h.oWb ∈ graded M C.bwd C.Xo
  gGb : h.gGb ∈ graded M C.bwd C.XG
  gAll : h.gAll ∈ graded M C.conj C.Xg

noncomputable def row0 (M : ArithModel) (h : Held) : Float64Val :=
  (FE.add (.mul (thetaE h) (.f (margin M))) (zeroE h)).ev M
noncomputable def row1 (M : ArithModel) (h : Held) : Float64Val := (rowE M (AE M h) (zeroE h) float64One).ev M
noncomputable def row2 (M : ArithModel) (h : Held) : Float64Val := (rowE M (AAE h) (zeroE h) float64One).ev M
noncomputable def row3 (M : ArithModel) (h : Held) : Float64Val := (rowE M (BE M h) (zeroE h) h.L0sq).ev M
/-- Line 232, the third array: the bound of the second derivative brought to the units of the cell. -/
def thd2E (M : ArithModel) {n : ℕ} (C : Cell n) (L0sq : Float64Val) : FE :=
  .div (.mul (.f C.thN) (.mul (.f (sOf M C.t_lo)) (.f (sOf M C.t_lo)))) (.f L0sq)

/-- The range monitor counted nothing. -/
structure Quiet (M : ArithModel) {n : ℕ} (C : Cell n) (h : Held) : Prop where
  r0 : (FE.add (.mul (thetaE h) (.f (margin M))) (zeroE h)).Kept M
  r1 : (rowE M (AE M h) (zeroE h) float64One).Kept M
  r2 : (rowE M (AAE h) (zeroE h) float64One).Kept M
  r3 : (rowE M (BE M h) (zeroE h) h.L0sq).Kept M
  q1 : (quotE M (AE M h) (TAE M h) (zeroE h) float64One).Kept M
  q2 : (quotE M (AAE h) (TAAE h) (zeroE h) float64One).Kept M
  q3 : (quotE M (BE M h) (TBE M h) (zeroE h) h.L0sq).Kept M
  up : Monitor.small (C.a_hi.val * (margin M).val) (aUp M C) = false
  om1 : Monitor.small (C.mF.val * C.a_lo.val) (M.mul_rn C.mF C.a_lo) = false
  om2 : Monitor.small ((M.mul_rn C.mF C.a_lo).val / (margin M).val) (omega1 M C) = false
  omN : Monitor.small (C.N.val * (omega1 M C).val) (omegaN M C) = false
  sh1 : Monitor.small ((shiftMax M C).val * C.L0.val) (M.mul_rn (shiftMax M C) C.L0) = false
  sh2 : Monitor.small ((M.mul_rn (shiftMax M C) C.L0).val * (margin M).val) (shift M C) = false
  c : Monitor.small (C.c0.val * (M.add_rn float64One (lit M (1 / 10 ^ 15))).val) (cTest M C) = false
  d2 : (thd2E M C h.L0sq).Kept M

/-- The outputs for the entry: the constants of the tests, the four rows of `contributions`, the six numbers of
`class_functions`. -/
structure Out where
  (c a_up Omega1 L0sq : Float64Val)
  (row0 row1 row2 row3 : Float64Val)
  (th_lo th_up th_d2 vp_lo vp_up vp_d2 : Float64Val)

/-- Lines 98-235 for one entry. The requirements are the monitor and the tests of lines 224, 226 and 234. -/
noncomputable def tail_enclosures (M : ArithModel) {n : ℕ} (C : Cell n) : Prog Out := do
  let L0sq ← Lib.rel C.L0.IsFin (8 * u) (C.L0.val ^ 2)
  let cubeP ← Lib.rel (sOf M C.t_lo).IsFin (8 * u) ((sOf M C.t_lo).val ^ 3)
  let cubeB ← Lib.rel (sOf M C.t_lo).IsFin (8 * u) ((sOf M C.t_lo).val ^ 3)
  let Wf ← graded M C.fwd C.XW
  let gWf ← graded M C.fwd C.Xg
  let oWf ← graded M C.fwd C.Xo
  let gGf ← graded M C.fwd C.XG
  let Wb ← graded M C.bwd C.XW
  let gWb ← graded M C.bwd C.Xg
  let oWb ← graded M C.bwd C.Xo
  let gGb ← graded M C.bwd C.XG
  let gAll ← graded M C.conj C.Xg
  let h := heldOf M C L0sq cubeP cubeB Wf gWf oWf gGf Wb gWb oWb gGb gAll
  Prog.require (float64Zero.lt (cTest M C) ∧
    (cTest M C).le (M.mul_rn C.cw (M.add_rn float64One (lit M (1 / 10 ^ 15)))))
  Prog.require (Quiet M C h)
  Prog.require ((row0 M h).IsFin ∧ (row1 M h).IsFin ∧ (row2 M h).IsFin ∧ (row3 M h).IsFin)
  Prog.require (((quotE M (AE M h) (TAE M h) (zeroE h) float64One).ev M).le float64One ∧
    ((quotE M (AAE h) (TAAE h) (zeroE h) float64One).ev M).le float64One ∧
    ((quotE M (BE M h) (TBE M h) (zeroE h) h.L0sq).ev M).le float64One)
  let th_lo := weights.functions.real_lower M C.thp
  let th_up := weights.functions.real_upper M C.thp
  let th_d2 := (thd2E M C L0sq).ev M
  let vp_lo := weights.functions.real_lower M C.vpp
  let vp_up := weights.functions.real_upper M C.vpp
  Prog.require (th_lo.IsFin ∧ th_up.IsFin ∧ th_d2.IsFin ∧ vp_lo.IsFin ∧ vp_up.IsFin ∧ C.vpN.IsFin)
  pure { c := cTest M C, a_up := aUp M C, Omega1 := omega1 M C, L0sq := L0sq, row0 := row0 M h, row1 := row1 M h,
         row2 := row2 M h, row3 := row3 M h, th_lo := th_lo, th_up := th_up, th_d2 := th_d2, vp_lo := vp_lo,
         vp_up := vp_up, vp_d2 := C.vpN }

/-! ### The assumptions -/

/-- What the page assumes of the numbers of a cell. -/
structure Data (M : ArithModel) {n : ℕ} (C : Cell n) : Prop where
  -- the mesh starts at 0, ends at 1 and increases (test, line 82)
  t_lo : C.t_lo.IsFin ∧ 0 ≤ C.t_lo.val ∧ C.t_lo.val ≤ 1
  t_up : C.t_up.IsFin ∧ 0 ≤ C.t_up.val ∧ C.t_up.val ≤ 1
  -- `L0` (data check `defect/ranges.py:74-76`)
  L0 : C.L0.IsFin ∧ 10 ≤ C.L0.val ∧ C.L0.val ≤ 100
  -- `check_weight_functions` (test, line 101)
  c_mu : C.c_mu.IsFin ∧ 0 ≤ C.c_mu.val ∧ C.c_mu.val ≤ 1
  th2 : C.th2.IsFin ∧ 0 < C.th2.val
  t0 : C.t0.IsFin ∧ 0 < C.t0.val
  t1 : C.t1.IsFin ∧ 0 < C.t1.val
  t2 : C.t2.IsFin ∧ 0 < C.t2.val
  t3 : C.t3.IsFin ∧ 0 < C.t3.val
  t4 : C.t4.IsFin ∧ 0 < C.t4.val
  eta : C.eta.IsFin ∧ 0 < C.eta.val
  th1 : C.th1.IsFin ∧ 0 < C.th1.val
  rho : C.rho.IsFin ∧ 0 < C.rho.val
  ell : C.ell.IsFin ∧ 0 < C.ell.val
  DD : C.DD.IsFin ∧ 0 < C.DD.val
  -- the divisors are finite: `4 θ2` as the page assumes, the arrays by the overflow monitor. The six doubles
  -- `2 t0 … 2 t4`, `2 η` are assumed finite HERE and not on the page (step 1a of the page is not proved)
  d0 : (M.mul_rn float64Two C.t0).IsFin
  d1 : (M.mul_rn float64Two C.t1).IsFin
  d2 : (M.mul_rn float64Two C.t2).IsFin
  d3 : (M.mul_rn float64Two C.t3).IsFin
  d4 : (M.mul_rn float64Two C.t4).IsFin
  deta : (M.mul_rn float64Two C.eta).IsFin
  dell : (M.mul_rn float64Two C.ell).IsFin
  dth1 : (M.mul_rn (lit M 4) C.th1).IsFin
  dth2 : (M.mul_rn (lit M 4) C.th2).IsFin
  drho : (M.mul_rn (lit M 4) C.rho).IsFin
  -- contracts of the spline functions and of `support_indicator`
  eps_rad : NonNegOrInf C.eps.2
  mu_rad : NonNegOrInf C.mu.2
  eps_on : C.eps_on.IsFin ∧ (C.eps_on.val = 0 ∨ C.eps_on.val = 1)
  mu_on : C.mu_on.IsFin ∧ (C.mu_on.val = 0 ∨ C.mu_on.val = 1)
  G : C.G.IsFin → 0 ≤ C.G.val
  G' : C.G'.IsFin → 0 ≤ C.G'.val
  -- the potentials (test, lines 92-94)
  lam : C.lam.IsFin ∧ 0 ≤ C.lam.val
  omega_sup : C.omega_sup.IsFin ∧ 0 ≤ C.omega_sup.val
  P : C.P.IsFin ∧ 0 ≤ C.P.val
  g : C.g.IsFin ∧ 0 ≤ C.g.val
  V : C.V.IsFin ∧ 0 ≤ C.V.val
  XW : ∀ i, (C.XW i).IsFin ∧ 0 ≤ (C.XW i).val
  Xg : ∀ i, (C.Xg i).IsFin ∧ 0 ≤ (C.Xg i).val
  Xo : ∀ i, (C.Xo i).IsFin ∧ 0 ≤ (C.Xo i).val
  XG : ∀ i, (C.XG i).IsFin ∧ 0 ≤ (C.XG i).val
  -- at most 1200 harmonics (data check `checks/clauses.py:862`)
  harmonics : n ≤ 1200
  -- `conj` counts the harmonics that a listed one stands for (1 or 2). `fwd`, `bwd` are the factors of the classes
  -- (contract of `tail_classes`: 0, 1 or 2, at most `conj`)
  conj : ∀ i, Factor (C.conj i)
  fwd : ∀ i, Factor (C.fwd i) ∧ (C.fwd i).val ≤ (C.conj i).val
  bwd : ∀ i, Factor (C.bwd i) ∧ (C.bwd i).val ≤ (C.conj i).val
  N : C.N.IsFin ∧ 0 ≤ C.N.val
  -- test, line 116
  speeds : C.a_lo.IsFin ∧ C.a_hi.IsFin ∧ C.a_pot.IsFin ∧ 0 < C.a_lo.val ∧ C.a_lo.val ≤ C.a_pot.val ∧
    C.a_pot.val ≤ C.a_hi.val
  mF : C.mF.IsFin ∧ 1 ≤ C.mF.val
  -- the constant `c` of the weight functions is below 1 (`check_weight_functions`, test, line 101)
  cw : C.cw.IsFin ∧ 0 ≤ C.cw.val ∧ C.cw.val ≤ 1

/-- The numbers of one point of the cell: `s`, the weights `ε, μ`, the moduli `gε = |∇(sε)|`, `gμ = |∇(s²μ)|`,
`ω = |ω|`, `gω = |∇ω|`, the frame speed `U a = |U_±|` for the speed `a`, and for each listed harmonic `β` the moduli
`w = |W_β|`, `gw = |∇W_β|`, `ow = |ω_β|`, `gg = |∇ω_β|`. -/
structure Point (n : ℕ) where
  (s ε μ gε gμ ω gω : ℝ)
  (U : ℝ → ℝ)
  (w gw ow gg : Fin n → ℝ)

/-- What holds of a point of the cell: the contracts of the spline functions and the bounds of the potentials. -/
structure AtPoint {n : ℕ} (C : Cell n) (p : Point n) : Prop where
  s_lo : 1 - C.t_up.val ≤ p.s
  s_hi : p.s ≤ 1 - C.t_lo.val
  s_pos : 0 < p.s
  t_pos : p.s < 1
  ε0 : 0 ≤ p.ε
  μ0 : 0 ≤ p.μ
  ε_pair : C.eps.2.IsFin → |p.ε - (weights.functions.reMid C.eps.1).val|
    ≤ C.eps.2.val - (2 : ℝ) ^ (-45 : ℤ) * (|(weights.functions.reMid C.eps.1).val| + C.eps.2.val)
  μ_pair : C.mu.2.IsFin → |p.μ - (weights.functions.reMid C.mu.1).val|
    ≤ C.mu.2.val - (2 : ℝ) ^ (-45 : ℤ) * (|(weights.functions.reMid C.mu.1).val| + C.mu.2.val)
  ε_off : C.eps_on.val = 0 → p.ε = 0 ∧ p.gε = 0
  μ_off : C.mu_on.val = 0 → p.μ = 0 ∧ p.gμ = 0
  gε0 : 0 ≤ p.gε
  gμ0 : 0 ≤ p.gμ
  gε : C.G.IsFin → p.gε ≤ p.s ^ 2 * C.G.val / C.L0.val
  gμ : C.G'.IsFin → p.gμ ≤ p.s ^ 3 * C.G'.val / C.L0.val
  ω0 : 0 ≤ p.ω
  ω : p.ω ≤ p.s ^ 2 * C.omega_sup.val / C.L0.val
  gω0 : 0 ≤ p.gω
  gω_off : C.t_lo.val ≠ 0 → p.gω ≤ p.s ^ 3 * C.P.val / (C.L0.val ^ 2 * (1 - p.s))
  gω_first : C.t_lo.val = 0 → p.gω ≤ C.g.val
  w0 : ∀ i, 0 ≤ p.w i
  w : ∀ i, p.w i ≤ (1 - p.s) * p.s * (C.XW i).val
  gw0 : ∀ i, 0 ≤ p.gw i
  gw : ∀ i, p.gw i ≤ p.s ^ 2 * (C.Xg i).val / C.L0.val
  ow0 : ∀ i, 0 ≤ p.ow i
  ow : ∀ i, p.ow i ≤ p.s ^ 2 * (C.Xo i).val / C.L0.val
  gg0 : ∀ i, 0 ≤ p.gg i
  gg_off : C.t_lo.val ≠ 0 → ∀ i, p.gg i ≤ p.s ^ 3 * (C.XG i).val / (C.L0.val ^ 2 * (1 - p.s))
  gg_first : C.t_lo.val = 0 → ∑ i, (C.conj i).val * p.gg i ≤ C.g.val
  -- `|U|` changes by at most `r |a - a'|` and `s r ≤ L0`
  U0 : ∀ a, 0 ≤ p.U a
  U_lip : ∀ a a', p.s * p.U a ≤ p.s * p.U a' + C.L0.val * |a - a'|
  -- `V_±` holds for speeds up to `100 u a_pot` away from `a_pot` (contract of `_sub_cell_suprema`)
  U_V : ∀ a', |a' - C.a_pot.val| ≤ 100 * u * C.a_pot.val → p.s * p.U a' ≤ C.V.val

/-! ### The four functions of the page -/

section Exact
variable {n : ℕ} (C : Cell n) (p : Point n) (m a : ℝ)

/-- `Σ_β k(β) x_β`. -/
noncomputable def ksum (k : Fin n → Float64Val) (x : Fin n → ℝ) : ℝ := ∑ i, (k i).val * x i

/-- `Th°`. -/
noncomputable def exactTh : ℝ :=
  (if C.member then C.th1.val * C.eps_on.val else 0) + C.th2.val * C.eps_on.val * ksum C.fwd p.w / (p.s * C.DD.val)

/-- `A°`. -/
noncomputable def exactA : ℝ :=
  -(p.s * p.ε) * ksum C.fwd p.gw / (2 * C.t1.val) +
  (if C.member then
    C.N.val * (m * a) * (p.s * p.ε) - (p.s * p.ε * p.U a + p.gε) ^ 2 / (4 * C.th1.val)
      - (p.s * p.ε) ^ 2 * (p.s * C.DD.val) * ksum C.bwd p.w / (4 * C.th2.val)
      - 1 / 2 * p.ε * C.ell.val * p.gω
      - p.s * p.ε * (a + 1 / 2 * (1 + C.t0.val) * p.ω + 1 / 2 * C.t1.val * ksum C.bwd p.gw
          + 1 / 2 * C.t2.val * ksum C.bwd p.gg + 1 / 2 * C.t3.val * ksum C.bwd p.ow)
  else 0)

/-- `AA°`. -/
noncomputable def exactAA : ℝ :=
  -(p.s * p.ε) * ksum C.fwd p.ow / (2 * C.t3.val) - p.s ^ 2 * p.μ * ksum C.fwd p.w / (2 * C.t4.val) -
  (if C.member then p.s * p.ε * p.ω / (2 * C.t0.val) + C.rho.val * C.mu_on.val else 0)

/-- `B°`. -/
noncomputable def exactB (c' : ℝ) : ℝ :=
  C.L0.val ^ 2 / p.s ^ 2 *
  (-(p.s * p.ε) * ksum C.fwd p.gg / (2 * C.t2.val) - ksum C.conj p.gw * ksum C.fwd p.gw / (2 * C.eta.val) +
  (if C.member then
    (1 - c') * C.N.val * (m * a) * (p.s ^ 2 * p.μ) - p.s * p.ε * p.gω / (2 * (C.ell.val / p.s))
      - (p.s ^ 2 * p.μ * p.U a + p.gμ) ^ 2 / (4 * C.rho.val)
      - p.s ^ 2 * p.μ * (a + 1 / 2 * C.t4.val * ksum C.bwd p.w)
      - 1 / 2 * C.eta.val * (p.s ^ 2 * p.μ) ^ 2 - ksum C.conj p.gw ^ 2 / (2 * C.eta.val)
  else 0))
end Exact

/-! ### The proof -/

private lemma val_nonneg_of {x : Float64Val} (h : x.IsFin → 0 ≤ x.val) : 0 ≤ x.val := by
  cases x with
  | finite v hv => exact h trivial
  | posInf => exact le_rfl
  | negInf => exact le_rfl
  | nan => exact le_rfl

private lemma lit4 (M : ArithModel) : (lit M 4).IsFin ∧ (lit M 4).val = 4 := by
  have b : |(4 : ℝ)| ≤ omegaMax := by
    rw [abs_of_nonneg (by norm_num)]
    have h : (2 : ℝ) ^ (2 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (show (2 : ℤ) ≤ 1023 by norm_num)
    exact le_trans (show (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℤ) by norm_num) h
  obtain ⟨f, v⟩ := lit_val M b
  refine ⟨f, ?_⟩
  rw [v]
  refine rn_of_unbounded M ?_
  have e : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
  rw [e]; exact isFloat64Unbounded_zpow (by norm_num)

private lemma lit_half (M : ArithModel) : (lit M (1 / 2)).IsFin ∧ (lit M (1 / 2)).val = 1 / 2 := by
  have e : (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
  have b : |(1 : ℝ) / 2| ≤ omegaMax := by
    rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax
  obtain ⟨f, v⟩ := lit_val M b
  refine ⟨f, ?_⟩
  rw [v]
  refine rn_of_unbounded M ?_
  rw [e]; exact isFloat64Unbounded_zpow (by norm_num)

/-- A product by a power of 2 that is finite is exact. -/
private lemma gd_scale (M : ArithModel) {k t : Float64Val} {j : ℤ} (j0 : 0 ≤ j) (hk : k.IsFin)
    (kv : k.val = (2 : ℝ) ^ j) (t0 : 0 ≤ t.val) (f : (M.mul_rn k t).IsFin) :
    Gd M 0 (k.val * t.val) (.mul (.f k) (.f t)) := by
  have tf := (mul_rn_isFin_args M f).2
  have v : (M.mul_rn k t).val = k.val * t.val := by
    rw [mul_rn_val M f]
    refine rn_of_unbounded M ?_
    obtain ⟨m, e, hm, he, hv⟩ := isFloat64Unbounded_val tf
    refine ⟨m, e + j, hm, by omega, ?_⟩
    rw [kv, hv, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  refine ⟨mul_nonneg (by rw [kv]; positivity) t0, fun _ _ => ?_⟩
  change Within 0 _ (M.mul_rn k t).val
  rw [v]; exact Within.zero _

private lemma pow9 : (1 - u) ^ 9 ≤ 1 - 8 * u := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have a : (1 - u) ^ 9 * (1 + u) ^ 9 ≤ 1 := by
    rw [← mul_pow]
    refine pow_le_one₀ (mul_nonneg one_sub_u_nonneg (by linarith)) ?_
    have e : (1 - u) * (1 + u) = 1 - u * u := by ring
    have := mul_nonneg hu0 hu0
    linarith
  have b : 1 + 9 * u ≤ (1 + u) ^ 9 := by
    have := one_add_mul_le_pow (a := u) (by linarith) 9
    exact_mod_cast this
  have c := le_trans (mul_le_mul_of_nonneg_left b (q_pos 9).le) a
  have d : 1 ≤ (1 - 8 * u) * (1 + 9 * u) := by
    have e : (1 - 8 * u) * (1 + 9 * u) = 1 + u * (1 - 72 * u) := by ring
    have := mul_nonneg hu0 (show (0 : ℝ) ≤ 1 - 72 * u by linarith)
    linarith
  exact le_of_mul_le_mul_right (c.trans d) (show (0 : ℝ) < 1 + 9 * u by linarith)

private lemma sq_facts (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {q : Float64Val}
    (h : q ∈ Lib.rel C.L0.IsFin (8 * u) (C.L0.val ^ 2)) :
    q.IsFin ∧ |q.val - C.L0.val ^ 2| ≤ 8 * u * C.L0.val ^ 2 ∧ Gd M 9 (C.L0.val ^ 2) (.f q) ∧
      99 ≤ q.val := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have L10 := D.L0.2.1
  have L100 := D.L0.2.2
  have lo : 100 ≤ C.L0.val ^ 2 := by
    rw [sq]; exact le_trans (by norm_num) (mul_le_mul L10 L10 (by norm_num) (by linarith))
  have hi : C.L0.val ^ 2 ≤ 10000 := by
    rw [sq]; exact le_trans (mul_le_mul L100 L100 (by linarith) (by norm_num)) (by norm_num)
  have p : 0 ≤ C.L0.val ^ 2 := by linarith
  have big : |C.L0.val ^ 2| ≤ omegaMax / 2 := by
    rw [abs_of_nonneg p]
    have h2 : (2 : ℝ) ^ (20 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
    have h3 : (20000 : ℝ) ≤ (2 : ℝ) ^ (20 : ℤ) := by norm_num
    linarith
  obtain ⟨qf, qe⟩ := Prog.mem_any.1 h D.L0.1 (Or.inr (by
    rw [abs_of_nonneg p]
    exact (zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 0)).trans
      (by linarith))) big
  rw [abs_of_nonneg p] at qe
  have e := abs_le.1 qe
  have q99 : 99 ≤ q.val := by
    have : 8 * u * C.L0.val ^ 2 ≤ 1 := by
      have := mul_le_mul (show 8 * u ≤ 1 / 10000 by linarith) hi p (by norm_num : (0 : ℝ) ≤ 1 / 10000)
      linarith
    linarith [e.1]
  refine ⟨qf, qe, Gd.leaf p (fun _ => ⟨?_, ?_⟩), q99⟩
  · have := mul_le_mul_of_nonneg_right pow9 p
    linarith [e.1]
  · have h1 : q.val ≤ (1 + 8 * u) * C.L0.val ^ 2 := by linarith [e.2]
    have h2 := mul_le_mul h1 pow9 (q_pos 9).le (mul_nonneg (by linarith) p)
    have h3 : (1 + 8 * u) * (1 - 8 * u) ≤ 1 := by
      have e' : (1 + 8 * u) * (1 - 8 * u) = 1 - 64 * (u * u) := by ring
      have := mul_nonneg hu0 hu0
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 p
    linarith

private lemma cube_facts (M : ArithModel) {t cube : Float64Val} (ht : t.IsFin ∧ 0 ≤ t.val ∧ t.val ≤ 1)
    (h : cube ∈ Lib.rel (sOf M t).IsFin (8 * u) ((sOf M t).val ^ 3)) : Gd M 12 ((1 - t.val) ^ 3) (.f cube) := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  obtain ⟨sf, sw, s0, s1⟩ := sOf_facts M ht.1 ht.2.1 ht.2.2
  set a := sOf M t with ha
  set S := 1 - t.val with hS
  have S0 : 0 ≤ S := by rw [hS]; linarith [ht.2.2]
  have a3 : 0 ≤ a.val ^ 3 := pow_nonneg s0 3
  have normal : a.val ^ 3 = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |a.val ^ 3| := by
    rcases lt_or_eq_of_le ht.2.2 with c | c
    · have Slow : (2 : ℝ) ^ (-53 : ℤ) ≤ S := float_lt_one ht.1 c
      have alow : (2 : ℝ) ^ (-54 : ℤ) ≤ a.val := by
        have h1 := sw.1
        rw [pow_one] at h1
        have e : (2 : ℝ) ^ (-54 : ℤ) = (2 : ℝ) ^ (-53 : ℤ) / 2 := by
          rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; rfl
        have h2 : S / 2 ≤ (1 - u) * S := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - u by linarith) S0
          linarith
        rw [e]
        exact le_trans (div_le_div_of_nonneg_right Slow (by norm_num)) (h2.trans h1)
      refine Or.inr ?_
      rw [abs_of_nonneg a3]
      have h2 := pow_le_pow_left₀ (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-54 : ℤ)) alow 3
      refine le_trans ?_ h2
      rw [← zpow_natCast, ← zpow_mul]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · refine Or.inl ?_
      have h1 := sw.2
      rw [pow_one, show S = 0 by rw [hS, c]; ring] at h1
      have : a.val = 0 := le_antisymm (nonpos_of_mul_nonpos_left h1 one_sub_u_pos) s0
      rw [this]; ring
  have big : |a.val ^ 3| ≤ omegaMax / 2 := by
    rw [abs_of_nonneg a3]
    refine (pow_le_one₀ s0 s1).trans ?_
    linarith [two_le_omegaMax]
  obtain ⟨cf, ce⟩ := Prog.mem_any.1 h sf normal big
  rw [abs_of_nonneg a3] at ce
  have e := abs_le.1 ce
  refine Gd.leaf (pow_nonneg S0 3) (fun _ => ?_)
  have al : (1 - u) * S ≤ a.val := by simpa using sw.1
  have au : a.val * (1 - u) ≤ S := by simpa using sw.2
  have c0 : 0 ≤ cube.val := by
    have := mul_nonneg (show (0 : ℝ) ≤ 1 - 8 * u by linarith) a3
    linarith [e.1]
  have q12 : (1 - u) ^ 12 = (1 - u) ^ 9 * (1 - u) ^ 3 := by rw [← pow_add]
  constructor
  · rw [q12]
    have h1 := pow_le_pow_left₀ (mul_nonneg one_sub_u_nonneg S0) al 3
    rw [mul_pow] at h1
    have h2 := mul_le_mul pow9 h1 (mul_nonneg (q_pos 3).le (pow_nonneg S0 3)) (by linarith : (0 : ℝ) ≤ 1 - 8 * u)
    linarith [e.1]
  · rw [q12]
    have h1 := pow_le_pow_left₀ (mul_nonneg s0 one_sub_u_nonneg) au 3
    rw [mul_pow] at h1
    have h2 : cube.val ≤ (1 + 8 * u) * a.val ^ 3 := by linarith [e.2]
    have h3 : (1 + 8 * u) * (1 - u) ^ 9 ≤ 1 := by
      have h4 := mul_le_mul_of_nonneg_left pow9 (show (0 : ℝ) ≤ 1 + 8 * u by linarith)
      have e' : (1 + 8 * u) * (1 - 8 * u) = 1 - 64 * (u * u) := by ring
      have := mul_nonneg hu0 hu0
      linarith
    have h5 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (q_pos 9).le (q_pos 3).le)
    have e2 : (1 + 8 * u) * a.val ^ 3 * ((1 - u) ^ 9 * (1 - u) ^ 3)
        = ((1 + 8 * u) * (1 - u) ^ 9) * (a.val ^ 3 * (1 - u) ^ 3) := by ring
    rw [e2] at h5
    have h6 := mul_le_mul h3 h1 (mul_nonneg a3 (q_pos 3).le) zero_le_one
    linarith

/-- The reciprocals and quotients of the first ring and off it. -/
private noncomputable def Pq {n : ℕ} (C : Cell n) (x : ℝ) : ℝ :=
  open Classical in if C.t_lo.val = 0 then C.g.val * C.L0.val ^ 2 / ((1 - C.t_up.val) * (1 - C.t_up.val))
  else (1 - C.t_lo.val) * x * (1 / C.t_lo.val)
private noncomputable def Gq {n : ℕ} (C : Cell n) (x : ℝ) : ℝ :=
  open Classical in if C.t_lo.val = 0 then C.g.val
  else (1 - C.t_lo.val) ^ 3 * x * (1 / C.t_lo.val) / C.L0.val ^ 2

private lemma gd_scaled (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {h : Held} (R : Run M C h)
    (S2 : C.t_lo.val = 0 → 0 < 1 - C.t_up.val) {x : Float64Val} (x0 : 0 ≤ x.val) :
    Gd M 14 (Pq C x.val) (scaledF h x) := by
  obtain ⟨-, -, gq, q99⟩ := sq_facts M D R.sq
  have qf := (sq_facts M D R.sq).1
  have e1 : h.first = open Classical in decide (C.t_lo.val = 0) := by rw [R.held]; rfl
  have e2 : h.g = C.g := by rw [R.held]; rfl
  have e3 : h.s_up = sOf M C.t_lo := by rw [R.held]; rfl
  have e4 : h.s_lo = sOf M C.t_up := by rw [R.held]; rfl
  have e5 : h.inv = open Classical in if C.t_lo.val = 0 then float64Zero else invT M C.t_lo := by rw [R.held]; rfl
  obtain ⟨sf, sw, s0, s1⟩ := sOf_facts M D.t_lo.1 D.t_lo.2.1 D.t_lo.2.2
  obtain ⟨lf, lw, l0, l1⟩ := sOf_facts M D.t_up.1 D.t_up.2.1 D.t_up.2.2
  have S10 : 0 ≤ 1 - C.t_lo.val := by linarith [D.t_lo.2.2]
  have S20 : 0 ≤ 1 - C.t_up.val := by linarith [D.t_up.2.2]
  by_cases c : C.t_lo.val = 0
  · have S2p := S2 c
    have ee : scaledF h x = .div (.mul (.f C.g) (.f h.L0sq)) (.mul (.f (sOf M C.t_up)) (.f (sOf M C.t_up))) := by
      unfold scaledF scaledE
      rw [e1, e2, e4, if_pos (by simpa using c)]
    have vv : Pq C x.val = C.g.val * C.L0.val ^ 2 / ((1 - C.t_up.val) * (1 - C.t_up.val)) := by
      unfold Pq; rw [if_pos c]
    rw [ee, vv]
    have gl : Gd M 1 (1 - C.t_up.val) (.f (sOf M C.t_up)) := Gd.leaf S20 fun _ => lw
    have num := (Gd.exact (M := M) (x := C.g) D.g.2).mul gq
    have den := gl.mul gl
    have m := mul_le_one_fin M lf l0 l1 lf l0
    exact (num.div den (mul_pos S2p S2p) m.1).mono (by norm_num)
  · have t0 : 0 < C.t_lo.val := lt_of_le_of_ne D.t_lo.2.1 (Ne.symm c)
    have ee : scaledF h x = .mul (.mul (.f (sOf M C.t_lo)) (.f x)) (.f (invT M C.t_lo)) := by
      unfold scaledF scaledE
      rw [e1, e3, e5, if_neg (by simpa using c), if_neg c]
    have vv : Pq C x.val = (1 - C.t_lo.val) * x.val * (1 / C.t_lo.val) := by unfold Pq; rw [if_neg c]
    rw [ee, vv]
    have gs : Gd M 1 (1 - C.t_lo.val) (.f (sOf M C.t_lo)) := Gd.leaf S10 fun _ => sw
    have gi : Gd M 1 (1 / C.t_lo.val) (.f (invT M C.t_lo)) :=
      Gd.leaf (one_div_nonneg.2 t0.le) fun f => invT_within M D.t_lo.1 t0 D.t_lo.2.2 f
    exact ((gs.mul (Gd.exact (x := x) x0)).mul gi).mono (by norm_num)

private lemma gd_grad (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {h : Held} (R : Run M C h)
    {cube x : Float64Val} (hc : cube ∈ Lib.rel (sOf M C.t_lo).IsFin (8 * u) ((sOf M C.t_lo).val ^ 3))
    (x0 : 0 ≤ x.val) : Gd M 25 (Gq C x.val) (gradF h cube x) := by
  obtain ⟨qf, -, gq, q99⟩ := sq_facts M D R.sq
  have e1 : h.first = open Classical in decide (C.t_lo.val = 0) := by rw [R.held]; rfl
  have e2 : h.g = C.g := by rw [R.held]; rfl
  have e5 : h.inv = open Classical in if C.t_lo.val = 0 then float64Zero else invT M C.t_lo := by rw [R.held]; rfl
  have L2 : 0 < C.L0.val ^ 2 := pow_pos (lt_of_lt_of_le (by norm_num) D.L0.2.1) 2
  by_cases c : C.t_lo.val = 0
  · have ee : gradF h cube x = .f C.g := by
      unfold gradF; rw [e1, e2, if_pos (by simpa using c)]
    have vv : Gq C x.val = C.g.val := by unfold Gq; rw [if_pos c]
    rw [ee, vv]
    exact (Gd.exact D.g.2).mono (by norm_num)
  · have t0 : 0 < C.t_lo.val := lt_of_le_of_ne D.t_lo.2.1 (Ne.symm c)
    have ee : gradF h cube x = .div (.mul (.mul (.f cube) (.f x)) (.f (invT M C.t_lo))) (.f h.L0sq) := by
      unfold gradF gradientE
      rw [e1, e5, if_neg (by simpa using c), if_neg c]
    have vv : Gq C x.val = (1 - C.t_lo.val) ^ 3 * x.val * (1 / C.t_lo.val) / C.L0.val ^ 2 := by
      unfold Gq; rw [if_neg c]
    rw [ee, vv]
    have gc := cube_facts M D.t_lo hc
    have gi : Gd M 1 (1 / C.t_lo.val) (.f (invT M C.t_lo)) :=
      Gd.leaf (one_div_nonneg.2 t0.le) fun f => invT_within M D.t_lo.1 t0 D.t_lo.2.2 f
    exact (((gc.mul (Gd.exact (x := x) x0)).mul gi).div gq L2 qf).mono (by norm_num)

/-- A graded sum of the run: not negative, and at least the exact one if it is finite. -/
private lemma graded_facts (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {k x : Fin n → Float64Val}
    (hk : ∀ i, Factor (k i)) (hx : ∀ i, (x i).IsFin ∧ 0 ≤ (x i).val) {v : Float64Val} (hv : v ∈ graded M k x) :
    0 ≤ v.val ∧ (v.IsFin → ∑ i, (k i).val * (x i).val ≤ v.val) := by
  have le := fun f => graded_ge M D.harmonics hk hx hv f
  refine ⟨val_nonneg_of fun f => le_trans ?_ (le f), le⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (factor_float (hk i) (hx i).1).2 (hx i).2

/-- `Σ k y ≤ c Σ k x` if `y ≤ c x`, and then `≤ c v`. -/
private lemma ksum_le {n : ℕ} {k x : Fin n → Float64Val} {y : Fin n → ℝ} {c v : ℝ} (k0 : ∀ i, 0 ≤ (k i).val)
    (h : ∀ i, y i ≤ c * (x i).val) (c0 : 0 ≤ c) (hv : ∑ i, (k i).val * (x i).val ≤ v) : ksum k y ≤ c * v := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv c0)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_left (h i) (k0 i)
  linarith

private lemma ksum_nonneg {n : ℕ} {k : Fin n → Float64Val} {y : Fin n → ℝ} (k0 : ∀ i, 0 ≤ (k i).val)
    (y0 : ∀ i, 0 ≤ y i) : 0 ≤ ksum k y := Finset.sum_nonneg fun i _ => mul_nonneg (k0 i) (y0 i)

private lemma factor_nonneg {k : Float64Val} (h : Factor k) : 0 ≤ k.val := by
  rcases h.2 with c | c | c <;> rw [c] <;> norm_num

/-- The upper number times the support, line 174. -/
private lemma up_bound (M : ArithModel) {pr : _root_.MidRad .real} {on : Float64Val} {v : ℝ}
    (rad : NonNegOrInf pr.2)
    (res : pr.2.IsFin → |v - (weights.functions.reMid pr.1).val|
      ≤ pr.2.val - (2 : ℝ) ^ (-45 : ℤ) * (|(weights.functions.reMid pr.1).val| + pr.2.val))
    (hon : on.IsFin ∧ (on.val = 0 ∨ on.val = 1)) (v0 : 0 ≤ v) (off : on.val = 0 → v = 0)
    (f : (M.mul_rn (weights.functions.real_upper M pr) on).IsFin) :
    v ≤ (M.mul_rn (weights.functions.real_upper M pr) on).val := by
  have uf := (mul_rn_isFin_args M f).1
  obtain ⟨-, -, up, -, -⟩ := weights.functions.real_upper.contract M pr v rad res uf
  have vle : v ≤ (weights.functions.real_upper M pr).val := by
    refine le_trans ?_ up
    have : 0 ≤ 240 * u * (‖pr.1.val‖ + pr.2.val) := by
      have r0 : 0 ≤ pr.2.val := val_nonneg_of rad.2
      exact mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (add_nonneg (norm_nonneg _) r0)
    linarith
  rw [mul_rn_val M f]
  rcases hon.2 with c | c
  · rw [c, mul_zero, rn_zero, off c]
  · rw [c, mul_one, rn_of_unbounded M (isFloat64Unbounded_val uf)]; exact vle

/-- The lower number cut off at 0, line 175. -/
private lemma lo_bound (M : ArithModel) {pr : _root_.MidRad .real} {v : ℝ} (rad : NonNegOrInf pr.2)
    (res : pr.2.IsFin → |v - (weights.functions.reMid pr.1).val|
      ≤ pr.2.val - (2 : ℝ) ^ (-45 : ℤ) * (|(weights.functions.reMid pr.1).val| + pr.2.val))
    (v0 : 0 ≤ v) : 0 ≤ (max0 (weights.functions.real_lower M pr)).val ∧
      (max0 (weights.functions.real_lower M pr)).val ≤ v := by
  obtain ⟨-, h⟩ := weights.functions.real_lower.contract M pr v rad res
  unfold max0
  split_ifs with c
  · exact ⟨le_rfl, v0⟩
  · cases e : weights.functions.real_lower M pr with
    | finite x hx =>
      have fin : (weights.functions.real_lower M pr).IsFin := by rw [e]; trivial
      obtain ⟨-, -, le, -, -⟩ := h fin
      rw [e] at le c
      have x0 : 0 ≤ x := not_lt.1 c
      have r0 : 0 ≤ pr.2.val := val_nonneg_of rad.2
      have : 0 ≤ 250 * u * (‖pr.1.val‖ + pr.2.val) :=
        mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (add_nonneg (norm_nonneg _) r0)
      exact ⟨x0, le_trans le (by linarith)⟩
    | posInf => exact ⟨le_rfl, v0⟩
    | negInf => exact ⟨le_rfl, v0⟩
    | nan => exact ⟨le_rfl, v0⟩

/-- `ε⁺`, `G` times the support, and `μ` likewise: what a point of the cell gives. -/
private lemma grad_bound (M : ArithModel) {G on : Float64Val} {v k L : ℝ} (G0 : G.IsFin → 0 ≤ G.val)
    (hon : on.IsFin ∧ (on.val = 0 ∨ on.val = 1)) (off : on.val = 0 → v = 0) (bound : G.IsFin → v ≤ k * G.val / L)
    (f : (M.mul_rn G on).IsFin) : v ≤ k * (M.mul_rn G on).val / L := by
  have gf := (mul_rn_isFin_args M f).1
  rw [mul_rn_val M f]
  rcases hon.2 with c | c
  · rw [c, mul_zero, rn_zero, off c, mul_zero, zero_div]
  · rw [c, mul_one, rn_of_unbounded M (isFloat64Unbounded_val gf)]; exact bound gf

private lemma mul_nonneg_val (M : ArithModel) {a b : Float64Val} (a0 : a.IsFin → 0 ≤ a.val) (b0 : 0 ≤ b.val) :
    0 ≤ (M.mul_rn a b).val := by
  refine val_nonneg_of fun f => ?_
  rw [mul_rn_val M f]
  exact rn_nonneg M (mul_nonneg (a0 (mul_rn_isFin_args M f).1) b0)

private lemma upper_nonneg_fin (M : ArithModel) {pr : _root_.MidRad .real} (rad : NonNegOrInf pr.2) {v : ℝ}
    (res : pr.2.IsFin → |v - (weights.functions.reMid pr.1).val|
      ≤ pr.2.val - (2 : ℝ) ^ (-45 : ℤ) * (|(weights.functions.reMid pr.1).val| + pr.2.val)) (v0 : 0 ≤ v)
    (f : (weights.functions.real_upper M pr).IsFin) : 0 ≤ (weights.functions.real_upper M pr).val := by
  obtain ⟨-, -, up, -, -⟩ := weights.functions.real_upper.contract M pr v rad res f
  refine le_trans (le_trans v0 ?_) up
  have r0 : 0 ≤ pr.2.val := val_nonneg_of rad.2
  have : 0 ≤ 240 * u * (‖pr.1.val‖ + pr.2.val) :=
    mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (add_nonneg (norm_nonneg _) r0)
  linarith

/-! ### Scalars of lines 105, 113, 114, 148 -/

private lemma one15 (M : ArithModel) : 1 + 10 * u ≤ (M.add_rn float64One (lit M (1 / 10 ^ 15))).val ∧
    (M.add_rn float64One (lit M (1 / 10 ^ 15))).IsFin ∧ (M.add_rn float64One (lit M (1 / 10 ^ 15))).val ≤ 2 := by
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  obtain ⟨lf, llo, lhi⟩ := lit_near M (x := 1 / 10 ^ 15)
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ -60 by norm_num)) (by norm_num))
    (by norm_num)
  set l := lit M (1 / 10 ^ 15) with hl
  have l0 : 0 ≤ l.val := le_trans (mul_nonneg one_sub_u_nonneg (by norm_num)) llo
  have y1 : (1 : ℝ) ≤ 1 + l.val := by linarith
  have y2 : 1 + l.val ≤ 2 := by
    have : (1 + u) * (1 / 10 ^ 15 : ℝ) ≤ 1 := by rw [hu]; norm_num
    linarith
  have e : M.add_rn float64One l = roundRNVal M.rn M.rn_mem (1 + l.val) := by
    rw [add_rn_finite M (a := float64One) trivial lf, val_float64One]
  have r1 : (1 : ℝ) ≤ M.rn (1 + l.val) := le_rn_of_le M isFloat64Unbounded_one y1
  have r2 : M.rn (1 + l.val) ≤ 2 := by
    have two : IsFloat64Unbounded (2 : ℝ) := by
      have h := isFloat64Unbounded_zpow (e := 1) (by norm_num)
      simpa using h
    exact rn_le_of_le M two y2
  have f : (M.add_rn float64One l).IsFin := by
    rw [e, roundRNVal_isFin_iff, abs_of_nonneg (by linarith)]
    exact r2.trans two_le_omegaMax
  have v : (M.add_rn float64One l).val = M.rn (1 + l.val) := by
    rw [e] at f ⊢; exact roundRNVal_val M f
  refine ⟨?_, f, by rw [v]; exact r2⟩
  rw [v]
  have low : 1 + 8 * u < M.rn (1 + l.val) := by
    have err := rn_rel_err M (x := 1 + l.val) (Or.inr (by
      rw [abs_of_nonneg (by linarith)]
      exact (zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 0)).trans y1))
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + l.val)] at err
    have h := (abs_le.1 err).1
    have h2 : 1 + 8 * u < (1 - u) * (1 + (1 - u) * (1 / 10 ^ 15)) := by rw [hu]; norm_num
    have h3 := mul_le_mul_of_nonneg_left (show 1 + (1 - u) * (1 / 10 ^ 15) ≤ 1 + l.val by linarith) one_sub_u_nonneg
    linarith
  obtain ⟨m, k, hm, _, hv⟩ := M.rn_mem (1 + l.val)
  have p : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hk : -52 ≤ k := by
    by_contra hc
    have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ 53 - 1 := by
      have : m ≤ (2 : ℤ) ^ 53 - 1 := (le_abs_self m).trans hm
      exact_mod_cast this
    have h3 : (m : ℝ) * (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ 53 - 1) * (2 : ℝ) ^ (-53 : ℤ) :=
      mul_le_mul h2 h1 p.le (by norm_num)
    have h4 : ((2 : ℝ) ^ 53 - 1) * (2 : ℝ) ^ (-53 : ℤ) < 1 := by norm_num
    linarith
  have n : ((k + 52).toNat : ℤ) = k + 52 := Int.toNat_of_nonneg (by omega)
  have split : (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 52).toNat * (2 : ℝ) ^ (-52 : ℤ) := by
    rw [← zpow_natCast, n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  have vK : M.rn (1 + l.val) = ((m * 2 ^ (k + 52).toNat : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
    rw [hv, split]; push_cast; ring
  set K := m * 2 ^ (k + 52).toNat with hK
  have w : (2 : ℝ) ^ (-52 : ℤ) = 2 * u := by rw [hu]; norm_num
  have one : (1 : ℝ) = (((2 : ℤ) ^ 52 : ℤ) : ℝ) * (2 * u) := by rw [hu]; norm_num
  rw [vK, w] at low ⊢
  have u0 : 0 < 2 * u := by have := u_pos; linarith
  have h1 : ((((2 : ℤ) ^ 52 + 4 : ℤ)) : ℝ) * (2 * u) < (K : ℝ) * (2 * u) := by
    have e1 : ((((2 : ℤ) ^ 52 + 4 : ℤ)) : ℝ) * (2 * u) = 1 + 8 * u := by
      rw [Int.cast_add, add_mul, ← one]; push_cast; ring
    linarith
  have h2 : (2 : ℤ) ^ 52 + 4 < K := by exact_mod_cast lt_of_mul_lt_mul_right h1 u0.le
  have h3 : (2 : ℤ) ^ 52 + 5 ≤ K := by omega
  have h4 : ((((2 : ℤ) ^ 52 + 5 : ℤ)) : ℝ) * (2 * u) ≤ (K : ℝ) * (2 * u) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h3) u0.le
  have e2 : ((((2 : ℤ) ^ 52 + 5 : ℤ)) : ℝ) * (2 * u) = 1 + 10 * u := by
    rw [Int.cast_add, add_mul, ← one]; push_cast; ring
  linarith

private lemma c_bound (M : ArithModel) {n : ℕ} {C : Cell n} (qc : Monitor.small
      (C.c0.val * (M.add_rn float64One (lit M (1 / 10 ^ 15))).val) (cTest M C) = false)
    (cform : ℝ) (cf : 0 ≤ cform) (lo : (1 - u) * cform ≤ C.c0.val) (f : (cTest M C).IsFin) :
    (1 + 7 * u) * cform ≤ (cTest M C).val := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  obtain ⟨flo, ff, -⟩ := one15 M
  have c00 : 0 ≤ C.c0.val := le_trans (mul_nonneg one_sub_u_nonneg cf) lo
  have h := abs_le.1 (mul_quiet M f qc)
  have f0 : 0 ≤ (M.add_rn float64One (lit M (1 / 10 ^ 15))).val := le_trans (by linarith) flo
  rw [abs_of_nonneg (mul_nonneg c00 f0)] at h
  change (1 + 7 * u) * cform ≤ (M.mul_rn C.c0 (M.add_rn float64One (lit M (1 / 10 ^ 15)))).val
  have h1 := mul_le_mul lo flo (by linarith) c00
  have h2 := mul_le_mul_of_nonneg_right h1 one_sub_u_nonneg
  have h3 : 1 + 7 * u ≤ (1 - u) * (1 + 10 * u) * (1 - u) := by
    have e : (1 - u) * (1 + 10 * u) * (1 - u) = 1 + 8 * u - u * u * (19 - 10 * u) := by ring
    have h4 : u * (19 - 10 * u) ≤ 1 := by
      have := mul_le_mul hu (show 19 - 10 * u ≤ 19 by linarith) (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 100000000)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hu0
    linarith
  have h6 := mul_le_mul_of_nonneg_right h3 cf
  linarith [h.1]

private lemma aup_bound (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C)
    (q : Monitor.small (C.a_hi.val * (margin M).val) (aUp M C) = false) (f : (aUp M C).IsFin) :
    (1 + 90000 * u) * C.a_hi.val ≤ (aUp M C).val := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  obtain ⟨-, -, -, l1, l2, l3⟩ := D.speeds
  have ah : 0 ≤ C.a_hi.val := by linarith
  have mlo := (margin_facts M).2.1
  have m0 : 0 ≤ (margin M).val := le_trans (by linarith) mlo
  have h := abs_le.1 (mul_quiet M f q)
  rw [abs_of_nonneg (mul_nonneg ah m0)] at h
  change _ ≤ (M.mul_rn C.a_hi (margin M)).val
  have h1 := mul_le_mul_of_nonneg_left mlo ah
  have h2 := mul_le_mul_of_nonneg_right h1 one_sub_u_nonneg
  have h3 : 1 + 90000 * u ≤ (1 + 90060 * u) * (1 - u) := by
    have e : (1 + 90060 * u) * (1 - u) = 1 + 90059 * u - 90060 * (u * u) := by ring
    have := mul_le_mul_of_nonneg_left hu hu0
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 ah
  linarith [h.1]

private lemma omega_bound (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C)
    (q1 : Monitor.small (C.mF.val * C.a_lo.val) (M.mul_rn C.mF C.a_lo) = false)
    (q2 : Monitor.small ((M.mul_rn C.mF C.a_lo).val / (margin M).val) (omega1 M C) = false)
    (f : (omega1 M C).IsFin) :
    0 ≤ (omega1 M C).val ∧ (omega1 M C).val ≤ (1 - 90000 * u) * (C.mF.val * C.a_lo.val) := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  obtain ⟨-, -, -, l1, -, -⟩ := D.speeds
  have mlo := (margin_facts M).2.1
  have mf := (margin_facts M).1
  have m0 : 0 < (margin M).val := lt_of_lt_of_le (by linarith) mlo
  have nf : (M.mul_rn C.mF C.a_lo).IsFin := div_rn_isFin_left M (b := margin M) f
  have P0 : 0 ≤ C.mF.val * C.a_lo.val := mul_nonneg (le_trans zero_le_one D.mF.2) l1.le
  have h1 := abs_le.1 (mul_quiet M nf q1)
  rw [abs_of_nonneg P0] at h1
  have n0 : 0 ≤ (M.mul_rn C.mF C.a_lo).val := by
    have := mul_nonneg one_sub_u_nonneg P0
    linarith [h1.1]
  have h2 := abs_le.1 (div_quiet M mf f q2)
  rw [abs_of_nonneg (div_nonneg n0 m0.le)] at h2
  change 0 ≤ (M.div_rn (M.mul_rn C.mF C.a_lo) (margin M)).val ∧
    (M.div_rn (M.mul_rn C.mF C.a_lo) (margin M)).val ≤ _
  set nv := (M.mul_rn C.mF C.a_lo).val
  set mv := (margin M).val
  set P := C.mF.val * C.a_lo.val
  have qd0 : 0 ≤ nv / mv := div_nonneg n0 m0.le
  refine ⟨?_, ?_⟩
  · have := mul_nonneg one_sub_u_nonneg qd0
    linarith [h2.1]
  have a1 : nv / mv ≤ (1 + u) * P / (1 + 90060 * u) :=
    div_le_div₀ (mul_nonneg (by linarith) P0) (by linarith [h1.2]) (by linarith) mlo
  have a2 : (M.div_rn (M.mul_rn C.mF C.a_lo) (margin M)).val ≤ (1 + u) * (nv / mv) := by linarith [h2.2]
  refine a2.trans ((mul_le_mul_of_nonneg_left a1 (by linarith)).trans ?_)
  have e : (1 + u) * ((1 + u) * P / (1 + 90060 * u)) = (1 + u) * (1 + u) / (1 + 90060 * u) * P := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ P0
  rw [div_le_iff₀ (by linarith)]
  have uu := mul_le_mul_of_nonneg_left hu hu0
  have e2 : (1 - 90000 * u) * (1 + 90060 * u) = 1 + 60 * u - 8105400000 * (u * u) := by ring
  have e3 : (1 + u) * (1 + u) = 1 + 2 * u + u * u := by ring
  have h5 : 8105400001 * u ≤ 58 := by
    have := u_le
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hu0
  linarith

private lemma omegaN_bound (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C)
    (q1 : Monitor.small (C.mF.val * C.a_lo.val) (M.mul_rn C.mF C.a_lo) = false)
    (q2 : Monitor.small ((M.mul_rn C.mF C.a_lo).val / (margin M).val) (omega1 M C) = false)
    (qN : Monitor.small (C.N.val * (omega1 M C).val) (omegaN M C) = false) (f : (omegaN M C).IsFin)
    (a : ℝ) (ha : (1 - 4 * u) * C.a_lo.val ≤ a) :
    0 ≤ (omegaN M C).val ∧ (omegaN M C).val ≤ C.N.val * (C.mF.val * a) := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  obtain ⟨-, -, -, l1, -, -⟩ := D.speeds
  have of : (omega1 M C).IsFin := (mul_rn_isFin_args M (a := C.N) f).2
  obtain ⟨o0, oh⟩ := omega_bound M D q1 q2 of
  have P0 : 0 ≤ C.N.val * (omega1 M C).val := mul_nonneg D.N.2 o0
  have h := abs_le.1 (mul_quiet M f qN)
  rw [abs_of_nonneg P0] at h
  change 0 ≤ (M.mul_rn C.N (omega1 M C)).val ∧ (M.mul_rn C.N (omega1 M C)).val ≤ _
  refine ⟨?_, ?_⟩
  · have := mul_nonneg one_sub_u_nonneg P0
    linarith [h.1]
  have mF0 : 0 ≤ C.mF.val := le_trans zero_le_one D.mF.2
  have h1 : (omega1 M C).val * (1 + u) ≤ C.mF.val * a := by
    have h2 := mul_le_mul_of_nonneg_right oh (show (0 : ℝ) ≤ 1 + u by linarith)
    have h3 : (1 - 90000 * u) * (1 + u) ≤ 1 - 4 * u := by
      have e : (1 - 90000 * u) * (1 + u) = 1 - 89999 * u - 90000 * (u * u) := by ring
      have := mul_nonneg hu0 hu0
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg mF0 l1.le)
    have h5 := mul_le_mul_of_nonneg_left ha mF0
    linarith
  have h6 := mul_le_mul_of_nonneg_left h1 D.N.2
  have h7 : (M.mul_rn C.N (omega1 M C)).val ≤ (1 + u) * (C.N.val * (omega1 M C).val) := by linarith [h.2]
  linarith

/-- Lines 148-149: `frame / (1-u)` bounds `s |U|` for all the speeds. -/
private lemma frame_bound (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C)
    (q1 : Monitor.small ((shiftMax M C).val * C.L0.val) (M.mul_rn (shiftMax M C) C.L0) = false)
    (q2 : Monitor.small ((M.mul_rn (shiftMax M C) C.L0).val * (margin M).val) (shift M C) = false)
    (f : (frameOf M C).IsFin) : 0 ≤ (frameOf M C).val ∧ ∀ p : Point n, AtPoint C p → ∀ a : ℝ,
      (1 - 4 * u) * C.a_lo.val ≤ a → a ≤ (1 + 4 * u) * C.a_hi.val →
      p.s * p.U a ≤ (frameOf M C).val / (1 - u) := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  obtain ⟨alf, ahf, apf, l1, l2, l3⟩ := D.speeds
  have ft := add_rn_isFin_args M (a := C.V) f
  have sf : (shift M C).IsFin := ft.2
  have pf : (M.mul_rn (shiftMax M C) C.L0).IsFin := (mul_rn_isFin_args M (b := margin M) sf).1
  have xf : (shiftMax M C).IsFin := (mul_rn_isFin_args M (b := C.L0) pf).1
  set H := C.a_hi.val with hH
  set P := C.a_pot.val with hP
  set A := C.a_lo.val with hA
  set Dm := max (H - P) (P - A) with hDm
  have D0 : 0 ≤ Dm := le_trans (by linarith : (0 : ℝ) ≤ H - P) (le_max_left _ _)
  have subf : ∀ (x y : Float64Val), x.IsFin → y.IsFin → 0 ≤ y.val → y.val ≤ x.val →
      (M.sub_rn x y).IsFin ∧ (1 - u) * (x.val - y.val) ≤ (M.sub_rn x y).val ∧ 0 ≤ (M.sub_rn x y).val := by
    intro x y hx hy y0 yx
    have e := sub_rn_finite M hx hy
    have d0 : 0 ≤ x.val - y.val := by linarith
    have le : M.rn (x.val - y.val) ≤ x.val := rn_le_of_le M (isFloat64Unbounded_val hx) (by linarith)
    have ge := rn_nonneg M d0
    have fn : (M.sub_rn x y).IsFin := by
      rw [e, roundRNVal_isFin_iff, abs_of_nonneg ge]
      exact le.trans ((le_abs_self _).trans (abs_val_le_omegaMax hx))
    have v : (M.sub_rn x y).val = M.rn (x.val - y.val) := by
      rw [e] at fn ⊢; exact roundRNVal_val M fn
    have err := abs_le.1 (sub_rn_rel_err M fn)
    rw [abs_of_nonneg d0] at err
    exact ⟨fn, by linarith [err.1], by rw [v]; exact ge⟩
  have s1 := subf C.a_hi C.a_pot ahf apf (by linarith) l3
  have s2 := subf C.a_pot C.a_lo apf alf l1.le l2
  have mx : (1 - u) * Dm ≤ (shiftMax M C).val := by
    have key : (M.sub_rn C.a_hi C.a_pot).val ≤ (shiftMax M C).val ∧
        (M.sub_rn C.a_pot C.a_lo).val ≤ (shiftMax M C).val := by
      obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin s1.1
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin s2.1
      unfold shiftMax pyMax
      split_ifs with c
      · rw [ex, ey] at c
        have c' : x < y := c
        rw [ex, ey]; exact ⟨c'.le, le_rfl⟩
      · rw [ex, ey] at c
        have c' : ¬ x < y := c
        rw [ex, ey]; exact ⟨le_rfl, not_lt.1 c'⟩
    rcases le_total (H - P) (P - A) with c | c
    · rw [hDm, max_eq_right c]; exact s2.2.1.trans key.2
    · rw [hDm, max_eq_left c]; exact s1.2.1.trans key.1
  have mx0 : 0 ≤ (shiftMax M C).val := le_trans (mul_nonneg one_sub_u_nonneg D0) mx
  have L0p : 0 ≤ C.L0.val := le_trans (by norm_num) D.L0.2.1
  have e1 := abs_le.1 (mul_quiet M pf q1)
  rw [abs_of_nonneg (mul_nonneg mx0 L0p)] at e1
  have p0 : 0 ≤ (M.mul_rn (shiftMax M C) C.L0).val := by
    have := mul_nonneg one_sub_u_nonneg (mul_nonneg mx0 L0p)
    linarith [e1.1]
  have mlo := (margin_facts M).2.1
  have m0 : 0 ≤ (margin M).val := le_trans (by linarith) mlo
  have e2 := abs_le.1 (mul_quiet M sf q2)
  rw [abs_of_nonneg (mul_nonneg p0 m0)] at e2
  have sh : (1 + 90000 * u) * (Dm * C.L0.val) ≤ (shift M C).val := by
    have a1 : (1 - u) * Dm * C.L0.val * (1 - u) ≤ (M.mul_rn (shiftMax M C) C.L0).val := by
      have h1 := mul_le_mul_of_nonneg_right mx L0p
      have h2 := mul_le_mul_of_nonneg_right h1 one_sub_u_nonneg
      linarith [e1.1]
    have q0 : 0 ≤ (1 - u) * Dm * C.L0.val * (1 - u) :=
      mul_nonneg (mul_nonneg (mul_nonneg one_sub_u_nonneg D0) L0p) one_sub_u_nonneg
    have a2 := mul_le_mul a1 mlo (by linarith) p0
    have a3 := mul_le_mul_of_nonneg_right a2 one_sub_u_nonneg
    have a4 : (M.mul_rn (shiftMax M C) C.L0).val * (margin M).val * (1 - u) ≤ (shift M C).val := by
      change _ ≤ (M.mul_rn (M.mul_rn (shiftMax M C) C.L0) (margin M)).val
      have h9 := e2.1
      change -(u * ((M.mul_rn (shiftMax M C) C.L0).val * (margin M).val)) ≤
        (M.mul_rn (M.mul_rn (shiftMax M C) C.L0) (margin M)).val
          - (M.mul_rn (shiftMax M C) C.L0).val * (margin M).val at h9
      linarith
    have a5 : 1 + 90000 * u ≤ (1 - u) * (1 - u) * (1 + 90060 * u) * (1 - u) := by
      have h3 : 1 - 3 * u ≤ (1 - u) ^ 3 := by simpa using q_bernoulli 3
      have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 1 + 90060 * u by linarith)
      have e : (1 - u) * (1 - u) * (1 + 90060 * u) * (1 - u) = (1 - u) ^ 3 * (1 + 90060 * u) := by ring
      have e' : (1 - 3 * u) * (1 + 90060 * u) = 1 + 90057 * u - 270180 * (u * u) := by ring
      have := mul_le_mul_of_nonneg_left hu hu0
      linarith
    have a6 := mul_le_mul_of_nonneg_right a5 (mul_nonneg D0 L0p)
    linarith
  have sh0 : 0 ≤ (shift M C).val := le_trans (mul_nonneg (by linarith) (mul_nonneg D0 L0p)) sh
  have V0 := D.V.2
  have fe := abs_le.1 (add_rn_rel_err M f)
  rw [abs_of_nonneg (add_nonneg V0 sh0)] at fe
  have flo : (1 - u) * (C.V.val + (shift M C).val) ≤ (frameOf M C).val := by
    change _ ≤ (M.add_rn C.V (shift M C)).val
    linarith [fe.1]
  have f0 : 0 ≤ (frameOf M C).val := le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg V0 sh0)) flo
  refine ⟨f0, fun p hp a a1 a2 => ?_⟩
  have goal : C.V.val + (shift M C).val ≤ (frameOf M C).val / (1 - u) := by
    rw [le_div_iff₀ one_sub_u_pos, mul_comm]; exact flo
  refine le_trans ?_ goal
  have P0 : 0 < P := lt_of_lt_of_le l1 l2
  have step : ∀ a', |a' - P| ≤ 100 * u * P → C.L0.val * |a - a'| ≤ (shift M C).val →
      p.s * p.U a ≤ C.V.val + (shift M C).val := by
    intro a' h1 h2
    have h3 := hp.U_lip a a'
    have h4 := hp.U_V a' h1
    linarith
  have use : ∀ d : ℝ, 0 ≤ d → d ≤ (1 + 90000 * u) * Dm → C.L0.val * d ≤ (shift M C).val := by
    intro d _ h
    have h1 := mul_le_mul_of_nonneg_left h L0p
    linarith
  have DmD : Dm ≤ (1 + 90000 * u) * Dm := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 90000) hu0) D0
    linarith
  have uP : 0 ≤ 100 * u * P := mul_nonneg (mul_nonneg (by norm_num) hu0) P0.le
  by_cases c1 : a < A
  · have dA : A - a ≤ 4 * u * P := by
      have := mul_le_mul_of_nonneg_left l2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hu0)
      linarith
    have uP4 : 4 * u * P ≤ 100 * u * P := by
      have := mul_nonneg hu0 P0.le
      linarith
    refine step (P - (A - a)) ?_ (use _ (abs_nonneg _) ?_)
    · rw [abs_le]; constructor <;> linarith
    · have e : a - (P - (A - a)) = -(P - A) := by ring
      rw [e, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ P - A)]
      exact (le_max_right _ _).trans DmD
  rw [not_lt] at c1
  by_cases c2 : a ≤ H
  · refine step P (by rw [sub_self, abs_zero]; exact uP) (use _ (abs_nonneg _) ?_)
    refine le_trans ?_ DmD
    rw [abs_le]
    have m1 : H - P ≤ Dm := le_max_left _ _
    have m2 : P - A ≤ Dm := le_max_right _ _
    constructor <;> linarith
  rw [not_le] at c2
  have dH : a - H ≤ 4 * u * H := by linarith
  have H0 : 0 < H := lt_of_lt_of_le P0 l3
  by_cases c3 : H ≤ 25 * P
  · have e0 : a - H ≤ 100 * u * P := by
      have := mul_le_mul_of_nonneg_left c3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hu0)
      linarith
    refine step (P + (a - H)) ?_ (use _ (abs_nonneg _) ?_)
    · rw [abs_le]; constructor <;> linarith
    · have e : a - (P + (a - H)) = H - P := by ring
      rw [e, abs_of_nonneg (by linarith : (0 : ℝ) ≤ H - P)]
      exact (le_max_left _ _).trans DmD
  · rw [not_le] at c3
    refine step P (by rw [sub_self, abs_zero]; exact uP) (use _ (abs_nonneg _) ?_)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ a - P)]
    have m1 : H - P ≤ Dm := le_max_left _ _
    have big : H ≤ 2 * Dm := by linarith
    have h1 : a - H ≤ 8 * u * Dm := by
      have := mul_le_mul_of_nonneg_left big (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hu0)
      linarith
    have h2 : 8 * u * Dm ≤ 90000 * u * Dm := by
      have := mul_nonneg hu0 D0
      linarith
    linarith

private lemma term_nn (M : ArithModel) {k : ℕ} {X : ℝ} {t : FE} (g : Gd M k X t) (kt : t.Kept M)
    (f : (t.ev M).IsFin) : NonNegOrInf (t.ev M) := nonNegOrInf_of_fin f ((g.2 kt f).nonneg g.1)

private lemma nn_add (M : ArithModel) {a b : FE} (ha : NonNegOrInf (a.ev M)) (hb : NonNegOrInf (b.ev M)) :
    NonNegOrInf ((FE.add a b).ev M) := nonNegOrInf_add_rn M ha hb

private lemma rowE_fin (M : ArithModel) {X Z : FE} {f : Float64Val} (h : ((rowE M X Z f).ev M).IsFin) :
    (X.ev M).IsFin ∧ (Z.ev M).IsFin := by
  have h1 := add_rn_isFin_args M (a := M.sub_rn (X.ev M) (M.mul_rn (c11 M) (M.add_rn (X.ev M).abs f)))
    (b := Z.ev M) h
  exact ⟨(sub_rn_isFin_args M h1.1).1, h1.2⟩

/-! ### The exact values of the held terms -/

section Values
variable {n : ℕ} (C : Cell n) (h : Held)

def S1 : ℝ := 1 - C.t_lo.val
def S2 : ℝ := 1 - C.t_up.val
noncomputable def Vf : ℝ := h.frame.val / (1 - u)
noncomputable def ax (x : ℝ) : ℝ := S1 C * S1 C * x / C.L0.val
noncomputable def sE : ℝ := S1 C * h.eps_up.val

noncomputable def va1 : ℝ := sE C h * ax C h.gWf.val / (2 * C.t1.val)
noncomputable def va2 : ℝ := sE C h * ax C h.oWf.val / (2 * C.t3.val)
noncomputable def va3 : ℝ := S1 C * S1 C * h.mu_up.val * (C.t_up.val * S1 C * h.Wf.val) / (2 * C.t4.val)
noncomputable def vb1 : ℝ := sE C h * Pq C h.gGf.val * h.flagF.val / (2 * C.t2.val)
noncomputable def vb2 : ℝ := S1 C * S1 C * h.gAll.val * h.gWf.val / (2 * C.eta.val)
noncomputable def vinner : ℝ :=
  sE C h * (h.a_up.val + 1 / 2 * (1 + C.t0.val) * ax C C.omega_sup.val + 1 / 2 * C.t1.val * ax C h.gWb.val
    + 1 / 2 * C.t2.val * Gq C h.gGb.val * h.flagB.val + 1 / 2 * C.t3.val * ax C h.oWb.val)
noncomputable def vc1 : ℝ := S2 C * h.eps_lo.val * h.OmegaN.val
noncomputable def vc2s : ℝ := h.eps_up.val * Vf h + S1 C * S1 C * h.gradE.val / C.L0.val
noncomputable def vc2 : ℝ := vc2s C h * vc2s C h / (4 * C.th1.val)
noncomputable def vc3 : ℝ :=
  sE C h * sE C h * C.DD.val * S1 C * (C.t_up.val * S1 C * h.Wb.val) / (4 * C.th2.val)
noncomputable def vc4 : ℝ := 1 / 2 * h.eps_up.val * C.ell.val * Gq C C.P.val
noncomputable def vd1 : ℝ := sE C h * ax C C.omega_sup.val / (2 * C.t0.val)
noncomputable def vd2 : ℝ := C.rho.val * C.mu_on.val
noncomputable def vf1 : ℝ := sE C h * S1 C * Pq C C.P.val / (2 * C.ell.val)
/-- `f2` with `1 - c_mu` put equal to `kappa`. -/
noncomputable def vf2 (kappa : ℝ) : ℝ := kappa * C.L0.val ^ 2 * h.mu_lo.val * h.OmegaN.val
noncomputable def vf3s : ℝ := C.L0.val * h.mu_up.val * Vf h + S1 C * S1 C * h.gradM.val
noncomputable def vf3 : ℝ := vf3s C h * vf3s C h / (4 * C.rho.val)
noncomputable def vf4 : ℝ :=
  C.L0.val ^ 2 * h.mu_up.val * (h.a_up.val + 1 / 2 * C.t4.val * (C.t_up.val * S1 C * h.Wb.val))
noncomputable def vf5 : ℝ := 1 / 2 * C.eta.val * C.L0.val ^ 2 * (S1 C * S1 C) * (h.mu_up.val * h.mu_up.val)
noncomputable def vf6 : ℝ := S1 C * S1 C * (h.gAll.val * h.gAll.val) / (2 * C.eta.val)

/-- The exact sum of the moduli of the held terms of row 3 (the `T` of the proof of the page). -/
noncomputable def moduli3 : ℝ :=
  0 + vb1 C h + vb2 C h +
    (if C.member then vf1 C h + vf2 C h (1 - C.c_mu.val) + vf3 C h + vf4 C h + vf5 C h + vf6 C h else 0)
end Values

/-- The held values are not negative (those that are not finite count as 0). -/
structure Nonneg (h : Held) : Prop where
  E : 0 ≤ h.eps_up.val
  M : 0 ≤ h.mu_up.val
  El : 0 ≤ h.eps_lo.val
  Ml : 0 ≤ h.mu_lo.val
  G : 0 ≤ h.gradE.val
  G' : 0 ≤ h.gradM.val
  aU : 0 ≤ h.a_up.val
  ON : 0 ≤ h.OmegaN.val
  frame : 0 ≤ h.frame.val
  Wf : 0 ≤ h.Wf.val
  gWf : 0 ≤ h.gWf.val
  oWf : 0 ≤ h.oWf.val
  gGf : 0 ≤ h.gGf.val
  Wb : 0 ≤ h.Wb.val
  gWb : 0 ≤ h.gWb.val
  oWb : 0 ≤ h.oWb.val
  gGb : 0 ≤ h.gGb.val
  gAll : 0 ≤ h.gAll.val
  flagF : 0 ≤ h.flagF.val
  flagB : 0 ≤ h.flagB.val

private lemma flag_nonneg {n : ℕ} (k : Fin n → Float64Val) : 0 ≤ (flag k).val := by
  unfold flag
  split_ifs
  · rw [val_float64One]; exact zero_le_one
  · rw [val_float64Zero]

/-! ### The terms within their roundings -/

section Gds
variable (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {h : Held} (R : Run M C h) (N : Nonneg h)
include D R

private lemma g_sup : Gd M 1 (S1 C) (.f h.s_up) := by
  have e : h.s_up = sOf M C.t_lo := by rw [R.held]; rfl
  rw [e]
  exact Gd.leaf (by unfold S1; linarith [D.t_lo.2.2]) fun _ => (sOf_facts M D.t_lo.1 D.t_lo.2.1 D.t_lo.2.2).2.1
private lemma g_slo : Gd M 1 (S2 C) (.f h.s_lo) := by
  have e : h.s_lo = sOf M C.t_up := by rw [R.held]; rfl
  rw [e]
  exact Gd.leaf (by unfold S2; linarith [D.t_up.2.2]) fun _ => (sOf_facts M D.t_up.1 D.t_up.2.1 D.t_up.2.2).2.1
private lemma g_tu : Gd M 0 C.t_up.val (.f h.t_up) := by
  have e : h.t_up = C.t_up := by rw [R.held]; rfl
  rw [e]; exact Gd.exact D.t_up.2.1
private lemma g_L0 : Gd M 0 C.L0.val (.f h.L0) := by
  have e : h.L0 = C.L0 := by rw [R.held]; rfl
  rw [e]; exact Gd.exact (le_trans (by norm_num) D.L0.2.1)
private lemma g_sq : Gd M 9 (C.L0.val ^ 2) (.f h.L0sq) := (sq_facts M D R.sq).2.2.1
omit D R in
private lemma g_x {x : Float64Val} (hx : 0 ≤ x.val) : Gd M 0 x.val (.f x) := Gd.exact hx
omit D R in
private lemma g_two : Gd M 0 2 (.f float64Two) := by
  have := Gd.exact (M := M) (x := float64Two) (by rw [val_float64Two]; norm_num)
  rwa [val_float64Two] at this
omit D R in
private lemma g_four : Gd M 0 4 (.f (lit M 4)) := by
  have := Gd.exact (M := M) (x := lit M 4) (by rw [(lit4 M).2]; norm_num)
  rwa [(lit4 M).2] at this
omit D R in
private lemma g_half : Gd M 0 (1 / 2) (.f (lit M (1 / 2))) := by
  have := Gd.exact (M := M) (x := lit M (1 / 2)) (by rw [(lit_half M).2]; norm_num)
  rwa [(lit_half M).2] at this
omit D R in
private lemma g_one : Gd M 0 1 (.f float64One) := by
  have := Gd.exact (M := M) (x := float64One) (by rw [val_float64One]; norm_num)
  rwa [val_float64One] at this

omit D R in
/-- A doubled constant as a divisor. -/
private lemma g_dbl {x : Float64Val} (hx : 0 ≤ x.val) : Gd M 1 (2 * x.val) (.mul (.f float64Two) (.f x)) :=
  (g_two M).mul (g_x M hx)

private lemma g_area (x : Float64Val) (hx : 0 ≤ x.val) : Gd M 5 (ax C x.val) (areaF h x) := by
  have s := g_sup M D R
  have l := g_L0 M D R
  have e : h.L0 = C.L0 := by rw [R.held]; rfl
  exact ((s.mul s).mul (g_x M hx)).div l (lt_of_lt_of_le (by norm_num) D.L0.2.1)
    (by change h.L0.IsFin; rw [e]; exact D.L0.1)

private lemma g_vel (x : Float64Val) (hx : 0 ≤ x.val) : Gd M 3 (C.t_up.val * S1 C * x.val) (velF h x) :=
  (((g_tu M D R).mul (g_sup M D R)).mul (g_x M hx)).mono (by norm_num)

include N

private lemma g_sEps : Gd M 2 (sE C h) (sEps h) := (g_sup M D R).mul (g_x M N.E)
private lemma g_sUp2 : Gd M 3 (S1 C * S1 C) (sUp2 h) := (g_sup M D R).mul (g_sup M D R)

private lemma g_a1 : Gd M 10 (va1 C h) (a1E h) := by
  have t : h.t1 = C.t1 := by rw [R.held]; rfl
  unfold a1E two va1; rw [t]
  exact (((g_sEps M D R N).mul (g_area M D R _ N.gWf)).div (g_dbl M D.t1.2.le)
    (mul_pos two_pos D.t1.2) D.d1).mono (by norm_num)
private lemma g_a2 : Gd M 10 (va2 C h) (a2E h) := by
  have t : h.t3 = C.t3 := by rw [R.held]; rfl
  unfold a2E two va2; rw [t]
  exact (((g_sEps M D R N).mul (g_area M D R _ N.oWf)).div (g_dbl M D.t3.2.le)
    (mul_pos two_pos D.t3.2) D.d3).mono (by norm_num)
private lemma g_a3 : Gd M 10 (va3 C h) (a3E h) := by
  have t : h.t4 = C.t4 := by rw [R.held]; rfl
  unfold a3E two va3; rw [t]
  exact ((((g_sUp2 M D R N).mul (g_x M N.M)).mul (g_vel M D R _ N.Wf)).div (g_dbl M D.t4.2.le)
    (mul_pos two_pos D.t4.2) D.d4).mono (by norm_num)
private lemma g_b1 (S2p : C.t_lo.val = 0 → 0 < S2 C) : Gd M 20 (vb1 C h) (b1E h) := by
  have t : h.t2 = C.t2 := by rw [R.held]; rfl
  unfold b1E two vb1; rw [t]
  exact ((((g_sEps M D R N).mul (gd_scaled M D R S2p N.gGf)).mul (g_x M N.flagF)).div (g_dbl M D.t2.2.le)
    (mul_pos two_pos D.t2.2) D.d2).mono (by norm_num)
private lemma g_b2 : Gd M 7 (vb2 C h) (b2E h) := by
  have t : h.eta = C.eta := by rw [R.held]; rfl
  unfold b2E two vb2; rw [t]
  exact ((((g_sUp2 M D R N).mul (g_x M N.gAll)).mul (g_x M N.gWf)).div (g_dbl M D.eta.2.le)
    (mul_pos two_pos D.eta.2) D.deta).mono (by norm_num)
private lemma g_inner : Gd M 33 (vinner C h) (innerE M h) := by
  have e0 : h.t0 = C.t0 := by rw [R.held]; rfl
  have e1 : h.t1 = C.t1 := by rw [R.held]; rfl
  have e2 : h.t2 = C.t2 := by rw [R.held]; rfl
  have e3 : h.t3 = C.t3 := by rw [R.held]; rfl
  have eo : h.omega_sup = C.omega_sup := by rw [R.held]; rfl
  have hh := g_half M
  unfold innerE half vinner; rw [e0, e1, e2, e3, eo]
  have p0 := hh.mul ((g_one M).add (g_x M D.t0.2.le))
  have p1 := p0.mul (g_area M D R _ D.omega_sup.2)
  have p2 := (hh.mul (g_x M D.t1.2.le)).mul (g_area M D R _ N.gWb)
  have p3 := ((hh.mul (g_x M D.t2.2.le)).mul (gd_grad M D R R.cubeB N.gGb)).mul (g_x M N.flagB)
  have p4 := (hh.mul (g_x M D.t3.2.le)).mul (g_area M D R _ N.oWb)
  exact ((g_sEps M D R N).mul ((((( g_x M N.aU).add p1).add p2).add p3).add p4)).mono (by norm_num)
private lemma g_c1 : Gd M 3 (vc1 C h) (c1E h) :=
  (((g_slo M D R).mul (g_x M N.El)).mul (g_x M N.ON)).mono (by norm_num)
private lemma g_c2 : Gd M 15 (vc2 C h) (c2E M h) := by
  have t : h.th1 = C.th1 := by rw [R.held]; rfl
  have e : h.L0 = C.L0 := by rw [R.held]; rfl
  have fr : Gd M 1 (Vf h) (.f h.frame) := by
    refine Gd.leaf (div_nonneg N.frame one_sub_u_pos.le) fun _ => ?_
    unfold Within Vf
    rw [pow_one]
    refine ⟨le_of_eq (mul_div_cancel₀ _ one_sub_u_pos.ne'), ?_⟩
    rw [le_div_iff₀ one_sub_u_pos]
    have h1 := mul_le_of_le_one_right N.frame one_sub_u_le_one
    have h2 := mul_le_of_le_one_right (mul_nonneg N.frame one_sub_u_nonneg) one_sub_u_le_one
    exact h2.trans h1
  have s := ((g_x M N.E).mul fr).add (((g_sUp2 M D R N).mul (g_x M N.G)).div (g_L0 M D R)
    (lt_of_lt_of_le (by norm_num) D.L0.2.1) (by change h.L0.IsFin; rw [e]; exact D.L0.1))
  have den := (g_four M).mul (g_x M D.th1.2.le)
  unfold c2E c2s four vc2 vc2s; rw [t]
  exact ((s.mul s).div den (mul_pos (by norm_num) D.th1.2) D.dth1).mono (by norm_num)
private lemma g_c3 : Gd M 14 (vc3 C h) (c3E M h) := by
  have t : h.th2 = C.th2 := by rw [R.held]; rfl
  have d : h.DD = C.DD := by rw [R.held]; rfl
  unfold c3E four vc3; rw [t, d]
  have se := g_sEps M D R N
  exact (((((se.mul se).mul (g_x M D.DD.2.le)).mul (g_sup M D R)).mul (g_vel M D R _ N.Wb)).div
    ((g_four M).mul (g_x M D.th2.2.le)) (mul_pos (by norm_num) D.th2.2) D.dth2).mono (by norm_num)
private lemma g_c4 : Gd M 28 (vc4 C h) (c4E M h) := by
  have l : h.ell = C.ell := by rw [R.held]; rfl
  have p : h.P = C.P := by rw [R.held]; rfl
  unfold c4E half vc4; rw [l, p]
  exact ((((g_half M).mul (g_x M N.E)).mul (g_x M D.ell.2.le)).mul (gd_grad M D R R.cubeP D.P.2)).mono
    (by norm_num)
private lemma g_d1 : Gd M 10 (vd1 C h) (d1E h) := by
  have t : h.t0 = C.t0 := by rw [R.held]; rfl
  have o : h.omega_sup = C.omega_sup := by rw [R.held]; rfl
  unfold d1E two vd1; rw [t, o]
  exact (((g_sEps M D R N).mul (g_area M D R _ D.omega_sup.2)).div (g_dbl M D.t0.2.le)
    (mul_pos two_pos D.t0.2) D.d0).mono (by norm_num)
private lemma g_d2 : Gd M 1 (vd2 C) (d2E h) := by
  have r : h.rho = C.rho := by rw [R.held]; rfl
  have m : h.mu_on = C.mu_on := by rw [R.held]; rfl
  have mu0 : 0 ≤ C.mu_on.val := by rcases D.mu_on.2 with c | c <;> rw [c] <;> norm_num
  unfold d2E vd2; rw [r, m]
  exact (g_x M D.rho.2.le).mul (g_x M mu0)
private lemma g_f1 (S2p : C.t_lo.val = 0 → 0 < S2 C) : Gd M 21 (vf1 C h) (f1E h) := by
  have l : h.ell = C.ell := by rw [R.held]; rfl
  have p : h.P = C.P := by rw [R.held]; rfl
  unfold f1E two vf1; rw [l, p]
  exact ((((g_sEps M D R N).mul (g_sup M D R)).mul (gd_scaled M D R S2p D.P.2)).div (g_dbl M D.ell.2.le)
    (mul_pos two_pos D.ell.2) D.dell).mono (by norm_num)
private lemma g_f2 : Gd M 13 (vf2 C h (1 - C.c_mu.val)) (f2E h) := by
  have c : h.c_mu = C.c_mu := by rw [R.held]; rfl
  have k : Gd M 1 (1 - C.c_mu.val) (.sub (.f float64One) (.f C.c_mu)) :=
    ⟨by linarith [D.c_mu.2.2], fun _ _ => (sOf_facts M D.c_mu.1 D.c_mu.2.1 D.c_mu.2.2).2.1⟩
  unfold f2E vf2; rw [c]
  exact (((k.mul (g_sq M D R)).mul (g_x M N.Ml)).mul (g_x M N.ON)).mono (by norm_num)
private lemma g_f3 : Gd M 13 (vf3 C h) (f3E M h) := by
  have r : h.rho = C.rho := by rw [R.held]; rfl
  have fr : Gd M 1 (Vf h) (.f h.frame) := by
    refine Gd.leaf (div_nonneg N.frame one_sub_u_pos.le) fun _ => ?_
    unfold Within Vf
    rw [pow_one]
    refine ⟨le_of_eq (mul_div_cancel₀ _ one_sub_u_pos.ne'), ?_⟩
    rw [le_div_iff₀ one_sub_u_pos]
    have h1 := mul_le_of_le_one_right N.frame one_sub_u_le_one
    have h2 := mul_le_of_le_one_right (mul_nonneg N.frame one_sub_u_nonneg) one_sub_u_le_one
    exact h2.trans h1
  have s := (((g_L0 M D R).mul (g_x M N.M)).mul fr).add ((g_sUp2 M D R N).mul (g_x M N.G'))
  unfold f3E f3s four vf3 vf3s; rw [r]
  exact ((s.mul s).div ((g_four M).mul (g_x M D.rho.2.le)) (mul_pos (by norm_num) D.rho.2) D.drho).mono
    (by norm_num)
private lemma g_f4 : Gd M 17 (vf4 C h) (f4E M h) := by
  have t : h.t4 = C.t4 := by rw [R.held]; rfl
  unfold f4E half vf4; rw [t]
  exact (((g_sq M D R).mul (g_x M N.M)).mul ((g_x M N.aU).add
    (((g_half M).mul (g_x M D.t4.2.le)).mul (g_vel M D R _ N.Wb)))).mono (by norm_num)
private lemma g_f5 : Gd M 17 (vf5 C h) (f5E M h) := by
  have t : h.eta = C.eta := by rw [R.held]; rfl
  unfold f5E half vf5; rw [t]
  exact (((((g_half M).mul (g_x M D.eta.2.le)).mul (g_sq M D R)).mul (g_sUp2 M D R N)).mul
    ((g_x M N.M).mul (g_x M N.M))).mono (by norm_num)
private lemma g_f6 : Gd M 7 (vf6 C h) (f6E h) := by
  have t : h.eta = C.eta := by rw [R.held]; rfl
  unfold f6E two vf6; rw [t]
  exact (((g_sUp2 M D R N).mul ((g_x M N.gAll).mul (g_x M N.gAll))).div (g_dbl M D.eta.2.le)
    (mul_pos two_pos D.eta.2) D.deta).mono (by norm_num)
end Gds

/-! ### The three rows before line 222: exact value, sum of moduli, finiteness of the terms -/

private lemma fadd (M : ArithModel) {a b : FE} (h : ((FE.add a b).ev M).IsFin) :
    (a.ev M).IsFin ∧ (b.ev M).IsFin := add_rn_isFin_args M h
private lemma fsub (M : ArithModel) {a b : FE} (h : ((FE.sub a b).ev M).IsFin) :
    (a.ev M).IsFin ∧ (b.ev M).IsFin := sub_rn_isFin_args M h
private lemma fmul (M : ArithModel) {a b : FE} (h : ((FE.mul a b).ev M).IsFin) :
    (a.ev M).IsFin ∧ (b.ev M).IsFin := mul_rn_isFin_args M h
private lemma fdiv (M : ArithModel) {a b : FE} (h : ((FE.div a b).ev M).IsFin) : (a.ev M).IsFin :=
  div_rn_isFin_left M h

private lemma nn_zero (M : ArithModel) : NonNegOrInf ((FE.f float64Zero).ev M) :=
  nonNegOrInf_of_fin (show float64Zero.IsFin from trivial) (le_of_eq val_float64Zero.symm)

private lemma g_zero (M : ArithModel) : Gd M 0 0 (.f float64Zero) := by
  have := Gd.exact (M := M) (x := float64Zero) (by rw [val_float64Zero])
  rwa [val_float64Zero] at this

/-- What `row_lemma` needs of one row, and what the finiteness of the row gives. -/
structure RowIn (M : ArithModel) (K : ℕ) (X T : FE) (Xs Ts : ℝ) : Prop where
  sx : Sg M K Xs Ts X
  gt : Gd M K Ts T
  tnn : X.Kept M → (X.ev M).IsFin → NonNegOrInf (T.ev M)

section Rows
variable (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {h : Held} (R : Run M C h) (N : Nonneg h)
include D R N

private lemma rowA_in : ∃ Ts, RowIn M 37 (AE M h) (TAE M h)
    (if C.member then 0 - va1 C h + vc1 C h - vc2 C h - vc3 C h - vinner C h - vc4 C h else 0 - va1 C h) Ts := by
  have hm : h.member = C.member := by rw [R.held]; rfl
  have z := g_zero M
  have a1 := g_a1 M D R N
  unfold AE TAE
  rw [hm]
  by_cases m : C.member = true
  · simp only [m, if_true]
    have c1 := g_c1 M D R N
    have c2 := g_c2 M D R N
    have c3 := g_c3 M D R N
    have i := g_inner M D R N
    have c4 := g_c4 M D R N
    refine ⟨_, ⟨(((((((Sg.ofGd z).sub (Sg.ofGd a1)).add (Sg.ofGd c1)).sub (Sg.ofGd c2)).sub (Sg.ofGd c3)).sub
      (Sg.ofGd i)).sub (Sg.ofGd c4)).mono (by norm_num),
      ((((((z.add a1).add c1).add c2).add c3).add i).add c4).mono (by norm_num), fun k f => ?_⟩⟩
    obtain ⟨⟨⟨⟨⟨⟨-, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := k
    obtain ⟨f5, t6⟩ := fsub M f
    obtain ⟨f4, t5⟩ := fsub M f5
    obtain ⟨f3, t4⟩ := fsub M f4
    obtain ⟨f2, t3⟩ := fsub M f3
    obtain ⟨f1, t2⟩ := fadd M f2
    obtain ⟨-, t1⟩ := fsub M f1
    exact nn_add M (nn_add M (nn_add M (nn_add M (nn_add M (nn_add M (nn_zero M) (term_nn M a1 k1 t1))
      (term_nn M c1 k2 t2)) (term_nn M c2 k3 t3)) (term_nn M c3 k4 t4)) (term_nn M i k5 t5))
      (term_nn M c4 k6 t6)
  · simp only [m, if_false, Bool.false_eq_true]
    refine ⟨_, ⟨((Sg.ofGd z).sub (Sg.ofGd a1)).mono (by norm_num), (z.add a1).mono (by norm_num),
      fun k f => ?_⟩⟩
    obtain ⟨-, k1⟩ := k
    obtain ⟨-, t1⟩ := fsub M f
    exact nn_add M (nn_zero M) (term_nn M a1 k1 t1)

private lemma rowAA_in : ∃ Ts, RowIn M 14 (AAE h) (TAAE h)
    (if C.member then 0 - va2 C h - va3 C h - vd1 C h - vd2 C else 0 - va2 C h - va3 C h) Ts := by
  have hm : h.member = C.member := by rw [R.held]; rfl
  have z := g_zero M
  have a2 := g_a2 M D R N
  have a3 := g_a3 M D R N
  unfold AAE TAAE
  rw [hm]
  by_cases m : C.member = true
  · simp only [m, if_true]
    have d1 := g_d1 M D R N
    have d2 := g_d2 M D R N
    refine ⟨_, ⟨((((Sg.ofGd z).sub (Sg.ofGd a2)).sub (Sg.ofGd a3)).sub (Sg.ofGd d1)).sub (Sg.ofGd d2)
      |>.mono (by norm_num), ((((z.add a2).add a3).add d1).add d2).mono (by norm_num), fun k f => ?_⟩⟩
    obtain ⟨⟨⟨⟨-, k1⟩, k2⟩, k3⟩, k4⟩ := k
    obtain ⟨f3, t4⟩ := fsub M f
    obtain ⟨f2, t3⟩ := fsub M f3
    obtain ⟨f1, t2⟩ := fsub M f2
    obtain ⟨-, t1⟩ := fsub M f1
    exact nn_add M (nn_add M (nn_add M (nn_add M (nn_zero M) (term_nn M a2 k1 t1)) (term_nn M a3 k2 t2))
      (term_nn M d1 k3 t3)) (term_nn M d2 k4 t4)
  · simp only [m, if_false, Bool.false_eq_true]
    refine ⟨_, ⟨((Sg.ofGd z).sub (Sg.ofGd a2)).sub (Sg.ofGd a3) |>.mono (by norm_num),
      ((z.add a2).add a3).mono (by norm_num), fun k f => ?_⟩⟩
    obtain ⟨⟨-, k1⟩, k2⟩ := k
    obtain ⟨f1, t2⟩ := fsub M f
    obtain ⟨-, t1⟩ := fsub M f1
    exact nn_add M (nn_add M (nn_zero M) (term_nn M a2 k1 t1)) (term_nn M a3 k2 t2)

private lemma rowB_in (S2p : C.t_lo.val = 0 → 0 < S2 C) : RowIn M 28 (BE M h) (TBE M h)
    (if C.member then 0 - vb1 C h - vb2 C h - vf1 C h + vf2 C h (1 - C.c_mu.val) - vf3 C h - vf4 C h - vf5 C h
      - vf6 C h else 0 - vb1 C h - vb2 C h) (moduli3 C h) := by
  have hm : h.member = C.member := by rw [R.held]; rfl
  have z := g_zero M
  have b1 := g_b1 M D R N S2p
  have b2 := g_b2 M D R N
  unfold BE TBE moduli3
  rw [hm]
  by_cases m : C.member = true
  · simp only [m, if_true]
    have e1 := g_f1 M D R N S2p
    have e2 := g_f2 M D R N
    have e3 := g_f3 M D R N
    have e4 := g_f4 M D R N
    have e5 := g_f5 M D R N
    have e6 := g_f6 M D R N
    have S := ((((((((Sg.ofGd z).sub (Sg.ofGd b1)).sub (Sg.ofGd b2)).sub (Sg.ofGd e1)).add (Sg.ofGd e2)).sub
      (Sg.ofGd e3)).sub (Sg.ofGd e4)).sub (Sg.ofGd e5)).sub (Sg.ofGd e6)
    have T := (((((((z.add b1).add b2).add e1).add e2).add e3).add e4).add e5).add e6
    have eq : 0 + vb1 C h + vb2 C h + (vf1 C h + vf2 C h (1 - C.c_mu.val) + vf3 C h + vf4 C h + vf5 C h
        + vf6 C h) = 0 + vb1 C h + vb2 C h + vf1 C h + vf2 C h (1 - C.c_mu.val) + vf3 C h + vf4 C h + vf5 C h
        + vf6 C h := by ring
    rw [eq]
    refine ⟨S.mono (by norm_num), T.mono (by norm_num), fun k f => ?_⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := k
    obtain ⟨f7, t8⟩ := fsub M f
    obtain ⟨f6, t7⟩ := fsub M f7
    obtain ⟨f5, t6⟩ := fsub M f6
    obtain ⟨f4, t5⟩ := fsub M f5
    obtain ⟨f3, t4⟩ := fadd M f4
    obtain ⟨f2, t3⟩ := fsub M f3
    obtain ⟨f1, t2⟩ := fsub M f2
    obtain ⟨-, t1⟩ := fsub M f1
    exact nn_add M (nn_add M (nn_add M (nn_add M (nn_add M (nn_add M (nn_add M (nn_add M (nn_zero M)
      (term_nn M b1 k1 t1)) (term_nn M b2 k2 t2)) (term_nn M e1 k3 t3)) (term_nn M e2 k4 t4))
      (term_nn M e3 k5 t5)) (term_nn M e4 k6 t6)) (term_nn M e5 k7 t7)) (term_nn M e6 k8 t8)
  · simp only [m, if_false, Bool.false_eq_true, add_zero]
    refine ⟨((Sg.ofGd z).sub (Sg.ofGd b1)).sub (Sg.ofGd b2) |>.mono (by norm_num),
      ((z.add b1).add b2).mono (by norm_num), fun k f => ?_⟩
    obtain ⟨⟨-, k1⟩, k2⟩ := k
    obtain ⟨f1, t2⟩ := fsub M f
    obtain ⟨-, t1⟩ := fsub M f1
    exact nn_add M (nn_add M (nn_zero M) (term_nn M b1 k1 t1)) (term_nn M b2 k2 t2)
end Rows

/-! ### The held terms against the exact ones at a point of the cell -/

private lemma gq_pq (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) (p : Point n) (P : AtPoint C p)
    {q X : ℝ} (q0 : 0 ≤ q) (X0 : 0 ≤ X)
    (off : C.t_lo.val ≠ 0 → q ≤ p.s ^ 3 * X / (C.L0.val ^ 2 * (1 - p.s))) (first : C.t_lo.val = 0 → q ≤ C.g.val) :
    q ≤ Gq C X ∧ ((C.t_lo.val = 0 → 0 < S2 C) → C.L0.val ^ 2 / p.s ^ 2 * q ≤ Pq C X) := by
  have L0p : 0 < C.L0.val := lt_of_lt_of_le (by norm_num) D.L0.2.1
  have sp := P.s_pos
  by_cases c : C.t_lo.val = 0
  · refine ⟨?_, fun S2p => ?_⟩
    · unfold Gq; rw [if_pos c]; exact first c
    unfold Pq; rw [if_pos c]
    have S2pos : 0 < 1 - C.t_up.val := S2p c
    have h1 : C.L0.val ^ 2 / p.s ^ 2 ≤ C.L0.val ^ 2 / ((1 - C.t_up.val) * (1 - C.t_up.val)) := by
      refine div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos S2pos S2pos) ?_
      rw [pow_two]; exact mul_le_mul P.s_lo P.s_lo S2pos.le sp.le
    have h2 := mul_le_mul h1 (first c) q0 (div_nonneg (sq_nonneg _) (mul_nonneg S2pos.le S2pos.le))
    refine h2.trans (le_of_eq (by ring))
  · have t0 : 0 < C.t_lo.val := lt_of_le_of_ne D.t_lo.2.1 (Ne.symm c)
    have tl : C.t_lo.val ≤ 1 - p.s := by linarith [P.s_hi]
    have d0 : 0 < 1 - p.s := lt_of_lt_of_le t0 tl
    have q1 := off c
    have s1 : p.s ≤ 1 - C.t_lo.val := P.s_hi
    have inv : 1 / (1 - p.s) ≤ 1 / C.t_lo.val := one_div_le_one_div_of_le t0 tl
    have i0 : 0 ≤ 1 / (1 - p.s) := (one_div_pos.2 d0).le
    have S0 : 0 ≤ 1 - C.t_lo.val := le_trans sp.le s1
    refine ⟨?_, fun _ => ?_⟩
    · unfold Gq; rw [if_neg c]
      refine q1.trans ?_
      have e : p.s ^ 3 * X / (C.L0.val ^ 2 * (1 - p.s)) = p.s ^ 3 * X * (1 / (1 - p.s)) / C.L0.val ^ 2 := by
        field_simp
      rw [e]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ sp.le s1 3) X0) inv i0
        (mul_nonneg (pow_nonneg S0 3) X0)
    · unfold Pq; rw [if_neg c]
      have h1 := mul_le_mul_of_nonneg_left q1 (div_nonneg (sq_nonneg C.L0.val) (sq_nonneg p.s))
      refine h1.trans ?_
      have e : C.L0.val ^ 2 / p.s ^ 2 * (p.s ^ 3 * X / (C.L0.val ^ 2 * (1 - p.s))) = p.s * X * (1 / (1 - p.s)) := by
        field_simp
      rw [e]
      exact mul_le_mul (mul_le_mul_of_nonneg_right s1 X0) inv i0 (mul_nonneg S0 X0)

/-- A sum of the `|∇ω_β|` with factors, against the raised sum of line 143 and the factor `counts.sum() > 0`. -/
private lemma gg_bound (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) (p : Point n) (P : AtPoint C p)
    {k : Fin n → Float64Val} (hk : ∀ i, Factor (k i) ∧ (k i).val ≤ (C.conj i).val) {v : Float64Val}
    (hv : v ∈ graded M k C.XG) (vf : C.t_lo.val ≠ 0 → v.IsFin) :
    ksum k p.gg ≤ Gq C v.val * (flag k).val ∧
    ((C.t_lo.val = 0 → 0 < S2 C) → C.L0.val ^ 2 / p.s ^ 2 * ksum k p.gg ≤ Pq C v.val * (flag k).val) := by
  have k0 : ∀ i, 0 ≤ (k i).val := fun i => factor_nonneg (hk i).1
  have q0 := ksum_nonneg k0 P.gg0
  by_cases c : ∃ i, 0 < (k i).val
  swap
  · have zero : ksum k p.gg = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (k i).val = 0 := le_antisymm (not_lt.1 fun h => c ⟨i, h⟩) (k0 i)
      rw [this, zero_mul]
    have f : (flag k).val = 0 := by unfold flag; rw [if_neg c, val_float64Zero]
    rw [zero, f, mul_zero, mul_zero, mul_zero]
    exact ⟨le_rfl, fun _ => le_rfl⟩
  have f : (flag k).val = 1 := by unfold flag; rw [if_pos c, val_float64One]
  rw [f, mul_one, mul_one]
  have gf := graded_facts M D (fun i => (hk i).1) D.XG hv
  refine gq_pq M D p P q0 gf.1 (fun c0 => ?_) (fun c0 => ?_)
  · have d0 : 0 < 1 - p.s := by
      have t0 : 0 < C.t_lo.val := lt_of_le_of_ne D.t_lo.2.1 (Ne.symm c0)
      linarith [P.s_hi]
    have L2 : 0 < C.L0.val ^ 2 := pow_pos (lt_of_lt_of_le (by norm_num) D.L0.2.1) 2
    have w : 0 ≤ p.s ^ 3 / (C.L0.val ^ 2 * (1 - p.s)) :=
      div_nonneg (pow_nonneg P.s_pos.le 3) (mul_nonneg L2.le d0.le)
    have h1 := ksum_le (k := k) (x := C.XG) (y := p.gg) (c := p.s ^ 3 / (C.L0.val ^ 2 * (1 - p.s))) k0
      (fun i => (P.gg_off c0 i).trans (le_of_eq (by ring))) w (gf.2 (vf c0))
    exact h1.trans (le_of_eq (by ring))
  · refine le_trans ?_ (P.gg_first c0)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hk i).2 (P.gg0 i)

/-- A sum of line 143 bounds `w_F`, `g_F`, `o_F`, `g_all` at a point. -/
private lemma sum_bound (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {k x : Fin n → Float64Val}
    (hk : ∀ i, Factor (k i)) (hx : ∀ i, (x i).IsFin ∧ 0 ≤ (x i).val) {v : Float64Val} (hv : v ∈ graded M k x)
    (vf : v.IsFin) {y : Fin n → ℝ} {c : ℝ} (hy : ∀ i, y i ≤ c * (x i).val) (c0 : 0 ≤ c) :
    ksum k y ≤ c * v.val :=
  ksum_le (fun i => factor_nonneg (hk i)) hy c0 ((graded_facts M D hk hx hv).2 vf)

/-! ### The contract -/

/-- One angular point of the cell for one pair of levels: the values `θ_ab`, `ϖ_ab` and bounds `D`, `D'` of the
norms of their second derivatives, times `L0^2 / s^2` for `θ`, not multiplied by it for `ϖ`. -/
structure Angle where
  (θ ϖ D D' : ℝ)

/-- The contract of `angular_enclosure` at this point (page, Assumes). -/
structure AtAngle {n : ℕ} (C : Cell n) (q : Angle) : Prop where
  th_rad : NonNegOrInf C.thp.2
  vp_rad : NonNegOrInf C.vpp.2
  th_pair : C.thp.2.IsFin → |q.θ - (weights.functions.reMid C.thp.1).val|
    ≤ C.thp.2.val - (2 : ℝ) ^ (-45 : ℤ) * (|(weights.functions.reMid C.thp.1).val| + C.thp.2.val)
  vp_pair : C.vpp.2.IsFin → |q.ϖ - (weights.functions.reMid C.vpp.1).val|
    ≤ C.vpp.2.val - (2 : ℝ) ^ (-45 : ℤ) * (|(weights.functions.reMid C.vpp.1).val| + C.vpp.2.val)
  D0 : 0 ≤ q.D
  D'0 : 0 ≤ q.D'
  dD : C.thN.IsFin → (1 + 70 * u) * q.D ≤ C.thN.val
  dD' : C.vpN.IsFin → (1 + 70 * u) * q.D' ≤ C.vpN.val

/-- Conclusion 7 of the page at one angular point: what the six numbers of `class_functions` bound. -/
structure ClassBounds {n : ℕ} (C : Cell n) (o : Out) (q : Angle) : Prop where
  finite : o.th_lo.IsFin ∧ o.th_up.IsFin ∧ o.th_d2.IsFin ∧ o.vp_lo.IsFin ∧ o.vp_up.IsFin ∧ o.vp_d2.IsFin
  th_lo : o.th_lo.val ≤ q.θ - 250 * u * (‖C.thp.1.val‖ + C.thp.2.val)
  th_up : q.θ + 240 * u * (‖C.thp.1.val‖ + C.thp.2.val) ≤ o.th_up.val
  th_lo_size : |o.th_lo.val| ≤ (1 + 20 * u) * (‖C.thp.1.val‖ + C.thp.2.val)
  th_up_size : |o.th_up.val| ≤ (1 + 20 * u) * (‖C.thp.1.val‖ + C.thp.2.val) + 1 / 10 ^ 299
  th_d2 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 - C.t_lo.val → (1 + 49 * u) * (s ^ 2 / C.L0.val ^ 2 * q.D) ≤ o.th_d2.val
  vp_lo : o.vp_lo.val ≤ q.ϖ - 250 * u * (‖C.vpp.1.val‖ + C.vpp.2.val)
  vp_up : q.ϖ + 240 * u * (‖C.vpp.1.val‖ + C.vpp.2.val) ≤ o.vp_up.val
  vp_lo_size : |o.vp_lo.val| ≤ (1 + 20 * u) * (‖C.vpp.1.val‖ + C.vpp.2.val)
  vp_up_size : |o.vp_up.val| ≤ (1 + 20 * u) * (‖C.vpp.1.val‖ + C.vpp.2.val) + 1 / 10 ^ 299
  vp_d2 : (1 + 70 * u) * q.D' ≤ o.vp_d2.val

/-- Conclusion 6 of the page at one point of the cell and one speed `a`, with `Omega1 = m a`. The last row is given
for every `c'` for which `1 - c'` differs from `1 - c_mu` by at most `9u` of it (step 6b of the page). -/
structure RowBounds (M : ArithModel) {n : ℕ} (C : Cell n) (o : Out) (p : Point n) (a : ℝ) : Prop where
  finite : o.row0.IsFin ∧ o.row1.IsFin ∧ o.row2.IsFin ∧ o.row3.IsFin
  th_nonneg : 0 ≤ exactTh C p
  row0 : exactTh C p ≤ o.row0.val
  row1 : o.row1.val ≤ exactA C p C.mF.val a - 49000 * u * (|o.row1.val| + 1)
  row2 : o.row2.val ≤ exactAA C p - 69000 * u * (|o.row2.val| + 1)
  row3 : ∀ c' : ℝ, c' ≤ 1 → |(1 - c') - (1 - C.c_mu.val)| ≤ 9 * u * (1 - C.c_mu.val) →
    o.row3.val ≤ exactB C p C.mF.val a c' - 51000 * u * (|o.row3.val| + C.L0.val ^ 2)
  moduli : ∃ h : Held, Run M C h ∧ moduli3 C h ≤ 1001 * (|o.row3.val| + C.L0.val ^ 2)

private lemma c_fin (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C)
    (h : float64Zero.lt (cTest M C) ∧ (cTest M C).le (M.mul_rn C.cw (M.add_rn float64One (lit M (1 / 10 ^ 15))))) :
    (cTest M C).IsFin := by
  obtain ⟨flo, ff, f2⟩ := one15 M
  set l := M.add_rn float64One (lit M (1 / 10 ^ 15)) with hl
  have l0 : 0 ≤ l.val := le_trans (by have := u_nonneg; linarith) flo
  have pf : (M.mul_rn C.cw l).IsFin := by
    have p0 : 0 ≤ C.cw.val * l.val := mul_nonneg D.cw.2.1 l0
    have p2 : C.cw.val * l.val ≤ 2 := by
      have := mul_le_mul D.cw.2.2 f2 l0 zero_le_one
      linarith
    have two : IsFloat64Unbounded (2 : ℝ) := by
      have h := isFloat64Unbounded_zpow (e := 1) (by norm_num)
      simpa using h
    rw [mul_rn_finite M D.cw.1 ff, roundRNVal_isFin_iff, abs_of_nonneg (rn_nonneg M p0)]
    exact (rn_le_of_le M two p2).trans two_le_omegaMax
  obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin pf
  obtain ⟨h1, h2⟩ := h
  rw [ex] at h2
  cases e : cTest M C with
  | finite v hv => trivial
  | posInf => rw [e] at h2; exact False.elim h2
  | negInf => rw [e] at h1; exact False.elim h1
  | nan => rw [e] at h1; exact False.elim h1

private lemma zero_val (M : ArithModel) (h : Held) (f : ((zeroE h).ev M).IsFin) : ((zeroE h).ev M).val = 0 := by
  have e := mul_rn_val M (a := float64Zero) (b := (areaF h h.lam).ev M) f
  change (M.mul_rn float64Zero ((areaF h h.lam).ev M)).val = 0
  rw [e, val_float64Zero, zero_mul, rn_zero]

private lemma area_fin (M : ArithModel) {h : Held} {x : Float64Val} (f : ((areaF h x).ev M).IsFin) : x.IsFin :=
  (fmul M (fdiv M f)).2
private lemma vel_fin (M : ArithModel) {h : Held} {x : Float64Val} (f : ((velF h x).ev M).IsFin) : x.IsFin :=
  (fmul M f).2

private lemma to_ax {n : ℕ} (C : Cell n) {s v L : ℝ} (hL : C.L0.val = L) (L0 : 0 < L) (s0 : 0 ≤ s) (s1 : s ≤ S1 C)
    (v0 : 0 ≤ v) : s ^ 2 / L * v ≤ ax C v := by
  unfold ax
  rw [hL, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ v0) L0.le
  rw [pow_two]; exact mul_le_mul s1 s1 s0 (s0.trans s1)

private lemma div_mono {a b c : ℝ} (h : a ≤ b) (c0 : 0 < c) : a / c ≤ b / c := div_le_div_of_nonneg_right h c0.le

/-- Row 0 of one entry (line 219). -/
private lemma row0_bound (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {h : Held} (R : Run M C h)
    (N : Nonneg h) (p : Point n) (P : AtPoint C p)
    (k : (FE.add (.mul (thetaE h) (.f (margin M))) (zeroE h)).Kept M) (f : (row0 M h).IsFin) :
    0 ≤ exactTh C p ∧ exactTh C p ≤ (row0 M h).val := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have hm : h.member = C.member := by rw [R.held]; rfl
  have e1 : h.th2 = C.th2 := by rw [R.held]; rfl
  have e2 : h.eps_on = C.eps_on := by rw [R.held]; rfl
  have e3 : h.DD = C.DD := by rw [R.held]; rfl
  have e4 : h.th1 = C.th1 := by rw [R.held]; rfl
  have hW : h.Wf ∈ graded M C.fwd C.XW := R.Wf
  have on0 : 0 ≤ C.eps_on.val := by rcases D.eps_on.2 with c | c <;> rw [c] <;> norm_num
  have S10 : 0 ≤ S1 C := le_trans P.s_pos.le P.s_hi
  have tu0 := D.t_up.2.1
  set X2 : ℝ := C.th2.val * C.eps_on.val * C.t_up.val * h.Wf.val / C.DD.val with hX2
  set X1 : ℝ := C.th1.val * C.eps_on.val with hX1
  have X20 : 0 ≤ X2 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg D.th2.2.le on0) tu0) N.Wf) D.DD.2.le
  have X10 : 0 ≤ X1 := mul_nonneg D.th1.2.le on0
  have g2 : Gd M 4 X2 (th2E h) := by
    unfold th2E; rw [e1, e2, e3, hX2]
    exact ((((g_x M D.th2.2.le).mul (g_x M on0)).mul (g_tu M D R)).mul (g_x M N.Wf)).div (g_x M D.DD.2.le)
      D.DD.2 D.DD.1 |>.mono (by norm_num)
  have g1 : Gd M 1 X1 (th1E h) := by
    unfold th1E; rw [e4, e2, hX1]; exact (g_x M D.th1.2.le).mul (g_x M on0)
  obtain ⟨mf, mlo, -⟩ := margin_facts M
  have m0 : 0 ≤ (margin M).val := le_trans (by linarith) mlo
  set X : ℝ := if C.member then X2 + X1 else X2 with hX
  have gt : ∃ T : ℝ, T = X ∧ Gd M 6 T (thetaE h) := by
    unfold thetaE; rw [hm]
    by_cases m : C.member = true
    · simp only [m, if_true, hX]
      refine ⟨0 + X2 + X1, by ring, ((g_zero M).add g2).add g1 |>.mono (by norm_num)⟩
    · simp only [m, hX, if_false, Bool.false_eq_true]
      exact ⟨0 + X2, by ring, ((g_zero M).add g2).mono (by norm_num)⟩
  obtain ⟨T, eT, gt⟩ := gt
  subst eT
  have gm := gt.mul (g_x M (x := margin M) m0)
  have f' := add_rn_isFin_args M (a := (FE.mul (thetaE h) (.f (margin M))).ev M) (b := (zeroE h).ev M) f
  have z := zero_val M h f'.2
  have v : (row0 M h).val = ((FE.mul (thetaE h) (.f (margin M))).ev M).val := by
    change (M.add_rn ((FE.mul (thetaE h) (.f (margin M))).ev M) ((zeroE h).ev M)).val = _
    rw [add_rn_val M f, z, add_zero, rn_of_unbounded M (isFloat64Unbounded_val f'.1)]
  have w := gm.2 k.1 f'.1
  have low : X ≤ (row0 M h).val := by
    have h1 := w.ge gm.1
    rw [v]
    refine le_trans ?_ h1
    have h2 : 1 ≤ (1 - ((6 + 0 + 1 : ℕ) : ℝ) * u) * (margin M).val := by
      have e : ((6 + 0 + 1 : ℕ) : ℝ) = 7 := by norm_num
      rw [e]
      have h3 := mul_le_mul_of_nonneg_left mlo (show (0 : ℝ) ≤ 1 - 7 * u by linarith)
      have h4 : 1 ≤ (1 - 7 * u) * (1 + 90000 * u) := by
        have e' : (1 - 7 * u) * (1 + 90000 * u) = 1 + u * (89993 - 630000 * u) := by ring
        have := mul_nonneg hu0 (show (0 : ℝ) ≤ 89993 - 630000 * u by linarith)
        linarith
      linarith
    have h5 := mul_le_mul_of_nonneg_left h2 gt.1
    have e : (1 - ((6 + 0 + 1 : ℕ) : ℝ) * u) * (X * (margin M).val)
        = X * ((1 - ((6 + 0 + 1 : ℕ) : ℝ) * u) * (margin M).val) := by ring
    rw [e]; linarith
  have wF : ksum C.fwd p.w ≤ (1 - p.s) * p.s * h.Wf.val := by
    have Wfin : h.Wf.IsFin := by
      have t := (fmul M f'.1).1
      have t2 : ((th2E h).ev M).IsFin := by
        unfold thetaE at t
        rw [hm] at t
        by_cases m : C.member = true
        · simp only [m, if_true] at t; exact (fadd M (fadd M t).1).2
        · simp only [m, if_false, Bool.false_eq_true] at t; exact (fadd M t).2
      unfold th2E at t2
      exact (fmul M (fdiv M t2)).2
    refine sum_bound M D (fun i => (D.fwd i).1) D.XW hW Wfin (fun i => ?_)
      (mul_nonneg (by linarith [P.t_pos]) P.s_pos.le)
    exact P.w i
  have th2le : C.th2.val * C.eps_on.val * ksum C.fwd p.w / (p.s * C.DD.val) ≤ X2 := by
    rw [hX2, div_le_div_iff₀ (mul_pos P.s_pos D.DD.2) D.DD.2]
    have h1 : ksum C.fwd p.w ≤ C.t_up.val * p.s * h.Wf.val := by
      refine wF.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ P.s_pos.le) N.Wf)
      linarith [P.s_lo]
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (mul_nonneg D.th2.2.le on0) D.DD.2.le)
    have e1' : C.th2.val * C.eps_on.val * ksum C.fwd p.w * C.DD.val
        = C.th2.val * C.eps_on.val * C.DD.val * ksum C.fwd p.w := by ring
    have e2' : C.th2.val * C.eps_on.val * C.t_up.val * h.Wf.val * (p.s * C.DD.val)
        = C.th2.val * C.eps_on.val * C.DD.val * (C.t_up.val * p.s * h.Wf.val) := by ring
    rw [e1', e2']; exact h2
  have th20 : 0 ≤ C.th2.val * C.eps_on.val * ksum C.fwd p.w / (p.s * C.DD.val) :=
    div_nonneg (mul_nonneg (mul_nonneg D.th2.2.le on0)
      (ksum_nonneg (fun i => factor_nonneg (D.fwd i).1) P.w0)) (mul_pos P.s_pos D.DD.2).le
  unfold exactTh
  refine ⟨?_, le_trans ?_ low⟩
  · split_ifs
    · exact add_nonneg X10 th20
    · exact add_nonneg le_rfl th20
  · rw [hX]
    split_ifs
    · rw [hX1] at *; linarith
    · linarith

/-- What a point gives against the held values of the weights. -/
private lemma eps_facts (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {h : Held} (R : Run M C h)
    (p : Point n) (P : AtPoint C p) (f : h.eps_up.IsFin) : p.ε ≤ h.eps_up.val := by
  have e : h.eps_up = M.mul_rn (weights.functions.real_upper M C.eps) C.eps_on := by rw [R.held]; rfl
  rw [e] at f ⊢
  exact up_bound M D.eps_rad P.ε_pair D.eps_on P.ε0 (fun c => (P.ε_off c).1) f
private lemma mu_facts (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {h : Held} (R : Run M C h)
    (p : Point n) (P : AtPoint C p) (f : h.mu_up.IsFin) : p.μ ≤ h.mu_up.val := by
  have e : h.mu_up = M.mul_rn (weights.functions.real_upper M C.mu) C.mu_on := by rw [R.held]; rfl
  rw [e] at f ⊢
  exact up_bound M D.mu_rad P.μ_pair D.mu_on P.μ0 (fun c => (P.μ_off c).1) f

/-- Row 1: the exact sum of the held terms is at most `A°`. -/
private lemma rowA_le (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {h : Held} (R : Run M C h)
    (N : Nonneg h) (p : Point n) (P : AtPoint C p) (a : ℝ) (a1 : (1 - 4 * u) * C.a_lo.val ≤ a)
    (a2 : a ≤ (1 + 4 * u) * C.a_hi.val) (Q : Quiet M C h) (f : ((AE M h).ev M).IsFin) :
    (if C.member then 0 - va1 C h + vc1 C h - vc2 C h - vc3 C h - vinner C h - vc4 C h else 0 - va1 C h)
      ≤ exactA C p C.mF.val a := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have hm : h.member = C.member := by rw [R.held]; rfl
  have L0p : 0 < C.L0.val := lt_of_lt_of_le (by norm_num) D.L0.2.1
  have sp := P.s_pos
  have s1 : p.s ≤ S1 C := P.s_hi
  have S10 : 0 ≤ S1 C := le_trans sp.le s1
  have sE0 : 0 ≤ sE C h := mul_nonneg S10 N.E
  have hfirst : ((a1E h).ev M).IsFin ∧ (C.member = true → ((c1E h).ev M).IsFin ∧ ((c2E M h).ev M).IsFin ∧
      ((c3E M h).ev M).IsFin ∧ ((innerE M h).ev M).IsFin ∧ ((c4E M h).ev M).IsFin) := by
    unfold AE at f
    rw [hm] at f
    by_cases m : C.member = true
    · simp only [m, if_true] at f
      obtain ⟨f5, t6⟩ := fsub M f
      obtain ⟨f4, t5⟩ := fsub M f5
      obtain ⟨f3, t4⟩ := fsub M f4
      obtain ⟨f2, t3⟩ := fsub M f3
      obtain ⟨f1, t2⟩ := fadd M f2
      exact ⟨(fsub M f1).2, fun _ => ⟨t2, t3, t4, t5, t6⟩⟩
    · simp only [m, if_false, Bool.false_eq_true] at f
      exact ⟨(fsub M f).2, fun c => absurd c m⟩
  obtain ⟨fa1, fmem⟩ := hfirst
  have fa := fmul M (fdiv M fa1)
  have eup : p.ε ≤ h.eps_up.val := eps_facts M D R p P (fmul M fa.1).2
  have se : p.s * p.ε ≤ sE C h := mul_le_mul s1 eup P.ε0 S10
  have se0 : 0 ≤ p.s * p.ε := mul_nonneg sp.le P.ε0
  have gWf : h.gWf ∈ graded M C.fwd C.Xg := R.gWf
  have gF : ksum C.fwd p.gw ≤ ax C h.gWf.val := by
    refine le_trans (sum_bound M D (fun i => (D.fwd i).1) D.Xg gWf (area_fin M fa.2) (c := p.s ^ 2 / C.L0.val)
      (fun i => (P.gw i).trans (le_of_eq (by ring))) (div_nonneg (sq_nonneg _) L0p.le))
      (to_ax C rfl L0p sp.le s1 N.gWf)
  have gF0 : 0 ≤ ksum C.fwd p.gw := ksum_nonneg (fun i => factor_nonneg (D.fwd i).1) P.gw0
  have A1 : p.s * p.ε * ksum C.fwd p.gw / (2 * C.t1.val) ≤ va1 C h :=
    div_mono (mul_le_mul se gF gF0 sE0) (mul_pos two_pos D.t1.2)
  have e1 : -(p.s * p.ε) * ksum C.fwd p.gw / (2 * C.t1.val)
      = -(p.s * p.ε * ksum C.fwd p.gw / (2 * C.t1.val)) := by ring
  unfold exactA
  by_cases m : C.member = true
  swap
  · simp only [m, if_false, Bool.false_eq_true, add_zero]
    rw [e1]; linarith
  simp only [m, if_true]
  obtain ⟨fc1, fc2, fc3, fi, fc4⟩ := fmem m
  have gWb : h.gWb ∈ graded M C.bwd C.Xg := R.gWb
  have Wb : h.Wb ∈ graded M C.bwd C.XW := R.Wb
  have oWb : h.oWb ∈ graded M C.bwd C.Xo := R.oWb
  have gGb : h.gGb ∈ graded M C.bwd C.XG := R.gGb
  have s2 : S2 C ≤ p.s := P.s_lo
  have S20 : 0 ≤ S2 C := by unfold S2; linarith [D.t_up.2.2]
  -- c1
  have C1 : vc1 C h ≤ C.N.val * (C.mF.val * a) * (p.s * p.ε) := by
    have el : h.eps_lo.val ≤ p.ε := by
      have e : h.eps_lo = max0 (weights.functions.real_lower M C.eps) := by rw [R.held]; rfl
      rw [e]; exact (lo_bound M D.eps_rad P.ε_pair P.ε0).2
    have onf : h.OmegaN.IsFin := (fmul M fc1).2
    have e : h.OmegaN = omegaN M C := by rw [R.held]; rfl
    have onb := omegaN_bound M D Q.om1 Q.om2 Q.omN (e ▸ onf) a a1
    rw [← e] at onb
    have h1 := mul_le_mul (mul_le_mul s2 el N.El sp.le) onb.2 N.ON (mul_nonneg sp.le P.ε0)
    unfold vc1
    refine h1.trans (le_of_eq (by ring))
  -- c2
  have hv : p.s * p.U a ≤ Vf h := by
    have s := fmul M (fdiv M fc2)
    have t := fadd M s.1
    have ff : h.frame.IsFin := (fmul M t.1).2
    have e : h.frame = frameOf M C := by rw [R.held]; rfl
    have fb := (frame_bound M D Q.sh1 Q.sh2 (e ▸ ff)).2 p P a a1 a2
    unfold Vf; rw [e]; exact fb
  have C2 : (p.s * p.ε * p.U a + p.gε) ^ 2 / (4 * C.th1.val) ≤ vc2 C h := by
    have s := fmul M (fdiv M fc2)
    have t := fadd M s.1
    have gf : h.gradE.IsFin := (fmul M (fdiv M t.2)).2
    have e : h.gradE = M.mul_rn C.G C.eps_on := by rw [R.held]; rfl
    have ge : p.gε ≤ p.s ^ 2 * h.gradE.val / C.L0.val := by
      rw [e]
      exact grad_bound M D.G D.eps_on (fun c => (P.ε_off c).2) P.gε (e ▸ gf)
    have ge2 : p.gε ≤ S1 C * S1 C * h.gradE.val / C.L0.val := by
      refine ge.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ N.G) L0p.le)
      rw [pow_two]; exact mul_le_mul s1 s1 sp.le S10
    have U0 := P.U0 a
    have le : p.s * p.ε * p.U a + p.gε ≤ vc2s C h := by
      unfold vc2s
      refine add_le_add ?_ ge2
      have : p.s * p.ε * p.U a = p.ε * (p.s * p.U a) := by ring
      rw [this]
      exact mul_le_mul eup hv (mul_nonneg sp.le U0) N.E
    have nn : 0 ≤ p.s * p.ε * p.U a + p.gε := add_nonneg (mul_nonneg se0 U0) P.gε0
    unfold vc2
    refine div_mono ?_ (mul_pos (by norm_num) D.th1.2)
    rw [pow_two]; exact mul_le_mul le le nn (nn.trans le)
  -- c3
  have C3 : (p.s * p.ε) ^ 2 * (p.s * C.DD.val) * ksum C.bwd p.w / (4 * C.th2.val) ≤ vc3 C h := by
    have Wfin : h.Wb.IsFin := vel_fin M (fmul M (fdiv M fc3)).2
    have wG : ksum C.bwd p.w ≤ C.t_up.val * S1 C * h.Wb.val := by
      have h1 := sum_bound M D (fun i => (D.bwd i).1) D.XW Wb Wfin (y := p.w) (c := (1 - p.s) * p.s)
        (fun i => P.w i) (mul_nonneg (by linarith [P.t_pos]) sp.le)
      refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul ?_ s1 sp.le D.t_up.2.1) N.Wb)
      linarith [P.s_lo]
    have wG0 : 0 ≤ ksum C.bwd p.w := ksum_nonneg (fun i => factor_nonneg (D.bwd i).1) P.w0
    unfold vc3
    refine div_mono ?_ (mul_pos (by norm_num) D.th2.2)
    have h1 : (p.s * p.ε) ^ 2 ≤ sE C h * sE C h := by rw [pow_two]; exact mul_le_mul se se se0 sE0
    have h2 : p.s * C.DD.val ≤ C.DD.val * S1 C := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left s1 D.DD.2.le
    have h3 := mul_le_mul h1 h2 (mul_nonneg sp.le D.DD.2.le) (mul_nonneg sE0 sE0)
    have h4 := mul_le_mul h3 wG wG0 (mul_nonneg (mul_nonneg sE0 sE0) (mul_nonneg D.DD.2.le S10))
    refine h4.trans (le_of_eq (by ring))
  -- gradients of omega
  have om := gq_pq M D p P P.gω0 D.P.2 (fun c => P.gω_off c) (fun c => P.gω_first c)
  -- c4
  have C4 : 1 / 2 * p.ε * C.ell.val * p.gω ≤ vc4 C h := by
    unfold vc4
    have h1 : 1 / 2 * p.ε * C.ell.val ≤ 1 / 2 * h.eps_up.val * C.ell.val :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eup (by norm_num)) D.ell.2.le
    exact mul_le_mul h1 om.1 P.gω0 (mul_nonneg (mul_nonneg (by norm_num) N.E) D.ell.2.le)
  -- inner
  have I : p.s * p.ε * (a + 1 / 2 * (1 + C.t0.val) * p.ω + 1 / 2 * C.t1.val * ksum C.bwd p.gw
      + 1 / 2 * C.t2.val * ksum C.bwd p.gg + 1 / 2 * C.t3.val * ksum C.bwd p.ow) ≤ vinner C h := by
    have br := fadd M (fmul M fi).2
    have br3 := fadd M br.1
    have br2 := fadd M br3.1
    have br1 := fadd M br2.1
    have aUf : h.a_up.IsFin := br1.1
    have e : h.a_up = aUp M C := by rw [R.held]; rfl
    have aub := aup_bound M D Q.up (e ▸ aUf)
    rw [← e] at aub
    have al : 0 < C.a_lo.val := D.speeds.2.2.2.1
    have a0 : 0 ≤ a := le_trans (mul_nonneg (by linarith) al.le) a1
    have ah : 0 ≤ C.a_hi.val := by
      obtain ⟨-, -, -, l1, l2, l3⟩ := D.speeds; linarith
    have au : a ≤ h.a_up.val := by
      refine a2.trans (le_trans (mul_le_mul_of_nonneg_right ?_ ah) aub)
      linarith
    have gWbf : h.gWb.IsFin := area_fin M (fmul M br2.2).2
    have oWbf : h.oWb.IsFin := area_fin M (fmul M br.2).2
    have gG : ksum C.bwd p.w = ksum C.bwd p.w := rfl
    have g1 : ksum C.bwd p.gw ≤ ax C h.gWb.val :=
      (sum_bound M D (fun i => (D.bwd i).1) D.Xg gWb gWbf (c := p.s ^ 2 / C.L0.val)
        (fun i => (P.gw i).trans (le_of_eq (by ring))) (div_nonneg (sq_nonneg _) L0p.le)).trans
        (to_ax C rfl L0p sp.le s1 N.gWb)
    have o1 : ksum C.bwd p.ow ≤ ax C h.oWb.val :=
      (sum_bound M D (fun i => (D.bwd i).1) D.Xo oWb oWbf (c := p.s ^ 2 / C.L0.val)
        (fun i => (P.ow i).trans (le_of_eq (by ring))) (div_nonneg (sq_nonneg _) L0p.le)).trans
        (to_ax C rfl L0p sp.le s1 N.oWb)
    have wo : p.ω ≤ ax C C.omega_sup.val :=
      (P.ω.trans (le_of_eq (by ring))).trans (to_ax C rfl L0p sp.le s1 D.omega_sup.2)
    have gGf : C.t_lo.val ≠ 0 → h.gGb.IsFin := by
      intro c
      have t := (fmul M (fmul M br3.2).1).2
      have first : h.first = false := by
        have e : h.first = open Classical in decide (C.t_lo.val = 0) := by rw [R.held]; rfl
        rw [e]; simpa using c
      unfold gradF at t
      rw [first] at t
      simp only [Bool.false_eq_true, if_false] at t
      unfold gradientE at t
      exact (fmul M (fmul M (fdiv M t)).1).2
    have fl : h.flagB = flag C.bwd := by rw [R.held]; rfl
    have qG := (gg_bound M D p P D.bwd gGb gGf).1
    rw [← fl] at qG
    have g10 : 0 ≤ ksum C.bwd p.gw := ksum_nonneg (fun i => factor_nonneg (D.bwd i).1) P.gw0
    have o10 : 0 ≤ ksum C.bwd p.ow := ksum_nonneg (fun i => factor_nonneg (D.bwd i).1) P.ow0
    have q10 : 0 ≤ ksum C.bwd p.gg := ksum_nonneg (fun i => factor_nonneg (D.bwd i).1) P.gg0
    have t00 := D.t0.2.le
    have t10 := D.t1.2.le
    have t20 := D.t2.2.le
    have t30 := D.t3.2.le
    unfold vinner
    have br0 : 0 ≤ a + 1 / 2 * (1 + C.t0.val) * p.ω + 1 / 2 * C.t1.val * ksum C.bwd p.gw
        + 1 / 2 * C.t2.val * ksum C.bwd p.gg + 1 / 2 * C.t3.val * ksum C.bwd p.ow := by
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (show (0 : ℝ) ≤ 1 + C.t0.val by linarith))
        P.ω0
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t10) g10
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t20) q10
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t30) o10
      linarith
    refine mul_le_mul se ?_ br0 sE0
    have h1 := mul_le_mul_of_nonneg_left wo
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (show (0 : ℝ) ≤ 1 + C.t0.val by linarith))
    have h2 := mul_le_mul_of_nonneg_left g1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t10)
    have h3 := mul_le_mul_of_nonneg_left qG (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t20)
    have h4 := mul_le_mul_of_nonneg_left o1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t30)
    have e3 : 1 / 2 * C.t2.val * (Gq C h.gGb.val * h.flagB.val)
        = 1 / 2 * C.t2.val * Gq C h.gGb.val * h.flagB.val := by ring
    linarith
  rw [e1]
  linarith

/-- Row 2: the exact sum of the held terms is at most `AA°`. -/
private lemma rowAA_le (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {h : Held} (R : Run M C h)
    (N : Nonneg h) (p : Point n) (P : AtPoint C p) (f : ((AAE h).ev M).IsFin) :
    (if C.member then 0 - va2 C h - va3 C h - vd1 C h - vd2 C else 0 - va2 C h - va3 C h) ≤ exactAA C p := by
  have hm : h.member = C.member := by rw [R.held]; rfl
  have L0p : 0 < C.L0.val := lt_of_lt_of_le (by norm_num) D.L0.2.1
  have sp := P.s_pos
  have s1 : p.s ≤ S1 C := P.s_hi
  have S10 : 0 ≤ S1 C := le_trans sp.le s1
  have sE0 : 0 ≤ sE C h := mul_nonneg S10 N.E
  have hfirst : ((a2E h).ev M).IsFin ∧ ((a3E h).ev M).IsFin := by
    unfold AAE at f
    rw [hm] at f
    by_cases m : C.member = true
    · simp only [m, if_true] at f
      have t := fsub M (fsub M (fsub M f).1).1
      exact ⟨(fsub M t.1).2, t.2⟩
    · simp only [m, if_false, Bool.false_eq_true] at f
      have t := fsub M f
      exact ⟨(fsub M t.1).2, t.2⟩
  obtain ⟨fa2, fa3⟩ := hfirst
  have fa := fmul M (fdiv M fa2)
  have eup : p.ε ≤ h.eps_up.val := eps_facts M D R p P (fmul M fa.1).2
  have se : p.s * p.ε ≤ sE C h := mul_le_mul s1 eup P.ε0 S10
  have se0 : 0 ≤ p.s * p.ε := mul_nonneg sp.le P.ε0
  have oWf : h.oWf ∈ graded M C.fwd C.Xo := R.oWf
  have Wf : h.Wf ∈ graded M C.fwd C.XW := R.Wf
  have oF : ksum C.fwd p.ow ≤ ax C h.oWf.val :=
    (sum_bound M D (fun i => (D.fwd i).1) D.Xo oWf (area_fin M fa.2) (c := p.s ^ 2 / C.L0.val)
      (fun i => (P.ow i).trans (le_of_eq (by ring))) (div_nonneg (sq_nonneg _) L0p.le)).trans
      (to_ax C rfl L0p sp.le s1 N.oWf)
  have oF0 : 0 ≤ ksum C.fwd p.ow := ksum_nonneg (fun i => factor_nonneg (D.fwd i).1) P.ow0
  have A2 : p.s * p.ε * ksum C.fwd p.ow / (2 * C.t3.val) ≤ va2 C h :=
    div_mono (mul_le_mul se oF oF0 sE0) (mul_pos two_pos D.t3.2)
  have A3 : p.s ^ 2 * p.μ * ksum C.fwd p.w / (2 * C.t4.val) ≤ va3 C h := by
    have t := fmul M (fdiv M fa3)
    have muf : h.mu_up.IsFin := (fmul M t.1).2
    have Wfin : h.Wf.IsFin := vel_fin M t.2
    have mu := mu_facts M D R p P muf
    have wF : ksum C.fwd p.w ≤ C.t_up.val * S1 C * h.Wf.val := by
      have h1 := sum_bound M D (fun i => (D.fwd i).1) D.XW Wf Wfin (y := p.w) (c := (1 - p.s) * p.s)
        (fun i => P.w i) (mul_nonneg (by linarith [P.t_pos]) sp.le)
      refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul ?_ s1 sp.le D.t_up.2.1) N.Wf)
      linarith [P.s_lo]
    have wF0 : 0 ≤ ksum C.fwd p.w := ksum_nonneg (fun i => factor_nonneg (D.fwd i).1) P.w0
    unfold va3
    refine div_mono ?_ (mul_pos two_pos D.t4.2)
    have h1 : p.s ^ 2 * p.μ ≤ S1 C * S1 C * h.mu_up.val := by
      rw [pow_two]; exact mul_le_mul (mul_le_mul s1 s1 sp.le S10) mu P.μ0 (mul_nonneg S10 S10)
    exact mul_le_mul h1 wF wF0 (mul_nonneg (mul_nonneg S10 S10) N.M)
  have e1 : -(p.s * p.ε) * ksum C.fwd p.ow / (2 * C.t3.val) - p.s ^ 2 * p.μ * ksum C.fwd p.w / (2 * C.t4.val)
      = -(p.s * p.ε * ksum C.fwd p.ow / (2 * C.t3.val)) - p.s ^ 2 * p.μ * ksum C.fwd p.w / (2 * C.t4.val) := by
    ring
  unfold exactAA
  rw [e1]
  by_cases m : C.member = true
  swap
  · simp only [m, if_false, Bool.false_eq_true]
    linarith
  simp only [m, if_true]
  have D1 : p.s * p.ε * p.ω / (2 * C.t0.val) ≤ vd1 C h := by
    have wo : p.ω ≤ ax C C.omega_sup.val :=
      (P.ω.trans (le_of_eq (by ring))).trans (to_ax C rfl L0p sp.le s1 D.omega_sup.2)
    exact div_mono (mul_le_mul se wo P.ω0 sE0) (mul_pos two_pos D.t0.2)
  have D2 : C.rho.val * C.mu_on.val = vd2 C := rfl
  rw [D2]
  linarith

/-- Row 3: the exact sum of the held terms, with `1 - c_mu` put equal to `1 - c'`, is at most `B°`. -/
private lemma rowB_le (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {h : Held} (R : Run M C h)
    (N : Nonneg h) (p : Point n) (P : AtPoint C p) (a : ℝ) (a1 : (1 - 4 * u) * C.a_lo.val ≤ a)
    (a2 : a ≤ (1 + 4 * u) * C.a_hi.val) (Q : Quiet M C h) (S2p : C.t_lo.val = 0 → 0 < S2 C)
    (f : ((BE M h).ev M).IsFin) (c' : ℝ) (c1 : c' ≤ 1) :
    (if C.member then 0 - vb1 C h - vb2 C h - vf1 C h + vf2 C h (1 - c') - vf3 C h - vf4 C h - vf5 C h
      - vf6 C h else 0 - vb1 C h - vb2 C h) ≤ exactB C p C.mF.val a c' := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have hm : h.member = C.member := by rw [R.held]; rfl
  have L0p : 0 < C.L0.val := lt_of_lt_of_le (by norm_num) D.L0.2.1
  have sp := P.s_pos
  have s1 : p.s ≤ S1 C := P.s_hi
  have S10 : 0 ≤ S1 C := le_trans sp.le s1
  have sE0 : 0 ≤ sE C h := mul_nonneg S10 N.E
  have hfirst : ((b1E h).ev M).IsFin ∧ ((b2E h).ev M).IsFin ∧ (C.member = true → ((f1E h).ev M).IsFin ∧
      ((f2E h).ev M).IsFin ∧ ((f3E M h).ev M).IsFin ∧ ((f4E M h).ev M).IsFin ∧ ((f5E M h).ev M).IsFin ∧
      ((f6E h).ev M).IsFin) := by
    unfold BE at f
    rw [hm] at f
    by_cases m : C.member = true
    · simp only [m, if_true] at f
      obtain ⟨f7, t8⟩ := fsub M f
      obtain ⟨f6, t7⟩ := fsub M f7
      obtain ⟨f5, t6⟩ := fsub M f6
      obtain ⟨f4, t5⟩ := fsub M f5
      obtain ⟨f3, t4⟩ := fadd M f4
      obtain ⟨f2, t3⟩ := fsub M f3
      obtain ⟨f1, t2⟩ := fsub M f2
      exact ⟨(fsub M f1).2, t2, fun _ => ⟨t3, t4, t5, t6, t7, t8⟩⟩
    · simp only [m, if_false, Bool.false_eq_true] at f
      have t := fsub M f
      exact ⟨(fsub M t.1).2, t.2, fun c => absurd c m⟩
  obtain ⟨fb1, fb2, fmem⟩ := hfirst
  have fb := fmul M (fmul M (fdiv M fb1)).1
  have eup : p.ε ≤ h.eps_up.val := eps_facts M D R p P (fmul M fb.1).2
  have se : p.s * p.ε ≤ sE C h := mul_le_mul s1 eup P.ε0 S10
  have se0 : 0 ≤ p.s * p.ε := mul_nonneg sp.le P.ε0
  set K := C.L0.val ^ 2 / p.s ^ 2 with hK
  have K0 : 0 ≤ K := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have gGf : h.gGf ∈ graded M C.fwd C.XG := R.gGf
  have gWf : h.gWf ∈ graded M C.fwd C.Xg := R.gWf
  have gAll : h.gAll ∈ graded M C.conj C.Xg := R.gAll
  have firstf : h.first = false ↔ C.t_lo.val ≠ 0 := by
    have e : h.first = open Classical in decide (C.t_lo.val = 0) := by rw [R.held]; rfl
    rw [e]; simp
  have B1 : K * (p.s * p.ε * ksum C.fwd p.gg / (2 * C.t2.val)) ≤ vb1 C h := by
    have vf : C.t_lo.val ≠ 0 → h.gGf.IsFin := by
      intro c
      have t := fb.2
      have first := firstf.2 c
      unfold scaledF scaledE at t
      rw [first] at t
      simp only [Bool.false_eq_true, if_false] at t
      exact (fmul M (fmul M t).1).2
    have fl : h.flagF = flag C.fwd := by rw [R.held]; rfl
    have qF := (gg_bound M D p P D.fwd gGf vf).2 S2p
    rw [← fl] at qF
    have q0 : 0 ≤ ksum C.fwd p.gg := ksum_nonneg (fun i => factor_nonneg (D.fwd i).1) P.gg0
    have h1 := mul_le_mul se qF (mul_nonneg K0 q0) sE0
    have h2 := div_mono h1 (mul_pos two_pos D.t2.2)
    unfold vb1
    refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq (by ring)))
  have gF0 : 0 ≤ ksum C.fwd p.gw := ksum_nonneg (fun i => factor_nonneg (D.fwd i).1) P.gw0
  have gA0 : 0 ≤ ksum C.conj p.gw := ksum_nonneg (fun i => factor_nonneg (D.conj i)) P.gw0
  have gAf : h.gAll.IsFin := (fmul M (fmul M (fdiv M fb2)).1).2
  have gA : ksum C.conj p.gw ≤ p.s ^ 2 / C.L0.val * h.gAll.val :=
    sum_bound M D D.conj D.Xg gAll gAf (c := p.s ^ 2 / C.L0.val)
      (fun i => (P.gw i).trans (le_of_eq (by ring))) (div_nonneg (sq_nonneg _) L0p.le)
  have ss : p.s ^ 2 ≤ S1 C * S1 C := by rw [pow_two]; exact mul_le_mul s1 s1 sp.le S10
  have B2 : K * (ksum C.conj p.gw * ksum C.fwd p.gw / (2 * C.eta.val)) ≤ vb2 C h := by
    have gff : h.gWf.IsFin := (fmul M (fdiv M fb2)).2
    have gF : ksum C.fwd p.gw ≤ p.s ^ 2 / C.L0.val * h.gWf.val :=
      sum_bound M D (fun i => (D.fwd i).1) D.Xg gWf gff (c := p.s ^ 2 / C.L0.val)
        (fun i => (P.gw i).trans (le_of_eq (by ring))) (div_nonneg (sq_nonneg _) L0p.le)
    have h1 := mul_le_mul gA gF gF0 (mul_nonneg (div_nonneg (sq_nonneg _) L0p.le) N.gAll)
    have h2 := mul_le_mul_of_nonneg_left h1 K0
    have e : K * (p.s ^ 2 / C.L0.val * h.gAll.val * (p.s ^ 2 / C.L0.val * h.gWf.val))
        = p.s ^ 2 * (h.gAll.val * h.gWf.val) := by
      rw [hK]; field_simp
    rw [e] at h2
    have h3 := mul_le_mul_of_nonneg_right ss (mul_nonneg N.gAll N.gWf)
    have h4 := div_mono (h2.trans h3) (mul_pos two_pos D.eta.2)
    unfold vb2
    refine le_trans (le_of_eq (by ring)) (h4.trans (le_of_eq (by ring)))
  have e1 : -(p.s * p.ε) * ksum C.fwd p.gg / (2 * C.t2.val)
      - ksum C.conj p.gw * ksum C.fwd p.gw / (2 * C.eta.val)
      = -(p.s * p.ε * ksum C.fwd p.gg / (2 * C.t2.val))
        - ksum C.conj p.gw * ksum C.fwd p.gw / (2 * C.eta.val) := by ring
  unfold exactB
  rw [← hK, e1]
  by_cases m : C.member = true
  swap
  · simp only [m, if_false, Bool.false_eq_true, add_zero]
    have e : K * (-(p.s * p.ε * ksum C.fwd p.gg / (2 * C.t2.val))
          - ksum C.conj p.gw * ksum C.fwd p.gw / (2 * C.eta.val))
        = -(K * (p.s * p.ε * ksum C.fwd p.gg / (2 * C.t2.val)))
          - K * (ksum C.conj p.gw * ksum C.fwd p.gw / (2 * C.eta.val)) := by ring
    rw [e]; linarith
  simp only [m, if_true]
  obtain ⟨ff1, ff2, ff3, ff4, ff5, ff6⟩ := fmem m
  have s2 : S2 C ≤ p.s := P.s_lo
  have s3 := fdiv M ff3
  have t3 := fadd M (fmul M s3).1
  have t31 := fmul M t3.1
  have muf : h.mu_up.IsFin := (fmul M t31.1).2
  have ff : h.frame.IsFin := t31.2
  have mu := mu_facts M D R p P muf
  have Vle : p.s * p.U a ≤ Vf h := by
    have e : h.frame = frameOf M C := by rw [R.held]; rfl
    have fb := (frame_bound M D Q.sh1 Q.sh2 (e ▸ ff)).2 p P a a1 a2
    unfold Vf; rw [e]; exact fb
  have onf : h.OmegaN.IsFin := (fmul M ff2).2
  have eO : h.OmegaN = omegaN M C := by rw [R.held]; rfl
  have onb := omegaN_bound M D Q.om1 Q.om2 Q.omN (eO ▸ onf) a a1
  rw [← eO] at onb
  have ml : h.mu_lo.val ≤ p.μ := by
    have e : h.mu_lo = max0 (weights.functions.real_lower M C.mu) := by rw [R.held]; rfl
    rw [e]; exact (lo_bound M D.mu_rad P.μ_pair P.μ0).2
  have aUf : h.a_up.IsFin := (fadd M (fmul M ff4).2).1
  have eA : h.a_up = aUp M C := by rw [R.held]; rfl
  have aub := aup_bound M D Q.up (eA ▸ aUf)
  rw [← eA] at aub
  have al : 0 < C.a_lo.val := D.speeds.2.2.2.1
  have a0 : 0 ≤ a := le_trans (mul_nonneg (by linarith) al.le) a1
  have ah : 0 ≤ C.a_hi.val := by
    obtain ⟨-, -, -, l1, l2, l3⟩ := D.speeds; linarith
  have au : a ≤ h.a_up.val := by
    refine a2.trans (le_trans (mul_le_mul_of_nonneg_right ?_ ah) aub)
    linarith
  have F1 : K * (p.s * p.ε * p.gω / (2 * (C.ell.val / p.s))) ≤ vf1 C h := by
    have om := (gq_pq M D p P P.gω0 D.P.2 (fun c => P.gω_off c) (fun c => P.gω_first c)).2 S2p
    rw [← hK] at om
    have h1 := mul_le_mul (mul_le_mul se s1 sp.le sE0) om (mul_nonneg K0 P.gω0) (mul_nonneg sE0 S10)
    have h2 := div_mono h1 (mul_pos two_pos D.ell.2)
    have l0 : C.ell.val ≠ 0 := ne_of_gt D.ell.2
    have e : K * (p.s * p.ε * p.gω / (2 * (C.ell.val / p.s))) = p.s * p.ε * p.s * (K * p.gω) / (2 * C.ell.val) := by
      field_simp
    rw [e]; exact h2
  have F2 : vf2 C h (1 - c') ≤ K * ((1 - c') * C.N.val * (C.mF.val * a) * (p.s ^ 2 * p.μ)) := by
    have e : K * ((1 - c') * C.N.val * (C.mF.val * a) * (p.s ^ 2 * p.μ))
        = (1 - c') * C.L0.val ^ 2 * (p.μ * (C.N.val * (C.mF.val * a))) := by
      rw [hK]; field_simp
    rw [e]
    unfold vf2
    have h1 := mul_le_mul ml onb.2 N.ON P.μ0
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (show (0 : ℝ) ≤ 1 - c' by linarith) (sq_nonneg C.L0.val))
    refine le_trans (le_of_eq (by ring)) h2
  have U0 := P.U0 a
  have F3 : K * ((p.s ^ 2 * p.μ * p.U a + p.gμ) ^ 2 / (4 * C.rho.val)) ≤ vf3 C h := by
    have gf : h.gradM.IsFin := (fmul M t3.2).2
    have e : h.gradM = M.mul_rn C.G' C.mu_on := by rw [R.held]; rfl
    have gm : p.gμ ≤ p.s ^ 3 * h.gradM.val / C.L0.val := by
      rw [e]
      exact grad_bound M D.G' D.mu_on (fun c => (P.μ_off c).2) P.gμ (e ▸ gf)
    have le : C.L0.val / p.s * (p.s ^ 2 * p.μ * p.U a + p.gμ) ≤ vf3s C h := by
      have e1 : C.L0.val / p.s * (p.s ^ 2 * p.μ * p.U a + p.gμ)
          = C.L0.val * p.μ * (p.s * p.U a) + C.L0.val / p.s * p.gμ := by field_simp
      rw [e1]
      unfold vf3s
      refine add_le_add ?_ ?_
      · exact mul_le_mul (mul_le_mul_of_nonneg_left mu L0p.le) Vle (mul_nonneg sp.le U0)
          (mul_nonneg L0p.le N.M)
      · have h1 := mul_le_mul_of_nonneg_left gm (div_nonneg L0p.le sp.le)
        have e2 : C.L0.val / p.s * (p.s ^ 3 * h.gradM.val / C.L0.val) = p.s ^ 2 * h.gradM.val := by
          field_simp
        rw [e2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right ss N.G')
    have nn : 0 ≤ C.L0.val / p.s * (p.s ^ 2 * p.μ * p.U a + p.gμ) :=
      mul_nonneg (div_nonneg L0p.le sp.le)
        (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) P.μ0) U0) P.gμ0)
    have h1 := mul_le_mul le le nn (nn.trans le)
    have h2 := div_mono h1 (mul_pos (by norm_num : (0 : ℝ) < 4) D.rho.2)
    have e3 : K * ((p.s ^ 2 * p.μ * p.U a + p.gμ) ^ 2 / (4 * C.rho.val))
        = C.L0.val / p.s * (p.s ^ 2 * p.μ * p.U a + p.gμ) * (C.L0.val / p.s * (p.s ^ 2 * p.μ * p.U a + p.gμ))
          / (4 * C.rho.val) := by
      rw [hK]; ring
    rw [e3]; exact h2
  have F4 : K * (p.s ^ 2 * p.μ * (a + 1 / 2 * C.t4.val * ksum C.bwd p.w)) ≤ vf4 C h := by
    have Wb : h.Wb ∈ graded M C.bwd C.XW := R.Wb
    have Wfin : h.Wb.IsFin := vel_fin M (fmul M (fadd M (fmul M ff4).2).2).2
    have wG : ksum C.bwd p.w ≤ C.t_up.val * S1 C * h.Wb.val := by
      have h1 := sum_bound M D (fun i => (D.bwd i).1) D.XW Wb Wfin (y := p.w) (c := (1 - p.s) * p.s)
        (fun i => P.w i) (mul_nonneg (by linarith [P.t_pos]) sp.le)
      refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul ?_ s1 sp.le D.t_up.2.1) N.Wb)
      linarith [P.s_lo]
    have wG0 : 0 ≤ ksum C.bwd p.w := ksum_nonneg (fun i => factor_nonneg (D.bwd i).1) P.w0
    have e : K * (p.s ^ 2 * p.μ * (a + 1 / 2 * C.t4.val * ksum C.bwd p.w))
        = C.L0.val ^ 2 * p.μ * (a + 1 / 2 * C.t4.val * ksum C.bwd p.w) := by
      rw [hK]; field_simp
    rw [e]
    unfold vf4
    have h1 := mul_le_mul_of_nonneg_left wG (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) D.t4.2.le)
    refine mul_le_mul (mul_le_mul_of_nonneg_left mu (sq_nonneg _)) (add_le_add au h1) ?_
      (mul_nonneg (sq_nonneg _) N.M)
    exact add_nonneg a0 (mul_nonneg (mul_nonneg (by norm_num) D.t4.2.le) wG0)
  have F5 : K * (1 / 2 * C.eta.val * (p.s ^ 2 * p.μ) ^ 2) ≤ vf5 C h := by
    have e : K * (1 / 2 * C.eta.val * (p.s ^ 2 * p.μ) ^ 2)
        = 1 / 2 * C.eta.val * C.L0.val ^ 2 * p.s ^ 2 * (p.μ * p.μ) := by
      rw [hK]; field_simp
    rw [e]
    unfold vf5
    have c0 : 0 ≤ 1 / 2 * C.eta.val * C.L0.val ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) D.eta.2.le) (sq_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left ss c0) (mul_le_mul mu mu P.μ0 N.M) (mul_nonneg P.μ0 P.μ0)
      (mul_nonneg c0 (mul_nonneg S10 S10))
  have F6 : K * (ksum C.conj p.gw ^ 2 / (2 * C.eta.val)) ≤ vf6 C h := by
    have h1 := mul_le_mul gA gA gA0 (mul_nonneg (div_nonneg (sq_nonneg _) L0p.le) N.gAll)
    have h2 := mul_le_mul_of_nonneg_left h1 K0
    have e : K * (p.s ^ 2 / C.L0.val * h.gAll.val * (p.s ^ 2 / C.L0.val * h.gAll.val))
        = p.s ^ 2 * (h.gAll.val * h.gAll.val) := by
      rw [hK]; field_simp
    rw [e] at h2
    have h3 := mul_le_mul_of_nonneg_right ss (mul_nonneg N.gAll N.gAll)
    have h4 := div_mono (h2.trans h3) (mul_pos two_pos D.eta.2)
    unfold vf6
    refine le_trans (le_of_eq (by ring)) h4
  have split : ∀ x y z w v q r s : ℝ, K * (-x - y + (z - w - v - q - r - s))
      = -(K * x) - K * y + (K * z - K * w - K * v - K * q - K * r - K * s) := fun _ _ _ _ _ _ _ _ => by ring
  rw [split]
  linarith

/-- Line 232 and line 233: the six numbers of one pair of levels. -/
private lemma class_bounds (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {q0 : Float64Val}
    (sq : q0 ∈ Lib.rel C.L0.IsFin (8 * u) (C.L0.val ^ 2)) (k : (thd2E M C q0).Kept M)
    (f : (weights.functions.real_lower M C.thp).IsFin ∧ (weights.functions.real_upper M C.thp).IsFin ∧
      ((thd2E M C q0).ev M).IsFin ∧ (weights.functions.real_lower M C.vpp).IsFin ∧
      (weights.functions.real_upper M C.vpp).IsFin ∧ C.vpN.IsFin)
    (o : Out) (e1 : o.th_lo = weights.functions.real_lower M C.thp)
    (e2 : o.th_up = weights.functions.real_upper M C.thp) (e3 : o.th_d2 = (thd2E M C q0).ev M)
    (e4 : o.vp_lo = weights.functions.real_lower M C.vpp) (e5 : o.vp_up = weights.functions.real_upper M C.vpp)
    (e6 : o.vp_d2 = C.vpN) (q : Angle) (A : AtAngle C q) : ClassBounds C o q := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f
  obtain ⟨-, l1⟩ := weights.functions.real_lower.contract M C.thp q.θ A.th_rad A.th_pair
  obtain ⟨-, -, a1, -, a2⟩ := l1 f1
  obtain ⟨-, -, b1, -, b2⟩ := weights.functions.real_upper.contract M C.thp q.θ A.th_rad A.th_pair f2
  obtain ⟨-, l2⟩ := weights.functions.real_lower.contract M C.vpp q.ϖ A.vp_rad A.vp_pair
  obtain ⟨-, -, c1, -, c2⟩ := l2 f4
  obtain ⟨-, -, d1, -, d2⟩ := weights.functions.real_upper.contract M C.vpp q.ϖ A.vp_rad A.vp_pair f5
  refine
    { finite := by rw [e1, e2, e3, e4, e5, e6]; exact ⟨f1, f2, f3, f4, f5, f6⟩
      th_lo := by rw [e1]; exact a1
      th_up := by rw [e2]; exact b1
      th_lo_size := by rw [e1]; exact a2 rfl
      th_up_size := by rw [e2]; exact b2 rfl
      th_d2 := ?_
      vp_lo := by rw [e4]; exact c1
      vp_up := by rw [e5]; exact d1
      vp_lo_size := by rw [e4]; exact c2 rfl
      vp_up_size := by rw [e5]; exact d2 rfl
      vp_d2 := by rw [e6]; exact A.dD' f6 }
  intro s s0 s1
  rw [e3]
  have f3' := fdiv M f3
  have thf : C.thN.IsFin := (fmul M f3').1
  have dD := A.dD thf
  have thN0 : 0 ≤ C.thN.val := le_trans (mul_nonneg (by linarith) A.D0) dD
  obtain ⟨qf, -, gq, -⟩ := sq_facts M D sq
  have L2 : 0 < C.L0.val ^ 2 := pow_pos (lt_of_lt_of_le (by norm_num) D.L0.2.1) 2
  have S0 : 0 ≤ 1 - C.t_lo.val := by linarith [D.t_lo.2.2]
  have gs : Gd M 1 (1 - C.t_lo.val) (.f (sOf M C.t_lo)) :=
    Gd.leaf S0 fun _ => (sOf_facts M D.t_lo.1 D.t_lo.2.1 D.t_lo.2.2).2.1
  have g : Gd M 14 (C.thN.val * ((1 - C.t_lo.val) * (1 - C.t_lo.val)) / C.L0.val ^ 2) (thd2E M C q0) :=
    (((g_x M thN0).mul (gs.mul gs)).div gq L2 qf).mono (by norm_num)
  have w := (g.2 k f3).ge g.1
  refine le_trans ?_ w
  set S := 1 - C.t_lo.val with hS
  have h1 : (1 + 49 * u) * q.D ≤ (1 - 14 * u) * C.thN.val := by
    have h2 := mul_le_mul_of_nonneg_left dD (show (0 : ℝ) ≤ 1 - 14 * u by linarith)
    have h3 : 1 + 49 * u ≤ (1 - 14 * u) * (1 + 70 * u) := by
      have e : (1 - 14 * u) * (1 + 70 * u) = 1 + 49 * u + u * (7 - 980 * u) := by ring
      have := mul_nonneg hu0 (show (0 : ℝ) ≤ 7 - 980 * u by linarith)
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 A.D0
    linarith
  have ss : s ^ 2 ≤ S * S := by rw [pow_two]; exact mul_le_mul s1 s1 s0 S0
  have e : ((14 : ℕ) : ℝ) = 14 := by norm_num
  rw [e]
  have h5 := mul_le_mul h1 (div_le_div_of_nonneg_right ss L2.le) (div_nonneg (sq_nonneg _) L2.le)
    (mul_nonneg (show (0 : ℝ) ≤ 1 - 14 * u by linarith) thN0)
  refine le_trans (le_of_eq (by ring)) (h5.trans (le_of_eq (by ring)))

/-- What a row of the run gives, from `row_lemma`. -/
private lemma row_of (M : ArithModel) {X T : FE} {Z : FE} {f : Float64Val} {K : ℕ} {Xs Ts : ℝ} (hK : K ≤ 37)
    (I : RowIn M K X T Xs Ts) (hz : (Z.ev M).IsFin → (Z.ev M).val = 0) (hf : f.IsFin ∧ 1 ≤ f.val)
    (k1 : (rowE M X Z f).Kept M) (k2 : (quotE M X T Z f).Kept M) (fin : ((rowE M X Z f).ev M).IsFin)
    (test : ((quotE M X T Z f).ev M).le float64One) :
    ((rowE M X Z f).ev M).val ≤ Xs - (90060 - 1002 * (K + 1)) * u * (|(X.ev M).val| + f.val) ∧
    |((rowE M X Z f).ev M).val| + f.val ≤ (1 + 1 / 10 ^ 9) * (|(X.ev M).val| + f.val) ∧
    Ts ≤ 10002 / 10 * (|(X.ev M).val| + f.val) ∧
    |(X.ev M).val| + f.val ≤ (1 + 1 / 10 ^ 9) * (|((rowE M X Z f).ev M).val| + f.val) := by
  have kx : X.Kept M := k1.1.1
  have kT : T.Kept M := k2.1.2.1.1
  exact row_lemma M X T Z f hK I.sx I.gt (fun xf => ⟨I.tnn kx xf, kT⟩) hz hf kx k1 k2 fin test

/-- The values of a run at a point of the cell are not negative. -/
private lemma nonneg_of (M : ArithModel) {n : ℕ} {C : Cell n} (D : Data M C) {h : Held} (R : Run M C h)
    (Q : Quiet M C h) (p : Point n) (P : AtPoint C p) (a : ℝ) (a1 : (1 - 4 * u) * C.a_lo.val ≤ a) : Nonneg h := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have on0 : 0 ≤ C.eps_on.val := by rcases D.eps_on.2 with c | c <;> rw [c] <;> norm_num
  have mon0 : 0 ≤ C.mu_on.val := by rcases D.mu_on.2 with c | c <;> rw [c] <;> norm_num
  have eE : h.eps_up = M.mul_rn (weights.functions.real_upper M C.eps) C.eps_on := by rw [R.held]; rfl
  have eM : h.mu_up = M.mul_rn (weights.functions.real_upper M C.mu) C.mu_on := by rw [R.held]; rfl
  have eEl : h.eps_lo = max0 (weights.functions.real_lower M C.eps) := by rw [R.held]; rfl
  have eMl : h.mu_lo = max0 (weights.functions.real_lower M C.mu) := by rw [R.held]; rfl
  have eG : h.gradE = M.mul_rn C.G C.eps_on := by rw [R.held]; rfl
  have eG' : h.gradM = M.mul_rn C.G' C.mu_on := by rw [R.held]; rfl
  have ea : h.a_up = aUp M C := by rw [R.held]; rfl
  have eO : h.OmegaN = omegaN M C := by rw [R.held]; rfl
  have ef : h.frame = frameOf M C := by rw [R.held]; rfl
  have eF : h.flagF = flag C.fwd := by rw [R.held]; rfl
  have eB : h.flagB = flag C.bwd := by rw [R.held]; rfl
  have fw := fun i => (D.fwd i).1
  have bw := fun i => (D.bwd i).1
  refine
    { E := val_nonneg_of fun f => le_trans P.ε0 (eps_facts M D R p P f)
      M := val_nonneg_of fun f => le_trans P.μ0 (mu_facts M D R p P f)
      El := by rw [eEl]; exact (lo_bound M D.eps_rad P.ε_pair P.ε0).1
      Ml := by rw [eMl]; exact (lo_bound M D.mu_rad P.μ_pair P.μ0).1
      G := by rw [eG]; exact mul_nonneg_val M D.G on0
      G' := by rw [eG']; exact mul_nonneg_val M D.G' mon0
      aU := val_nonneg_of fun f => ?_
      ON := val_nonneg_of fun f => ?_
      frame := val_nonneg_of fun f => ?_
      Wf := (graded_facts M D fw D.XW R.Wf).1
      gWf := (graded_facts M D fw D.Xg R.gWf).1
      oWf := (graded_facts M D fw D.Xo R.oWf).1
      gGf := (graded_facts M D fw D.XG R.gGf).1
      Wb := (graded_facts M D bw D.XW R.Wb).1
      gWb := (graded_facts M D bw D.Xg R.gWb).1
      oWb := (graded_facts M D bw D.Xo R.oWb).1
      gGb := (graded_facts M D bw D.XG R.gGb).1
      gAll := (graded_facts M D D.conj D.Xg R.gAll).1
      flagF := by rw [eF]; exact flag_nonneg _
      flagB := by rw [eB]; exact flag_nonneg _ }
  · have ah : 0 ≤ C.a_hi.val := by
      obtain ⟨-, -, -, l1, l2, l3⟩ := D.speeds; linarith
    rw [ea] at f ⊢
    exact le_trans (mul_nonneg (by linarith) ah) (aup_bound M D Q.up f)
  · rw [eO] at f ⊢
    exact (omegaN_bound M D Q.om1 Q.om2 Q.omN f a a1).1
  · rw [ef] at f ⊢
    exact (frame_bound M D Q.sh1 Q.sh2 f).1

/-- **`tail_enclosures`, lines 98-235, one mesh cell, one side, one class**, for data in which the six doubles
`2 t0 … 2 t4`, `2 eta` are finite (`Data.d0 … deta`; the page assumes nothing on them, its step 1a is not proved
here). Every result of the step gives: the constant and the two speeds of the tests; `L0^2` within `8u`; at EVERY
point of the cell (`AtPoint`) and for every speed `a` up to `4u` outside `[a_lo, a_hi]`, with `Omega1 = m a`, the
four inequalities of conclusion 6; at every angular point the bounds of conclusion 7. -/
theorem tail_enclosures.contract_of_finite_doubles (M : ArithModel) {n : ℕ} (C : Cell n) (D : Data M C)
    (cform : ℝ) (cf : 0 ≤ cform) (c0lo : (1 - u) * cform ≤ C.c0.val) (o : Out) (ho : o ∈ tail_enclosures M C) :
    (o.c.IsFin ∧ (1 + 7 * u) * cform ≤ o.c.val) ∧
    (o.a_up.IsFin → (1 + 90000 * u) * C.a_hi.val ≤ o.a_up.val) ∧
    (o.Omega1.IsFin → o.Omega1.val ≤ (1 - 90000 * u) * (C.mF.val * C.a_lo.val)) ∧
    (o.L0sq.IsFin ∧ |o.L0sq.val - C.L0.val ^ 2| ≤ 8 * u * C.L0.val ^ 2) ∧
    (∀ p : Point n, AtPoint C p → ∀ a : ℝ, (1 - 4 * u) * C.a_lo.val ≤ a → a ≤ (1 + 4 * u) * C.a_hi.val →
      RowBounds M C o p a) ∧
    (∀ q : Angle, AtAngle C q → ClassBounds C o q) := by
  have hu : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  unfold tail_enclosures at ho
  obtain ⟨L0sq, hsq, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨cubeP, hcP, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨cubeB, hcB, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨Wf, h1, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨gWf, h2, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨oWf, h3, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨gGf, h4, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨Wb, h5, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨gWb, h6, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨oWb, h7, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨gGb, h8, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨gAll, h9, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨_, hc, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨_, Q, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨_, hfin, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨_, htest, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨_, hcl, ho⟩ := Prog.mem_bind.1 ho
  rw [Prog.mem_pure] at ho
  rw [Prog.mem_require] at hc Q hfin htest hcl
  set h := heldOf M C L0sq cubeP cubeB Wf gWf oWf gGf Wb gWb oWb gGb gAll with hh
  have R : Run M C h := ⟨rfl, hsq, hcP, hcB, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have eq : h.L0sq = L0sq := rfl
  subst ho
  have cfin := c_fin M D hc
  obtain ⟨sqf, sqe, -, sq99⟩ := sq_facts M D hsq
  refine ⟨⟨cfin, c_bound M Q.c cform cf c0lo cfin⟩, fun f => aup_bound M D Q.up f,
    fun f => (omega_bound M D Q.om1 Q.om2 f).2, ⟨sqf, sqe⟩, fun p P a a1 a2 => ?_,
    fun q A => class_bounds M D hsq Q.d2 hcl _ rfl rfl rfl rfl rfl rfl q A⟩
  have N : Nonneg h := nonneg_of M D R Q p P a a1
  obtain ⟨f0, f1, f2, f3⟩ := hfin
  obtain ⟨t1, t2, t3⟩ := htest
  have hz : ((zeroE h).ev M).IsFin → ((zeroE h).ev M).val = 0 := zero_val M h
  have one1 : float64One.IsFin ∧ 1 ≤ float64One.val := ⟨trivial, by rw [val_float64One]⟩
  have Lf : h.L0sq.IsFin ∧ 1 ≤ h.L0sq.val := ⟨sqf, by rw [eq]; linarith⟩
  have XB : ((BE M h).ev M).IsFin := (rowE_fin M f3).1
  have S2p : C.t_lo.val = 0 → 0 < S2 C := by
    intro c0
    have hm : h.member = C.member := rfl
    have fb1 : ((b1E h).ev M).IsFin := by
      have XB' := XB
      unfold BE at XB'
      rw [hm] at XB'
      by_cases m : C.member = true
      · simp only [m, if_true] at XB'
        have t := fsub M (fsub M (fsub M (fsub M XB').1).1).1
        have t' := fadd M t.1
        exact (fsub M (fsub M (fsub M t'.1).1).1).2
      · simp only [m, if_false, Bool.false_eq_true] at XB'
        exact (fsub M (fsub M XB').1).2
    have t := (fmul M (fmul M (fdiv M fb1)).1).2
    have first : h.first = true := by
      have e : h.first = open Classical in decide (C.t_lo.val = 0) := rfl
      rw [e]; simpa using c0
    unfold scaledF scaledE at t
    rw [first] at t
    simp only [if_true] at t
    have es : h.s_lo = sOf M C.t_up := rfl
    obtain ⟨sf, sw, s0, -⟩ := sOf_facts M D.t_up.1 D.t_up.2.1 D.t_up.2.2
    have S20 : 0 ≤ S2 C := by unfold S2; linarith [D.t_up.2.2]
    refine lt_of_le_of_ne S20 fun c => ?_
    have z : (sOf M C.t_up).val = 0 := by
      have h1 := sw.2
      rw [pow_one, show 1 - C.t_up.val = 0 by unfold S2 at c; exact c.symm] at h1
      exact le_antisymm (nonpos_of_mul_nonpos_left h1 one_sub_u_pos) s0
    have t' : (M.div_rn (M.mul_rn h.g h.L0sq) (M.mul_rn h.s_lo h.s_lo)).IsFin := t
    have nf : (M.mul_rn h.g h.L0sq).IsFin := div_rn_isFin_left M t'
    rw [es] at t'
    have df : (M.mul_rn (sOf M C.t_up) (sOf M C.t_up)).IsFin := by
      rw [mul_rn_finite M sf sf, z, mul_zero, roundRNVal_isFin_iff, rn_zero, abs_zero]
      exact omegaMax_nonneg
    refine div_rn_ne_zero M nf df t' ?_
    rw [mul_rn_val M df, z, mul_zero, rn_zero]
  obtain ⟨TsA, IA⟩ := rowA_in M D R N
  obtain ⟨TsAA, IAA⟩ := rowAA_in M D R N
  have IB := rowB_in M D R N S2p
  have rA := row_of M (Z := zeroE h) (f := float64One) le_rfl IA hz one1 Q.r1 Q.q1 f1 t1
  have rAA := row_of M (Z := zeroE h) (f := float64One) (by norm_num) IAA hz one1 Q.r2 Q.q2 f2 t2
  have rB := row_of M (Z := zeroE h) (f := h.L0sq) (by norm_num) IB hz Lf Q.r3 Q.q3 f3 t3
  have r0 := row0_bound M D R N p P Q.r0 f0
  have XA := rowE_fin M f1
  have XAA := rowE_fin M f2
  have mA := rowA_le M D R N p P a a1 a2 Q XA.1
  have mAA := rowAA_le M D R N p P XAA.1
  have vone : float64One.val = 1 := val_float64One
  -- the moduli of row 3
  have W3 : 0 ≤ |((BE M h).ev M).val| + h.L0sq.val := add_nonneg (abs_nonneg _) (le_trans zero_le_one Lf.2)
  have Lq := abs_le.1 sqe
  have L2 : 100 ≤ C.L0.val ^ 2 := by
    rw [pow_two]; exact le_trans (by norm_num) (mul_le_mul D.L0.2.1 D.L0.2.1 (by norm_num) (le_trans (by norm_num) D.L0.2.1))
  have Lup : L0sq.val ≤ (1 + 8 * u) * C.L0.val ^ 2 := by linarith [Lq.2]
  have Llo : (1 - 8 * u) * C.L0.val ^ 2 ≤ L0sq.val := by linarith [Lq.1]
  have Ts1001 : moduli3 C h ≤ 1001 * (|((rowE M (BE M h) (zeroE h) h.L0sq).ev M).val| + C.L0.val ^ 2) := by
    have h1 := rB.2.2.1
    have h2 := rB.2.2.2
    set y := |((rowE M (BE M h) (zeroE h) h.L0sq).ev M).val| with hy
    have y0 : 0 ≤ y := abs_nonneg _
    refine h1.trans ?_
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 10002 / 10 by norm_num)
    refine h3.trans ?_
    have h4 : y + h.L0sq.val ≤ (1 + 8 * u) * (y + C.L0.val ^ 2) := by
      rw [eq]
      have := mul_nonneg hu0 y0
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 10002 / 10 * (1 + 1 / 10 ^ 9) by norm_num)
    have h6 : 10002 / 10 * (1 + 1 / 10 ^ 9) * (1 + 8 * u) ≤ 1001 := by
      have e : u = 1 / 2 ^ 53 := by unfold u; norm_num
      rw [e]; norm_num
    have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ y + C.L0.val ^ 2 by
      have := sq_nonneg C.L0.val; linarith)
    linarith
  refine
    { finite := ⟨f0, f1, f2, f3⟩
      th_nonneg := r0.1
      row0 := r0.2
      row1 := ?_
      row2 := ?_
      row3 := fun c' c1 cc => ?_
      moduli := ⟨h, R, Ts1001⟩ }
  · change ((rowE M (AE M h) (zeroE h) float64One).ev M).val ≤ _ - 49000 * u * (|((rowE M (AE M h) (zeroE h)
      float64One).ev M).val| + 1)
    have h1 := rA.1
    have h2 := rA.2.1
    rw [vone] at h1 h2
    set y := ((rowE M (AE M h) (zeroE h) float64One).ev M).val with hy
    set W := |((AE M h).ev M).val| + 1 with hW
    have W0 : 0 ≤ W := by rw [hW]; positivity
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (show (0 : ℝ) ≤ 49000 by norm_num) hu0)
    have h4 : 49000 * u * ((1 + 1 / 10 ^ 9) * W) ≤ (90060 - 1002 * ((37 : ℕ) + 1)) * u * W := by
      have e : 49000 * u * ((1 + 1 / 10 ^ 9) * W) = (49000 * (1 + 1 / 10 ^ 9)) * (u * W) := by ring
      have e2 : (90060 - 1002 * (((37 : ℕ) : ℝ) + 1)) * u * W = 51984 * (u * W) := by push_cast; ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hu0 W0)
    clear * - h1 h3 h4 mA
    have k1 : y ≤ exactA C p C.mF.val a - (90060 - 1002 * (((37 : ℕ) : ℝ) + 1)) * u * W := le_trans h1 (sub_le_sub_right mA _)
    have k2 := le_trans h3 h4
    linarith only [k1, k2]
  · change ((rowE M (AAE h) (zeroE h) float64One).ev M).val ≤ _ - 69000 * u * (|((rowE M (AAE h) (zeroE h)
      float64One).ev M).val| + 1)
    have h1 := rAA.1
    have h2 := rAA.2.1
    rw [vone] at h1 h2
    set y := ((rowE M (AAE h) (zeroE h) float64One).ev M).val with hy
    set W := |((AAE h).ev M).val| + 1 with hW
    have W0 : 0 ≤ W := by rw [hW]; positivity
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (show (0 : ℝ) ≤ 69000 by norm_num) hu0)
    have h4 : 69000 * u * ((1 + 1 / 10 ^ 9) * W) ≤ (90060 - 1002 * ((14 : ℕ) + 1)) * u * W := by
      have e : 69000 * u * ((1 + 1 / 10 ^ 9) * W) = (69000 * (1 + 1 / 10 ^ 9)) * (u * W) := by ring
      have e2 : (90060 - 1002 * (((14 : ℕ) : ℝ) + 1)) * u * W = 75030 * (u * W) := by push_cast; ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hu0 W0)
    clear * - h1 h3 h4 mAA
    have k1 : y ≤ exactAA C p - (90060 - 1002 * (((14 : ℕ) : ℝ) + 1)) * u * W := le_trans h1 (sub_le_sub_right mAA _)
    have k2 := le_trans h3 h4
    linarith only [k1, k2]
  · change ((rowE M (BE M h) (zeroE h) h.L0sq).ev M).val ≤ _ - 51000 * u * (|((rowE M (BE M h) (zeroE h)
      h.L0sq).ev M).val| + C.L0.val ^ 2)
    have h1 := rB.1
    have h2 := rB.2.1
    have h3 := rB.2.2.1
    have mB := rowB_le M D R N p P a a1 a2 Q S2p XB c' c1
    set y := ((rowE M (BE M h) (zeroE h) h.L0sq).ev M).val with hy
    set W := |((BE M h).ev M).val| + h.L0sq.val with hW
    have W0 : 0 ≤ W := W3
    -- the change of `c_mu`
    have change : (if C.member then 0 - vb1 C h - vb2 C h - vf1 C h + vf2 C h (1 - C.c_mu.val) - vf3 C h - vf4 C h
          - vf5 C h - vf6 C h else 0 - vb1 C h - vb2 C h)
        ≤ exactB C p C.mF.val a c' + 9 * u * (10002 / 10 * W) := by
      have k0 : 0 ≤ 1 - C.c_mu.val := by linarith [D.c_mu.2.2]
      have TW0 : 0 ≤ 9 * u * (10002 / 10 * W) :=
        mul_nonneg (mul_nonneg (by norm_num) hu0) (mul_nonneg (by norm_num) W0)
      by_cases m : C.member = true
      swap
      · simp only [m, if_false, Bool.false_eq_true] at mB ⊢
        linarith
      simp only [m, if_true] at mB ⊢
      have diff : vf2 C h (1 - C.c_mu.val) - vf2 C h (1 - c') ≤ 9 * u * vf2 C h (1 - C.c_mu.val) := by
        have base : 0 ≤ C.L0.val ^ 2 * h.mu_lo.val * h.OmegaN.val :=
          mul_nonneg (mul_nonneg (sq_nonneg _) N.Ml) N.ON
        have h4 := mul_le_mul_of_nonneg_right (show (1 - C.c_mu.val) - (1 - c') ≤ 9 * u * (1 - C.c_mu.val) by
          linarith [(abs_le.1 cc).1]) base
        unfold vf2
        linarith
      have le : vf2 C h (1 - C.c_mu.val) ≤ moduli3 C h := by
        have G := rowB_in M D R N S2p
        have g1 := (g_b1 M D R N S2p).1
        have g2 := (g_b2 M D R N).1
        have e1 := (g_f1 M D R N S2p).1
        have e3 := (g_f3 M D R N).1
        have e4 := (g_f4 M D R N).1
        have e5 := (g_f5 M D R N).1
        have e6 := (g_f6 M D R N).1
        unfold moduli3
        simp only [m, if_true]
        linarith
      have h5 := mul_le_mul_of_nonneg_left (le.trans h3) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) hu0)
      linarith
    have far : y ≤ exactB C p C.mF.val a c' + 9 * u * (10002 / 10 * W)
        - (90060 - 1002 * ((28 : ℕ) + 1)) * u * W := le_trans h1 (sub_le_sub_right change _)
    have size : |y| + C.L0.val ^ 2 ≤ (1 + 1 / 10 ^ 6) * W := by
      have h4 : C.L0.val ^ 2 ≤ (1 + 1 / 10 ^ 7) * h.L0sq.val := by
        rw [eq]
        have h5 := mul_le_mul_of_nonneg_left Llo (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 7 by norm_num)
        have h6 : 1 ≤ (1 + 1 / 10 ^ 7) * (1 - 8 * u) := by
          have e : u = 1 / 2 ^ 53 := by unfold u; norm_num
          rw [e]; norm_num
        have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg C.L0.val)
        linarith
      have y0 := abs_nonneg y
      have h8 : |y| + C.L0.val ^ 2 ≤ (1 + 1 / 10 ^ 7) * (|y| + h.L0sq.val) := by linarith
      refine h8.trans ((mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 7 by norm_num)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) W0
    have h9 := mul_le_mul_of_nonneg_left size (mul_nonneg (show (0 : ℝ) ≤ 51000 by norm_num) hu0)
    have h10 : 51000 * u * ((1 + 1 / 10 ^ 6) * W) + 9 * u * (10002 / 10 * W)
        ≤ (90060 - 1002 * ((28 : ℕ) + 1)) * u * W := by
      have e : 51000 * u * ((1 + 1 / 10 ^ 6) * W) + 9 * u * (10002 / 10 * W)
          = (51000 * (1 + 1 / 10 ^ 6) + 9 * (10002 / 10)) * (u * W) := by ring
      have e2 : (90060 - 1002 * (((28 : ℕ) : ℝ) + 1)) * u * W = 61002 * (u * W) := by push_cast; ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hu0 W0)
    linarith

/-! ### Examples: the assumptions of the four methods and of `coefficient_bounds` can hold together -/

private lemma ex_round (M : ArithModel) {x : ℝ} {c : Float64Val} (hc : c.IsFin) (h : x = c.val) :
    roundRNVal M.rn M.rn_mem x = c := by
  subst h
  have r : M.rn c.val = c.val := rn_of_unbounded M (isFloat64Unbounded_val hc)
  have f : (roundRNVal M.rn M.rn_mem c.val).IsFin := by
    rw [roundRNVal_isFin_iff, r]; exact abs_val_le_omegaMax hc
  exact eq_of_isFin_val f hc (by rw [roundRNVal_val M f, r])

private lemma ex_sOf (M : ArithModel) : sOf M float64Zero = float64One := by
  unfold sOf
  rw [sub_rn_finite M isFin_float64One isFin_float64Zero]
  exact ex_round M isFin_float64One (by rw [val_float64One, val_float64Zero, sub_zero])

private lemma ex_mul11 (M : ArithModel) : M.mul_rn float64One float64One = float64One := by
  rw [mul_rn_finite M isFin_float64One isFin_float64One]
  exact ex_round M isFin_float64One (by rw [val_float64One, mul_one])

private lemma ex_mul10 (M : ArithModel) : M.mul_rn float64One float64Zero = float64Zero := by
  rw [mul_rn_finite M isFin_float64One isFin_float64Zero]
  exact ex_round M isFin_float64Zero (by rw [val_float64Zero, mul_zero])

private lemma ex_mul01 (M : ArithModel) : M.mul_rn float64Zero float64One = float64Zero := by
  rw [mul_rn_finite M isFin_float64Zero isFin_float64One]
  exact ex_round M isFin_float64Zero (by rw [val_float64Zero, zero_mul])

private lemma ex_mul00 (M : ArithModel) : M.mul_rn float64Zero float64Zero = float64Zero := by
  rw [mul_rn_finite M isFin_float64Zero isFin_float64Zero]
  exact ex_round M isFin_float64Zero (by rw [val_float64Zero, mul_zero])

private lemma ex_add00 (M : ArithModel) : M.add_rn float64Zero float64Zero = float64Zero := by
  rw [add_rn_finite M isFin_float64Zero isFin_float64Zero]
  exact ex_round M isFin_float64Zero (by rw [val_float64Zero, add_zero])

private lemma ex_sub00 (M : ArithModel) : M.sub_rn float64Zero float64Zero = float64Zero := by
  rw [sub_rn_finite M isFin_float64Zero isFin_float64Zero]
  exact ex_round M isFin_float64Zero (by rw [val_float64Zero, sub_zero])

private lemma ex_zero_margin (M : ArithModel) : M.mul_rn float64Zero (NSOrbit.Rnd5a.margin M) = float64Zero := by
  rw [mul_rn_finite M isFin_float64Zero (margin_bounds M).1]
  exact ex_round M isFin_float64Zero (by rw [val_float64Zero, zero_mul])

private lemma ex_small0 (r : Float64Val) : Monitor.small 0 r = false := by
  rw [Monitor.small_eq_false]; exact fun _ _ => rfl

private lemma ex_small1 : Monitor.small 1 float64One = false := by
  rw [Monitor.small_eq_false, val_float64One]
  intro _ h
  have le1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |(1 : ℝ)| :=
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-1000 : ℤ) ≤ 0 by norm_num)).trans
      (by rw [zpow_zero, abs_one])
  exact absurd h (not_lt.2 le1)

private lemma ex_div01 (M : ArithModel) : M.div_rn float64Zero float64One = float64Zero := by
  rw [div_rn_finite M isFin_float64Zero isFin_float64One (by rw [val_float64One]; exact one_ne_zero)]
  exact ex_round M isFin_float64Zero (by rw [val_float64Zero, zero_div])

/-- `area`: `t_lo = 0`, `h = 0`, `L0 = 1`. -/
example (M : ArithModel) := TailEnclosures.area.contract M (t_lo := float64Zero) (h := float64Zero) (L0 := float64One)
  ⟨isFin_float64Zero, by simp [val_float64Zero], by simp [val_float64Zero]⟩
  ⟨isFin_float64Zero, by simp [val_float64Zero]⟩ ⟨isFin_float64One, by simp [val_float64One]⟩
  (by
    rw [ex_sOf]
    simp [areaE, FE.Kept, FE.ev, ex_mul11, ex_mul10, val_float64One, val_float64Zero, ex_small0, ex_small1])

/-- `velocity`: `t_lo = t_up = 0`, `h = 0`. -/
example (M : ArithModel) := TailEnclosures.velocity.contract M (t_lo := float64Zero) (t_up := float64Zero)
  (h := float64Zero) ⟨isFin_float64Zero, by simp [val_float64Zero], by simp [val_float64Zero]⟩
  ⟨isFin_float64Zero, by simp [val_float64Zero], by simp [val_float64Zero]⟩
  ⟨isFin_float64Zero, by simp [val_float64Zero]⟩
  (by
    rw [ex_sOf]
    simp [velocityE, FE.Kept, FE.ev, ex_mul01, ex_mul00, val_float64One, val_float64Zero, ex_small0])

/-- A result of `gradient` exists if the monitor counts nothing for every result of the cube. -/
theorem TailEnclosures.gradient.exists_result (M : ArithModel) (first : Bool) (g s_up h inv_t L0sq : Float64Val)
    (quiet : ∀ cube : Float64Val, first = false → (gradientE cube h inv_t L0sq).Kept M) :
    ∃ v, v ∈ TailEnclosures.gradient M first g s_up h inv_t L0sq := by
  have h8 : u ≤ 8 * u := by have := u_nonneg; linarith
  obtain ⟨cube, hc⟩ := Lib.exists_rel (ok := s_up.IsFin) (y := s_up.val ^ 3) h8
  exact ⟨_, Prog.mem_bind.2 ⟨cube, hc, Prog.mem_bind.2 ⟨(), quiet cube, Prog.mem_pure.2 rfl⟩⟩⟩

/-- `gradient`: a first ring with `t_lo = 0`, `L0 = 1`. -/
example (M : ArithModel) : ∃ v, v ∈ TailEnclosures.gradient M true float64Zero (sOf M float64Zero) float64Zero
      (invT M float64Zero) float64One ∧ v = float64Zero := by
  obtain ⟨v, hv⟩ := TailEnclosures.gradient.exists_result M true float64Zero (sOf M float64Zero) float64Zero
    (invT M float64Zero) float64One (fun _ e => by cases e)
  refine ⟨v, hv, ?_⟩
  exact (TailEnclosures.gradient.contract M (t_lo := float64Zero) (L0 := 1)
    ⟨isFin_float64Zero, by simp [val_float64Zero], by simp [val_float64Zero]⟩
    ⟨isFin_float64Zero, by simp [val_float64Zero]⟩ one_pos
    ⟨isFin_float64One, by simp [val_float64One, u_nonneg]⟩ hv).1.1 rfl

/-- `scaled_gradient`: a first ring with `t_lo = t_up = 0`, `g = h = 0`, `L0 = 1`. -/
example (M : ArithModel) := TailEnclosures.scaled_gradient.contract M (first := true) (g := float64Zero)
  (t_lo := float64Zero) (t_up := float64Zero) (h := float64Zero) (L0sq := float64One) (L0 := 1)
  ⟨isFin_float64Zero, by simp [val_float64Zero], by simp [val_float64Zero]⟩
  ⟨isFin_float64Zero, by simp [val_float64Zero], by simp [val_float64Zero]⟩
  ⟨isFin_float64Zero, by simp [val_float64Zero]⟩ ⟨isFin_float64Zero, by simp [val_float64Zero]⟩ one_pos
  ⟨isFin_float64One, by simp [val_float64One, u_nonneg]⟩
  (by
    rw [ex_sOf]
    simp [scaledE, FE.Kept, FE.ev, ex_mul11, ex_mul01, ex_div01, val_float64One, val_float64Zero, ex_small0,
      ex_small1])

/-- `coefficient_bounds`: all rows and class numbers 0, `c = w0 = 0`, `t_lo = t_up = 0`, `L0 = 1`. -/
example (M : ArithModel) := CertificateCells.coefficient_bounds.contract M
  (U0 := float64Zero) (U1 := float64Zero) (U2 := float64Zero) (U3 := float64Zero) (M0 := float64Zero)
  (M1 := float64Zero) (M2 := float64Zero) (M3 := float64Zero) (th_lo := float64Zero) (th_up := float64Zero)
  (th_d2 := float64Zero) (vp_lo := float64Zero) (vp_up := float64Zero) (vp_d2 := float64Zero) (c := float64Zero)
  (w0 := float64Zero) (L0sq := float64One) (t_lo := float64Zero) (t_up := float64Zero) (L0 := 1)
  ⟨isFin_float64Zero, by simp [val_float64Zero], by simp [val_float64Zero]⟩
  ⟨isFin_float64Zero, by simp [val_float64Zero], by simp [val_float64Zero]⟩ one_pos
  ⟨isFin_float64One, by simp [val_float64One, u_nonneg]⟩
  ⟨isFin_float64Zero, isFin_float64Zero, isFin_float64Zero, isFin_float64Zero⟩
  ⟨isFin_float64Zero, isFin_float64Zero, isFin_float64Zero, isFin_float64Zero⟩
  ⟨isFin_float64Zero, isFin_float64Zero, isFin_float64Zero, isFin_float64Zero, isFin_float64Zero, isFin_float64Zero⟩
  ⟨isFin_float64Zero, by simp [val_float64Zero]⟩ ⟨isFin_float64Zero, by simp [val_float64Zero]⟩
  ⟨by simp [val_float64Zero], by simp [val_float64Zero]⟩
  (by
    rw [ex_sOf]
    constructor <;> simp [hatE, FE.Kept, FE.ev, ex_add00, ex_sub00, ex_mul11, ex_mul01, ex_mul00, ex_zero_margin,
      ex_div01, val_float64One, val_float64Zero, ex_small0, ex_small1])

end

end weights.tail
