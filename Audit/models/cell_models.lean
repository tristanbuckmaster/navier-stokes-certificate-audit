import Audit.holds.fields
import Audit.Common.Fields
import NSOrbit.Proofs.Rnd250Main
import NSOrbit.Statements.OutsideFactsV3
import NSOrbit.Proofs.Rnd251Main
import NSOrbit.Proofs.Sup46aMain
import Batteries.Tactic.OpenPrivate
import Audit.Common.CheckedProduct

/-!
# `models/cell_models.py`: the models of the cells

Page: `cell_models.md`. Here: `local_coordinates`, `orthonormal_legendre`, one step of `StatePolynomials._prepare`,
`_model_values`, `_model_rounding`, `chebyshev_values`, one step of `StatePolynomials.__init__`, `radial_phase`,
`_frobenius_along`, one step of `quantities`, `_truncation`, `amplitudes`.

Not here: `_primitive_bounds`, `majorants`, `enclose`.

Of a matrix product of cuBLAS (lines 223, 229, 231, 573) only `Common.Checked` of each of its numbers is assumed
(`Common/CheckedProduct.lean`; `Assumptions.md`, section 5, row "Matrix products"); for the check of this on the computation see `CUDA.md`.
-/

open NSOrbit NSOrbit.KitFloat Common Polynomial
open NSOrbit.OutsideFactsV2 (leafPairs SumTree)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult IsSumTreeResult)
open private chebyshev_bound from NSOrbit.Proofs.Rnd251Main

namespace models.cell_models

open holds.fields (torch_quotient exists_torch_quotient eta_le_u)

/-! ### Lower bounds that survive rounding and overflow -/

/-- `x` is never below 0, and if it is finite it is at least `b`. -/
def AtLeast (x : Float64Val) (b : ℝ) : Prop := NonNegOrInf x ∧ (x.IsFin → b ≤ x.val)

lemma AtLeast.mono {x : Float64Val} {b c : ℝ} (h : AtLeast x b) (hc : c ≤ b) : AtLeast x c :=
  ⟨h.1, fun f => hc.trans (h.2 f)⟩

lemma AtLeast.upperOf {x : Float64Val} {b : ℝ} (h : AtLeast x b) : UpperOf x b := ⟨h.1.1, h.2⟩

lemma atLeast_of_fin {x : Float64Val} {b : ℝ} (hf : x.IsFin) (h0 : 0 ≤ x.val) (h : b ≤ x.val) : AtLeast x b :=
  ⟨nonNegOrInf_of_fin hf h0, fun _ => h⟩

lemma nonNegOrInf_round (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : NonNegOrInf (roundRNVal M.rn M.rn_mem x) := by
  unfold roundRNVal
  split_ifs with h1 h2
  · exact ⟨by simp, fun _ => rn_nonneg M hx⟩
  · exact ⟨by simp, fun h => h.elim⟩
  · have h0 : x = 0 := le_antisymm (le_of_not_gt h2) hx
    rw [h0, rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

lemma two_big : (2 : ℝ) ^ (1001 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)

/-- A constant of the program that is not negative and not huge. -/
lemma atLeast_lit (M : ArithModel) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 2 ^ (1001 : ℤ)) (hn : x = 0 ∨ 2 ^ (-1022 : ℤ) ≤ x) :
    AtLeast (lit M x) ((1 - u) * x) := by
  have ax : |x| ≤ omegaMax := by rw [abs_of_nonneg h0]; exact hx.trans two_big
  obtain ⟨hf, hv⟩ := lit_val M ax
  refine atLeast_of_fin hf (by rw [hv]; exact rn_nonneg M h0) ?_
  rw [hv]
  rcases hn with rfl | hn
  · rw [mul_zero, rn_zero]
  · exact rn_ge_of_normal M hn

lemma atLeast_add (M : ArithModel) {a b : Float64Val} {p q : ℝ} (ha : AtLeast a p) (hb : AtLeast b q)
    (hp : 0 ≤ p) (hq : 0 ≤ q) : AtLeast (M.add_rn a b) ((1 - u) * (p + q)) := by
  refine ⟨nonNegOrInf_add_rn M ha.1 hb.1, fun h => ?_⟩
  have args := add_rn_isFin_args M h
  have pa := ha.2 args.1
  have qb := hb.2 args.2
  rw [add_rn_val M h]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add pa qb) one_sub_u_pos.le) ?_
  exact rn_add_ge M (isFloat64Unbounded_val args.1) (isFloat64Unbounded_val args.2) (by linarith)

lemma atLeast_mul (M : ArithModel) {a b : Float64Val} {p q : ℝ} (ha : AtLeast a p) (hb : AtLeast b q)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : p * q = 0 ∨ 2 ^ (-1022 : ℤ) ≤ p * q) :
    AtLeast (M.mul_rn a b) ((1 - u) * (p * q)) := by
  refine ⟨nonNegOrInf_mul_rn M ha.1 hb.1, fun h => ?_⟩
  have args := mul_rn_isFin_args M h
  have pa := ha.2 args.1
  have qb := hb.2 args.2
  have le : p * q ≤ a.val * b.val := mul_le_mul pa qb hq (hp.trans pa)
  rw [mul_rn_val M h]
  rcases hn with h0 | hn
  · rw [h0, mul_zero]
    exact rn_nonneg M (mul_nonneg (hp.trans pa) (hq.trans qb))
  · exact (rn_ge_of_normal M hn).trans (rn_mono M le)

open Classical in
/-- `torch.where(x > 0, x.clamp_min(low), x)` and `clamp_min`, both for a number that is not below 0. -/
noncomputable def clamp_min (x low : Float64Val) : Float64Val :=
  if x.IsFin ∧ x.val < low.val then low else x

lemma atLeast_clamp {x low : Float64Val} {b c : ℝ} (hx : AtLeast x b) (hl : AtLeast low c) (lf : low.IsFin)
    (hc : 0 ≤ c) : AtLeast (clamp_min x low) c ∧ AtLeast (clamp_min x low) b := by
  unfold clamp_min
  split_ifs with h
  · have l := hl.2 lf
    exact ⟨hl, atLeast_of_fin lf (hc.trans l) ((hx.2 h.1).trans h.2.le)⟩
  · refine ⟨⟨hx.1, fun f => ?_⟩, hx⟩
    have := not_lt.1 fun hlt => h ⟨f, hlt⟩
    exact (hl.2 lf).trans this

/-! ### The mesh, and `local_coordinates` -/

/-- The fields of `StatePolynomials` that are used here. -/
structure Mesh where
  nt : ℕ
  nx : ℕ
  L0 : Float64Val
  t_knots : Fin (nt + 1) → Float64Val
  x_knots : Fin (nx + 1) → Float64Val
  s_knots : Fin (nt + 1) → Float64Val
  half_t : Fin nt → Float64Val
  half_x : Fin nx → Float64Val

/-- What the page concludes on `StatePolynomials.__init__` (its conclusions 1 to 3, with its assumptions
`10 ≤ L0 ≤ 100` of `defect/ranges.py:74-76` and widths `≥ 10^-12` of `models/exact_checks.py:223-243`), at the cell
`(i, j)`. `StatePolynomials.__init__.contract` below concludes it for every cell. -/
structure Mesh.CellFacts (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) : Prop where
  L0_fin : G.L0.IsFin
  L0_lo : 10 ≤ G.L0.val
  L0_hi : G.L0.val ≤ 100
  t0_fin : (G.t_knots i.castSucc).IsFin
  t1_fin : (G.t_knots i.succ).IsFin
  t0_nonneg : 0 ≤ (G.t_knots i.castSucc).val
  t1_le : (G.t_knots i.succ).val ≤ 1
  t_width : 1 / 10 ^ 12 ≤ (G.t_knots i.succ).val - (G.t_knots i.castSucc).val
  s0_fin : (G.s_knots i.castSucc).IsFin
  s0_nonneg : 0 ≤ (G.s_knots i.castSucc).val
  s0_le : (G.s_knots i.castSucc).val ≤ 1
  s0_err : |(G.s_knots i.castSucc).val - (1 - (G.t_knots i.castSucc).val)| ≤ u * (1 - (G.t_knots i.castSucc).val)
  s1_fin : (G.s_knots i.succ).IsFin
  s1_nonneg : 0 ≤ (G.s_knots i.succ).val
  s1_le : (G.s_knots i.succ).val ≤ 1
  s1_exact : 1 / 2 < (G.t_knots i.succ).val → (G.s_knots i.succ).val = 1 - (G.t_knots i.succ).val
  ht_fin : (G.half_t i).IsFin
  ht_err : |(G.half_t i).val - ((G.t_knots i.succ).val - (G.t_knots i.castSucc).val) / 2|
    ≤ u * (((G.t_knots i.succ).val - (G.t_knots i.castSucc).val) / 2)
  x0_fin : (G.x_knots j.castSucc).IsFin
  x1_fin : (G.x_knots j.succ).IsFin
  x0_nonneg : 0 ≤ (G.x_knots j.castSucc).val
  x1_le : (G.x_knots j.succ).val ≤ 1
  x_width : 1 / 10 ^ 12 ≤ (G.x_knots j.succ).val - (G.x_knots j.castSucc).val
  hx_fin : (G.half_x j).IsFin
  hx_err : |(G.half_x j).val - ((G.x_knots j.succ).val - (G.x_knots j.castSucc).val) / 2|
    ≤ u * (((G.x_knots j.succ).val - (G.x_knots j.castSucc).val) / 2)

/-- A mesh of one cell satisfies the facts. -/
lemma Mesh.exists_facts (M : ArithModel) : ∃ (G : Mesh) (i : Fin G.nt) (j : Fin G.nx), G.CellFacts i j := by
  have ten : (lit M 10).IsFin ∧ (lit M 10).val = 10 := by
    simpa using holds.fields.lit_nat M (k := 10) (by norm_num)
  have h2 : IsFloat64 (1 / 2 : ℝ) := by
    have e : (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) := by norm_num
    rw [e]
    exact ⟨isFloat64Unbounded_zpow (by norm_num), by
      rw [abs_of_pos (zpow_pos two_pos _)]; exact two_zpow_le_omegaMax (by norm_num)⟩
  refine ⟨⟨1, 1, lit M 10, ![float64Zero, float64One], ![float64Zero, float64One],
    ![float64One, float64Zero], ![.finite (1 / 2) h2], ![.finite (1 / 2) h2]⟩, 0, 0, ?_⟩
  have half : (Float64Val.finite (1 / 2) h2).val = 1 / 2 := rfl
  have z : float64Zero.val = 0 := rfl
  have o : float64One.val = 1 := rfl
  have e0 : |(1 : ℝ) / 2 - (1 - 0) / 2| ≤ u * ((1 - 0) / 2) := by
    norm_num
    exact u_nonneg
  refine ⟨ten.1, ?_, ?_, isFin_float64Zero, isFin_float64One, ?_, ?_, ?_, isFin_float64One, ?_, ?_, ?_,
    isFin_float64Zero, ?_, ?_, ?_, trivial, ?_, isFin_float64Zero, isFin_float64One, ?_, ?_, ?_, trivial, ?_⟩
  all_goals try simp [ten.2, half, z, o, e0]
  all_goals try norm_num [u_nonneg]
  all_goals try (rw [half, sub_self, abs_zero]; exact mul_nonneg u_nonneg (by norm_num))

/-- The exact half widths, the exact local coordinates and the two ratios `rho_t`, `rho_x` of the page. -/
noncomputable def Mesh.Ht (G : Mesh) (i : Fin G.nt) : ℝ := ((G.t_knots i.succ).val - (G.t_knots i.castSucc).val) / 2
noncomputable def Mesh.Hx (G : Mesh) (j : Fin G.nx) : ℝ := ((G.x_knots j.succ).val - (G.x_knots j.castSucc).val) / 2
noncomputable def Mesh.xi (G : Mesh) (i : Fin G.nt) (t : ℝ) : ℝ := (t - (G.t_knots i.castSucc).val) / G.Ht i - 1
noncomputable def Mesh.eta (G : Mesh) (j : Fin G.nx) (x : ℝ) : ℝ := (x - (G.x_knots j.castSucc).val) / G.Hx j - 1
noncomputable def Mesh.rho_t (G : Mesh) (i : Fin G.nt) : ℝ :=
  (if (G.t_knots i.succ).val ≤ 1 / 2 then (G.t_knots i.succ).val else 1 - (G.t_knots i.castSucc).val) / G.Ht i
noncomputable def Mesh.rho_x (G : Mesh) (j : Fin G.nx) : ℝ := (G.x_knots j.succ).val / G.Hx j

lemma Mesh.CellFacts.Ht_lo {G : Mesh} {i : Fin G.nt} {j : Fin G.nx} (F : G.CellFacts i j) : 4 / 10 ^ 13 ≤ G.Ht i := by
  have := F.t_width
  unfold Mesh.Ht; linarith

lemma Mesh.CellFacts.Hx_lo {G : Mesh} {i : Fin G.nt} {j : Fin G.nx} (F : G.CellFacts i j) : 4 / 10 ^ 13 ≤ G.Hx j := by
  have := F.x_width
  unfold Mesh.Hx; linarith

/-- `local_coordinates`, lines 199-206. The sum `r + L0` is one rounding, `r / (r + L0)` one, a quotient by a number
and of a number at most two. -/
noncomputable irreducible_def local_coordinates (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx)
    {ι : Type} (r x : ι → Float64Val) : Prog (ι → Float64Val × Float64Val) :=
  Prog.each fun p => do
    let xi ← if (G.t_knots i.succ).val ≤ 1 / 2 then
        (do let q ← torch_quotient M
              (M.sub_rn (M.div_rn (r p) (M.add_rn (r p) G.L0)) (G.t_knots i.castSucc)) (G.half_t i)
            pure (M.sub_rn q float64One))
      else
        (do let s ← torch_quotient M G.L0 (M.add_rn (r p) G.L0)
            let q ← torch_quotient M (M.sub_rn s (G.s_knots i.succ)) (G.half_t i)
            pure (M.sub_rn float64One q))
    let q ← torch_quotient M (M.sub_rn (x p) (G.x_knots j.castSucc)) (G.half_x j)
    pure (xi, M.sub_rn q float64One)

theorem local_coordinates.exists_result (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx)
    {ι : Type} (r x : ι → Float64Val) : ∃ out, out ∈ local_coordinates M G i j r x := by
  rw [local_coordinates_def]
  refine Prog.exists_each fun p => ?_
  dsimp only
  split_ifs
  · exact Prog.exists_bind (Prog.exists_bind (exists_torch_quotient M _ _) fun _ _ => Prog.exists_pure _) fun _ _ =>
      Prog.exists_bind (exists_torch_quotient M _ _) fun _ _ => Prog.exists_pure _
  · exact Prog.exists_bind (Prog.exists_bind (exists_torch_quotient M _ _) fun _ _ =>
      Prog.exists_bind (exists_torch_quotient M _ _) fun _ _ => Prog.exists_pure _) fun _ _ =>
      Prog.exists_bind (exists_torch_quotient M _ _) fun _ _ => Prog.exists_pure _

/-- Difference from the lower knot and quotient by the computed half width: lines 201, 204, 205. -/
lemma half_step (M : ArithModel) {T lo h q : Float64Val} {H : ℝ} (Tf : T.IsFin) (lof : lo.IsFin) (hf : h.IsFin)
    (size : |T.val - lo.val| ≤ 3) (Hlo : 4 / 10 ^ 13 ≤ H) (Hhi : H ≤ 1) (he : |h.val - H| ≤ u * H)
    (hq : q ∈ torch_quotient M (M.sub_rn T lo) h) :
    q.IsFin ∧ |q.val| ≤ 2 ^ (100 : ℤ) ∧ (|q.val| ≤ 2 + 3 / 10 ^ 7 →
      |T.val - lo.val| ≤ (2 + 3 / 10 ^ 6) * H ∧ |q.val - (T.val - lo.val) / H| ≤ 8001 / 1000 * u) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have heta := etaMin_pos
  have Hpos : 0 < H := lt_of_lt_of_le (by norm_num) Hlo
  have uH : u * H ≤ 1 / 10 ^ 15 * H := mul_le_mul_of_nonneg_right hu1 Hpos.le
  have he' := abs_le.1 he
  have hlo : 39 / 10 ^ 14 ≤ h.val := by linarith [he'.1]
  have hpos : 0 < h.val := lt_of_lt_of_le (by norm_num) hlo
  have hhi : h.val ≤ 2 := by linarith [he'.2]
  have w := holds.fields.sub_ok M Tf lof (size.trans (le_trans (by norm_num : (3 : ℝ) ≤ 2 ^ (2 : ℤ))
    (zpow_le_zpow_right₀ one_le_two (by norm_num))))
  set wv := (M.sub_rn T lo).val with hwv
  set D := T.val - lo.val with hD
  have wD : |wv - D| ≤ u * |D| := w.2
  have wsize : |wv| ≤ 4 := by
    have h1 := abs_sub_abs_le_abs_sub wv D
    have h2 : u * |D| ≤ 1 / 10 ^ 15 * 3 := mul_le_mul hu1 size (abs_nonneg _) (by norm_num)
    linarith
  have wh : |wv / h.val| ≤ 2 ^ (45 : ℤ) := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    refine wsize.trans ?_
    have h1 : (4 : ℝ) ≤ 2 ^ (45 : ℤ) * (39 / 10 ^ 14) := by norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left hlo (zpow_nonneg zero_le_two _))
  have qo := holds.fields.quot_ok M w.1 hf (by
      rw [abs_of_pos hpos]
      exact le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-900 : ℤ) ≤ -42))
        (by norm_num : (2 : ℝ) ^ (-42 : ℤ) ≤ 39 / 10 ^ 14)) hlo) (by
      rw [abs_of_pos hpos]
      exact hhi.trans (le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ)) (zpow_le_zpow_right₀ one_le_two (by norm_num))))
    (wh.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))) hq
  rw [← hwv] at qo
  set A := |wv / h.val| with hA
  have A0 : 0 ≤ A := abs_nonneg _
  have E : |q.val - wv / h.val| ≤ (2 * u + u ^ 2) * A + 2 * etaMin := qo.2
  have c : 2 * u + u ^ 2 ≤ 3 / 10 ^ 15 := by nlinarith
  have eta : etaMin ≤ u / 10 ^ 40 := eta_le_u
  refine ⟨qo.1, ?_, fun hq2 => ?_⟩
  · have h1 := abs_sub_abs_le_abs_sub q.val (wv / h.val)
    have h2 : (2 * u + u ^ 2) * A ≤ 1 * A := mul_le_mul_of_nonneg_right (by linarith) A0
    have h3 : (2 : ℝ) ^ (100 : ℤ) = 2 ^ (55 : ℤ) * 2 ^ (45 : ℤ) := by rw [← zpow_add₀ two_ne_zero]; norm_num
    have h4 : (4 : ℝ) ≤ 2 ^ (55 : ℤ) := by norm_num
    have h5 : (1 : ℝ) ≤ 2 ^ (45 : ℤ) := by norm_num
    have h6 := mul_le_mul_of_nonneg_right h4 (zpow_nonneg zero_le_two (45 : ℤ) : (0 : ℝ) ≤ 2 ^ (45 : ℤ))
    rw [h3]
    linarith
  · have Ab : A ≤ 2 + 4 / 10 ^ 7 := by
      have h1 := abs_sub_abs_le_abs_sub (wv / h.val) q.val
      rw [abs_sub_comm] at h1
      have h2 : (2 * u + u ^ 2) * A ≤ 3 / 10 ^ 15 * A := mul_le_mul_of_nonneg_right c A0
      linarith
    have wA : |wv| = A * h.val := by rw [hA, abs_div, abs_of_pos hpos]; field_simp
    have wH : |wv| ≤ (2 + 5 / 10 ^ 7) * H := by
      rw [wA]
      have h1 : h.val ≤ (1 + 1 / 10 ^ 15) * H := by linarith [he'.2]
      refine (mul_le_mul Ab h1 hpos.le (by norm_num)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) Hpos.le
    have DH : |D| ≤ (2 + 6 / 10 ^ 7) * H := by
      have h1 := abs_sub_abs_le_abs_sub D wv
      rw [abs_sub_comm D wv] at h1
      have h2 : u * |D| ≤ 1 / 10 ^ 15 * |D| := mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
      linarith
    refine ⟨DH.trans (mul_le_mul_of_nonneg_right (by norm_num) Hpos.le), ?_⟩
    have split : wv / h.val - D / H = wv / h.val * ((H - h.val) / H) + (wv - D) / H := by
      field_simp; ring
    have s1 : |(H - h.val) / H| ≤ u := by
      rw [abs_div, abs_of_pos Hpos, div_le_iff₀ Hpos, abs_sub_comm]; exact he
    have s2 : |(wv - D) / H| ≤ u * (2 + 6 / 10 ^ 7) := by
      rw [abs_div, abs_of_pos Hpos, div_le_iff₀ Hpos]
      refine wD.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left DH hu
    have s3 : |wv / h.val - D / H| ≤ A * u + u * (2 + 6 / 10 ^ 7) := by
      rw [split]
      refine (abs_add_le _ _).trans (add_le_add ?_ s2)
      rw [abs_mul, ← hA]
      exact mul_le_mul_of_nonneg_left s1 A0
    have tri := abs_sub_le q.val (wv / h.val) (D / H)
    have b1 : (2 * u + u ^ 2) * A ≤ (2 * u + u ^ 2) * (2 + 4 / 10 ^ 7) :=
      mul_le_mul_of_nonneg_left Ab (by positivity)
    have b2 : A * u ≤ (2 + 4 / 10 ^ 7) * u := mul_le_mul_of_nonneg_right Ab hu
    have b3 : u ^ 2 ≤ u * (1 / 10 ^ 15) := by rw [sq]; exact mul_le_mul_of_nonneg_left hu1 hu
    nlinarith

/-- The last difference: `q - 1` rounded. -/
lemma last_minus (M : ArithModel) {q : Float64Val} (qf : q.IsFin) (qs : |q.val| ≤ 2 ^ (100 : ℤ)) :
    (M.sub_rn q float64One).IsFin ∧ |(M.sub_rn q float64One).val - (q.val - 1)| ≤ u * |q.val - 1| := by
  have h : |q.val - float64One.val| ≤ 2 ^ (1000 : ℤ) := by
    rw [val_float64One]
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    have h1 : (2 : ℝ) ^ (100 : ℤ) + 1 ≤ 2 ^ (101 : ℤ) := by norm_num
    exact (add_le_add qs le_rfl).trans (h1.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  have r := holds.fields.sub_ok M qf isFin_float64One h
  rwa [val_float64One] at r

lemma one_minus (M : ArithModel) {q : Float64Val} (qf : q.IsFin) (qs : |q.val| ≤ 2 ^ (100 : ℤ)) :
    (M.sub_rn float64One q).IsFin ∧ |(M.sub_rn float64One q).val - (1 - q.val)| ≤ u * |1 - q.val| := by
  have h : |float64One.val - q.val| ≤ 2 ^ (1000 : ℤ) := by
    rw [val_float64One]
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    have h1 : 1 + (2 : ℝ) ^ (100 : ℤ) ≤ 2 ^ (101 : ℤ) := by norm_num
    exact (add_le_add le_rfl qs).trans (h1.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  have r := holds.fields.sub_ok M isFin_float64One qf h
  rwa [val_float64One] at r

/-- From a result of modulus `≤ 1 + 10^-7` back to the quotient. -/
lemma small_quot {res z : ℝ} (h : |res - z| ≤ u * |z|) (hr : |res| ≤ 1 + 1 / 10 ^ 7) :
    |z| ≤ 1 + 2 / 10 ^ 7 ∧ u * |z| ≤ 1001 / 1000 * u := by
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have h1 := abs_sub_abs_le_abs_sub z res
  rw [abs_sub_comm] at h1
  have h2 : u * |z| ≤ 1 / 10 ^ 15 * |z| := mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
  have z1 : |z| ≤ 1 + 2 / 10 ^ 7 := by linarith
  refine ⟨z1, ?_⟩
  rw [mul_comm (1001 / 1000 : ℝ)]
  exact mul_le_mul_of_nonneg_left (z1.trans (by norm_num)) u_nonneg

/-- A sum up to `2^1001`: the radius plus `L0` may pass `2^1000`. -/
lemma add_wide (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val + b.val| ≤ 2 ^ (1001 : ℤ)) :
    (M.add_rn a b).IsFin ∧ |(M.add_rn a b).val - (a.val + b.val)| ≤ u * |a.val + b.val| := by
  have hf : (roundRNVal M.rn M.rn_mem (a.val + b.val)).IsFin :=
    (roundRNVal_isFin_iff M).2
      ((abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num : (-1074 : ℤ) ≤ 1001)) h).trans two_big)
  rw [add_rn_finite M ha hb]
  refine ⟨hf, ?_⟩
  rw [roundRNVal_val M hf]
  exact rn_add_err M (isFloat64Unbounded_val ha) (isFloat64Unbounded_val hb)

/-- A number of `[10, 100]` over a number of `[9, 2^1002]`: two roundings, both of normal numbers. -/
lemma num_over (M : ArithModel) {a b s : Float64Val} (af : a.IsFin) (bf : b.IsFin) (a0 : 10 ≤ a.val)
    (a1 : a.val ≤ 100) (b0 : 9 ≤ b.val) (b1 : b.val ≤ 2 ^ (1002 : ℤ)) (hs : s ∈ torch_quotient M a b) :
    s.IsFin ∧ |s.val - a.val / b.val| ≤ (2 * u + u ^ 2) * (a.val / b.val) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have bpos : 0 < b.val := by linarith
  have apos : 0 < a.val := by linarith
  have inv_lo : (2 : ℝ) ^ (-1002 : ℤ) ≤ 1 / b.val := by
    rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le bpos b1
  have inv_hi : 1 / b.val ≤ 1 := by rw [div_le_one bpos]; linarith
  have inv0 : 0 ≤ 1 / b.val := by positivity
  have x0 : 0 ≤ a.val / b.val := by positivity
  have x_lo : (2 : ℝ) ^ (-1002 : ℤ) ≤ a.val / b.val := by
    refine inv_lo.trans ?_
    exact div_le_div_of_nonneg_right (by linarith) bpos.le
  have x_hi : a.val / b.val ≤ 2 ^ (10 : ℤ) := by
    rw [div_le_iff₀ bpos]
    have : (2 : ℝ) ^ (10 : ℤ) = 1024 := by norm_num
    rw [this]; linarith
  have normal : ∀ y : ℝ, (2 : ℝ) ^ (-1002 : ℤ) ≤ y → (2 : ℝ) ^ (-1022 : ℤ) ≤ |y| := by
    intro y hy
    rw [abs_of_nonneg (le_trans (zpow_nonneg zero_le_two _) hy)]
    exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) hy
  rcases hs with rfl | rfl
  · have q := holds.fields.round_ok M (x := 1 / b.val) (by
      rw [abs_of_nonneg inv0]
      exact inv_hi.trans (one_le_zpow₀ one_le_two (by norm_num)))
    have qv : (M.div_rn float64One b) = roundRNVal M.rn M.rn_mem (1 / b.val) := by
      rw [div_rn_finite M isFin_float64One bf bpos.ne', val_float64One]
    rw [qv]
    set w := roundRNVal M.rn M.rn_mem (1 / b.val) with hw
    have e1 := rn_rel_err_of_ge M (normal _ inv_lo)
    rw [← q.2, abs_of_nonneg inv0] at e1
    have l1 := abs_le.1 e1
    have u1 : u * (1 / b.val) ≤ 1 / 10 ^ 15 * (1 / b.val) := mul_le_mul_of_nonneg_right hu1 inv0
    have w0 : 0 ≤ w.val := by linarith [l1.1]
    have prod_lo : (2 : ℝ) ^ (-1002 : ℤ) ≤ a.val * w.val := by
      have h1 : 10 * ((1 - u) * (1 / b.val)) ≤ a.val * w.val :=
        mul_le_mul a0 (by linarith [l1.1]) (mul_nonneg one_sub_u_pos.le inv0) apos.le
      refine inv_lo.trans (le_trans ?_ h1)
      have e : 10 * ((1 - u) * (1 / b.val)) = (10 - 10 * u) * (1 / b.val) := by ring
      rw [e]
      exact le_mul_of_one_le_left inv0 (by linarith)
    have prod_hi : a.val * w.val ≤ 2 ^ (10 : ℤ) := by
      have ub : u * (1 / b.val) ≤ u := mul_le_of_le_one_right hu inv_hi
      have h1 : a.val * w.val ≤ 100 * (1 + u) := mul_le_mul a1 (by linarith [l1.2]) w0 (by norm_num)
      refine h1.trans ?_
      have : (2 : ℝ) ^ (10 : ℤ) = 1024 := by norm_num
      rw [this]; linarith
    have prod0 : 0 ≤ a.val * w.val := mul_nonneg apos.le w0
    have m := holds.fields.round_ok M (x := a.val * w.val) (by
      rw [abs_of_nonneg prod0]
      exact prod_hi.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
    rw [mul_rn_finite M af q.1]
    refine ⟨m.1, ?_⟩
    rw [m.2]
    have e2 := rn_rel_err_of_ge M (normal _ prod_lo)
    rw [abs_of_nonneg prod0] at e2
    have e3 : |a.val * w.val - a.val / b.val| ≤ u * (a.val / b.val) := by
      have e : a.val * w.val - a.val / b.val = a.val * (w.val - 1 / b.val) := by ring
      rw [e, abs_mul, abs_of_pos apos]
      refine (mul_le_mul_of_nonneg_left e1 apos.le).trans_eq (by ring)
    have e4 : a.val * w.val ≤ (1 + u) * (a.val / b.val) := by
      have := (abs_le.1 e3).2
      linarith
    have tri := abs_sub_le (M.rn (a.val * w.val)) (a.val * w.val) (a.val / b.val)
    have h5 := mul_le_mul_of_nonneg_left e4 hu
    refine tri.trans ((add_le_add (e2.trans h5) e3).trans (le_of_eq (by ring)))
  · have q := holds.fields.round_ok M (x := a.val / b.val) (by
      rw [abs_of_nonneg x0]
      exact x_hi.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
    rw [div_rn_finite M af bf bpos.ne']
    refine ⟨q.1, ?_⟩
    rw [q.2]
    have e := rn_rel_err_of_ge M (normal _ x_lo)
    rw [abs_of_nonneg x0] at e
    refine e.trans (mul_le_mul_of_nonneg_right ?_ x0)
    have := sq_nonneg u
    linarith

/-- The radius: `t = r / (r + L0)` and `s = L0 / (r + L0)` at the stored radius `a`, against those at `r`. -/
lemma radius_shift {a r L : ℝ} (a0 : 0 < a) (L0 : 0 < L) (h : |a - r| ≤ 24 * u * r) :
    0 < r ∧ |a / (a + L) - r / (r + L)| ≤ 24 * u * (r / (r + L)) ∧
      |L / (a + L) - L / (r + L)| ≤ 24001 / 1000 * u * (L / (r + L)) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have l := abs_le.1 h
  have r0 : 0 < r := by
    by_contra c
    have c' := not_lt.1 c
    have : 24 * u * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) c'
    linarith [l.2, l.1]
  have aL : 0 < a + L := by linarith
  have rL : 0 < r + L := by linarith
  refine ⟨r0, ?_, ?_⟩
  · have e : a / (a + L) - r / (r + L) = (a - r) / r * (L / (a + L)) * (r / (r + L)) := by
      field_simp; ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (div_nonneg L0.le aL.le), abs_of_nonneg (div_nonneg r0.le rL.le)]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg r0.le rL.le)
    have h1 : |(a - r) / r| ≤ 24 * u := by
      rw [abs_div, abs_of_pos r0, div_le_iff₀ r0]; exact h
    have h2 : L / (a + L) ≤ 1 := by rw [div_le_one aL]; linarith
    exact (mul_le_mul h1 h2 (div_nonneg L0.le aL.le) (by positivity)).trans_eq (mul_one _)
  · have e : L / (a + L) - L / (r + L) = (r - a) / (a + L) * (L / (r + L)) := by
      field_simp; ring
    rw [e, abs_mul, abs_of_nonneg (div_nonneg L0.le rL.le)]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg L0.le rL.le)
    rw [abs_div, abs_of_pos aL, div_le_iff₀ aL, abs_sub_comm]
    refine h.trans ?_
    have ur : u * r ≤ 1 / 10 ^ 15 * r := mul_le_mul_of_nonneg_right hu1 r0.le
    have h3 : 24 * r ≤ 24001 / 1000 * (a + L) := by linarith [l.1]
    have h4 := mul_le_mul_of_nonneg_right h3 hu
    linarith

/-- The three rounded numbers of one node on the side of `t`. -/
lemma sum_radius (M : ArithModel) {a L : Float64Val} (af : a.IsFin) (Lf : L.IsFin) (L0 : 10 ≤ L.val)
    (L1 : L.val ≤ 100) (alo : (2 : ℝ) ^ (-1000 : ℤ) ≤ a.val) (ahi : a.val ≤ 2 ^ (1000 : ℤ)) :
    (M.add_rn a L).IsFin ∧ |(M.add_rn a L).val - (a.val + L.val)| ≤ u * (a.val + L.val) ∧
      9 ≤ (M.add_rn a L).val ∧ (M.add_rn a L).val ≤ 2 ^ (1002 : ℤ) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have a0 : 0 < a.val := lt_of_lt_of_le (zpow_pos two_pos _) alo
  have s0 : 0 < a.val + L.val := by linarith
  set P := (2 : ℝ) ^ (1000 : ℤ) with hP
  have big : (100 : ℝ) ≤ P :=
    le_trans (show (100 : ℝ) ≤ 2 ^ (10 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have e1001 : (2 : ℝ) ^ (1001 : ℤ) = 2 * P := by
    rw [hP, show (1001 : ℤ) = 1000 + 1 by norm_num, zpow_add_one₀ two_ne_zero, mul_comm]
  have e1002 : (2 : ℝ) ^ (1002 : ℤ) = 4 * P := by
    rw [show (1002 : ℤ) = 1001 + 1 by norm_num, zpow_add_one₀ two_ne_zero, e1001]; ring
  have P0 : (0 : ℝ) ≤ P := zpow_nonneg zero_le_two _
  clear_value P
  have size : a.val + L.val ≤ 2 ^ (1001 : ℤ) := by
    rw [e1001]; linarith only [ahi, L1, big]
  have d := add_wide M af Lf (by rw [abs_of_pos s0]; exact size)
  rw [abs_of_pos s0] at d
  have l := abs_le.1 d.2
  have us : u * (a.val + L.val) ≤ 1 / 10 ^ 15 * (a.val + L.val) := mul_le_mul_of_nonneg_right hu1 s0.le
  refine ⟨d.1, d.2, by linarith [l.1], ?_⟩
  rw [e1002]; rw [e1001] at size
  linarith only [l.2, us, size, P0]

/-- A quotient by the computed sum `r + L0`, against the quotient by the exact one. -/
lemma sum_shift {dv w : ℝ} (dv0 : 0 < dv) (w0 : 0 < w) (h : |dv - w| ≤ u * w) (n : ℝ) (n0 : 0 ≤ n) :
    |n / dv - n / w| ≤ 10001 / 10000 * u * (n / w) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have l := abs_le.1 h
  have uw : u * w ≤ 1 / 10 ^ 15 * w := mul_le_mul_of_nonneg_right hu1 w0.le
  have e : n / dv - n / w = (w - dv) / dv * (n / w) := by field_simp
  rw [e, abs_mul, abs_of_nonneg (div_nonneg n0 w0.le)]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg n0 w0.le)
  rw [abs_div, abs_of_pos dv0, div_le_iff₀ dv0, abs_sub_comm]
  refine h.trans ?_
  have h1 : w ≤ 10001 / 10000 * dv := by linarith [l.1]
  have h2 := mul_le_mul_of_nonneg_left h1 hu
  linarith

/-- Lines 205-206: the coordinate along the axis. -/
lemma coord_x (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (F : G.CellFacts i j) {x' q : Float64Val}
    (xf : x'.IsFin) (xs : |x'.val| ≤ 2)
    (hq : q ∈ torch_quotient M (M.sub_rn x' (G.x_knots j.castSucc)) (G.half_x j)) :
    (M.sub_rn q float64One).IsFin ∧
      ∀ x : ℝ, |x'.val - x| ≤ 46 * u * |x| → |(M.sub_rn q float64One).val| ≤ 1 + 1 / 10 ^ 7 →
        |(M.sub_rn q float64One).val - G.eta j x| ≤ 51 * u * G.rho_x j := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have Hx0 : 4 / 10 ^ 13 ≤ G.Hx j := F.Hx_lo
  have Hx1 : G.Hx j ≤ 1 := by
    have h1 := F.x1_le
    have h2 := F.x0_nonneg
    unfold Mesh.Hx; linarith
  have Hxp : 0 < G.Hx j := lt_of_lt_of_le (by norm_num) Hx0
  have xsize : |x'.val - (G.x_knots j.castSucc).val| ≤ 3 := by
    have h1 := F.x0_nonneg
    have h2 : (G.x_knots j.castSucc).val ≤ 1 := by
      have := F.x_width
      have := F.x1_le
      linarith
    have h3 := abs_le.1 xs
    exact abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
  obtain ⟨qf, qs, rest⟩ := half_step M xf F.x0_fin F.hx_fin xsize Hx0 Hx1 F.hx_err hq
  have lm := last_minus M qf qs
  refine ⟨lm.1, fun x hx he => ?_⟩
  set e' := (M.sub_rn q float64One).val with he'
  obtain ⟨z1, uz⟩ := small_quot lm.2 he
  have zl := abs_le.1 z1
  obtain ⟨TH, qe⟩ := rest (abs_le.2 ⟨by linarith [zl.1], by linarith [zl.2]⟩)
  set X := x'.val with hX
  set x0 := (G.x_knots j.castSucc).val with hx0
  set x1 := (G.x_knots j.succ).val with hx1
  set H := G.Hx j with hH
  have H2 : x1 = x0 + 2 * H := by rw [hH, hx1, hx0]; unfold Mesh.Hx; ring
  have x00 : 0 ≤ x0 := F.x0_nonneg
  have Hx : 2 * H ≤ x1 := by linarith
  have x10 : 0 ≤ x1 := by linarith
  have rho : G.rho_x j = x1 / H := rfl
  have rho2 : 2 ≤ x1 / H := by rw [le_div_iff₀ Hxp]; linarith
  have qel := abs_le.1 qe
  have Xhi : X ≤ x1 * (1 + 2 / 10 ^ 6) := by
    have h1 := (abs_le.1 TH).2
    linarith
  have Xlo : -(x1 * (1 + 2 / 10 ^ 6)) ≤ X := by
    have h1 : -(3 / 10 ^ 7) ≤ (X - x0) / H := by linarith [qel.2, zl.1]
    rw [le_div_iff₀ Hxp] at h1
    linarith
  have Xa : |X| ≤ x1 * (1 + 2 / 10 ^ 6) := abs_le.2 ⟨Xlo, Xhi⟩
  have xa : |x| ≤ x1 * (1 + 3 / 10 ^ 6) := by
    have h1 := abs_sub_abs_le_abs_sub x X
    rw [abs_sub_comm x X] at h1
    have h2 : u * |x| ≤ 1 / 10 ^ 15 * |x| := mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
    have h3 := abs_nonneg x
    linarith
  have err : e' - G.eta j x = (e' - (q.val - 1)) + (q.val - (X - x0) / H) + (X - x) / H := by
    unfold Mesh.eta
    rw [← hH, ← hx0]
    field_simp
    ring
  have h3 : |(X - x) / H| ≤ 46 * u * (1 + 3 / 10 ^ 6) * (x1 / H) := by
    rw [abs_div, abs_of_pos Hxp]
    have h4 : |X - x| ≤ 46 * u * (x1 * (1 + 3 / 10 ^ 6)) := hx.trans (mul_le_mul_of_nonneg_left xa (by positivity))
    refine (div_le_div_of_nonneg_right h4 Hxp.le).trans_eq ?_
    ring
  have tot : |e' - G.eta j x| ≤ 1001 / 1000 * u + 8001 / 1000 * u + 46 * u * (1 + 3 / 10 ^ 6) * (x1 / H) := by
    rw [err]
    exact (abs_add_three _ _ _).trans (add_le_add (add_le_add (lm.2.trans uz) qe) h3)
  rw [rho]
  refine tot.trans ?_
  have h5 := mul_le_mul_of_nonneg_left rho2 hu
  have h6 : 0 ≤ u * (x1 / H) := mul_nonneg hu (by linarith)
  linarith

/-- Line 201: the radius below the middle. -/
lemma coord_low (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (F : G.CellFacts i j)
    {r' q : Float64Val} (rf : r'.IsFin) (rlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ r'.val) (rhi : r'.val ≤ 2 ^ (1000 : ℤ))
    (half : (G.t_knots i.succ).val ≤ 1 / 2)
    (hq : q ∈ torch_quotient M
      (M.sub_rn (M.div_rn r' (M.add_rn r' G.L0)) (G.t_knots i.castSucc)) (G.half_t i)) :
    (M.sub_rn q float64One).IsFin ∧
      ∀ r : ℝ, |r'.val - r| ≤ 24 * u * r → |(M.sub_rn q float64One).val| ≤ 1 + 1 / 10 ^ 7 →
        |(M.sub_rn q float64One).val - G.xi i (r / (r + G.L0.val))| ≤ 32 * u * G.rho_t i := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  set a := r'.val with ha
  set L := G.L0.val with hL
  have L10 : 10 ≤ L := F.L0_lo
  have L100 : L ≤ 100 := F.L0_hi
  have Lpos : 0 < L := by linarith
  have a0 : 0 < a := lt_of_lt_of_le (zpow_pos two_pos _) rlo
  have aL : 0 < a + L := by linarith
  have dd := sum_radius M rf F.L0_fin F.L0_lo F.L0_hi rlo rhi
  rw [← ha, ← hL] at dd
  set D := M.add_rn r' G.L0 with hD
  have dl := abs_le.1 dd.2.1
  have uaL : u * (a + L) ≤ 1 / 10 ^ 15 * (a + L) := mul_le_mul_of_nonneg_right hu1 aL.le
  set dv := D.val with hdv
  have dv0 : 0 < dv := lt_of_lt_of_le (by norm_num) dd.2.2.1
  have tshift := sum_shift dv0 aL dd.2.1
  have Ht0 : 4 / 10 ^ 13 ≤ G.Ht i := F.Ht_lo
  set t0 := (G.t_knots i.castSucc).val with ht0
  set t1 := (G.t_knots i.succ).val with ht1
  set H := G.Ht i with hH
  have H2 : t1 = t0 + 2 * H := by rw [hH, ht1, ht0]; unfold Mesh.Ht; ring
  have t00 : 0 ≤ t0 := F.t0_nonneg
  have t11 : t1 ≤ 1 := F.t1_le
  have Hp : 0 < H := lt_of_lt_of_le (by norm_num) Ht0
  have H1 : H ≤ 1 := by linarith
  have xiexact : ∀ t : ℝ, G.xi i t = (t - t0) / H - 1 := fun t => rfl
  have rho : G.rho_t i = (if t1 ≤ 1 / 2 then t1 else 1 - t0) / H := rfl
  -- the computed `t`
  have tau0 : 0 ≤ a / dv := div_nonneg a0.le dv0.le
  have tau2 : a / dv ≤ 2 := by
    rw [div_le_iff₀ dv0]; linarith [dl.1]
  have taulo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a / dv| := by
    rw [abs_of_nonneg tau0]
    rcases le_or_gt a 1 with h1 | h1
    · have dv200 : dv ≤ 2 ^ (8 : ℤ) := by
        have : (2 : ℝ) ^ (8 : ℤ) = 256 := by norm_num
        rw [this]; linarith [dl.2]
      have h2 : (2 : ℝ) ^ (-1022 : ℤ) * dv ≤ a := by
        refine le_trans (mul_le_mul_of_nonneg_left dv200 (zpow_nonneg zero_le_two _)) ?_
        rw [← zpow_add₀ two_ne_zero]
        exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) rlo
      exact (le_div_iff₀ dv0).2 h2
    · have h2 : 1 / 200 ≤ a / dv := by
        rw [le_div_iff₀ dv0]; linarith [dl.2]
      refine le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -8)) ?_) h2
      norm_num
  have T := holds.fields.round_ok M (x := a / dv) (by
    rw [abs_of_nonneg tau0]
    exact tau2.trans (le_trans (show (2 : ℝ) = 2 ^ (1 : ℤ) by norm_num).le
      (zpow_le_zpow_right₀ one_le_two (by norm_num))))
  have Tv : M.div_rn r' D = roundRNVal M.rn M.rn_mem (a / dv) :=
    div_rn_finite M rf dd.1 dv0.ne'
  have Te := rn_rel_err_of_ge M taulo
  rw [abs_of_nonneg tau0, ← T.2, ← Tv] at Te
  have Tf : (M.div_rn r' D).IsFin := Tv ▸ T.1
  set T' := (M.div_rn r' D).val with hT'
  have Tl := abs_le.1 Te
  have utau : u * (a / dv) ≤ 1 / 10 ^ 15 * (a / dv) := mul_le_mul_of_nonneg_right hu1 tau0
  have T0 : 0 ≤ T' := by linarith [Tl.1]
  have T3 : T' ≤ 3 := by linarith [Tl.2]
  have size : |T' - t0| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨qf, qs, rest⟩ := half_step M Tf F.t0_fin F.ht_fin size Ht0 H1 F.ht_err hq
  have lm := last_minus M qf qs
  refine ⟨lm.1, fun r hr hxs => ?_⟩
  set e' := (M.sub_rn q float64One).val with he'
  obtain ⟨z1, uz⟩ := small_quot lm.2 hxs
  have zl := abs_le.1 z1
  obtain ⟨TH, qe⟩ := rest (abs_le.2 ⟨by linarith [zl.1], by linarith [zl.2]⟩)
  rw [← hT'] at TH qe
  rw [← ht0] at TH qe
  obtain ⟨r0, sh, -⟩ := radius_shift a0 Lpos hr
  set t := r / (r + L) with ht
  set tr := a / (a + L) with htr
  have tr0 : 0 ≤ tr := div_nonneg a0.le aL.le
  have t_0 : 0 ≤ t := div_nonneg r0.le (by linarith)
  have h1 := tshift a a0.le
  rw [← htr] at h1
  have h1l := abs_le.1 h1
  have shl := abs_le.1 sh
  have utr : u * tr ≤ 1 / 10 ^ 15 * tr := mul_le_mul_of_nonneg_right hu1 tr0
  have ut : u * t ≤ 1 / 10 ^ 15 * t := mul_le_mul_of_nonneg_right hu1 t_0
  have trt : tr ≤ (1 + 1 / 10 ^ 13) * t := by linarith [shl.2]
  have utrt : u * tr ≤ (1 + 1 / 10 ^ 13) * (u * t) := by
    have := mul_le_mul_of_nonneg_left trt hu
    linarith
  have ut0 : 0 ≤ u * t := mul_nonneg hu t_0
  have Terr : |T' - t| ≤ 261 / 10 * (u * t) := by
    have tri1 := abs_sub_le T' (a / dv) tr
    have tri2 := abs_sub_le T' tr t
    have h2 : u * (a / dv) ≤ u * tr * (1 + 1 / 10 ^ 13) := by
      have : a / dv ≤ tr * (1 + 1 / 10 ^ 13) := by linarith [h1l.2]
      have := mul_le_mul_of_nonneg_left this hu
      linarith
    have sh' : |tr - t| ≤ 24 * (u * t) := sh.trans_eq (by ring)
    linarith
  have t_le : t ≤ t1 * (1 + 3 / 10 ^ 6) := by
    have h2 := (abs_le.1 TH).2
    have h3 := (abs_le.1 Terr).1
    have h4 : u * t ≤ 1 / 10 ^ 15 * t := ut
    linarith
  have rho2 : 2 ≤ t1 / H := by rw [le_div_iff₀ Hp]; linarith
  have err : e' - G.xi i t = (e' - (q.val - 1)) + (q.val - (T' - t0) / H) + (T' - t) / H := by
    rw [xiexact]; field_simp; ring
  have h3 : |(T' - t) / H| ≤ 261 / 10 * u * (1 + 3 / 10 ^ 6) * (t1 / H) := by
    rw [abs_div, abs_of_pos Hp]
    have h4 : |T' - t| ≤ 261 / 10 * (u * (t1 * (1 + 3 / 10 ^ 6))) :=
      Terr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t_le hu) (by norm_num))
    refine (div_le_div_of_nonneg_right h4 Hp.le).trans_eq ?_
    ring
  have tot : |e' - G.xi i t| ≤ 1001 / 1000 * u + 8001 / 1000 * u + 261 / 10 * u * (1 + 3 / 10 ^ 6) * (t1 / H) := by
    rw [err]
    exact (abs_add_three _ _ _).trans (add_le_add (add_le_add (lm.2.trans uz) qe) h3)
  rw [rho, if_pos half]
  refine tot.trans ?_
  have h5 := mul_le_mul_of_nonneg_left rho2 hu
  have h6 : 0 ≤ u * (t1 / H) := mul_nonneg hu (by linarith)
  linarith

/-- Lines 203-204: the radius above the middle, through `s = 1 - t`. -/
lemma coord_high (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (F : G.CellFacts i j)
    {r' s q : Float64Val} (rf : r'.IsFin) (rlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ r'.val) (rhi : r'.val ≤ 2 ^ (1000 : ℤ))
    (half : ¬(G.t_knots i.succ).val ≤ 1 / 2)
    (hs : s ∈ torch_quotient M G.L0 (M.add_rn r' G.L0))
    (hq : q ∈ torch_quotient M (M.sub_rn s (G.s_knots i.succ)) (G.half_t i)) :
    (M.sub_rn float64One q).IsFin ∧
      ∀ r : ℝ, |r'.val - r| ≤ 24 * u * r → |(M.sub_rn float64One q).val| ≤ 1 + 1 / 10 ^ 7 →
        |(M.sub_rn float64One q).val - G.xi i (r / (r + G.L0.val))| ≤ 32 * u * G.rho_t i := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  set a := r'.val with ha
  set L := G.L0.val with hL
  have L10 : 10 ≤ L := F.L0_lo
  have L100 : L ≤ 100 := F.L0_hi
  have Lpos : 0 < L := by linarith
  have a0 : 0 < a := lt_of_lt_of_le (zpow_pos two_pos _) rlo
  have aL : 0 < a + L := by linarith
  have dd := sum_radius M rf F.L0_fin F.L0_lo F.L0_hi rlo rhi
  rw [← ha, ← hL] at dd
  set D := M.add_rn r' G.L0 with hD
  have dl := abs_le.1 dd.2.1
  have uaL : u * (a + L) ≤ 1 / 10 ^ 15 * (a + L) := mul_le_mul_of_nonneg_right hu1 aL.le
  set dv := D.val with hdv
  have dv0 : 0 < dv := lt_of_lt_of_le (by norm_num) dd.2.2.1
  have tshift := sum_shift dv0 aL dd.2.1
  have Ht0 : 4 / 10 ^ 13 ≤ G.Ht i := F.Ht_lo
  set t0 := (G.t_knots i.castSucc).val with ht0
  set t1 := (G.t_knots i.succ).val with ht1
  set H := G.Ht i with hH
  have H2 : t1 = t0 + 2 * H := by rw [hH, ht1, ht0]; unfold Mesh.Ht; ring
  have t00 : 0 ≤ t0 := F.t0_nonneg
  have t11 : t1 ≤ 1 := F.t1_le
  have Hp : 0 < H := lt_of_lt_of_le (by norm_num) Ht0
  have H1 : H ≤ 1 := by linarith
  have xiexact : ∀ t : ℝ, G.xi i t = (t - t0) / H - 1 := fun t => rfl
  have rho : G.rho_t i = (if t1 ≤ 1 / 2 then t1 else 1 - t0) / H := rfl
  have half' : 1 / 2 < t1 := not_le.1 half
  have S := num_over M F.L0_fin dd.1 F.L0_lo F.L0_hi dd.2.2.1 dd.2.2.2 hs
  rw [← hL, ← hdv] at S
  set s' := s.val with hs'
  set sr := L / (a + L) with hsr
  have sr0 : 0 ≤ sr := div_nonneg Lpos.le aL.le
  have sr1 : sr ≤ 1 := by rw [hsr, div_le_one aL]; linarith
  have h1 := tshift L Lpos.le
  rw [← hsr] at h1
  have h1l := abs_le.1 h1
  have usr : u * sr ≤ 1 / 10 ^ 15 * sr := mul_le_mul_of_nonneg_right hu1 sr0
  have sig0 : 0 ≤ L / dv := div_nonneg Lpos.le dv0.le
  have sigle : L / dv ≤ (1 + 1 / 10 ^ 13) * sr := by linarith [h1l.2]
  have c : 2 * u + u ^ 2 ≤ 2001 / 1000 * u := by
    have : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
    rw [sq]; linarith
  have s_sig : |s' - L / dv| ≤ 2001 / 1000 * u * ((1 + 1 / 10 ^ 13) * sr) :=
    S.2.trans (mul_le_mul c sigle sig0 (by positivity))
  have s_sr : |s' - sr| ≤ 301 / 100 * (u * sr) := by
    have tri := abs_sub_le s' (L / dv) sr
    have usr0 : 0 ≤ u * sr := mul_nonneg hu sr0
    linarith
  have s_l := abs_le.1 s_sr
  have s0' : 0 ≤ s' := by linarith [s_l.1]
  have s2' : s' ≤ 2 := by linarith [s_l.2]
  have s1v : (G.s_knots i.succ).val = 1 - t1 := F.s1_exact half'
  have size : |s' - (G.s_knots i.succ).val| ≤ 3 := by
    have := F.s1_nonneg
    have := F.s1_le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨qf, qs, rest⟩ := half_step M S.1 F.s1_fin F.ht_fin size Ht0 H1 F.ht_err hq
  have lm := one_minus M qf qs
  refine ⟨lm.1, fun r hr hxs => ?_⟩
  set e' := (M.sub_rn float64One q).val with he'
  obtain ⟨z1, uz⟩ := small_quot lm.2 hxs
  have zl := abs_le.1 z1
  obtain ⟨TH, qe⟩ := rest (abs_le.2 ⟨by linarith [zl.2], by linarith [zl.1]⟩)
  rw [← hs', s1v] at TH qe
  obtain ⟨r0, -, sh⟩ := radius_shift a0 Lpos hr
  rw [← hsr] at sh
  have rL : 0 < r + L := by linarith
  set sx := L / (r + L) with hsx
  have sx0 : 0 ≤ sx := div_nonneg Lpos.le rL.le
  have tsx : r / (r + L) = 1 - sx := by
    rw [hsx]; field_simp; ring
  have shl := abs_le.1 sh
  have usx : u * sx ≤ 1 / 10 ^ 15 * sx := mul_le_mul_of_nonneg_right hu1 sx0
  have usx0 : 0 ≤ u * sx := mul_nonneg hu sx0
  have srx : sr ≤ (1 + 1 / 10 ^ 13) * sx := by linarith [shl.2]
  have usrx : u * sr ≤ (1 + 1 / 10 ^ 13) * (u * sx) := by
    have := mul_le_mul_of_nonneg_left srx hu
    linarith
  have Serr : |s' - sx| ≤ 271 / 10 * (u * sx) := by
    have tri := abs_sub_le s' sr sx
    have sh' : |sr - sx| ≤ 24001 / 1000 * (u * sx) := sh.trans_eq (by ring)
    linarith
  have s_le : sx ≤ (1 - t0) * (1 + 3 / 10 ^ 6) := by
    have h2 := (abs_le.1 TH).2
    have h3 := (abs_le.1 Serr).1
    linarith
  have rho2 : 2 ≤ (1 - t0) / H := by rw [le_div_iff₀ Hp]; linarith
  have err : e' - G.xi i (r / (r + L))
      = (e' - (1 - q.val)) - (q.val - (s' - (1 - t1)) / H) - (s' - sx) / H := by
    rw [xiexact, tsx]
    have : t1 = t0 + 2 * H := H2
    rw [this]; field_simp; ring
  have h3 : |(s' - sx) / H| ≤ 271 / 10 * u * (1 + 3 / 10 ^ 6) * ((1 - t0) / H) := by
    rw [abs_div, abs_of_pos Hp]
    have h4 : |s' - sx| ≤ 271 / 10 * (u * ((1 - t0) * (1 + 3 / 10 ^ 6))) :=
      Serr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s_le hu) (by norm_num))
    refine (div_le_div_of_nonneg_right h4 Hp.le).trans_eq ?_
    ring
  have tot : |e' - G.xi i (r / (r + L))|
      ≤ 1001 / 1000 * u + 8001 / 1000 * u + 271 / 10 * u * (1 + 3 / 10 ^ 6) * ((1 - t0) / H) := by
    rw [err]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (lm.2.trans uz) qe)) h3)
  rw [rho, if_neg half]
  refine tot.trans ?_
  have h5 := mul_le_mul_of_nonneg_left rho2 hu
  have h6 : 0 ≤ u * ((1 - t0) / H) := mul_nonneg hu (by linarith)
  linarith

/-- `local_coordinates`, lines 199-206, the page's two statements at each node. As on the page, `|x'| <= 2` is
assumed (a huge `x'` overflows the quotient).

`r`, `x` are the exact radius and coordinate, `r'`, `x'` the stored ones. -/
theorem local_coordinates.contract (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (F : G.CellFacts i j)
    {ι : Type} (r' x' : ι → Float64Val) {out : ι → Float64Val × Float64Val}
    (call : out ∈ local_coordinates M G i j r' x') (p : ι) (rf : (r' p).IsFin)
    (rlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ (r' p).val) (rhi : (r' p).val ≤ 2 ^ (1000 : ℤ)) (xf : (x' p).IsFin)
    (xs : |(x' p).val| ≤ 2) :
    (out p).1.IsFin ∧ (out p).2.IsFin ∧
      (∀ r : ℝ, |(r' p).val - r| ≤ 24 * u * r → |(out p).1.val| ≤ 1 + 1 / 10 ^ 7 →
        |(out p).1.val - G.xi i (r / (r + G.L0.val))| ≤ 32 * u * G.rho_t i) ∧
      (∀ x : ℝ, |(x' p).val - x| ≤ 46 * u * |x| → |(out p).2.val| ≤ 1 + 1 / 10 ^ 7 →
        |(out p).2.val - G.eta j x| ≤ 51 * u * G.rho_x j) := by
  rw [local_coordinates_def] at call
  have call := Prog.mem_each.1 call p
  dsimp only at call
  split_ifs at call with half
  · obtain ⟨xi, hxi, call⟩ := Prog.mem_bind.1 call
    obtain ⟨q2, hq2, call⟩ := Prog.mem_bind.1 call
    obtain ⟨q, hq, hxi⟩ := Prog.mem_bind.1 hxi
    rw [Prog.mem_pure] at hxi call
    have f1 := coord_low M G i j F rf rlo rhi half hq
    have f2 := coord_x M G i j F xf xs hq2
    rw [call, hxi]
    exact ⟨f1.1, f2.1, f1.2, f2.2⟩
  · obtain ⟨xi, hxi, call⟩ := Prog.mem_bind.1 call
    obtain ⟨q2, hq2, call⟩ := Prog.mem_bind.1 call
    obtain ⟨s, hs, hxi⟩ := Prog.mem_bind.1 hxi
    obtain ⟨q, hq, hxi⟩ := Prog.mem_bind.1 hxi
    rw [Prog.mem_pure] at hxi call
    have f1 := coord_high M G i j F rf rlo rhi half hs hq
    have f2 := coord_x M G i j F xf xs hq2
    rw [call, hxi]
    exact ⟨f1.1, f2.1, f1.2, f2.2⟩

/-- The assumptions can all hold, and there is a result: one cell, one node. -/
example (M : ArithModel) : ∃ (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (r x : Fin 1 → Float64Val)
    (out : Fin 1 → Float64Val × Float64Val), G.CellFacts i j ∧ out ∈ local_coordinates M G i j r x ∧ (r 0).IsFin ∧
      (2 : ℝ) ^ (-1000 : ℤ) ≤ (r 0).val ∧ (r 0).val ≤ 2 ^ (1000 : ℤ) ∧ (x 0).IsFin ∧ |(x 0).val| ≤ 2 := by
  obtain ⟨G, i, j, F⟩ := Mesh.exists_facts M
  obtain ⟨out, h⟩ := local_coordinates.exists_result M G i j (fun _ : Fin 1 => float64One) (fun _ => float64Zero)
  refine ⟨G, i, j, _, _, out, F, h, isFin_float64One, ?_, ?_, isFin_float64Zero, ?_⟩
  · rw [val_float64One]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  · rw [val_float64One]; exact one_le_zpow₀ one_le_two (by norm_num)
  · rw [show float64Zero.val = 0 from rfl, abs_zero]; exact zero_le_two

/-! ### `orthonormal_legendre` -/

/-- `on`, lines 263-265, for one side `[a, b]`: `(u - a) * (2 / (b - a)) - 1`, the Legendre values, times the rounded
`sqrt (2 k + 1)`, divided by the power `(b - a)^(1/2)` of the C library (error `≤ 8 u`). -/
noncomputable def on_side (M : ArithModel) {ι : Type} (d : ℕ) (z : ι → Float64Val) (a b : Float64Val) :
    Prog (ι → Fin (d + 1) → Float64Val) := do
  let P ← holds.fields._legendre_values M
    (fun p => M.sub_rn (M.mul_rn (M.sub_rn (z p) a) (M.div_rn float64Two (M.sub_rn b a))) float64One) (d + 1)
  let root ← Lib.rel ((M.sub_rn b a).IsFin ∧ 0 ≤ (M.sub_rn b a).val) (8 * u) (Real.sqrt (M.sub_rn b a).val)
  Prog.each fun p => Prog.each fun k : Fin (d + 1) =>
    torch_quotient M (M.mul_rn (P p k) (M.sqrt_rn (lit M (2 * (k.val : ℝ) + 1)))) root

/-- `orthonormal_legendre`, lines 259-267. -/
noncomputable irreducible_def orthonormal_legendre (M : ArithModel) (box : Cells.Box) (d : ℕ) {ι : Type}
    (rho z : ι → Float64Val) : Prog ((ι → Fin (d + 1) → Float64Val) × (ι → Fin (d + 1) → Float64Val)) := do
  let Lr ← on_side M d rho box.r1 box.r2
  let Lz ← on_side M d z box.z1 box.z2
  pure (Lr, Lz)

lemma u_le_eight : u ≤ 8 * u := by linarith [u_nonneg]

lemma exists_on_side (M : ArithModel) {ι : Type} (d : ℕ) (z : ι → Float64Val) (a b : Float64Val) :
    ∃ r, r ∈ on_side M d z a b :=
  Prog.exists_bind (holds.fields._legendre_values.exists_result M _ _) fun _ _ =>
    Prog.exists_bind (Lib.exists_rel u_le_eight) fun _ _ =>
      Prog.exists_each fun _ => Prog.exists_each fun _ => exists_torch_quotient M _ _

theorem orthonormal_legendre.exists_result (M : ArithModel) (box : Cells.Box) (d : ℕ) {ι : Type}
    (rho z : ι → Float64Val) : ∃ out, out ∈ orthonormal_legendre M box d rho z := by
  rw [orthonormal_legendre_def]
  exact Prog.exists_bind (exists_on_side M _ _ _ _) fun _ _ =>
    Prog.exists_bind (exists_on_side M _ _ _ _) fun _ _ => Prog.exists_pure _

/-- A side of the box: finite ends and a length in `[10^-12, 10^12]` (`models/exact_checks.py:236-243`). -/
structure Side (a b : Float64Val) : Prop where
  a_fin : a.IsFin
  b_fin : b.IsFin
  lo : 1 / 10 ^ 12 ≤ b.val - a.val
  hi : b.val - a.val ≤ 10 ^ 12

/-- The local coordinate `y (ζ) = 2 (ζ - lo) / (hi - lo) - 1` of the page. -/
noncomputable def local_y (a b : Float64Val) (ζ : ℝ) : ℝ := 2 * (ζ - a.val) / (b.val - a.val) - 1

/-- `sqrt ((2 k + 1) / (hi - lo))`. -/
noncomputable def nu (a b : Float64Val) (k : ℕ) : ℝ := Real.sqrt ((2 * k + 1) / (b.val - a.val))

lemma onBasis_eq (a b : Float64Val) (k : ℕ) (ζ : ℝ) (h : b.val - a.val ≠ 0) :
    Cells.onBasis a.val b.val k ζ = nu a b k * Cells.legendre k (local_y a b ζ) := by
  unfold Cells.onBasis nu local_y
  congr 2
  field_simp
  ring

lemma nu_range {a b : Float64Val} (s : Side a b) {k : ℕ} (hk : k ≤ 100) :
    1 / 10 ^ 6 ≤ nu a b k ∧ nu a b k ≤ 15 * 10 ^ 6 := by
  have D0 : 0 < b.val - a.val := lt_of_lt_of_le (by norm_num) s.lo
  have kr : (k : ℝ) ≤ 100 := by exact_mod_cast hk
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ D0]
    have := s.hi
    nlinarith
  · rw [nu, Real.sqrt_le_left (by norm_num), div_le_iff₀ D0]
    have := s.lo
    nlinarith

/-- `C = 1.208` bounds `P_k` for `k ≤ 100` and `|y| ≤ 1 + 2.001 10^-5`. -/
lemma legendre_le_wide {y : ℝ} (hy : |y| ≤ 1 + 2001 / 10 ^ 8) {k : ℕ} (hk : k ≤ 100) :
    holds.fields.TA y k ≤ 1208 / 1000 :=
  (holds.fields.TA_le_of (e := 2001 / 10 ^ 8) (b := 633 / 1000) (by norm_num) hy hk (by norm_num) (by norm_num)
    (by norm_num)).trans (by norm_num)

/-- `|P_k (y) - P_k (y')| ≤ 1.208 k^2 |y - y'|`, by a lemma of the supporting files on the growth of polynomials. -/
lemma legendre_lipschitz {y y' : ℝ} (hy : |y| ≤ 1 + 2001 / 10 ^ 8) (hy' : |y'| ≤ 1 + 2001 / 10 ^ 8) {k : ℕ}
    (hk : k ≤ 100) :
    |Cells.legendre k y - Cells.legendre k y'| ≤ 1208 / 1000 * (k : ℝ) ^ 2 * |y - y'| := by
  set c : Fin (k + 1) → ℂ := fun j => (((holds.fields.legP k).coeff j.val : ℝ) : ℂ) with hc
  have ev : ∀ x : ℝ, ∑ j : Fin (k + 1), ((x : ℂ) ^ j.val) • c j = ((Cells.legendre k x : ℝ) : ℂ) := by
    intro x
    have deg : (holds.fields.legP k).natDegree < k + 1 := by rw [holds.fields.legP_natDegree]; omega
    rw [← holds.fields.legP_eval, eval_eq_sum_range' deg,
      ← Fin.sum_univ_eq_sum_range fun j => (holds.fields.legP k).coeff j * x ^ j]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by rw [hc, smul_eq_mul, mul_comm]
  have h1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖∑ j : Fin (k + 1), ((x : ℂ) ^ j.val) • c j‖ ≤ 1 := by
    intro x hx
    rw [ev, Complex.norm_real, Real.norm_eq_abs]
    refine (holds.fields.abs_legendre_le x k).trans (le_of_eq ?_)
    have : max |x| 1 = 1 := max_eq_right (abs_le.2 hx)
    rw [holds.fields.TA, holds.fields.angle, this, Real.arcosh_zero, mul_zero, Real.cosh_zero]
  have r := (NSOrbit.rnd_250.1 k (2001 / 10 ^ 8) (by norm_num) ℂ c 1 zero_le_one h1).2 y y' hy hy'
  have C : NSOrbit.Rnd3b.chebGrowthC k (2001 / 10 ^ 8) ≤ 1208 / 1000 := by
    have t : (k : ℝ) * Real.sqrt (2 * (2001 / 10 ^ 8)) ≤ 633 / 1000 := by
      have s : Real.sqrt (2 * (2001 / 10 ^ 8)) ≤ 633 / 100000 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have kr : (k : ℝ) ≤ 100 := by exact_mod_cast hk
      exact (mul_le_mul kr s (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)
    have t0 : 0 ≤ (k : ℝ) * Real.sqrt (2 * (2001 / 10 ^ 8)) := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    refine (holds.fields.cosh_le_of_le_one t0 (t.trans (by norm_num))).trans ?_
    refine le_trans ?_ (show 1 + (633 / 1000 : ℝ) ^ 2 / 2 + (633 / 1000) ^ 4 / 24 + (633 / 1000) ^ 6 / 600
      ≤ 1208 / 1000 by norm_num)
    gcongr
  dsimp only at r
  rw [ev, ev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_one] at r
  refine r.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [mul_comm (1208 / 1000 : ℝ)]
  exact mul_le_mul_of_nonneg_left C (sq_nonneg _)

/-- Line 264: the computed coordinate. -/
lemma coord_err (M : ArithModel) {a b z : Float64Val} (s : Side a b) (zf : z.IsFin)
    (hy : |local_y a b z.val| ≤ 1 + 2 / 10 ^ 5) :
    (M.sub_rn (M.mul_rn (M.sub_rn z a) (M.div_rn float64Two (M.sub_rn b a))) float64One).IsFin ∧
      |(M.sub_rn (M.mul_rn (M.sub_rn z a) (M.div_rn float64Two (M.sub_rn b a))) float64One).val
        - local_y a b z.val| ≤ 91 / 10 * u ∧ (M.sub_rn b a).IsFin ∧
      |(M.sub_rn b a).val - (b.val - a.val)| ≤ u * (b.val - a.val) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have heta := etaMin_pos
  have eta : etaMin ≤ u / 10 ^ 40 := eta_le_u
  set D := b.val - a.val with hD
  have D0 : 0 < D := lt_of_lt_of_le (by norm_num) s.lo
  have big : ∀ x : ℝ, |x| ≤ 10 ^ 14 → |x| ≤ 2 ^ (1000 : ℤ) := fun x hx =>
    hx.trans (le_trans (show (10 : ℝ) ^ 14 ≤ 2 ^ (50 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  have d := holds.fields.sub_ok M s.b_fin s.a_fin (big _ (by
    rw [← hD, abs_of_pos D0]; exact s.hi.trans (by norm_num)))
  rw [← hD, abs_of_pos D0] at d
  set Dh := (M.sub_rn b a).val with hDh
  have dl := abs_le.1 d.2
  have uD : u * D ≤ 1 / 10 ^ 15 * D := mul_le_mul_of_nonneg_right hu1 D0.le
  have Dh0 : 0 < Dh := by linarith [dl.1]
  have two : float64Two.val = 2 := val_float64Two
  have inv : |2 / Dh| ≤ 10 ^ 14 := by
    rw [abs_of_pos (div_pos two_pos Dh0), div_le_iff₀ Dh0]
    have h1 := s.lo
    rw [← hD] at h1
    linarith [dl.1]
  have invlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |2 / Dh| := by
    rw [abs_of_pos (div_pos two_pos Dh0), le_div_iff₀ Dh0]
    have h1 := s.hi
    rw [← hD] at h1
    have h2 : Dh ≤ 2 ^ (41 : ℤ) := by
      have : (2 : ℝ) ^ (41 : ℤ) = 2199023255552 := by norm_num
      rw [this]; linarith [dl.2]
    refine (mul_le_mul_of_nonneg_left h2 (zpow_nonneg zero_le_two _)).trans ?_
    rw [← zpow_add₀ two_ne_zero]
    exact (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) + 41 ≤ 1)).trans (by norm_num)
  have Dhne : (M.sub_rn b a).val ≠ 0 := Dh0.ne'
  have k := holds.fields.div_ok M isFin_float64Two d.1 Dhne (big _ (by rw [two]; exact inv))
  have kv : (M.div_rn float64Two (M.sub_rn b a)).val = M.rn (2 / Dh) := by
    rw [div_rn_val M isFin_float64Two d.1 k.1, two]
  have ke : |(M.div_rn float64Two (M.sub_rn b a)).val - 2 / Dh| ≤ u * (2 / Dh) := by
    rw [kv]
    have := rn_rel_err_of_ge M invlo
    rwa [abs_of_pos (div_pos two_pos Dh0)] at this
  set Z := z.val - a.val with hZ
  have Y : local_y a b z.val = 2 * Z / D - 1 := rfl
  have ya := abs_le.1 hy
  rw [Y] at ya
  have Zb : |Z| ≤ 100001 / 100000 * D := by
    have h1 : |2 * Z / D| ≤ 200002 / 100000 := abs_le.2 ⟨by linarith [ya.1], by linarith [ya.2]⟩
    rw [abs_div, abs_of_pos D0, div_le_iff₀ D0, abs_mul, abs_two] at h1
    linarith
  have Zbig : |Z| ≤ 10 ^ 14 := by
    have h1 := s.hi
    rw [← hD] at h1
    linarith
  have v := holds.fields.sub_ok M zf s.a_fin (big _ (hZ ▸ Zbig))
  rw [← hZ] at v
  set vv := (M.sub_rn z a).val with hvv
  set kk := (M.div_rn float64Two (M.sub_rn b a)).val with hkk
  -- `vv kk - 2 Z / D`
  have prod : |vv * kk - 2 * Z / D| ≤ 601 / 100 * u := by
    have split : vv * kk - 2 * Z / D
        = 2 * Z * (1 / Dh - 1 / D) + (vv - Z) * (2 / Dh) + Z * (kk - 2 / Dh) + (vv - Z) * (kk - 2 / Dh) := by
      field_simp; ring
    have inv_diff : |1 / Dh - 1 / D| ≤ u / Dh := by
      have e : 1 / Dh - 1 / D = (D - Dh) / (D * Dh) := by field_simp
      rw [e, abs_div, abs_of_pos (mul_pos D0 Dh0), div_le_div_iff₀ (mul_pos D0 Dh0) Dh0, abs_sub_comm]
      calc |Dh - D| * Dh ≤ u * D * Dh := mul_le_mul_of_nonneg_right d.2 Dh0.le
        _ = u * (D * Dh) := by ring
    have t1 : |2 * Z * (1 / Dh - 1 / D)| ≤ 2 * |Z| * (u / Dh) := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left inv_diff (by positivity)
    have t2 : |(vv - Z) * (2 / Dh)| ≤ u * |Z| * (2 / Dh) := by
      rw [abs_mul, abs_of_pos (div_pos two_pos Dh0)]
      exact mul_le_mul_of_nonneg_right v.2 (div_pos two_pos Dh0).le
    have t3 : |Z * (kk - 2 / Dh)| ≤ |Z| * (u * (2 / Dh)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ke (abs_nonneg _)
    have t4 : |(vv - Z) * (kk - 2 / Dh)| ≤ (u * |Z|) * (u * (2 / Dh)) := by
      rw [abs_mul]; exact mul_le_mul v.2 ke (abs_nonneg _) (mul_nonneg hu (abs_nonneg _))
    have tot : |vv * kk - 2 * Z / D| ≤ |Z| / Dh * (6 * u + 2 * u ^ 2) := by
      rw [split]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_three _ _ _) t4).trans ?_)
      refine (add_le_add (add_le_add (add_le_add t1 t2) t3) le_rfl).trans (le_of_eq ?_)
      ring
    have ratio : |Z| / Dh ≤ 100002 / 100000 := by
      rw [div_le_iff₀ Dh0]
      linarith [dl.1]
    have uu : u ^ 2 ≤ 1 / 10 ^ 15 * u := by rw [sq]; exact mul_le_mul_of_nonneg_right hu1 hu
    refine tot.trans ?_
    refine (mul_le_mul ratio (show 6 * u + 2 * u ^ 2 ≤ 60001 / 10000 * u by linarith) (by positivity)
      (by norm_num)).trans ?_
    linarith
  have vk : |vv * kk| ≤ 200003 / 100000 := by
    have h1 := abs_sub_abs_le_abs_sub (vv * kk) (2 * Z / D)
    have h2 : |2 * Z / D| ≤ 200002 / 100000 := by
      rw [abs_div, abs_of_pos D0, div_le_iff₀ D0, abs_mul, abs_two]; linarith
    linarith
  have m := holds.fields.mul_ok M v.1 k.1 (big _ (vk.trans (by norm_num)))
  rw [← hvv, ← hkk] at m
  set mv := (M.mul_rn (M.sub_rn z a) (M.div_rn float64Two (M.sub_rn b a))).val with hmv
  have me : |mv - vv * kk| ≤ 201 / 100 * u := by
    have h1 := mul_le_mul_of_nonneg_left vk hu
    linarith [m.2]
  have mone : |mv - 1| ≤ 100003 / 100000 := by
    have e : mv - 1 = (2 * Z / D - 1) + (vv * kk - 2 * Z / D) + (mv - vv * kk) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have h1 : |2 * Z / D - 1| ≤ 1 + 2 / 10 ^ 5 := abs_le.2 ya
    linarith
  have r := holds.fields.sub_ok M m.1 isFin_float64One (by
    rw [val_float64One, ← hmv]; exact big _ (mone.trans (by norm_num)))
  rw [val_float64One, ← hmv] at r
  refine ⟨r.1, ?_, d.1, d.2⟩
  rw [Y]
  have re : |(M.sub_rn (M.mul_rn (M.sub_rn z a) (M.div_rn float64Two (M.sub_rn b a))) float64One).val - (mv - 1)|
      ≤ 1001 / 1000 * u := by
    refine r.2.trans ?_
    rw [mul_comm (1001 / 1000 : ℝ)]
    exact mul_le_mul_of_nonneg_left (mone.trans (by norm_num)) hu
  set yv := (M.sub_rn (M.mul_rn (M.sub_rn z a) (M.div_rn float64Two (M.sub_rn b a))) float64One).val
  have e : yv - (2 * Z / D - 1) = (yv - (mv - 1)) + (vv * kk - 2 * Z / D) + (mv - vv * kk) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  linarith

/-- The computed root of a side: line 265. -/
lemma root_spec (M : ArithModel) {a b root : Float64Val} (s : Side a b) (df : (M.sub_rn b a).IsFin)
    (de : |(M.sub_rn b a).val - (b.val - a.val)| ≤ u * (b.val - a.val))
    (hroot : root ∈ Lib.rel ((M.sub_rn b a).IsFin ∧ 0 ≤ (M.sub_rn b a).val) (8 * u) (Real.sqrt (M.sub_rn b a).val)) :
    root.IsFin ∧ 1 / 10 ^ 8 ≤ root.val ∧ root.val ≤ 10 ^ 7 ∧
      root.val ≤ (1 + 8 * u) * (1 + u) * Real.sqrt (b.val - a.val) ∧
      (1 - 8 * u) * (1 - u) * Real.sqrt (b.val - a.val) ≤ root.val := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  set D := b.val - a.val with hD
  have D0 : 0 < D := lt_of_lt_of_le (by norm_num) s.lo
  set Dh := (M.sub_rn b a).val with hDh
  have dl := abs_le.1 de
  have uD : u * D ≤ 1 / 10 ^ 15 * D := mul_le_mul_of_nonneg_right hu1 D0.le
  have Dh0 : 0 < Dh := by linarith [dl.1]
  set r0 := Real.sqrt D with hr0
  have r00 : 0 < r0 := Real.sqrt_pos.2 D0
  have r0lo : 1 / 10 ^ 6 ≤ r0 := Real.le_sqrt_of_sq_le (le_trans (by norm_num) s.lo)
  have r0hi : r0 ≤ 10 ^ 6 := by
    rw [hr0, Real.sqrt_le_left (by norm_num)]; exact s.hi.trans (by norm_num)
  set rh := Real.sqrt Dh with hrh
  have rhb : (1 - u) * r0 ≤ rh ∧ rh ≤ (1 + u) * r0 := by
    have u1 : 0 ≤ 1 - u := by linarith
    constructor
    · refine Real.le_sqrt_of_sq_le ?_
      have e : ((1 - u) * r0) ^ 2 = (1 - u) ^ 2 * D := by rw [mul_pow, hr0, Real.sq_sqrt D0.le]
      have h1 : (1 - u) ^ 2 ≤ 1 - u := by
        rw [sq]; exact mul_le_of_le_one_left u1 (by linarith)
      rw [e]
      refine (mul_le_mul_of_nonneg_right h1 D0.le).trans ?_
      linarith [dl.1]
    · rw [hrh, Real.sqrt_le_left (by positivity)]
      have e : ((1 + u) * r0) ^ 2 = (1 + u) ^ 2 * D := by rw [mul_pow, hr0, Real.sq_sqrt D0.le]
      have h1 : 1 + u ≤ (1 + u) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
      rw [e]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 D0.le)
      linarith [dl.2]
  have ur0 : u * r0 ≤ 1 / 10 ^ 15 * r0 := mul_le_mul_of_nonneg_right hu1 r00.le
  have rh0 : 0 < rh := lt_of_lt_of_le (by linarith) rhb.1
  have rhhi : rh ≤ 2 * 10 ^ 6 := by linarith [rhb.2]
  have rhlo : 1 / 10 ^ 7 ≤ rh := by linarith [rhb.1]
  have rootP : root.IsFin ∧ |root.val - rh| ≤ 8 * u * rh := by
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ |rh| := by
      rw [abs_of_pos rh0]
      refine le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -30)) ?_) rhlo
      norm_num
    have small : |rh| ≤ omegaMax / 2 := by
      rw [abs_of_pos rh0, le_div_iff₀ two_pos]
      refine le_trans ?_ holds.fields.big_le
      refine le_trans (le_trans (mul_le_mul_of_nonneg_right rhhi zero_le_two) ?_)
        (zpow_le_zpow_right₀ one_le_two (by norm_num : (30 : ℤ) ≤ 1000))
      norm_num
    have := hroot ⟨df, Dh0.le⟩ (Or.inr normal) small
    rwa [abs_of_pos rh0] at this
  set rv := root.val with hrv
  have rl := abs_le.1 rootP.2
  have urh : u * rh ≤ 1 / 10 ^ 15 * rh := mul_le_mul_of_nonneg_right hu1 rh0.le
  refine ⟨rootP.1, by linarith [rl.1], by linarith [rl.2], ?_, ?_⟩
  · have h1 : rv ≤ (1 + 8 * u) * rh := by linarith [rl.2]
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left rhb.2 (by positivity)
  · have h1 : (1 - 8 * u) * rh ≤ rv := by linarith [rl.1]
    refine le_trans ?_ h1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left rhb.1 (by linarith)

/-- The chain from the computed quotient to the exact one, as real numbers. -/
lemma quot_chain {Nv w Q0 X e : ℝ} (q : |Nv - w| ≤ (2 * u + u ^ 2) * |w| + 2 * etaMin)
    (qe : |w - Q0| ≤ u * |Q0| + e) (ex : e ≤ u / 10 ^ 30) (q0e : |Q0 - X| ≤ |X| * (1002 / 100 * u)) :
    |Nv - X| ≤ |X| * (1303 / 100 * u) + u / 10 ^ 28 := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have eta : etaMin ≤ u / 10 ^ 40 := eta_le_u
  have uu : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
  have XX := abs_nonneg X
  have uX : u * |X| ≤ 1 / 10 ^ 15 * |X| := mul_le_mul_of_nonneg_right hu1 XX
  have uuX : u * u * |X| ≤ 1 / 10 ^ 15 * (u * |X|) := by
    have := mul_le_mul_of_nonneg_right uu XX
    linarith
  have uX0 : 0 ≤ u * |X| := mul_nonneg hu XX
  have Q0size : |Q0| ≤ |X| + 1002 / 100 * (u * |X|) := by
    have h1 := abs_sub_abs_le_abs_sub Q0 X
    linarith
  have uQ0 : u * |Q0| ≤ 1001 / 1000 * (u * |X|) := by
    have h1 := mul_le_mul_of_nonneg_left Q0size hu
    linarith
  have wsize : |w| ≤ |X| + 1103 / 100 * (u * |X|) + u / 10 ^ 30 := by
    have h1 := abs_sub_abs_le_abs_sub w Q0
    linarith
  have c : 2 * u + u ^ 2 ≤ 200001 / 100000 * u := by rw [sq]; linarith
  have h2 : (2 * u + u ^ 2) * |w| ≤ 200001 / 100000 * u * (|X| + 1103 / 100 * (u * |X|) + u / 10 ^ 30) :=
    mul_le_mul c wsize (abs_nonneg _) (by positivity)
  have e2 : 200001 / 100000 * u * (|X| + 1103 / 100 * (u * |X|) + u / 10 ^ 30)
      = 200001 / 100000 * (u * |X|) + 200001 / 100000 * 1103 / 100 * (u * u * |X|)
        + 200001 / 100000 * (u * u) / 10 ^ 30 := by ring
  have tri1 := abs_sub_le Nv w X
  have tri2 := abs_sub_le w Q0 X
  have e3 : |X| * (1002 / 100 * u) = 1002 / 100 * (u * |X|) := by ring
  have e4 : |X| * (1303 / 100 * u) = 1303 / 100 * (u * |X|) := by ring
  rw [e3] at q0e
  rw [e4]
  linarith

/-- One entry of line 266 against `sv / r0 * Pv`, as real numbers. -/
lemma one_entry {Nv Pv mv nv sv rv r0 : ℝ} (q : |Nv - mv / rv| ≤ (2 * u + u ^ 2) * |mv / rv| + 2 * etaMin)
    (m : |mv - Pv * nv| ≤ u * |Pv * nv| + etaMin) (n : |nv - sv| ≤ u * sv) (s1 : 1 ≤ sv) (r00 : 0 < r0)
    (rvlo : 1 / 10 ^ 8 ≤ rv) (up : rv ≤ (1 + 8 * u) * (1 + u) * r0) (dn : (1 - 8 * u) * (1 - u) * r0 ≤ rv)
    (Psize : |Pv| ≤ 12081 / 10000) (nulo : 1 / 10 ^ 6 ≤ sv / r0) :
    |Nv - sv / r0 * Pv| ≤ sv / r0 * (1575 / 100 * u) + sv / r0 * (u / 10) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have eta : etaMin ≤ u / 10 ^ 40 := eta_le_u
  have uu : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
  have rv0 : 0 < rv := lt_of_lt_of_le (by norm_num) rvlo
  have sp : 0 < sv := by linarith
  have nupos : 0 < sv / r0 := div_pos sp r00
  set X := Pv * sv / r0 with hX
  have XP : X = sv / r0 * Pv := by rw [hX]; ring
  set ρ := nv / sv * (r0 / rv) with hρ
  set Q0 := Pv * nv / rv with hQ0
  have Q0X : Q0 = X * ρ := by
    rw [hQ0, hX, hρ]
    field_simp
  have nl := abs_le.1 n
  have r1 : 1 - u ≤ nv / sv ∧ nv / sv ≤ 1 + u := by
    constructor
    · rw [le_div_iff₀ sp]; linarith [nl.1]
    · rw [div_le_iff₀ sp]; linarith [nl.2]
  have r2 : 1 - 901 / 100 * u ≤ r0 / rv ∧ r0 / rv ≤ 1 + 901 / 100 * u := by
    constructor
    · rw [le_div_iff₀ rv0]
      have h1 : (1 - 901 / 100 * u) * rv ≤ (1 - 901 / 100 * u) * ((1 + 8 * u) * (1 + u) * r0) :=
        mul_le_mul_of_nonneg_left up (by linarith)
      have h2 : (1 - 901 / 100 * u) * ((1 + 8 * u) * (1 + u)) ≤ 1 := by
        have e : (1 - 901 / 100 * u) * ((1 + 8 * u) * (1 + u))
            = 1 - u / 100 - 7309 / 100 * (u * u) - 7208 / 100 * (u * u * u) := by ring
        rw [e]
        have := mul_nonneg hu hu
        have := mul_nonneg (mul_nonneg hu hu) hu
        linarith
      refine h1.trans ?_
      have e : (1 - 901 / 100 * u) * ((1 + 8 * u) * (1 + u) * r0)
          = ((1 - 901 / 100 * u) * ((1 + 8 * u) * (1 + u))) * r0 := by ring
      rw [e]
      exact (mul_le_mul_of_nonneg_right h2 r00.le).trans_eq (one_mul _)
    · rw [div_le_iff₀ rv0]
      have h1 : (1 + 901 / 100 * u) * ((1 - 8 * u) * (1 - u) * r0) ≤ (1 + 901 / 100 * u) * rv :=
        mul_le_mul_of_nonneg_left dn (by positivity)
      have h2 : 1 ≤ (1 + 901 / 100 * u) * ((1 - 8 * u) * (1 - u)) := by
        have e : (1 + 901 / 100 * u) * ((1 - 8 * u) * (1 - u))
            = 1 + u * (1 / 100 - 7309 / 100 * u + 7208 / 100 * (u * u)) := by ring
        rw [e]
        have h3 : 0 ≤ 1 / 100 - 7309 / 100 * u + 7208 / 100 * (u * u) := by
          have := mul_nonneg hu hu
          linarith
        have := mul_nonneg hu h3
        linarith
      refine le_trans ?_ h1
      have e : (1 + 901 / 100 * u) * ((1 - 8 * u) * (1 - u) * r0)
          = ((1 + 901 / 100 * u) * ((1 - 8 * u) * (1 - u))) * r0 := by ring
      rw [e]
      exact le_mul_of_one_le_left r00.le h2
  have rr : |ρ - 1| ≤ 1002 / 100 * u := by
    have lo := mul_le_mul r1.1 r2.1 (by linarith) (le_trans (by linarith : (0 : ℝ) ≤ 1 - u) r1.1)
    have hi := mul_le_mul r1.2 r2.2 (le_trans (by linarith : (0 : ℝ) ≤ 1 - 901 / 100 * u) r2.1)
      (by linarith : (0 : ℝ) ≤ 1 + u)
    rw [← hρ] at lo hi
    have el : (1 - u) * (1 - 901 / 100 * u) = 1 - 1001 / 100 * u + 901 / 100 * (u * u) := by ring
    have eh : (1 + u) * (1 + 901 / 100 * u) = 1 + 1001 / 100 * u + 901 / 100 * (u * u) := by ring
    have := mul_nonneg hu hu
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have Q0e : |Q0 - X| ≤ |X| * (1002 / 100 * u) := by
    have e : Q0 - X = X * (ρ - 1) := by rw [Q0X]; ring
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_left rr (abs_nonneg _)
  have Qe : |mv / rv - Q0| ≤ u * |Q0| + etaMin / rv := by
    have e : mv / rv - Q0 = (mv - Pv * nv) / rv := by rw [hQ0]; ring
    rw [e, abs_div, abs_of_pos rv0, div_le_iff₀ rv0]
    refine m.trans (le_of_eq ?_)
    rw [hQ0, abs_div, abs_of_pos rv0]
    field_simp
  have ex : etaMin / rv ≤ u / 10 ^ 30 := by
    rw [div_le_iff₀ rv0]
    refine eta.trans ?_
    have h1 : u / 10 ^ 30 * (1 / 10 ^ 8) ≤ u / 10 ^ 30 * rv :=
      mul_le_mul_of_nonneg_left rvlo (by positivity)
    refine le_trans ?_ h1
    linarith
  have tot := quot_chain q Qe ex Q0e
  rw [XP, abs_mul, abs_of_pos nupos] at tot
  refine tot.trans (add_le_add ?_ ?_)
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ nupos.le
    have h1 := mul_le_mul_of_nonneg_right Psize (show 0 ≤ 1303 / 100 * u by positivity)
    linarith
  · have h2 := mul_le_mul_of_nonneg_right nulo (show 0 ≤ u / 10 by positivity)
    linarith

/-- The rounded root of `2 k + 1`. -/
lemma root_degree (M : ArithModel) {k : ℕ} (kl : k ≤ 100) :
    (M.sqrt_rn (lit M (2 * (k : ℝ) + 1))).IsFin ∧
      |(M.sqrt_rn (lit M (2 * (k : ℝ) + 1))).val - Real.sqrt (2 * (k : ℝ) + 1)| ≤ u * Real.sqrt (2 * (k : ℝ) + 1) := by
  have kr : (k : ℝ) ≤ 100 := by exact_mod_cast kl
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have l2 : lit M (2 * (k : ℝ) + 1) = lit M ((2 * k + 1 : ℕ) : ℝ) := by push_cast; rfl
  obtain ⟨lf, lv⟩ := holds.fields.lit_nat M (k := 2 * k + 1) (by omega)
  set sv := Real.sqrt (2 * (k : ℝ) + 1) with hsv
  have s1 : 1 ≤ sv := by rw [hsv, Real.one_le_sqrt]; linarith
  have s15 : sv ≤ 15 := by rw [hsv, Real.sqrt_le_left (by norm_num)]; nlinarith only [kr]
  have h0 : 0 ≤ (lit M (2 * (k : ℝ) + 1)).val := by rw [l2, lv]; positivity
  have f : (lit M (2 * (k : ℝ) + 1)).IsFin := by rw [l2]; exact lf
  have arg : (lit M (2 * (k : ℝ) + 1)).val = 2 * (k : ℝ) + 1 := by rw [l2, lv]; push_cast; rfl
  have r := holds.fields.round_ok M (x := Real.sqrt (lit M (2 * (k : ℝ) + 1)).val) (by
    rw [arg, ← hsv, abs_of_nonneg (by linarith)]
    refine s15.trans (le_trans ?_ (zpow_le_zpow_right₀ one_le_two (by norm_num : (4 : ℤ) ≤ 1000)))
    norm_num)
  rw [sqrt_rn_finite M f h0]
  refine ⟨r.1, ?_⟩
  rw [r.2, arg, ← hsv]
  have := rn_rel_err_of_ge M (x := sv) (by
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)) s1)
  rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ sv)] at this

/-- One side: the entry for the node `p` and the degree `k`. -/
lemma on_side_err (M : ArithModel) {ι : Type} {d : ℕ} (d_le : d ≤ 100) {z : ι → Float64Val} {a b : Float64Val}
    (s : Side a b) {N : ι → Fin (d + 1) → Float64Val} (call : N ∈ on_side M d z a b) (p : ι) (zf : (z p).IsFin)
    (hy : |local_y a b (z p).val| ≤ 1 + 2 / 10 ^ 5) (k : Fin (d + 1)) :
    (N p k).IsFin ∧ ∀ ζ : ℝ, |local_y a b ζ| ≤ 1 + 2 / 10 ^ 5 →
      |(N p k).val - Cells.onBasis a.val b.val k.val ζ| ≤
        nu a b k.val * (16 * u + 17 * u * (k.val : ℝ) ^ 2
          + 121 / 100 * (k.val : ℝ) ^ 2 * (2 * |(z p).val - ζ| / (b.val - a.val))) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have eta : etaMin ≤ u / 10 ^ 40 := eta_le_u
  unfold on_side at call
  obtain ⟨P, hP, call⟩ := Prog.mem_bind.1 call
  obtain ⟨root, hroot, call⟩ := Prog.mem_bind.1 call
  have hN := Prog.mem_each.1 (Prog.mem_each.1 call p) k
  obtain ⟨yf, ye, df, de⟩ := coord_err M s zf hy
  have rt := root_spec M s df de hroot
  set D := b.val - a.val with hD
  have D0 : 0 < D := lt_of_lt_of_le (by norm_num) s.lo
  set y := fun q => M.sub_rn (M.mul_rn (M.sub_rn (z q) a) (M.div_rn float64Two (M.sub_rn b a))) float64One with hyd
  have yv : (y p) = M.sub_rn (M.mul_rn (M.sub_rn (z p) a) (M.div_rn float64Two (M.sub_rn b a))) float64One := rfl
  rw [← yv] at yf ye
  have ysize : |(y p).val| ≤ 1 + 2001 / 10 ^ 8 := by
    have h1 := abs_sub_abs_le_abs_sub (y p).val (local_y a b (z p).val)
    linarith
  have kl : k.val ≤ 100 := by have := k.isLt; omega
  have kr : (k.val : ℝ) ≤ 100 := by exact_mod_cast kl
  have k0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  have fin := holds.fields._legendre_values.finite M y (n := d + 1) (by omega) hP p yf
    (ysize.trans (by norm_num))
  have Pe := (holds.fields._legendre_values.contract M y (n := d + 1) (by omega) hP p k
    (fun j _ => (fin j).1)).1
  have Pe' : |(P p k).val - Cells.legendre k.val (y p).val| ≤ 5 * u * (k.val : ℝ) ^ 2 := by
    refine Pe.trans ?_
    have T := legendre_le_wide ysize kl
    have kk : (k.val : ℝ) * (k.val - 1) ≤ (k.val : ℝ) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) k0
    have kk0 : 0 ≤ (k.val : ℝ) * (k.val - 1) := by
      rcases Nat.eq_zero_or_pos k.val with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ k.val := by exact_mod_cast h
        exact mul_nonneg k0 (by linarith)
    have h1 : 41 / 10 * ((k.val : ℝ) * (k.val - 1)) * u ≤ 41 / 10 * (k.val : ℝ) ^ 2 * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left kk (by norm_num)) hu
    refine (mul_le_mul h1 T (zero_le_one.trans (holds.fields.one_le_TA _ _))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hu)).trans ?_
    have := mul_nonneg hu (sq_nonneg (k.val : ℝ))
    nlinarith only [this]
  have Pl : |Cells.legendre k.val (y p).val| ≤ 1208 / 1000 :=
    (holds.fields.abs_legendre_le _ _).trans (legendre_le_wide ysize kl)
  have Psize : |(P p k).val| ≤ 12081 / 10000 := by
    have h1 := abs_sub_abs_le_abs_sub (P p k).val (Cells.legendre k.val (y p).val)
    have h2 : 5 * u * (k.val : ℝ) ^ 2 ≤ 5 * (1 / 10 ^ 15) * 100 ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu1 (by norm_num)) (pow_le_pow_left₀ k0 kr 2) (sq_nonneg _)
        (by norm_num)
    linarith
  -- the rounded root of `2 k + 1`
  have nf := root_degree M kl
  set sv := Real.sqrt (2 * (k.val : ℝ) + 1) with hsv
  have s1 : 1 ≤ sv := by rw [hsv, Real.one_le_sqrt]; linarith
  have s15 : sv ≤ 15 := by rw [hsv, Real.sqrt_le_left (by norm_num)]; nlinarith only [kr]
  have big : ∀ x : ℝ, |x| ≤ 10 ^ 14 → |x| ≤ 2 ^ (1000 : ℤ) := fun x hx =>
    hx.trans (le_trans (show (10 : ℝ) ^ 14 ≤ 2 ^ (50 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  set nv := (M.sqrt_rn (lit M (2 * (k.val : ℝ) + 1))).val with hnv
  have nl := abs_le.1 nf.2
  have us : u * sv ≤ 1 / 10 ^ 15 * sv := mul_le_mul_of_nonneg_right hu1 (by linarith)
  have nsize : |nv| ≤ 16 := abs_le.2 ⟨by linarith [nl.1], by linarith [nl.2]⟩
  have pn : |(P p k).val * nv| ≤ 20 := by
    rw [abs_mul]; exact (mul_le_mul Psize nsize (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have m := holds.fields.mul_ok M (fin k).1 nf.1 (big _ (pn.trans (by norm_num)))
  rw [← hnv] at m
  set mv := (M.mul_rn (P p k) (M.sqrt_rn (lit M (2 * (k.val : ℝ) + 1)))).val with hmv
  have msize : |mv| ≤ 21 := by
    have h1 := abs_sub_abs_le_abs_sub mv ((P p k).val * nv)
    have h2 : u * |(P p k).val * nv| ≤ 1 / 10 ^ 15 * 20 := mul_le_mul hu1 pn (abs_nonneg _) (by norm_num)
    have h3 := holds.fields.eta_le_one
    have h4 : etaMin ≤ 1 / 10 ^ 9 := eta.trans (by unfold u; norm_num)
    linarith [m.2]
  obtain ⟨rf, rvlo, rvhi, up, dn⟩ := rt
  set r0 := Real.sqrt D with hr0
  have r00 : 0 < r0 := Real.sqrt_pos.2 D0
  set rv := root.val with hrv
  have rv0 : 0 < rv := lt_of_lt_of_le (by norm_num) rvlo
  have mr : |mv / rv| ≤ 10 ^ 10 := by
    rw [abs_div, abs_of_pos rv0, div_le_iff₀ rv0]
    linarith
  have q := holds.fields.quot_ok M (a := M.mul_rn (P p k) (M.sqrt_rn (lit M (2 * (k.val : ℝ) + 1)))) (b := root)
    m.1 rf (by
      rw [← hrv, abs_of_pos rv0]
      refine le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-900 : ℤ) ≤ -30)) ?_) rvlo
      norm_num) (by
      rw [← hrv, abs_of_pos rv0]
      refine rvhi.trans (le_trans ?_ (zpow_le_zpow_right₀ one_le_two (by norm_num : (30 : ℤ) ≤ 900)))
      norm_num) (by
      rw [← hmv, ← hrv]
      refine mr.trans (le_trans ?_ (zpow_le_zpow_right₀ one_le_two (by norm_num : (40 : ℤ) ≤ 998)))
      norm_num) hN
  rw [← hmv, ← hrv] at q
  refine ⟨q.1, fun ζ hζ => ?_⟩
  set Nv := (N p k).val with hNv
  set Pv := (P p k).val with hPv
  -- the computed number against `nu P'`
  have nuv : nu a b k.val = sv / r0 := by
    rw [nu, ← hD, Real.sqrt_div (by positivity), ← hsv, ← hr0]
  have nupos : 0 < nu a b k.val := by rw [nuv]; exact div_pos (by linarith) r00
  have first : |Nv - nu a b k.val * Pv| ≤ nu a b k.val * (1575 / 100 * u) + nu a b k.val * (u / 10) := by
    have h := one_entry q.2 m.2 nf.2 s1 r00 rvlo up dn Psize (by rw [← nuv]; exact (nu_range s kl).1)
    rwa [← nuv] at h
  -- the shift from the computed coordinate to that of `ζ`
  have zs : |local_y a b ζ| ≤ 1 + 2001 / 10 ^ 8 := hζ.trans (by norm_num)
  have shift := legendre_lipschitz ysize zs kl
  have dy : |(y p).val - local_y a b ζ| ≤ 91 / 10 * u + 2 * |(z p).val - ζ| / D := by
    have e : local_y a b (z p).val - local_y a b ζ = 2 * ((z p).val - ζ) / D := by
      unfold local_y; rw [← hD]; ring
    have tri := abs_sub_le (y p).val (local_y a b (z p).val) (local_y a b ζ)
    rw [e, abs_div, abs_mul, abs_two, abs_of_pos D0] at tri
    linarith
  have second : |Pv - Cells.legendre k.val (local_y a b ζ)|
      ≤ 5 * u * (k.val : ℝ) ^ 2 + 1208 / 1000 * (k.val : ℝ) ^ 2 * (91 / 10 * u + 2 * |(z p).val - ζ| / D) := by
    have tri := abs_sub_le Pv (Cells.legendre k.val (y p).val) (Cells.legendre k.val (local_y a b ζ))
    have h1 := mul_le_mul_of_nonneg_left dy (show 0 ≤ 1208 / 1000 * (k.val : ℝ) ^ 2 by positivity)
    linarith
  rw [onBasis_eq a b _ _ (by rw [← hD]; exact D0.ne')]
  have tri := abs_sub_le Nv (nu a b k.val * Pv) (nu a b k.val * Cells.legendre k.val (local_y a b ζ))
  have e : nu a b k.val * Pv - nu a b k.val * Cells.legendre k.val (local_y a b ζ)
      = nu a b k.val * (Pv - Cells.legendre k.val (local_y a b ζ)) := by ring
  rw [e, abs_mul, abs_of_pos nupos] at tri
  have s2 := mul_le_mul_of_nonneg_left second nupos.le
  refine (tri.trans (add_le_add first s2)).trans ?_
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ nupos.le
  have W : 0 ≤ 2 * |(z p).val - ζ| / D := by positivity
  have kk : 0 ≤ (k.val : ℝ) ^ 2 := sq_nonneg _
  have uk := mul_nonneg hu kk
  have kW := mul_nonneg kk W
  nlinarith only [hu, uk, kW]

/-- `orthonormal_legendre`, lines 259-267, as on the page. Assumptions: the sides of the box (data check), `d ≤ 100`,
the finite numbers `ζ'`, the power of the C library with error `≤ 8 u` (in `on_side`). The number test inside
`legendre_values`, which the page assumes too, is not needed for this bound.

If `|y (ζ')| ≤ 1 + 2 10^-5`, the entry is finite, and for each real `ζ` with `|y (ζ)| ≤ 1 + 2 10^-5` it misses
`N_a (ζ)` by at most the bound of the page. The page asks `|y| ≤ 1 + 2 10^-5` for both numbers before anything is
claimed; here the same. -/
theorem orthonormal_legendre.contract (M : ArithModel) (box : Cells.Box) {d : ℕ} (d_le : d ≤ 100) {ι : Type}
    (rho z : ι → Float64Val) (side_r : Side box.r1 box.r2) (side_z : Side box.z1 box.z2)
    {out : (ι → Fin (d + 1) → Float64Val) × (ι → Fin (d + 1) → Float64Val)}
    (call : out ∈ orthonormal_legendre M box d rho z) (p : ι) (a : Fin (d + 1)) :
    ((rho p).IsFin → |local_y box.r1 box.r2 (rho p).val| ≤ 1 + 2 / 10 ^ 5 →
      (out.1 p a).IsFin ∧ ∀ ζ : ℝ, |local_y box.r1 box.r2 ζ| ≤ 1 + 2 / 10 ^ 5 →
        |(out.1 p a).val - Cells.onBasis box.r1.val box.r2.val a.val ζ| ≤
          nu box.r1 box.r2 a.val * (16 * u + 17 * u * (a.val : ℝ) ^ 2
            + 121 / 100 * (a.val : ℝ) ^ 2 * (2 * |(rho p).val - ζ| / (box.r2.val - box.r1.val)))) ∧
    ((z p).IsFin → |local_y box.z1 box.z2 (z p).val| ≤ 1 + 2 / 10 ^ 5 →
      (out.2 p a).IsFin ∧ ∀ ζ : ℝ, |local_y box.z1 box.z2 ζ| ≤ 1 + 2 / 10 ^ 5 →
        |(out.2 p a).val - Cells.onBasis box.z1.val box.z2.val a.val ζ| ≤
          nu box.z1 box.z2 a.val * (16 * u + 17 * u * (a.val : ℝ) ^ 2
            + 121 / 100 * (a.val : ℝ) ^ 2 * (2 * |(z p).val - ζ| / (box.z2.val - box.z1.val)))) := by
  rw [orthonormal_legendre_def] at call
  obtain ⟨Lr, hr, call⟩ := Prog.mem_bind.1 call
  obtain ⟨Lz, hz, call⟩ := Prog.mem_bind.1 call
  rw [Prog.mem_pure] at call
  subst call
  exact ⟨fun f h => on_side_err M d_le side_r hr p f h a, fun f h => on_side_err M d_le side_z hz p f h a⟩

/-! ### `StatePolynomials._prepare`, one step: raised moduli and errors, majorant and allowance -/

/-- The stored record of a mesh cell: `C`, `e`, `de` and the degrees of `rec`. `deg_t`, `deg_x` hold the degree
plus 1, so that the degree `-1` is 0. -/
structure CellRecord (h nc nt nx : ℕ) where
  C : Fin h → Fin nc → Fin nt → Fin nx → ComplexF
  e : Fin h → Fin nc → Float64Val
  de : Fin h → Fin nc → Float64Val
  deg_t : Fin h → Fin nc → ℕ
  deg_x : Fin h → Fin nc → ℕ

/-- `where(x > 0, x.clamp_min(low), x)`, lines 151 and 156. -/
noncomputable def raise (x low : Float64Val) : Float64Val := if 0 < x.val then clamp_min x low else x

/-- The literal `1 + eps` of the program text. -/
noncomputable def one_plus (M : ArithModel) (eps : ℝ) : Float64Val := M.add_rn float64One (lit M eps)

/-- `rt`, lines 164-169. -/
noncomputable def rt (M : ArithModel) (G : Mesh) (i : Fin G.nt) : Float64Val :=
  M.div_rn (if (G.t_knots i.succ).val ≤ 1 / 2 then G.t_knots i.succ else G.s_knots i.castSucc) (G.half_t i)

/-- `rx`, line 170. -/
noncomputable def rx (M : ArithModel) (G : Mesh) (j : Fin G.nx) : Float64Val :=
  M.div_rn (G.x_knots j.succ) (G.half_x j)

/-- `growth`, line 174. -/
noncomputable def growth (M : ArithModel) (rt rx : Float64Val) (k l : ℕ) : Float64Val :=
  M.add_rn
    (M.add_rn (lit M (1 / 10 ^ 12))
      (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 14)) (M.add_rn rt float64Two)) (lit M ((k : ℝ) ^ 2))))
    (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 14)) (M.add_rn rx float64Two)) (lit M ((l : ℝ) ^ 2)))

/-- `upper`, lines 149-154, from the computed modulus `m`. -/
noncomputable def upper (M : ArithModel) (z : ComplexF) (m : Float64Val) : Float64Val :=
  M.mul_rn (if z.1.val ≠ 0 ∨ z.2.val ≠ 0 then clamp_min m (lit M (1 / 10 ^ 200)) else float64Zero)
    (one_plus M (1 / 10 ^ 15))

/-- The counted degrees, lines 158-160. -/
def CellRecord.counted {h nc nt nx : ℕ} (rec : CellRecord h nc nt nx) (a : Fin h) (c : Fin nc) (k : Fin nt)
    (l : Fin nx) : Prop := k.val < rec.deg_t a c ∧ l.val < rec.deg_x a c

instance {h nc nt nx : ℕ} (rec : CellRecord h nc nt nx) (a : Fin h) (c : Fin nc) (k : Fin nt) (l : Fin nx) :
    Decidable (rec.counted a c k l) := inferInstanceAs (Decidable (_ ∧ _))

/-- The test of lines 161-163: the coefficients vanish beyond the counted degrees, and
`(deg_t + 1) (deg_x + 1) de <= e (1 + 1e-12)` with the raised numbers. -/
def CellRecord.test (M : ArithModel) {h nc nt nx : ℕ} (rec : CellRecord h nc nt nx) : Prop :=
  ∀ a c, (∀ k l, ¬rec.counted a c k l → (rec.C a c k l).1.val = 0 ∧ (rec.C a c k l).2.val = 0) ∧
    Float64Val.le
      (M.mul_rn (M.mul_rn (raise (rec.de a c) (lit M (1 / 10 ^ 220))) (lit M (rec.deg_t a c))) (lit M (rec.deg_x a c)))
      (M.mul_rn (raise (rec.e a c) (lit M (1 / 10 ^ 200))) (one_plus M (1 / 10 ^ 12)))

/-- Lines 149-182 for one mesh cell, without the tests of shape and type and without the copies: the test of lines
161-163, then `al` and `A`. -/
noncomputable irreducible_def StatePolynomials._prepare (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx)
    {h nc nt nx : ℕ} (rec : CellRecord h nc nt nx) :
    Prog ((Fin h → Fin nc → Float64Val) × (Fin h → Fin nc → Fin nt → Fin nx → Float64Val)) := do
  let modulus ← Prog.each fun a => Prog.each fun c => Prog.each fun k => Prog.each fun l =>
    Assume.cuda.abs M (rec.C a c k l)
  let err := fun a c => raise (rec.e a c) (lit M (1 / 10 ^ 200))
  let err1 := fun a c => raise (rec.de a c) (lit M (1 / 10 ^ 220))
  Prog.require (rec.test M)
  let al ← Prog.each fun a => Prog.each fun c => do
    let S ← Assume.torch.sum M fun m : Fin (nt * nx) =>
      M.mul_rn (upper M (rec.C a c (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2)
          (modulus a c (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2))
        (growth M (rt M G i) (rx M G j) (finProdFinEquiv.symm m).1.val (finProdFinEquiv.symm m).2.val)
    pure (M.mul_rn (clamp_min (M.add_rn (err a c) S) (lit M (1 / 10 ^ 100))) (one_plus M (1 / 10 ^ 12)))
  pure (al, fun a c k l => M.add_rn (upper M (rec.C a c k l) (modulus a c k l))
    (M.mul_rn (err1 a c) (if rec.counted a c k l then float64One else float64Zero)))

lemma mul_one_exact (M : ArithModel) {x : Float64Val} (hx : x.IsFin) : M.mul_rn x float64One = x := by
  cases x with
  | finite v hv =>
    have h : IsFloat64 ((Float64Val.finite v hv).val * float64One.val) := by
      rw [val_float64One, mul_one]; exact hv
    rw [mul_rn_of_exact M hx isFin_float64One h]
    congr 1
    rw [val_float64One, mul_one]; rfl
  | posInf => exact hx.elim
  | negInf => exact hx.elim
  | nan => exact hx.elim

/-- `gamma_kl` of the page, for any two ratios `rho_t`, `rho_x`. -/
noncomputable def gamma (rho_t rho_x : ℝ) (k l : ℕ) : ℝ :=
  1 / 10 ^ 12 + 1 / 10 ^ 14 * (rho_t + 2) * (k : ℝ) ^ 2 + 1 / 10 ^ 14 * (rho_x + 2) * (l : ℝ) ^ 2

/-- The assumptions of the page on one record. `c a k l` are the exact coefficients. -/
structure RecordOk {h nc nt nx : ℕ} (rec : CellRecord h nc nt nx)
    (c : Fin h → Fin nc → Fin nt → Fin nx → ℂ) : Prop where
  C_fin : ∀ a b k l, (rec.C a b k l).IsFin
  e_fin : ∀ a b, (rec.e a b).IsFin ∧ 0 ≤ (rec.e a b).val
  /-- not on the page, added there by this step: with `e` near the largest number the test of line 162 passes as
  `inf <= inf` -/
  e_small : ∀ a b, (rec.e a b).val ≤ 2 ^ (900 : ℤ)
  de_fin : ∀ a b, (rec.de a b).IsFin ∧ 0 ≤ (rec.de a b).val
  de_rel : ∀ a b k l, (rec.C a b k l).IsFin → 1 / 10 ^ 14 * ‖(rec.C a b k l).val‖ ≤ (rec.de a b).val
  near : ∀ a b k l, ‖(rec.C a b k l).val - c a b k l‖ ≤ 9 / 10 * (rec.de a b).val
  c_zero : ∀ a b k l, ¬rec.counted a b k l → c a b k l = 0
  deg_t_le : ∀ a b, rec.deg_t a b ≤ nt
  deg_x_le : ∀ a b, rec.deg_x a b ≤ nx
  size : nt * nx ≤ 2500

lemma lit_nat_small (M : ArithModel) {k : ℕ} (hk : k ≤ 10 ^ 7) :
    (lit M (k : ℝ)).IsFin ∧ (lit M (k : ℝ)).val = k := by
  have f : IsFloat64 (k : ℝ) := isFloat64_natCast (le_trans hk (by norm_num))
  have e : lit M (k : ℝ) = .finite (k : ℝ) f := roundRNVal_eq_self M f
  rw [e]; exact ⟨trivial, rfl⟩

lemma normal_of_le {x y : ℝ} (h : (2 : ℝ) ^ (-1000 : ℤ) ≤ x) (hy : x ≤ y) : (2 : ℝ) ^ (-1022 : ℤ) ≤ y :=
  le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -1000)) h) hy

lemma tiny_le {x : ℝ} {n : ℕ} (h : (1 : ℝ) / 2 ^ n ≤ x) (hn : n ≤ 1000) : (2 : ℝ) ^ (-1000 : ℤ) ≤ x := by
  refine le_trans ?_ h
  have e : (1 : ℝ) / 2 ^ n = 2 ^ (-(n : ℤ)) := by rw [zpow_neg, zpow_natCast, one_div]
  rw [e]
  exact zpow_le_zpow_right₀ one_le_two (by omega)

/-- A decimal `10^-n` of the program, `n ≤ 250`: stored within `u`, and not huge. -/
lemma lit_dec (M : ArithModel) {x : ℝ} (lo : (1 : ℝ) / 2 ^ 900 ≤ x) (hi : x ≤ 1) :
    (lit M x).IsFin ∧ (1 - u) * x ≤ (lit M x).val ∧ (lit M x).val ≤ (1 + u) * x := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) lo
  have ax : |x| ≤ omegaMax := by
    rw [abs_of_pos x0]
    exact hi.trans (le_trans (by norm_num : (1 : ℝ) ≤ 2 ^ (1 : ℤ)) (two_zpow_le_omegaMax (by norm_num)))
  obtain ⟨f, v⟩ := lit_val M ax
  have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := normal_of_le (tiny_le lo (by norm_num)) le_rfl
  rw [v]
  exact ⟨f, rn_ge_of_normal M n, rn_le_of_normal M n⟩

lemma ten_pow_ge {n : ℕ} (hn : n ≤ 225) : (1 : ℝ) / 2 ^ 900 ≤ 1 / 10 ^ n := by
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h1 : (10 : ℝ) ^ n ≤ (2 ^ 4) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  rw [← pow_mul] at h1
  exact h1.trans (pow_le_pow_right₀ one_le_two (by omega))

/-- The modulus of the card, from below, for `0` and for numbers that are not tiny. -/
lemma abs_lower (M : ArithModel) {z : ComplexF} {m : Float64Val} (h : m ∈ Assume.cuda.abs M z) (fin : m.IsFin)
    (big : (2 : ℝ) ^ (-900 : ℤ) ≤ ‖z.val‖) : (1 - 51 / 10 * u) * ‖z.val‖ ≤ m.val := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have r := (h.2 fin).2
  have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ ‖z.val‖ :=
    le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -900)) big
  have lo := rn_ge_of_normal M n
  have tail : (2 : ℝ) ^ (-1000 : ℤ) ≤ u / 1000 * ‖z.val‖ := by
    have h1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ u / 1000 * 2 ^ (-900 : ℤ) := by
      have h2 : (2 : ℝ) ^ (-1000 : ℤ) = 2 ^ (-100 : ℤ) * 2 ^ (-900 : ℤ) := by
        rw [← zpow_add₀ two_ne_zero]; norm_num
      rw [h2]
      refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg zero_le_two _)
      unfold u; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left big (by positivity))
  have l := (abs_le.1 r).1
  have h4 : 0 ≤ 1 - 4 * u := by linarith
  have h5 := mul_le_mul_of_nonneg_left lo h4
  have z0 := norm_nonneg z.val
  have uu : 0 ≤ u * u * ‖z.val‖ := mul_nonneg (mul_nonneg hu hu) z0
  have e : (1 - 4 * u) * ((1 - u) * ‖z.val‖) = ‖z.val‖ - 5 * (u * ‖z.val‖) + 4 * (u * u * ‖z.val‖) := by ring
  have un := mul_nonneg hu z0
  linarith

lemma pow_bern (n : ℕ) : 1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
  have := one_add_mul_le_pow (a := -u) (by have := u_lt_one; linarith) n
  simpa [mul_neg, ← sub_eq_add_neg] using this

/-- `upper` is at least the modulus of the stored coefficient, and 0 or at least `10^-201`. -/
lemma upper_spec (M : ArithModel) {z : ComplexF} {m : Float64Val} (h : m ∈ Assume.cuda.abs M z) (zf : z.IsFin) :
    AtLeast (upper M z m) ‖z.val‖ ∧
      ((z.1.val ≠ 0 ∨ z.2.val ≠ 0) → AtLeast (upper M z m) (1 / 10 ^ 201)) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have uu : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
  -- the factor `1 + 1e-15`
  have c := lit_dec M (x := 1 / 10 ^ 15) (ten_pow_ge (by norm_num)) (by norm_num)
  have f : AtLeast (one_plus M (1 / 10 ^ 15)) (1 + 7 * u) := by
    have a := atLeast_add M (a := float64One) (b := lit M (1 / 10 ^ 15)) (p := 1) (q := (1 - u) * (1 / 10 ^ 15))
      (atLeast_of_fin isFin_float64One (by rw [val_float64One]; norm_num) (by rw [val_float64One]))
      (atLeast_of_fin c.1 (le_trans (mul_nonneg one_sub_u_pos.le (by norm_num)) c.2.1) c.2.1)
      zero_le_one (mul_nonneg one_sub_u_pos.le (by norm_num))
    refine a.mono ?_
    have e : (1 : ℝ) / 10 ^ 15 ≥ 9 * u := by unfold u; norm_num
    have h2 : (1 - u) * (9 * u) ≤ (1 - u) * (1 / 10 ^ 15) := mul_le_mul_of_nonneg_left e one_sub_u_pos.le
    have h3 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) h2) one_sub_u_pos.le
    refine le_trans ?_ h3
    have ee : (1 - u) * (1 + (1 - u) * (9 * u)) = 1 + 8 * u - 18 * (u * u) + 9 * (u * u * u) := by ring
    rw [ee]
    have := mul_nonneg (mul_nonneg hu hu) hu
    linarith
  unfold upper
  by_cases nz : z.1.val ≠ 0 ∨ z.2.val ≠ 0
  swap
  · rw [if_neg nz]
    have z0 : z.val = 0 := by
      push Not at nz
      change (⟨z.1.val, z.2.val⟩ : ℂ) = 0
      rw [nz.1, nz.2]; rfl
    refine ⟨?_, fun h => absurd h nz⟩
    rw [z0, norm_zero]
    have a := atLeast_mul M (a := float64Zero) (p := 0) (q := 1 + 7 * u)
      (atLeast_of_fin isFin_float64Zero le_rfl le_rfl) f le_rfl (by positivity) (Or.inl (zero_mul _))
    exact a.mono (by rw [zero_mul, mul_zero])
  rw [if_pos nz]
  have lo := lit_dec M (x := 1 / 10 ^ 200) (ten_pow_ge (by norm_num)) (by norm_num)
  set low := lit M (1 / 10 ^ 200) with hlow
  set B := max (99 / 100 * (1 / 10 ^ 200)) ((1 - 51 / 10 * u) * ‖z.val‖) with hB
  have m' : AtLeast (clamp_min m low) B := by
    refine ⟨?_, fun fin => ?_⟩
    · unfold clamp_min
      split_ifs
      · exact nonNegOrInf_of_fin lo.1 (le_trans (mul_nonneg one_sub_u_pos.le (by norm_num)) lo.2.1)
      · exact h.1
    have lowv : 99 / 100 * (1 / 10 ^ 200) ≤ low.val := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by norm_num)) lo.2.1
      linarith
    have ge : low.val ≤ (clamp_min m low).val ∧ (m.IsFin → m.val ≤ (clamp_min m low).val) := by
      unfold clamp_min at fin ⊢
      split_ifs at fin ⊢ with c
      · exact ⟨le_rfl, fun _ => c.2.le⟩
      · exact ⟨not_lt.1 fun hlt => c ⟨fin, hlt⟩, fun _ => le_rfl⟩
    have mfin : m.IsFin := by
      unfold clamp_min at fin
      split_ifs at fin with c
      · exact c.1
      · exact fin
    refine max_le (lowv.trans ge.1) ?_
    by_cases big : (2 : ℝ) ^ (-900 : ℤ) ≤ ‖z.val‖
    · exact (abs_lower M h mfin big).trans (ge.2 mfin)
    · refine le_trans ?_ (lowv.trans ge.1)
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) ?_
      refine (not_le.1 big).le.trans ?_
      have e : (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 := by rw [zpow_neg, zpow_ofNat, one_div]
      rw [e]
      have h1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 10 ^ 201 := ten_pow_ge (by norm_num)
      refine h1.trans ?_
      norm_num
  have B0 : 99 / 100 * (1 / 10 ^ 200) ≤ B := le_max_left _ _
  have Bpos : 0 ≤ B := le_trans (by norm_num) B0
  have prod : (2 : ℝ) ^ (-1022 : ℤ) ≤ B * (1 + 7 * u) := by
    have h1 : B ≤ B * (1 + 7 * u) := le_mul_of_one_le_right Bpos (by linarith)
    refine normal_of_le (x := 99 / 100 * (1 / 10 ^ 200)) (tiny_le (n := 700) ?_ (by norm_num)) (B0.trans h1)
    have h2 : (1 : ℝ) / 2 ^ 700 ≤ 1 / 10 ^ 203 := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h3 : (10 : ℝ) ^ 203 ≤ 2 ^ 700 := by
        have h4 : (10 : ℝ) ^ 203 ≤ (10 ^ 3) ^ 68 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
        have h5 : ((10 : ℝ) ^ 3) ^ 68 ≤ (2 ^ 10) ^ 68 := pow_le_pow_left₀ (by positivity) (by norm_num) _
        rw [← pow_mul 2] at h5
        exact h4.trans (h5.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
      exact h3
    exact h2.trans (by norm_num)
  have a := atLeast_mul M m' f Bpos (by positivity) (Or.inr prod)
  have key : ∀ x, x ≤ B → x ≤ (1 - u) * (B * (1 + 7 * u)) := by
    intro x hx
    refine hx.trans ?_
    have e : (1 - u) * (B * (1 + 7 * u)) = B * ((1 - u) * (1 + 7 * u)) := by ring
    rw [e]
    refine le_mul_of_one_le_right Bpos ?_
    have e2 : (1 - u) * (1 + 7 * u) = 1 + 6 * u - 7 * (u * u) := by ring
    rw [e2]; linarith
  refine ⟨?_, fun _ => a.mono (key _ (le_trans (by norm_num) B0))⟩
  -- at least the modulus: the factor makes up the loss of the modulus
  refine a.mono ?_
  by_cases big : (2 : ℝ) ^ (-900 : ℤ) ≤ ‖z.val‖
  · have h1 : (1 - 51 / 10 * u) * ‖z.val‖ ≤ B := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1 - u) * (1 + 7 * u) from
      mul_nonneg one_sub_u_pos.le (by positivity))
    have e : (1 - u) * (B * (1 + 7 * u)) = B * ((1 - u) * (1 + 7 * u)) := by ring
    rw [e]
    refine le_trans ?_ h2
    have one : 1 ≤ (1 - 51 / 10 * u) * ((1 - u) * (1 + 7 * u)) := by
      have e2 : (1 - 51 / 10 * u) * ((1 - u) * (1 + 7 * u))
          = 1 + u * (9 / 10 - 376 / 10 * u + 357 / 10 * (u * u)) := by ring
      have h3 : 0 ≤ 9 / 10 - 376 / 10 * u + 357 / 10 * (u * u) := by
        have := mul_nonneg hu hu
        linarith
      have := mul_nonneg hu h3
      rw [e2]; linarith
    have e3 : (1 - 51 / 10 * u) * ‖z.val‖ * ((1 - u) * (1 + 7 * u))
        = ‖z.val‖ * ((1 - 51 / 10 * u) * ((1 - u) * (1 + 7 * u))) := by ring
    rw [e3]
    exact le_mul_of_one_le_right (norm_nonneg _) one
  · refine key _ (le_trans (not_le.1 big).le (le_trans ?_ B0))
    have e : (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 := by rw [zpow_neg, zpow_ofNat, one_div]
    rw [e]
    have h1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 10 ^ 201 := ten_pow_ge (by norm_num)
    refine h1.trans ?_
    norm_num

theorem StatePolynomials._prepare.exists_result (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx)
    {h nc nt nx : ℕ} (rec : CellRecord h nc nt nx) (test : rec.test M) :
    ∃ out, out ∈ StatePolynomials._prepare M G i j rec := by
  rw [StatePolynomials._prepare_def]
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
    Prog.exists_each fun _ => Assume.cuda.exists_abs M _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_require test) fun _ _ => ?_
  exact Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ =>
    Prog.exists_bind (Assume.torch.exists_sum M _) fun _ _ => Prog.exists_pure _) fun _ _ => Prog.exists_pure _

lemma raise_spec (M : ArithModel) {x : Float64Val} (xf : x.IsFin) (x0 : 0 ≤ x.val) {e : ℝ}
    (lo : (1 : ℝ) / 2 ^ 900 ≤ e) (hi : e ≤ 1) :
    (raise x (lit M e)).IsFin ∧ x.val ≤ (raise x (lit M e)).val ∧ (raise x (lit M e)).val ≤ max x.val (2 * e) ∧
      ((raise x (lit M e)).val = 0 ∨ (1 - u) * e ≤ (raise x (lit M e)).val) := by
  have d := lit_dec M lo hi
  have e0 : 0 < e := lt_of_lt_of_le (by positivity) lo
  have hu := u_nonneg
  have l2 : (lit M e).val ≤ 2 * e := d.2.2.trans (mul_le_mul_of_nonneg_right (by have := u_lt_one; linarith) e0.le)
  unfold raise clamp_min
  split_ifs with h1 h2
  · exact ⟨d.1, h2.2.le, le_max_of_le_right l2, Or.inr d.2.1⟩
  · refine ⟨xf, le_rfl, le_max_left _ _, Or.inr (d.2.1.trans ?_)⟩
    exact not_lt.1 fun c => h2 ⟨xf, c⟩
  · have : x.val = 0 := le_antisymm (not_lt.1 h1) x0
    exact ⟨xf, le_rfl, le_max_left _ _, Or.inl this⟩

lemma one_plus_twelve (M : ArithModel) : (one_plus M (1 / 10 ^ 12)).IsFin ∧ 1 + 9000 * u ≤ (one_plus M (1 / 10 ^ 12)).val ∧
    (one_plus M (1 / 10 ^ 12)).val ≤ 1 + 2 / 10 ^ 12 := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have c := lit_dec M (x := 1 / 10 ^ 12) (ten_pow_ge (by norm_num)) (by norm_num)
  set w := (lit M (1 / 10 ^ 12)).val with hw
  have w0 : 0 ≤ w := le_trans (mul_nonneg one_sub_u_pos.le (by norm_num)) c.2.1
  have uw : u * (1 / 10 ^ 12) ≤ 1 / 10 ^ 15 * (1 / 10 ^ 12) := mul_le_mul_of_nonneg_right hu1 (by norm_num)
  have wu : w ≤ 1001 / 1000 * (1 / 10 ^ 12) := by
    refine c.2.2.trans (mul_le_mul_of_nonneg_right ?_ (by norm_num))
    linarith
  have sum : |float64One.val + (lit M (1 / 10 ^ 12)).val| ≤ 2 ^ (1000 : ℤ) := by
    rw [val_float64One, ← hw, abs_of_nonneg (by linarith)]
    refine le_trans (show 1 + w ≤ 2 ^ (1 : ℤ) by rw [zpow_one]; linarith) ?_
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have a := holds.fields.add_ok M isFin_float64One c.1 sum
  rw [val_float64One, ← hw, abs_of_nonneg (show (0 : ℝ) ≤ 1 + w by linarith)] at a
  have b := abs_le.1 a.2
  have uw1 : u * w ≤ 1 / 10 ^ 15 * w := mul_le_mul_of_nonneg_right hu1 w0
  have uw2 : u * (1 + w) = u + u * w := by ring
  have big : 9006 * u ≤ w := by
    refine le_trans ?_ c.2.1
    have h1 : 9007 * u ≤ 1 / 10 ^ 12 := by unfold u; norm_num
    have h2 : (1 - u) * (9007 * u) ≤ (1 - u) * (1 / 10 ^ 12) := mul_le_mul_of_nonneg_left h1 one_sub_u_pos.le
    refine le_trans ?_ h2
    have e : (1 - u) * (9007 * u) = 9007 * u - 9007 * (u * u) := by ring
    have : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
    rw [e]; linarith
  refine ⟨a.1, ?_, ?_⟩
  · unfold one_plus
    linarith [b.1]
  · unfold one_plus
    linarith [b.2]

/-- The growth of line 174 is at least `(1 - u)^6 gamma`. -/
lemma growth_lower (M : ArithModel) {rho_t rho_x : Float64Val} (tf : rho_t.IsFin) (t0 : 0 ≤ rho_t.val)
    (xf : rho_x.IsFin) (x0 : 0 ≤ rho_x.val) {k l : ℕ} (hk : k ≤ 2500) (hl : l ≤ 2500) :
    AtLeast (growth M rho_t rho_x k l) ((1 - u) ^ 6 * gamma rho_t.val rho_x.val k l) := by
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have q1 : 1 - u ≤ 1 := by linarith [u_nonneg]
  have half : 1 / 2 ≤ 1 - u := by
    have : u ≤ 1 / 10 ^ 15 := u_le
    linarith
  have c12 := lit_dec M (x := 1 / 10 ^ 12) (ten_pow_ge (by norm_num)) (by norm_num)
  have c14 := lit_dec M (x := 1 / 10 ^ 14) (ten_pow_ge (by norm_num)) (by norm_num)
  have a12 : AtLeast (lit M (1 / 10 ^ 12)) ((1 - u) * (1 / 10 ^ 12)) :=
    atLeast_of_fin c12.1 (le_trans (mul_nonneg q0 (by norm_num)) c12.2.1) c12.2.1
  have a14 : AtLeast (lit M (1 / 10 ^ 14)) ((1 - u) * (1 / 10 ^ 14)) :=
    atLeast_of_fin c14.1 (le_trans (mul_nonneg q0 (by norm_num)) c14.2.1) c14.2.1
  have part : ∀ (r : Float64Val), r.IsFin → 0 ≤ r.val → ∀ n : ℕ, n ≤ 2500 →
      AtLeast (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 14)) (M.add_rn r float64Two)) (lit M ((n : ℝ) ^ 2)))
        ((1 - u) ^ 4 * (1 / 10 ^ 14 * (r.val + 2) * (n : ℝ) ^ 2)) := by
    intro r rf r0 n hn
    have two : AtLeast float64Two 2 := atLeast_of_fin isFin_float64Two (by rw [val_float64Two]; norm_num)
      (by rw [val_float64Two])
    have s := atLeast_add M (atLeast_of_fin rf r0 le_rfl) two r0 zero_le_two
    have s0 : 0 ≤ (1 - u) * (r.val + 2) := mul_nonneg q0 (by linarith)
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * (1 / 10 ^ 14) * ((1 - u) * (r.val + 2)) := by
      have h1 : 1 / 2 * (1 / 10 ^ 14) ≤ (1 - u) * (1 / 10 ^ 14) := mul_le_mul_of_nonneg_right half (by norm_num)
      have h2 : (1 : ℝ) ≤ (1 - u) * (r.val + 2) := by
        have := mul_le_mul half (show (2 : ℝ) ≤ r.val + 2 by linarith) zero_le_two q0
        linarith
      refine normal_of_le (x := 1 / 2 * (1 / 10 ^ 14) * 1) (tiny_le (n := 100) (by norm_num) (by norm_num)) ?_
      exact mul_le_mul h1 h2 zero_le_one (mul_nonneg q0 (by norm_num))
    have m := atLeast_mul M a14 s (mul_nonneg q0 (by norm_num)) s0 (Or.inr normal)
    have sq : (lit M ((n : ℝ) ^ 2)).IsFin ∧ (lit M ((n : ℝ) ^ 2)).val = (n : ℝ) ^ 2 := by
      have h := lit_nat_small M (k := n ^ 2) ((Nat.pow_le_pow_left hn 2).trans (by norm_num))
      push_cast at h
      exact h
    have asq : AtLeast (lit M ((n : ℝ) ^ 2)) ((n : ℝ) ^ 2) :=
      atLeast_of_fin sq.1 (by rw [sq.2]; positivity) sq.2.symm.le
    have m0 : 0 ≤ (1 - u) * ((1 - u) * (1 / 10 ^ 14) * ((1 - u) * (r.val + 2))) :=
      mul_nonneg q0 (mul_nonneg (mul_nonneg q0 (by norm_num)) s0)
    have normal2 : (1 - u) * ((1 - u) * (1 / 10 ^ 14) * ((1 - u) * (r.val + 2))) * (n : ℝ) ^ 2 = 0 ∨
        (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * ((1 - u) * (1 / 10 ^ 14) * ((1 - u) * (r.val + 2))) * (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · left; rw [h]; simp
      right
      have n1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast h)
      have h1 : 1 / 2 * (1 / 2 * (1 / 10 ^ 14) * 1) ≤
          (1 - u) * ((1 - u) * (1 / 10 ^ 14) * ((1 - u) * (r.val + 2))) := by
        refine mul_le_mul half (mul_le_mul (mul_le_mul_of_nonneg_right half (by norm_num)) ?_ zero_le_one
          (mul_nonneg q0 (by norm_num))) (by norm_num) q0
        have := mul_le_mul half (show (2 : ℝ) ≤ r.val + 2 by linarith) zero_le_two q0
        linarith
      refine normal_of_le (x := 1 / 2 * (1 / 2 * (1 / 10 ^ 14) * 1) * 1)
        (tiny_le (n := 100) (by norm_num) (by norm_num)) ?_
      exact mul_le_mul h1 n1 zero_le_one m0
    refine (atLeast_mul M m asq m0 (sq_nonneg _) normal2).mono (le_of_eq ?_)
    ring
  have pt := part rho_t tf t0 k hk
  have px := part rho_x xf x0 l hl
  have X0 : 0 ≤ 1 / 10 ^ 14 * (rho_t.val + 2) * (k : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  have Y0 : 0 ≤ 1 / 10 ^ 14 * (rho_x.val + 2) * (l : ℝ) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  have s1 := atLeast_add M a12 pt (mul_nonneg q0 (by norm_num)) (mul_nonneg (pow_nonneg q0 _) X0)
  have s1' : AtLeast (M.add_rn (lit M (1 / 10 ^ 12))
      (M.mul_rn (M.mul_rn (lit M (1 / 10 ^ 14)) (M.add_rn rho_t float64Two)) (lit M ((k : ℝ) ^ 2))))
      ((1 - u) ^ 5 * (1 / 10 ^ 12 + 1 / 10 ^ 14 * (rho_t.val + 2) * (k : ℝ) ^ 2)) := by
    refine s1.mono ?_
    have h1 : (1 - u) ^ 4 ≤ 1 - u := by
      have := pow_le_pow_of_le_one q0 q1 (show 1 ≤ 4 by norm_num)
      rwa [pow_one] at this
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 / 10 ^ 12 by norm_num)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl
      ((1 - u) ^ 4 * (1 / 10 ^ 14 * (rho_t.val + 2) * (k : ℝ) ^ 2)))) q0
    refine le_trans (le_of_eq ?_) h3
    ring
  have s2 := atLeast_add M s1' px (mul_nonneg (pow_nonneg q0 _) (add_nonneg (by norm_num) X0))
    (mul_nonneg (pow_nonneg q0 _) Y0)
  unfold growth
  refine s2.mono ?_
  unfold gamma
  have h1 : (1 - u) ^ 5 ≤ (1 - u) ^ 4 := pow_le_pow_of_le_one q0 q1 (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 Y0
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (le_refl
    ((1 - u) ^ 5 * (1 / 10 ^ 12 + 1 / 10 ^ 14 * (rho_t.val + 2) * (k : ℝ) ^ 2))) h2) q0
  refine le_trans (le_of_eq ?_) h3
  ring

/-- A quotient of a knot by a half width is a finite number `≥ 0`. -/
lemma ratio_fin (M : ArithModel) {a h : Float64Val} {H : ℝ} (af : a.IsFin) (hf : h.IsFin) (a0 : 0 ≤ a.val)
    (a1 : a.val ≤ 1) (Hlo : 4 / 10 ^ 13 ≤ H) (he : |h.val - H| ≤ u * H) :
    (M.div_rn a h).IsFin ∧ 0 ≤ (M.div_rn a h).val := by
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have Hpos : 0 < H := lt_of_lt_of_le (by norm_num) Hlo
  have uH : u * H ≤ 1 / 10 ^ 15 * H := mul_le_mul_of_nonneg_right hu1 Hpos.le
  have he' := abs_le.1 he
  have hlo : 39 / 10 ^ 14 ≤ h.val := by linarith [he'.1]
  have hpos : 0 < h.val := lt_of_lt_of_le (by norm_num) hlo
  have q : |a.val / h.val| ≤ 2 ^ (1000 : ℤ) := by
    rw [abs_of_nonneg (div_nonneg a0 hpos.le)]
    refine le_trans ?_ (zpow_le_zpow_right₀ one_le_two (by norm_num : (45 : ℤ) ≤ 1000))
    rw [div_le_iff₀ hpos]
    refine a1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hlo (zpow_nonneg zero_le_two _)))
    norm_num
  have r := holds.fields.div_ok M af hf hpos.ne' q
  refine ⟨r.1, ?_⟩
  rw [div_rn_val M af hf r.1]
  exact rn_nonneg M (div_nonneg a0 hpos.le)

/-- A computed ratio of line 164-170 is at least `(1 - u)^3` times the exact one: the knot (`1 - u`), the half width
(`u` the other way) and the quotient. -/
lemma ratio_ge (M : ArithModel) {a h : Float64Val} {A H : ℝ} (af : a.IsFin) (hf : h.IsFin) (fin : (M.div_rn a h).IsFin)
    (Hpos : 0 < H) (he : |h.val - H| ≤ u * H) (Aa : (1 - u) * A ≤ a.val) (AH : H ≤ A) :
    (1 - u) ^ 3 * (A / H) ≤ (M.div_rn a h).val := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have he' := abs_le.1 he
  have uH : u * H ≤ 1 / 10 ^ 15 * H := mul_le_mul_of_nonneg_right hu1 Hpos.le
  have hpos : 0 < h.val := by linarith [he'.1]
  have r1 : 1 ≤ A / H := by rw [le_div_iff₀ Hpos, one_mul]; exact AH
  have A0 : 0 ≤ A := Hpos.le.trans AH
  have low : (1 - u) ^ 2 * (A / H) ≤ a.val / h.val := by
    rw [le_div_iff₀ hpos]
    have h1 : h.val ≤ (1 + u) * H := by linarith [he'.2]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (pow_nonneg q0 2) (le_trans zero_le_one r1))
    have e : (1 - u) ^ 2 * (A / H) * ((1 + u) * H) = (1 - u) * A - (1 - u) * A * u ^ 2 := by
      field_simp
      ring
    have n : 0 ≤ (1 - u) * A * u ^ 2 := mul_nonneg (mul_nonneg q0 A0) (sq_nonneg _)
    linarith
  have half : 1 / 2 ≤ a.val / h.val := by
    refine le_trans ?_ low
    have b : 1 / 2 ≤ (1 - u) ^ 2 := by
      have := pow_bern 2
      push_cast at this
      linarith
    exact b.trans (le_mul_of_one_le_right (sq_nonneg _) r1)
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val / h.val :=
    normal_of_le (x := 1 / 2 ^ 1) (tiny_le (n := 1) le_rfl (by norm_num)) (by simpa using half)
  rw [div_rn_val M af hf fin]
  refine le_trans ?_ (rn_ge_of_normal M normal)
  have := mul_le_mul_of_nonneg_left low q0
  refine le_trans (le_of_eq ?_) this
  ring

/-- `gamma` grows with its ratios, at most in proportion. -/
lemma gamma_scale {c r s rho sigma : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (hr : c * rho ≤ r) (hs : c * sigma ≤ s) (k l : ℕ) :
    c * gamma rho sigma k l ≤ gamma r s k l := by
  unfold gamma
  have a : c * (1 / 10 ^ 14 * (rho + 2)) ≤ 1 / 10 ^ 14 * (r + 2) := by
    have := mul_le_of_le_one_left (show (0 : ℝ) ≤ 2 by norm_num) c1
    linarith
  have b : c * (1 / 10 ^ 14 * (sigma + 2)) ≤ 1 / 10 ^ 14 * (s + 2) := by
    have := mul_le_of_le_one_left (show (0 : ℝ) ≤ 2 by norm_num) c1
    linarith
  have d : c * (1 / 10 ^ 12) ≤ 1 / 10 ^ 12 := mul_le_of_le_one_left (by norm_num) c1
  have a' := mul_le_mul_of_nonneg_right a (sq_nonneg (k : ℝ))
  have b' := mul_le_mul_of_nonneg_right b (sq_nonneg (l : ℝ))
  linear_combination d + a' + b'

/-- One step of `StatePolynomials._prepare`: conclusions 3, 4, 5 of the page. `e^` is the stored error raised as in
line 151 (at least `10^-200` if it is positive). Conclusion 5 is stated with `e^`, as the page now says (with the stored
`e` itself it would be false for `0 < e < 10^-200`). Conclusion 3 with `e^` is a little stronger than on the page.
The numbers `rho_t`, `rho_x` in conclusion 3 are the exact ratios of the page (`Mesh.rho_t`, `Mesh.rho_x`), not the
computed ones of lines 164-170. -/
theorem StatePolynomials._prepare.contract (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx)
    (F : G.CellFacts i j) {h nc nt nx : ℕ} (rec : CellRecord h nc nt nx)
    (c : Fin h → Fin nc → Fin nt → Fin nx → ℂ) (ok : RecordOk rec c)
    {out : (Fin h → Fin nc → Float64Val) × (Fin h → Fin nc → Fin nt → Fin nx → Float64Val)}
    (call : out ∈ StatePolynomials._prepare M G i j rec) (a : Fin h) (b : Fin nc) :
    AtLeast (out.1 a b) (max (1 / 10 ^ 100) ((raise (rec.e a b) (lit M (1 / 10 ^ 200))).val
        + ∑ k : Fin nt, ∑ l : Fin nx, ‖(rec.C a b k l).val‖ * gamma (G.rho_t i) (G.rho_x j) k.val l.val)) ∧
      (∀ k l, UpperOf (out.2 a b k l) ‖c a b k l‖) ∧
      ∑ k : Fin nt, ∑ l : Fin nx, ‖(rec.C a b k l).val - c a b k l‖
        ≤ (raise (rec.e a b) (lit M (1 / 10 ^ 200))).val := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have q1 : 1 - u ≤ 1 := by linarith
  have uu : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
  rw [StatePolynomials._prepare_def] at call
  obtain ⟨m, hm, call⟩ := Prog.mem_bind.1 call
  obtain ⟨_, test, call⟩ := Prog.mem_bind.1 call
  obtain ⟨al, hal, call⟩ := Prog.mem_bind.1 call
  rw [Prog.mem_require] at test
  rw [Prog.mem_pure] at call
  subst call
  have mo : ∀ k l, m a b k l ∈ Assume.cuda.abs M (rec.C a b k l) := fun k l =>
    Prog.mem_each.1 (Prog.mem_each.1 (Prog.mem_each.1 (Prog.mem_each.1 hm a) b) k) l
  have up : ∀ k l, AtLeast (upper M (rec.C a b k l) (m a b k l)) ‖(rec.C a b k l).val‖ ∧
      (((rec.C a b k l).1.val ≠ 0 ∨ (rec.C a b k l).2.val ≠ 0) →
        AtLeast (upper M (rec.C a b k l) (m a b k l)) (1 / 10 ^ 201)) :=
    fun k l => upper_spec M (mo k l) (ok.C_fin a b k l)
  -- the raised errors
  have E := raise_spec M (ok.e_fin a b).1 (ok.e_fin a b).2 (e := 1 / 10 ^ 200) (ten_pow_ge (by norm_num)) (by norm_num)
  have Dl := raise_spec M (ok.de_fin a b).1 (ok.de_fin a b).2 (e := 1 / 10 ^ 220) (ten_pow_ge (by norm_num))
    (by norm_num)
  set eh := raise (rec.e a b) (lit M (1 / 10 ^ 200)) with heh
  set dh := raise (rec.de a b) (lit M (1 / 10 ^ 220)) with hdh
  have eh0 : 0 ≤ eh.val := (ok.e_fin a b).2.trans E.2.1
  have dh0 : 0 ≤ dh.val := (ok.de_fin a b).2.trans Dl.2.1
  refine ⟨?_, fun k l => ?_, ?_⟩
  · -- the allowance
    have hS := Prog.mem_each.1 (Prog.mem_each.1 hal a) b
    obtain ⟨S, hS, hS'⟩ := Prog.mem_bind.1 hS
    rw [Prog.mem_pure] at hS'
    change AtLeast (al a b) _
    rw [hS']
    have size : nt * nx ≤ 2500 := ok.size
    have far : (if (G.t_knots i.succ).val ≤ 1 / 2 then G.t_knots i.succ else G.s_knots i.castSucc).IsFin ∧
        0 ≤ (if (G.t_knots i.succ).val ≤ 1 / 2 then G.t_knots i.succ else G.s_knots i.castSucc).val ∧
        (if (G.t_knots i.succ).val ≤ 1 / 2 then G.t_knots i.succ else G.s_knots i.castSucc).val ≤ 1 := by
      split_ifs
      · have w := F.t_width
        exact ⟨F.t1_fin, by linarith [F.t0_nonneg], F.t1_le⟩
      · exact ⟨F.s0_fin, F.s0_nonneg, F.s0_le⟩
    have rT : (rt M G i).IsFin ∧ 0 ≤ (rt M G i).val :=
      ratio_fin M far.1 F.ht_fin far.2.1 far.2.2 F.Ht_lo F.ht_err
    have rX : (rx M G j).IsFin ∧ 0 ≤ (rx M G j).val :=
      ratio_fin M F.x1_fin F.hx_fin (by linarith [F.x0_nonneg, F.x_width]) F.x1_le F.Hx_lo F.hx_err
    set T := ∑ k : Fin nt, ∑ l : Fin nx, ‖(rec.C a b k l).val‖ * gamma (rt M G i).val (rx M G j).val k.val l.val
      with hT
    have g0 : ∀ k l : ℕ, 1 / 10 ^ 12 ≤ gamma (rt M G i).val (rx M G j).val k l := by
      intro k l
      unfold gamma
      have h1 : 0 ≤ 1 / 10 ^ 14 * ((rt M G i).val + 2) * (k : ℝ) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith [rT.2])) (sq_nonneg _)
      have h2 : 0 ≤ 1 / 10 ^ 14 * ((rx M G j).val + 2) * (l : ℝ) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith [rX.2])) (sq_nonneg _)
      linarith
    have T0 : 0 ≤ T := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (norm_nonneg _) (le_trans (by norm_num) (g0 _ _))
    -- each term of the sum
    set term := fun n : Fin (nt * nx) =>
      M.mul_rn (upper M (rec.C a b (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2)
          (m a b (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2))
        (growth M (rt M G i) (rx M G j) (finProdFinEquiv.symm n).1.val (finProdFinEquiv.symm n).2.val) with hterm
    have tl : ∀ n : Fin (nt * nx), AtLeast (term n) ((1 - u) ^ 7 *
        (‖(rec.C a b (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2).val‖
          * gamma (rt M G i).val (rx M G j).val (finProdFinEquiv.symm n).1.val (finProdFinEquiv.symm n).2.val)) := by
      intro n
      set k := (finProdFinEquiv.symm n).1 with hk
      set l := (finProdFinEquiv.symm n).2 with hl
      have nt0 : 0 < nx := lt_of_le_of_lt (Nat.zero_le _) l.isLt
      have nx0 : 0 < nt := lt_of_le_of_lt (Nat.zero_le _) k.isLt
      have kb : k.val ≤ 2500 := le_trans k.isLt.le (le_trans (Nat.le_mul_of_pos_right _ nt0) size)
      have lb : l.val ≤ 2500 := le_trans l.isLt.le (le_trans (Nat.le_mul_of_pos_left _ nx0) size)
      have gr := growth_lower M rT.1 rT.2 rX.1 rX.2 kb lb
      set g := gamma (rt M G i).val (rx M G j).val k.val l.val with hg
      have gpos : 0 ≤ g := le_trans (by norm_num) (g0 _ _)
      have gr0 : 0 ≤ (1 - u) ^ 6 * g := mul_nonneg (pow_nonneg q0 _) gpos
      by_cases nz : (rec.C a b k l).1.val ≠ 0 ∨ (rec.C a b k l).2.val ≠ 0
      swap
      · have z0 : (rec.C a b k l).val = 0 := by
          push Not at nz
          change (⟨(rec.C a b k l).1.val, (rec.C a b k l).2.val⟩ : ℂ) = 0
          rw [nz.1, nz.2]; rfl
        have t := atLeast_mul M (p := 0) ((up k l).1.mono (norm_nonneg _)) gr le_rfl gr0 (Or.inl (zero_mul _))
        exact t.mono (by rw [z0, norm_zero]; simp)
      set P := max ‖(rec.C a b k l).val‖ (1 / 10 ^ 201) with hP
      have U : AtLeast (upper M (rec.C a b k l) (m a b k l)) P :=
        ⟨(up k l).1.1, fun f => max_le ((up k l).1.2 f) (((up k l).2 nz).2 f)⟩
      have P0 : 1 / 10 ^ 201 ≤ P := le_max_right _ _
      have Ppos : 0 ≤ P := le_trans (by norm_num) P0
      have q6 : 1 / 2 ≤ (1 - u) ^ 6 := by
        have := pow_bern 6
        push_cast at this
        linarith
      have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ P * ((1 - u) ^ 6 * g) := by
        have h1 : 1 / 10 ^ 201 * (1 / 2 * (1 / 10 ^ 12)) ≤ P * ((1 - u) ^ 6 * g) :=
          mul_le_mul P0 (mul_le_mul q6 (g0 _ _) (by norm_num) (pow_nonneg q0 _)) (by norm_num) Ppos
        refine normal_of_le (x := 1 / 10 ^ 201 * (1 / 2 * (1 / 10 ^ 12))) (tiny_le (n := 800) ?_ (by norm_num)) h1
        have h2 : (1 : ℝ) / 2 ^ 800 ≤ 1 / 10 ^ 214 := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have h4 : (10 : ℝ) ^ 214 ≤ (10 ^ 3) ^ 72 := by
            rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
          have h5 : ((10 : ℝ) ^ 3) ^ 72 ≤ (2 ^ 10) ^ 72 := pow_le_pow_left₀ (by positivity) (by norm_num) _
          rw [← pow_mul 2] at h5
          exact h4.trans (h5.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
        refine h2.trans ?_
        norm_num
      refine (atLeast_mul M U gr Ppos gr0 (Or.inr normal)).mono ?_
      have e : (1 - u) ^ 7 * (‖(rec.C a b k l).val‖ * g) = (1 - u) * (‖(rec.C a b k l).val‖ * ((1 - u) ^ 6 * g)) := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) gr0) q0
    have sl := Assume.torch.sum_lower M hS fun n => (tl n).1
    have Sl : AtLeast S ((1 - u) ^ (nt * nx - 1) * ((1 - u) ^ 7 * T)) := by
      refine ⟨sl.1, fun f => ?_⟩
      have s := sl.2 f
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg q0 _)) s.2
      have eT : T = ∑ n : Fin (nt * nx), ‖(rec.C a b (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2).val‖
          * gamma (rt M G i).val (rx M G j).val (finProdFinEquiv.symm n).1.val (finProdFinEquiv.symm n).2.val := by
        rw [hT, ← Fintype.sum_prod_type' (f := fun (k : Fin nt) (l : Fin nx) =>
          ‖(rec.C a b k l).val‖ * gamma (rt M G i).val (rx M G j).val k.val l.val)]
        exact (Equiv.sum_comp finProdFinEquiv.symm fun p : Fin nt × Fin nx =>
          ‖(rec.C a b p.1 p.2).val‖ * gamma (rt M G i).val (rx M G j).val p.1.val p.2.val).symm
      rw [eT, Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ => (tl n).2 (s.1 n)
    have S0 : 0 ≤ (1 - u) ^ (nt * nx - 1) * ((1 - u) ^ 7 * T) :=
      mul_nonneg (pow_nonneg q0 _) (mul_nonneg (pow_nonneg q0 _) T0)
    have aE : AtLeast eh eh.val := atLeast_of_fin E.1 eh0 le_rfl
    have add := atLeast_add M aE Sl eh0 S0
    have c100 := lit_dec M (x := 1 / 10 ^ 100) (ten_pow_ge (by norm_num)) (by norm_num)
    have a100 : AtLeast (lit M (1 / 10 ^ 100)) ((1 - u) * (1 / 10 ^ 100)) :=
      atLeast_of_fin c100.1 (le_trans (mul_nonneg q0 (by norm_num)) c100.2.1) c100.2.1
    have cl := atLeast_clamp add a100 c100.1 (mul_nonneg q0 (by norm_num))
    set B := max ((1 - u) * (eh.val + (1 - u) ^ (nt * nx - 1) * ((1 - u) ^ 7 * T))) ((1 - u) * (1 / 10 ^ 100))
      with hB
    have clB : AtLeast (clamp_min (M.add_rn eh S) (lit M (1 / 10 ^ 100))) B :=
      ⟨cl.1.1, fun f => max_le (cl.2.2 f) (cl.1.2 f)⟩
    have B100 : (1 - u) * (1 / 10 ^ 100) ≤ B := le_max_right _ _
    have Bpos : 0 ≤ B := le_trans (mul_nonneg q0 (by norm_num)) B100
    have op := one_plus_twelve M
    have aop : AtLeast (one_plus M (1 / 10 ^ 12)) (1 + 9000 * u) :=
      atLeast_of_fin op.1 (le_trans (by positivity) op.2.1) op.2.1
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ B * (1 + 9000 * u) := by
      have h1 : B ≤ B * (1 + 9000 * u) := le_mul_of_one_le_right Bpos (by linarith)
      have h2 : 1 / 2 * (1 / 10 ^ 100) ≤ B :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) B100
      refine normal_of_le (x := 1 / 2 * (1 / 10 ^ 100)) (tiny_le (n := 400) ?_ (by norm_num)) (h2.trans h1)
      have h3 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 10 ^ 101 := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h4 : (10 : ℝ) ^ 101 ≤ (10 ^ 3) ^ 34 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
        have h5 : ((10 : ℝ) ^ 3) ^ 34 ≤ (2 ^ 10) ^ 34 := pow_le_pow_left₀ (by positivity) (by norm_num) _
        rw [← pow_mul 2] at h5
        exact h4.trans (h5.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
      refine h3.trans ?_
      norm_num
    refine (atLeast_mul M clB aop Bpos (by positivity) (Or.inr normal)).mono (max_le ?_ ?_)
    · have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right B100
        (show 0 ≤ 1 + 9000 * u by positivity)) q0
      refine le_trans ?_ h1
      have one : 1 ≤ (1 - u) * ((1 - u) * (1 + 9000 * u)) := by
        have e : (1 - u) * ((1 - u) * (1 + 9000 * u)) = 1 + u * (8998 - 17999 * u + 9000 * (u * u)) := by ring
        have h3 : 0 ≤ 8998 - 17999 * u + 9000 * (u * u) := by
          have := mul_nonneg hu hu
          linarith
        have := mul_nonneg hu h3
        rw [e]; linarith
      have e : (1 - u) * ((1 - u) * (1 / 10 ^ 100) * (1 + 9000 * u))
          = 1 / 10 ^ 100 * ((1 - u) * ((1 - u) * (1 + 9000 * u))) := by ring
      rw [e]
      exact le_mul_of_one_le_right (by norm_num) one
    · set Tx := ∑ k : Fin nt, ∑ l : Fin nx, ‖(rec.C a b k l).val‖ * gamma (G.rho_t i) (G.rho_x j) k.val l.val
        with hTx
      -- the computed ratios against the exact ones
      have c0 : 0 ≤ (1 - u) ^ 3 := pow_nonneg q0 3
      have c1 : (1 - u) ^ 3 ≤ 1 := pow_le_one₀ q0 q1
      have Hxpos : 0 < G.Hx j := lt_of_lt_of_le (by norm_num) F.Hx_lo
      have Htpos : 0 < G.Ht i := lt_of_lt_of_le (by norm_num) F.Ht_lo
      have lower : ∀ x : ℝ, 0 ≤ x → (1 - u) * x ≤ x := fun x x0 => mul_le_of_le_one_left x0 q1
      have gt : (1 - u) ^ 3 * G.rho_t i ≤ (rt M G i).val := by
        have w := F.t_width
        have t0 := F.t0_nonneg
        have t1 := F.t1_le
        unfold Mesh.rho_t
        have fin := rT.1
        unfold rt at fin ⊢
        by_cases c : (G.t_knots i.succ).val ≤ 1 / 2
        · rw [if_pos c] at fin
          rw [if_pos c, if_pos c]
          refine ratio_ge M F.t1_fin F.ht_fin fin Htpos F.ht_err (lower _ (by linarith)) ?_
          unfold Mesh.Ht; linarith
        · rw [if_neg c] at fin
          rw [if_neg c, if_neg c]
          refine ratio_ge M F.s0_fin F.ht_fin fin Htpos F.ht_err ?_ ?_
          · have e := (abs_le.1 F.s0_err).1
            linear_combination e
          · unfold Mesh.Ht; linarith
      have gx : (1 - u) ^ 3 * G.rho_x j ≤ (rx M G j).val := by
        have w := F.x_width
        have x0 := F.x0_nonneg
        have x1 : 0 ≤ (G.x_knots j.succ).val := by linarith
        unfold Mesh.rho_x rx
        refine ratio_ge M F.x1_fin F.hx_fin rX.1 Hxpos F.hx_err (lower _ x1) ?_
        unfold Mesh.Hx; linarith
      have rho0 : 0 ≤ G.rho_t i ∧ 0 ≤ G.rho_x j := by
        have w := F.t_width
        have w' := F.x_width
        have t0 := F.t0_nonneg
        have t1 := F.t1_le
        have x0 := F.x0_nonneg
        refine ⟨?_, div_nonneg (by linarith) Hxpos.le⟩
        unfold Mesh.rho_t
        refine div_nonneg ?_ Htpos.le
        split_ifs <;> linarith
      have Tx0 : 0 ≤ Tx := by
        refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => mul_nonneg (norm_nonneg _) ?_
        unfold gamma
        have h1 : 0 ≤ 1 / 10 ^ 14 * (G.rho_t i + 2) * (k.val : ℝ) ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num) (by linarith [rho0.1])) (sq_nonneg _)
        have h2 : 0 ≤ 1 / 10 ^ 14 * (G.rho_x j + 2) * (l.val : ℝ) ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num) (by linarith [rho0.2])) (sq_nonneg _)
        linarith
      have TxT : (1 - u) ^ 3 * Tx ≤ T := by
        rw [hTx, hT, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (gamma_scale c0 c1 gt gx _ _) (norm_nonneg _)
      have N : nt * nx - 1 + 11 ≤ 2511 := by omega
      set V := eh.val + Tx with hV
      have V0 : 0 ≤ V := add_nonneg eh0 Tx0
      have low : (1 - u) ^ (nt * nx - 1 + 11) * V ≤ B := by
        refine le_trans ?_ (le_max_left _ _)
        have h1 : (1 - u) ^ (nt * nx - 1 + 10) ≤ 1 := pow_le_one₀ q0 q1
        have h2 := mul_le_mul_of_nonneg_right h1 eh0
        have h3 : (1 - u) ^ (nt * nx - 1 + 10) * V ≤ eh.val + (1 - u) ^ (nt * nx - 1) * ((1 - u) ^ 7 * T) := by
          have e : (1 - u) ^ (nt * nx - 1 + 10) * V
              = (1 - u) ^ (nt * nx - 1 + 10) * eh.val
                + (1 - u) ^ (nt * nx - 1) * ((1 - u) ^ 7 * ((1 - u) ^ 3 * Tx)) := by
            rw [hV, mul_add, show nt * nx - 1 + 10 = (nt * nx - 1) + 7 + 3 by omega, pow_add, pow_add]; ring
          rw [e]
          have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left TxT (pow_nonneg q0 7))
            (pow_nonneg q0 (nt * nx - 1))
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 q0
        refine le_trans (le_of_eq ?_) h4
        rw [show nt * nx - 1 + 11 = (nt * nx - 1 + 10) + 1 by omega, pow_succ]; ring
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right low
        (show 0 ≤ 1 + 9000 * u by positivity)) q0
      refine le_trans ?_ h1
      have one : 1 ≤ (1 - u) ^ (nt * nx - 1 + 12) * (1 + 9000 * u) := by
        have b := pow_bern (nt * nx - 1 + 12)
        have nb : ((nt * nx - 1 + 12 : ℕ) : ℝ) ≤ 2512 := by exact_mod_cast (show nt * nx - 1 + 12 ≤ 2512 by omega)
        have h2 : 1 - 2512 * u ≤ (1 - u) ^ (nt * nx - 1 + 12) :=
          le_trans (by have := mul_le_mul_of_nonneg_right nb hu; linarith) b
        refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + 9000 * u by positivity))
        have e : (1 - 2512 * u) * (1 + 9000 * u) = 1 + u * (6488 - 22608000 * u) := by ring
        have h3 : 0 ≤ 6488 - 22608000 * u := by linarith
        have := mul_nonneg hu h3
        rw [e]; linarith
      have e : (1 - u) * ((1 - u) ^ (nt * nx - 1 + 11) * V * (1 + 9000 * u))
          = V * ((1 - u) ^ (nt * nx - 1 + 12) * (1 + 9000 * u)) := by
        rw [show nt * nx - 1 + 12 = (nt * nx - 1 + 11) + 1 by omega, pow_succ]; ring
      rw [e]
      exact le_mul_of_one_le_right V0 one
  · -- the majorant `A`
    have prod : M.mul_rn dh (if rec.counted a b k l then float64One else float64Zero)
        = if rec.counted a b k l then dh else float64Zero := by
      split_ifs
      · exact mul_one_exact M Dl.1
      · exact mul_rn_zero_right M Dl.1
    change UpperOf (M.add_rn (upper M (rec.C a b k l) (m a b k l))
      (M.mul_rn dh (if rec.counted a b k l then float64One else float64Zero))) _
    rw [prod]
    refine AtLeast.upperOf ?_
    by_cases cn : rec.counted a b k l
    · rw [if_pos cn]
      have add := atLeast_add M (up k l).1 (atLeast_of_fin Dl.1 dh0 le_rfl) (norm_nonneg _) dh0
      refine add.mono ?_
      have d1 := ok.de_rel a b k l (ok.C_fin a b k l)
      have d2 := ok.near a b k l
      set Cn := ‖(rec.C a b k l).val‖ with hCn
      set d := (rec.de a b).val with hd
      have d0 : 0 ≤ d := (ok.de_fin a b).2
      have tri : ‖c a b k l‖ ≤ Cn + 9 / 10 * d := by
        have h1 := norm_le_norm_add_norm_sub (rec.C a b k l).val (c a b k l)
        linarith
      have uC : u * Cn ≤ 2 / 100 * d := by
        have h1 : Cn ≤ 10 ^ 14 * d := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hu
        have h3 : u * 10 ^ 14 ≤ 2 / 100 := by unfold u; norm_num
        have h4 := mul_le_mul_of_nonneg_right h3 d0
        linarith
      have ud : u * d ≤ 1 / 10 ^ 15 * d := mul_le_mul_of_nonneg_right hu1 d0
      have h5 := mul_le_mul_of_nonneg_left (add_le_add (le_refl Cn) Dl.2.1) q0
      refine le_trans ?_ h5
      have e : (1 - u) * (Cn + d) = Cn + d - u * Cn - u * d := by ring
      rw [e]; linarith
    · rw [if_neg cn]
      have add := atLeast_add M (q := 0) (up k l).1 (atLeast_of_fin isFin_float64Zero le_rfl le_rfl)
        (norm_nonneg _) le_rfl
      refine add.mono ?_
      rw [ok.c_zero a b k l cn, norm_zero]
      exact mul_nonneg q0 (add_nonneg (norm_nonneg _) le_rfl)
  · -- the error of the coefficients
    obtain ⟨zero, le⟩ := test a b
    set nD := rec.deg_t a b with hnD
    set nX := rec.deg_x a b with hnX
    have dt : nD ≤ 2500 ∨ nX = 0 ∨ nt = 0 ∨ nx = 0 := by
      rcases Nat.eq_zero_or_pos nx with h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl ((ok.deg_t_le a b).trans ((Nat.le_mul_of_pos_right _ h).trans ok.size))
    have terms : ∀ k l, ‖(rec.C a b k l).val - c a b k l‖ ≤ if rec.counted a b k l then 9 / 10 * dh.val else 0 := by
      intro k l
      split_ifs with cn
      · exact (ok.near a b k l).trans (mul_le_mul_of_nonneg_left Dl.2.1 (by norm_num))
      · have z := zero k l cn
        have z0 : (rec.C a b k l).val = 0 := by
          change (⟨(rec.C a b k l).1.val, (rec.C a b k l).2.val⟩ : ℂ) = 0
          rw [z.1, z.2]; rfl
        rw [z0, ok.c_zero a b k l cn, sub_zero, norm_zero]
    have count : ∑ k : Fin nt, ∑ l : Fin nx, (if rec.counted a b k l then 9 / 10 * dh.val else 0)
        ≤ 9 / 10 * dh.val * ((nD : ℝ) * nX) := by
      have h1 : ∑ k : Fin nt, ∑ l : Fin nx, (if rec.counted a b k l then 9 / 10 * dh.val else 0)
          = 9 / 10 * dh.val * (((Finset.univ.filter fun k : Fin nt => k.val < nD).card : ℝ)
            * ((Finset.univ.filter fun l : Fin nx => l.val < nX).card : ℝ)) := by
        have e : ∀ (k : Fin nt) (l : Fin nx), (if rec.counted a b k l then 9 / 10 * dh.val else 0)
            = 9 / 10 * dh.val * ((if k.val < nD then 1 else 0) * (if l.val < nX then 1 else 0)) := by
          intro k l
          by_cases p : k.val < nD <;> by_cases q : l.val < nX
          · rw [if_pos (show rec.counted a b k l from ⟨p, q⟩), if_pos p, if_pos q, mul_one, mul_one]
          · rw [if_neg (show ¬rec.counted a b k l from fun h => q h.2), if_pos p, if_neg q, mul_zero, mul_zero]
          · rw [if_neg (show ¬rec.counted a b k l from fun h => p h.1), if_neg p, zero_mul, mul_zero]
          · rw [if_neg (show ¬rec.counted a b k l from fun h => p h.1), if_neg p, zero_mul, mul_zero]
        simp only [e, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_boole]
      rw [h1]
      have card : ∀ (n N : ℕ), (Finset.univ.filter fun k : Fin n => k.val < N).card ≤ N := by
        intro n N
        refine (Finset.card_le_card_of_injOn (fun k : Fin n => k.val) (t := Finset.range N) (fun k hk => ?_)
          fun x _ y _ h => Fin.ext h).trans (Finset.card_range N).le
        simpa using (Finset.mem_filter.1 hk).2
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast card nt nD) (by exact_mod_cast card nx nX)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => terms k l).trans (count.trans ?_)
    -- what the test gives
    have nb : ∀ (x n N : ℕ), x ≤ n → n * N ≤ 2500 → 0 < N → x ≤ 2500 := fun x n N h1 h2 h3 =>
      h1.trans ((Nat.le_mul_of_pos_right _ h3).trans h2)
    rcases Nat.eq_zero_or_pos nt with h0 | ntpos
    · have : nD = 0 := by have := ok.deg_t_le a b; omega
      rw [this, Nat.cast_zero, zero_mul, mul_zero]; exact eh0
    rcases Nat.eq_zero_or_pos nx with h0 | nxpos
    · have : nX = 0 := by have := ok.deg_x_le a b; omega
      rw [this, Nat.cast_zero, mul_zero, mul_zero]; exact eh0
    have nDb : nD ≤ 2500 := nb _ _ _ (ok.deg_t_le a b) ok.size nxpos
    have nXb : nX ≤ 2500 := nb _ _ _ (ok.deg_x_le a b) (by rw [mul_comm]; exact ok.size) ntpos
    have lt := lit_nat_small M (k := nD) (nDb.trans (by norm_num))
    have lx := lit_nat_small M (k := nX) (nXb.trans (by norm_num))
    have op := one_plus_twelve M
    set f := (one_plus M (1 / 10 ^ 12)).val with hf
    have f1 : 1 ≤ f := le_trans (by linarith) op.2.1
    have ehb : eh.val ≤ 2 ^ (900 : ℤ) := by
      refine E.2.2.1.trans (max_le (ok.e_small a b) ?_)
      exact le_trans (show (2 : ℝ) * (1 / 10 ^ 200) ≤ 1 by norm_num) (one_le_zpow₀ one_le_two (by norm_num))
    have rhs : |eh.val * f| ≤ 2 ^ (1000 : ℤ) := by
      rw [abs_of_nonneg (mul_nonneg eh0 (by linarith))]
      have h1 : eh.val * f ≤ 2 ^ (900 : ℤ) * 2 ^ (1 : ℤ) :=
        mul_le_mul ehb (by rw [zpow_one]; linarith [op.2.2]) (by linarith) (zpow_nonneg zero_le_two _)
      rw [← zpow_add₀ two_ne_zero] at h1
      exact h1.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
    have mr := holds.fields.round_ok M rhs
    have rv : M.mul_rn eh (one_plus M (1 / 10 ^ 12)) = roundRNVal M.rn M.rn_mem (eh.val * f) :=
      mul_rn_finite M E.1 op.1
    set L1 := M.mul_rn dh (lit M (nD : ℝ)) with hL1
    set L2 := M.mul_rn L1 (lit M (nX : ℝ)) with hL2
    have L2f : L2.IsFin := by
      have n1 : NonNegOrInf L2 := nonNegOrInf_mul_rn M
        (nonNegOrInf_mul_rn M (nonNegOrInf_of_fin Dl.1 dh0) (nonNegOrInf_of_fin lt.1 (by rw [lt.2]; positivity)))
        (nonNegOrInf_of_fin lx.1 (by rw [lx.2]; positivity))
      rw [rv] at le
      have r1 := mr.1
      revert le r1 n1
      generalize roundRNVal M.rn M.rn_mem (eh.val * f) = R
      intro le n1 r1
      cases hL : L2 with
      | finite x hx => trivial
      | posInf => rw [hL] at le; cases R <;> first | exact r1.elim | exact le.elim
      | negInf => exact absurd hL n1.1
      | nan => rw [hL] at le; exact le.elim
    have L1f : L1.IsFin := (mul_rn_isFin_args M (hL2 ▸ L2f)).1
    have v1 : L1.val = M.rn (dh.val * nD) := by rw [hL1, mul_rn_val M (hL1 ▸ L1f), lt.2]
    have v2 : L2.val = M.rn (L1.val * nX) := by rw [hL2, mul_rn_val M (hL2 ▸ L2f), lx.2]
    have test' : L2.val ≤ M.rn (eh.val * f) := by
      rw [rv] at le
      have r1 := mr.1
      have r2 := mr.2
      revert le r1 r2
      generalize roundRNVal M.rn M.rn_mem (eh.val * f) = R
      intro le r1 r2
      cases hL : L2 with
      | finite x hx =>
        cases R with
        | finite y hy => rw [hL] at le; rw [← r2]; exact le
        | posInf => exact r1.elim
        | negInf => exact r1.elim
        | nan => exact r1.elim
      | posInf => rw [hL] at L2f; exact L2f.elim
      | negInf => rw [hL] at L2f; exact L2f.elim
      | nan => rw [hL] at L2f; exact L2f.elim
    -- the left side from below
    have normal : ∀ x : ℝ, x = 0 ∨ (1 : ℝ) / 2 ^ 900 ≤ x → 0 ≤ x → (1 - u) * x ≤ M.rn x := by
      rintro x (rfl | h) x0
      · rw [mul_zero, rn_zero]
      · exact rn_ge_of_normal M (normal_of_le (tiny_le h (by norm_num)) le_rfl)
    have dhn : dh.val = 0 ∨ (1 : ℝ) / 2 ^ 900 ≤ dh.val := by
      refine Dl.2.2.2.imp id fun h => le_trans ?_ h
      have h1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 10 ^ 221 := ten_pow_ge (by norm_num)
      refine h1.trans ?_
      have h2 : (1 : ℝ) / 10 ^ 221 = 1 / 10 * (1 / 10 ^ 220) := by rw [pow_succ]; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have big : ∀ (x : ℝ) (n : ℕ), (x = 0 ∨ (1 : ℝ) / 2 ^ 900 ≤ x) → x * n = 0 ∨ (1 : ℝ) / 2 ^ 900 ≤ x * n := by
      intro x n h
      rcases Nat.eq_zero_or_pos n with hn | hn
      · left; rw [hn, Nat.cast_zero, mul_zero]
      rcases h with rfl | h
      · left; rw [zero_mul]
      right
      have x0 : 0 ≤ x := le_trans (by positivity) h
      exact h.trans (le_mul_of_one_le_right x0 (by exact_mod_cast hn))
    have p0 : 0 ≤ dh.val * nD := mul_nonneg dh0 (Nat.cast_nonneg _)
    have l1 := normal _ (big _ nD dhn) p0
    rw [← v1] at l1
    have L1n : L1.val = 0 ∨ (1 : ℝ) / 2 ^ 900 ≤ L1.val := by
      rcases big _ nD dhn with h | h
      · left; rw [v1, h, rn_zero]
      · right
        rw [v1]
        have f9 : IsFloat64 ((1 : ℝ) / 2 ^ 900) := by
          have : (1 : ℝ) / 2 ^ 900 = 2 ^ (-900 : ℤ) := by rw [zpow_neg, one_div]; norm_cast
          rw [this]
          exact ⟨isFloat64Unbounded_zpow (by norm_num), by
            rw [abs_of_pos (zpow_pos two_pos _)]
            exact two_zpow_le_omegaMax (by norm_num)⟩
        exact le_rn_of_le M f9.1 h
    have L10 : 0 ≤ L1.val := by rw [v1]; exact rn_nonneg M p0
    have l2 := normal _ (big _ nX L1n) (mul_nonneg L10 (Nat.cast_nonneg _))
    rw [← v2] at l2
    have lhs : (1 - u) * ((1 - u) * (dh.val * ((nD : ℝ) * nX))) ≤ L2.val := by
      refine le_trans ?_ l2
      refine mul_le_mul_of_nonneg_left ?_ q0
      have h1 := mul_le_mul_of_nonneg_right l1 (Nat.cast_nonneg nX : (0 : ℝ) ≤ nX)
      refine le_trans (le_of_eq ?_) h1
      ring
    have right : M.rn (eh.val * f) ≤ (1 + u) * (eh.val * f) := by
      rcases E.2.2.2 with h | h
      · rw [h, zero_mul, rn_zero, mul_zero]
      · refine rn_le_of_normal M (normal_of_le (tiny_le (n := 900) ?_ (by norm_num)) le_rfl)
        have h1 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 10 ^ 201 := ten_pow_ge (by norm_num)
        refine h1.trans (le_trans ?_ (le_mul_of_one_le_right eh0 f1))
        refine le_trans ?_ h
        have h2 : (1 : ℝ) / 10 ^ 201 = 1 / 10 * (1 / 10 ^ 200) := by rw [pow_succ]; ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    set Q := dh.val * ((nD : ℝ) * nX) with hQ
    have Q0 : 0 ≤ Q := mul_nonneg dh0 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have chain : (1 - u) * ((1 - u) * Q) ≤ (1 + u) * (eh.val * (1 + 2 / 10 ^ 12)) :=
      lhs.trans (test'.trans (right.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left op.2.2 eh0)
        (by linarith))))
    have e1 : (1 - u) * ((1 - u) * Q) = Q - 2 * (u * Q) + u * u * Q := by ring
    have uQ : u * Q ≤ 1 / 10 ^ 15 * Q := mul_le_mul_of_nonneg_right hu1 Q0
    have uuQ : 0 ≤ u * u * Q := mul_nonneg (mul_nonneg hu hu) Q0
    have e2 : (1 + u) * (eh.val * (1 + 2 / 10 ^ 12)) ≤ (1 + 1 / 10 ^ 15) * (eh.val * (1 + 2 / 10 ^ 12)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg eh0 (by norm_num))
    have e3 : 9 / 10 * dh.val * ((nD : ℝ) * nX) = 9 / 10 * Q := by rw [hQ]; ring
    rw [e3]
    rw [e1] at chain
    linarith

/-- The assumptions can all hold, and the step has a result: a mesh of one cell and a record of zeros. -/
example (M : ArithModel) : ∃ (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (rec : CellRecord 1 1 1 1)
    (c : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℂ), G.CellFacts i j ∧ RecordOk rec c ∧
      ∃ out, out ∈ StatePolynomials._prepare M G i j rec := by
  obtain ⟨G, i, j, F⟩ := Mesh.exists_facts M
  have z : float64Zero.val = 0 := rfl
  have zz : ComplexF.val (float64Zero, float64Zero) = 0 := rfl
  refine ⟨G, i, j, ⟨fun _ _ _ _ => (float64Zero, float64Zero), fun _ _ => float64Zero, fun _ _ => float64Zero,
    fun _ _ => 0, fun _ _ => 0⟩, fun _ _ _ _ => 0, F, ?_, StatePolynomials._prepare.exists_result M G i j _ ?_⟩
  · constructor
    · exact fun _ _ _ _ => ⟨isFin_float64Zero, isFin_float64Zero⟩
    · exact fun _ _ => ⟨isFin_float64Zero, z.ge⟩
    · exact fun _ _ => z.le.trans (zpow_nonneg zero_le_two _)
    · exact fun _ _ => ⟨isFin_float64Zero, z.ge⟩
    · intro _ _ _ _ _
      simp [zz, z]
    · intro _ _ _ _
      simp [zz, z]
    · exact fun _ _ _ _ _ => rfl
    · exact fun _ _ => Nat.zero_le _
    · exact fun _ _ => Nat.zero_le _
    · norm_num
  · intro a b
    refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, ?_⟩
    have r : raise float64Zero (lit M (1 / 10 ^ 220)) = float64Zero := by
      unfold raise; rw [if_neg]; rw [z]; exact lt_irrefl _
    have r' : raise float64Zero (lit M (1 / 10 ^ 200)) = float64Zero := by
      unfold raise; rw [if_neg]; rw [z]; exact lt_irrefl _
    have n0 := lit_nat_small M (k := 0) (by norm_num)
    have op := one_plus_twelve M
    have zero : ∀ w : Float64Val, w.IsFin → M.mul_rn float64Zero w = roundRNVal M.rn M.rn_mem 0 := by
      intro w wf; rw [mul_rn_finite M isFin_float64Zero wf, z, zero_mul]
    have o := holds.fields.round_ok M (x := 0) (by rw [abs_zero]; exact zpow_nonneg zero_le_two _)
    have o0 : (roundRNVal M.rn M.rn_mem 0).val = 0 := by rw [o.2, rn_zero]
    simp only [Nat.cast_zero] at n0 ⊢
    rw [r, r', zero _ n0.1, zero _ op.1, mul_rn_finite M o.1 n0.1, o0, zero_mul]
    revert o
    generalize roundRNVal M.rn M.rn_mem 0 = R
    intro o
    cases R with
    | finite y hy => exact le_refl y
    | posInf => exact o.1.elim
    | negInf => exact o.1.elim
    | nan => exact o.1.elim

/-! ### `_model_values` -/

/-- The error of a tree of rounded sums and products, also when products underflow. -/
lemma tree_err (M : ArithModel) : ∀ t : DotTree, (t.evalRN M).IsFin →
    1 ≤ (leafPairs t).length ∧ (∀ x ∈ leafPairs t, x.1.IsFin ∧ x.2.IsFin) ∧
    |(t.evalRN M).val - ((leafPairs t).map fun x => x.1.val * x.2.val).sum|
      ≤ ((1 + u) ^ (leafPairs t).length - 1) * ((leafPairs t).map fun x => |x.1.val * x.2.val|).sum
        + (leafPairs t).length * etaMin * (1 + u) ^ (leafPairs t).length ∧
    |((leafPairs t).map fun x => x.1.val * x.2.val).sum| ≤ ((leafPairs t).map fun x => |x.1.val * x.2.val|).sum := by
  have hu := u_nonneg
  have heta := etaMin_pos
  have one : (1 : ℝ) ≤ 1 + u := by linarith
  intro t
  induction t with
  | prod a b =>
    intro h
    simp only [DotTree.evalRN] at h ⊢
    have args := mul_rn_isFin_args M h
    simp only [leafPairs, List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      pow_one, Nat.cast_one, one_mul, le_refl, List.mem_singleton, forall_eq, true_and]
    refine ⟨args, ?_, trivial⟩
    rw [mul_rn_val M h]
    refine (abs_rn_sub_le M _).trans (add_le_add (le_of_eq (by ring)) ?_)
    have := le_mul_of_one_le_right heta.le one
    linarith
  | add t₁ t₂ ih₁ ih₂ =>
    intro h
    simp only [DotTree.evalRN] at h ⊢
    have args := add_rn_isFin_args M h
    obtain ⟨n1, f1, e1, a1⟩ := ih₁ args.1
    obtain ⟨n2, f2, e2, a2⟩ := ih₂ args.2
    rw [add_rn_val M h]
    have r := rn_add_err M (isFloat64Unbounded_val args.1) (isFloat64Unbounded_val args.2)
    simp only [leafPairs, List.length_append, List.map_append, List.sum_append]
    set n := (leafPairs t₁).length with hn
    set m := (leafPairs t₂).length with hm
    set S1 := ((leafPairs t₁).map fun x => x.1.val * x.2.val).sum
    set S2 := ((leafPairs t₂).map fun x => x.1.val * x.2.val).sum
    set A1 := ((leafPairs t₁).map fun x => |x.1.val * x.2.val|).sum
    set A2 := ((leafPairs t₂).map fun x => |x.1.val * x.2.val|).sum
    set v1 := (t₁.evalRN M).val
    set v2 := (t₂.evalRN M).val
    refine ⟨by omega, fun x hx => ?_, ?_, (abs_add_le _ _).trans (add_le_add a1 a2)⟩
    · rcases List.mem_append.1 hx with h | h
      exacts [f1 x h, f2 x h]
    set P := (1 + u) ^ (n + m) with hP
    have p1 : (1 + u) * (1 + u) ^ n ≤ P := by
      rw [← pow_succ']; exact pow_le_pow_right₀ one (by omega)
    have p2 : (1 + u) * (1 + u) ^ m ≤ P := by
      rw [← pow_succ']; exact pow_le_pow_right₀ one (by omega)
    have A10 : 0 ≤ A1 := (abs_nonneg _).trans a1
    have A20 : 0 ≤ A2 := (abs_nonneg _).trans a2
    have key : ∀ (e A : ℝ) (k : ℕ), 0 ≤ A → (1 + u) * (1 + u) ^ k ≤ P →
        e ≤ ((1 + u) ^ k - 1) * A + k * etaMin * (1 + u) ^ k → (1 + u) * e + u * A ≤ (P - 1) * A + k * etaMin * P := by
      intro e A k A0 p he
      have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + u by linarith)
      have h2 := mul_le_mul_of_nonneg_right p A0
      have h3 := mul_le_mul_of_nonneg_left p (mul_nonneg (Nat.cast_nonneg k) heta.le : (0 : ℝ) ≤ k * etaMin)
      have e1 : (1 + u) * (((1 + u) ^ k - 1) * A + k * etaMin * (1 + u) ^ k) + u * A
          = (1 + u) * (1 + u) ^ k * A - A + k * etaMin * ((1 + u) * (1 + u) ^ k) := by ring
      have e2 : (P - 1) * A = P * A - A := by ring
      linarith
    have k1 := key _ A1 n A10 p1 e1
    have k2 := key _ A2 m A20 p2 e2
    have vs : |v1 + v2| ≤ A1 + A2 + |v1 - S1| + |v2 - S2| := by
      have h1 : |v1| ≤ |S1| + |v1 - S1| := by
        have := abs_sub_abs_le_abs_sub v1 S1; linarith
      have h2 : |v2| ≤ |S2| + |v2 - S2| := by
        have := abs_sub_abs_le_abs_sub v2 S2; linarith
      refine (abs_add_le _ _).trans ?_
      linarith
    have tri : |M.rn (v1 + v2) - (S1 + S2)| ≤ u * |v1 + v2| + |v1 - S1| + |v2 - S2| := by
      have e : M.rn (v1 + v2) - (S1 + S2) = (M.rn (v1 + v2) - (v1 + v2)) + (v1 - S1) + (v2 - S2) := by ring
      rw [e]
      exact (abs_add_three _ _ _).trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_left vs hu
    have e3 : (((n + m : ℕ) : ℝ)) * etaMin * P = n * etaMin * P + m * etaMin * P := by push_cast; ring
    have e4 : (P - 1) * (A1 + A2) = (P - 1) * A1 + (P - 1) * A2 := by ring
    linarith
  | fma a b t ih =>
    intro h
    simp only [DotTree.evalRN] at h ⊢
    have args := fma_rn_isFin_args M h
    obtain ⟨n1, f1, e1, a1⟩ := ih args.2.2
    rw [fma_rn_val M h]
    simp only [leafPairs, List.length_cons, List.map_cons, List.sum_cons]
    set n := (leafPairs t).length with hn
    set S := ((leafPairs t).map fun x => x.1.val * x.2.val).sum
    set A := ((leafPairs t).map fun x => |x.1.val * x.2.val|).sum
    set v := (t.evalRN M).val
    set z := a.val * b.val with hz
    refine ⟨by omega, fun x hx => ?_, ?_, (abs_add_le _ _).trans (add_le_add le_rfl a1)⟩
    · rcases List.mem_cons.1 hx with h | h
      · subst h; exact ⟨args.1, args.2.1⟩
      · exact f1 x h
    set P := (1 + u) ^ (n + 1) with hP
    have p1 : (1 + u) * (1 + u) ^ n = P := by rw [hP, pow_succ']
    have A0 : 0 ≤ A := (abs_nonneg _).trans a1
    have Pu : u ≤ P - 1 := by
      have : (1 + u) ^ 1 ≤ P := pow_le_pow_right₀ one (by omega)
      rw [pow_one] at this; linarith
    have P1 : 1 ≤ P := one_le_pow₀ one
    have r : |M.rn (z + v) - (z + v)| ≤ u * |z + v| + etaMin / 2 := abs_rn_sub_le M _
    have tri : |M.rn (z + v) - (z + S)| ≤ u * |z + v| + etaMin / 2 + |v - S| := by
      have e : M.rn (z + v) - (z + S) = (M.rn (z + v) - (z + v)) + (v - S) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add r le_rfl)
    have zv : |z + v| ≤ |z| + A + |v - S| := by
      have h1 : |v| ≤ |S| + |v - S| := by
        have := abs_sub_abs_le_abs_sub v S; linarith
      exact (abs_add_le _ _).trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_left zv hu
    have h5 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1 + u by linarith)
    have e2 : (1 + u) * (((1 + u) ^ n - 1) * A + n * etaMin * (1 + u) ^ n) + u * A = (P - 1) * A + n * etaMin * P := by
      rw [← p1]; ring
    have h6 := mul_le_mul_of_nonneg_right Pu (abs_nonneg z)
    have h7 : etaMin / 2 ≤ etaMin * P := by
      have := le_mul_of_one_le_right heta.le P1
      linarith
    have e3 : (((n + 1 : ℕ) : ℝ)) * etaMin * P = n * etaMin * P + etaMin * P := by push_cast; ring
    have e4 : (P - 1) * (|z| + A) = (P - 1) * |z| + (P - 1) * A := by ring
    linarith

/-- The error of a product that is one tree. Not used in this file: the products of cuBLAS here are `Checked`. -/
lemma matmul_err (M : ArithModel) {N : ℕ} {a b : Fin N → Float64Val} {r : Float64Val}
    (h : IsMatmulRealResult M a b r) (rf : r.IsFin) :
    (∀ i, (a i).IsFin ∧ (b i).IsFin) ∧ |r.val - ∑ i, (a i).val * (b i).val|
      ≤ ((1 + u) ^ N - 1) * ∑ i, |(a i).val * (b i).val| + N * etaMin * (1 + u) ^ N := by
  obtain ⟨t, perm, rfl⟩ := h
  obtain ⟨_, fin, err, _⟩ := tree_err M t rf
  have len : (leafPairs t).length = N := by rw [perm.length_eq, List.length_ofFn]
  have sum : ∀ f : Float64Val × Float64Val → ℝ, ((leafPairs t).map f).sum = ∑ i, f (a i, b i) := by
    intro f
    rw [(perm.map f).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
  refine ⟨fun i => fin (a i, b i) (perm.mem_iff.2 (List.mem_ofFn.2 ⟨i, rfl⟩)), ?_⟩
  rw [len, sum, sum] at err
  exact err

/-- `(1 + u)^N - 1 ≤ 10201.1 u` for the at most `101^2` terms. -/
lemma growth_10201 {N : ℕ} (hN : N ≤ 10201) : (1 + u) ^ N - 1 ≤ 102011 / 10 * u ∧ (1 + u) ^ N ≤ 2 := by
  have hu := u_nonneg
  have h1 : (1 + u) ^ N ≤ Real.exp (10201 * u) := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 + u by linarith)
      (show 1 + u ≤ Real.exp u by rw [add_comm]; exact Real.add_one_le_exp u) N
    rw [← Real.exp_nat_mul] at h
    refine h.trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hu
  have x0 : 0 ≤ 10201 * u := by positivity
  have x1 : |10201 * u| ≤ 1 := by
    rw [abs_of_nonneg x0]; unfold u; norm_num
  have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le x1)).2
  have h4 : (10201 * u) ^ 2 ≤ u / 10 := by
    have e : (10201 * u) ^ 2 = u * (10201 ^ 2 * u) := by ring
    have s : 10201 ^ 2 * u ≤ 1 / 10 := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left s hu
    rw [e]; linarith
  have us : u ≤ 1 / 10 ^ 15 := u_le
  exact ⟨by linarith, by linarith⟩

/-- The constant of the check for at most `101^2` terms. -/
lemma checked_10201 {N : ℕ} (hN : N ≤ 10201) : ((N : ℝ) + 1 / 20) * u ≤ 102011 / 10 * u := by
  have h : (N : ℝ) ≤ 10201 := by exact_mod_cast hN
  exact mul_le_mul_of_nonneg_right (by linarith) u_nonneg

/-- `_model_values`, lines 566-575, for every quantity `q` at once; `nc q` is its number of components. The matrix
product is cuBLAS: of each of its numbers only `Checked` is assumed. -/
noncomputable irreducible_def _model_values (M : ArithModel) (box : Cells.Box) (d : ℕ) {ι κ Q : Type} {nc : Q → ℕ}
    (rho z : ι → Float64Val)
    (models : ∀ q, κ → Fin (nc q) → Fin (d + 1) → Fin (d + 1) → ComplexF) :
    Prog (∀ q, ι → κ → Fin (nc q) → ComplexF) := do
  let L ← orthonormal_legendre M box d rho z
  let basis : ι → Fin ((d + 1) * (d + 1)) → Float64Val := fun p n =>
    M.mul_rn (L.1 p (finProdFinEquiv.symm n).1) (L.2 p (finProdFinEquiv.symm n).2)
  let prod ← Prog.any fun X : ∀ q, ι → κ → Fin (nc q) → ComplexF => ∀ q p h c,
    Checked true (basis p) (fun n => (models q h c (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2).1)
      (X q p h c).1 ∧
    Checked true (basis p) (fun n => (models q h c (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2).2)
      (X q p h c).2
  pure fun q p h c => ((prod q p h c).1.neg, (prod q p h c).2.neg)

theorem _model_values.exists_result (M : ArithModel) (box : Cells.Box) (d : ℕ) {ι κ Q : Type} {nc : Q → ℕ}
    (rho z : ι → Float64Val) (models : ∀ q, κ → Fin (nc q) → Fin (d + 1) → Fin (d + 1) → ComplexF) :
    ∃ out, out ∈ _model_values M box d rho z models := by
  rw [_model_values_def]
  refine Prog.exists_bind (orthonormal_legendre.exists_result M box d rho z) fun L _ => ?_
  refine Prog.exists_bind ?_ fun _ _ => Prog.exists_pure _
  choose v hv using fun a b : Fin ((d + 1) * (d + 1)) → Float64Val => exists_checked M a b
  exact ⟨fun q p h c => (v _ _, v _ _), fun q p h c => ⟨hv _ _, hv _ _⟩⟩

/-- `omega_ab` of the page: `(sum_c |p_abc|) sqrt ((2a+1)(2b+1)) / sqrt area`. -/
noncomputable def omega (box : Cells.Box) {d n : ℕ} (p : Fin n → Fin (d + 1) → Fin (d + 1) → ComplexF)
    (a b : Fin (d + 1)) : ℝ :=
  (∑ c, ‖(p c a b).val‖) * (nu box.r1 box.r2 a.val * nu box.z1 box.z2 b.val)

/-- The polynomial of the model at the point `(x, y)`: `sum_ab p_abc N_a (x) N_b (y)`. -/
noncomputable def model_poly (box : Cells.Box) {d : ℕ} (p : Fin (d + 1) → Fin (d + 1) → ComplexF) (x y : ℝ) : ℂ :=
  ∑ a, ∑ b, (p a b).val * ((Cells.onBasis box.r1.val box.r2.val a.val x
    * Cells.onBasis box.z1.val box.z2.val b.val y : ℝ) : ℂ)

/-- The bound with `|P_a (y)| ≤ C` at the two local coordinates. -/
lemma model_values_bound (M : ArithModel) (box : Cells.Box) {d : ℕ} (d_le : d ≤ 100) {ι κ Q : Type} {nc : Q → ℕ}
    (nc_le : ∀ q, nc q ≤ 9) (rho z : ι → Float64Val) (side_r : Side box.r1 box.r2) (side_z : Side box.z1 box.z2)
    (models : ∀ q, κ → Fin (nc q) → Fin (d + 1) → Fin (d + 1) → ComplexF)
    {V : ∀ q, ι → κ → Fin (nc q) → ComplexF} (call : V ∈ _model_values M box d rho z models) (q : Q) (p : ι) (h : κ)
    (rf : (rho p).IsFin) (zf : (z p).IsFin) (Vf : ∀ c, (V q p h c).IsFin)
    (yr : |local_y box.r1 box.r2 (rho p).val| ≤ 1 + 1 / 10 ^ 5)
    (yz : |local_y box.z1 box.z2 (z p).val| ≤ 1 + 1 / 10 ^ 5) {C : ℝ} (C1 : 1 ≤ C) (C2 : C ≤ 1102 / 1000)
    (Cr : ∀ a ≤ 100, |Cells.legendre a (local_y box.r1 box.r2 (rho p).val)| ≤ C)
    (Cz : ∀ a ≤ 100, |Cells.legendre a (local_y box.z1 box.z2 (z p).val)| ≤ C) :
    ∑ c, ‖(V q p h c).val + model_poly box (models q h c) (rho p).val (z p).val‖ ≤
      (∑ a, ∑ b, omega box (models q h) a b *
        (C * (32 + 17 * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)) * (1 + 1 / 10 ^ 10) * u + C ^ 2 * (101 / 100) * u
          + 102011 / 10 * u * (C ^ 2 * (1 + 1 / 10 ^ 9)))) + 1 / 10 ^ 141 := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have heta := etaMin_pos
  have eta : etaMin ≤ u / 10 ^ 40 := eta_le_u
  have C0 : 0 < C := lt_of_lt_of_le one_pos C1
  rw [_model_values_def] at call
  obtain ⟨L, hL, call⟩ := Prog.mem_bind.1 call
  obtain ⟨X, hX, call⟩ := Prog.mem_bind.1 call
  rw [Prog.mem_pure] at call
  simp only [Prog.mem_any] at hX
  have con := orthonormal_legendre.contract M box d_le rho z side_r side_z hL p
  -- one factor
  have factor : ∀ (y : ℝ) (lo hi Lv : Float64Val) (a : ℕ) (x : ℝ), Side lo hi → a ≤ 100 → y = local_y lo hi x →
      |Cells.legendre a y| ≤ C →
      |Lv.val - Cells.onBasis lo.val hi.val a x| ≤ nu lo hi a * (16 * u + 17 * u * (a : ℝ) ^ 2) →
      |Cells.onBasis lo.val hi.val a x| ≤ nu lo hi a * C ∧ |Lv.val| ≤ nu lo hi a * (C + 1 / 10 ^ 10) := by
    intro y lo hi Lv a x s ha hy hC hL
    have D0 : hi.val - lo.val ≠ 0 := by have := s.lo; intro h; rw [h] at this; norm_num at this
    have nu0 : 0 ≤ nu lo hi a := Real.sqrt_nonneg _
    have N : |Cells.onBasis lo.val hi.val a x| ≤ nu lo hi a * C := by
      rw [onBasis_eq lo hi a x D0, ← hy, abs_mul, abs_of_nonneg nu0]
      exact mul_le_mul_of_nonneg_left hC nu0
    refine ⟨N, ?_⟩
    have small : 16 * u + 17 * u * (a : ℝ) ^ 2 ≤ 1 / 10 ^ 10 := by
      have ar : (a : ℝ) ≤ 100 := by exact_mod_cast ha
      have a2 : (a : ℝ) ^ 2 ≤ 100 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ar 2
      have h1 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 17 * u by positivity)
      have h2 : 16 * u + 17 * u * 100 ^ 2 ≤ 1 / 10 ^ 10 := by unfold u; norm_num
      linarith
    have h1 := abs_sub_abs_le_abs_sub Lv.val (Cells.onBasis lo.val hi.val a x)
    have h2 := mul_le_mul_of_nonneg_left small nu0
    rw [mul_add]
    linarith
  have yr' : |local_y box.r1 box.r2 (rho p).val| ≤ 1 + 2 / 10 ^ 5 := yr.trans (by norm_num)
  have yz' : |local_y box.z1 box.z2 (z p).val| ≤ 1 + 2 / 10 ^ 5 := yz.trans (by norm_num)
  -- the basis functions
  have basis : ∀ a b : Fin (d + 1),
      |(M.mul_rn (L.1 p a) (L.2 p b)).val - Cells.onBasis box.r1.val box.r2.val a.val (rho p).val
          * Cells.onBasis box.z1.val box.z2.val b.val (z p).val| ≤
        nu box.r1 box.r2 a.val * nu box.z1 box.z2 b.val *
          (C * (32 + 17 * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)) * (1 + 1 / 10 ^ 10) * u + C ^ 2 * (101 / 100) * u) ∧
      |(M.mul_rn (L.1 p a) (L.2 p b)).val| ≤
        nu box.r1 box.r2 a.val * nu box.z1 box.z2 b.val * (C ^ 2 * (1 + 1 / 10 ^ 9)) := by
    intro a b
    have al : a.val ≤ 100 := by have := a.isLt; omega
    have bl : b.val ≤ 100 := by have := b.isLt; omega
    obtain ⟨fa, ea⟩ := (con a).1 rf yr'
    obtain ⟨fb, eb⟩ := (con b).2 zf yz'
    have ea' := ea (rho p).val yr'
    have eb' := eb (z p).val yz'
    rw [sub_self, abs_zero, mul_zero, zero_div, mul_zero, add_zero] at ea' eb'
    have Fa := factor _ box.r1 box.r2 (L.1 p a) a.val (rho p).val side_r al rfl (Cr _ al) ea'
    have Fb := factor _ box.z1 box.z2 (L.2 p b) b.val (z p).val side_z bl rfl (Cz _ bl) eb'
    set va := nu box.r1 box.r2 a.val with hva
    set vb := nu box.z1 box.z2 b.val with hvb
    set Na := Cells.onBasis box.r1.val box.r2.val a.val (rho p).val
    set Nb := Cells.onBasis box.z1.val box.z2.val b.val (z p).val
    set La := (L.1 p a).val with hLa
    set Lb := (L.2 p b).val with hLb
    have va0 := (nu_range side_r al).1
    have vb0 := (nu_range side_z bl).1
    have va1 := (nu_range side_r al).2
    have vb1 := (nu_range side_z bl).2
    rw [← hva] at va0 va1
    rw [← hvb] at vb0 vb1
    have vap : 0 ≤ va := le_trans (by norm_num) va0
    have vbp : 0 ≤ vb := le_trans (by norm_num) vb0
    have vv : 1 / 10 ^ 12 ≤ va * vb :=
      le_trans (by norm_num) (mul_le_mul va0 vb0 (by norm_num) vap)
    have vvp : 0 ≤ va * vb := mul_nonneg vap vbp
    have LL : |La * Lb| ≤ va * vb * (C + 1 / 10 ^ 10) ^ 2 := by
      rw [abs_mul]
      refine (mul_le_mul Fa.2 Fb.2 (abs_nonneg _) (mul_nonneg vap (by linarith))).trans (le_of_eq ?_)
      ring
    have LLbig : |La * Lb| ≤ 2 ^ (1000 : ℤ) := by
      refine LL.trans ?_
      have h1 : va * vb ≤ 15 * 10 ^ 6 * (15 * 10 ^ 6) := mul_le_mul va1 vb1 vbp (by norm_num)
      have h2 : (C + 1 / 10 ^ 10) ^ 2 ≤ 2 := by
        have h3 : (C + 1 / 10 ^ 10) ^ 2 ≤ (1103 / 1000) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        exact h3.trans (by norm_num)
      refine (mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)).trans ?_
      refine le_trans ?_ (zpow_le_zpow_right₀ one_le_two (by norm_num : (50 : ℤ) ≤ 1000))
      norm_num
    have m := holds.fields.mul_ok M fa fb LLbig
    rw [← hLa, ← hLb] at m
    set bv := (M.mul_rn (L.1 p a) (L.2 p b)).val
    have etav : etaMin ≤ va * vb * (u / 1000) := by
      refine eta.trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right vv (by positivity))
      rw [show 1 / 10 ^ 12 * (u / 1000) = u / 10 ^ 15 by ring]
      exact div_le_div_of_nonneg_left hu (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have C2' : (C + 1 / 10 ^ 10) ^ 2 ≤ C ^ 2 * (1005 / 1000) := by
      have e : (C + 1 / 10 ^ 10) ^ 2 = C ^ 2 + 2 / 10 ^ 10 * C + 1 / 10 ^ 20 := by ring
      have h1 : C ≤ C ^ 2 := by rw [sq]; exact le_mul_of_one_le_left C0.le C1
      have h2 : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ C1
      rw [e]; linarith
    have uLL : u * |La * Lb| + etaMin ≤ va * vb * (C ^ 2 * (101 / 100) * u) := by
      have h1 := mul_le_mul_of_nonneg_left (LL.trans (mul_le_mul_of_nonneg_left C2' vvp)) hu
      have h2 : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ C1
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg vvp hu)
      have h4 : 0 ≤ va * vb * u * C ^ 2 := mul_nonneg (mul_nonneg vvp hu) (sq_nonneg _)
      have e1 : u * (va * vb * (C ^ 2 * (1005 / 1000))) = 1005 / 1000 * (va * vb * u * C ^ 2) := by ring
      have e2 : va * vb * (C ^ 2 * (101 / 100) * u) = 101 / 100 * (va * vb * u * C ^ 2) := by ring
      have e3 : va * vb * (u / 1000) = 1 / 1000 * (va * vb * u) := by ring
      rw [e2]; linarith
    have diff : |La * Lb - Na * Nb| ≤ va * vb * (C * (32 + 17 * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2))
        * (1 + 1 / 10 ^ 10) * u) := by
      set α := 16 * u + 17 * u * (a.val : ℝ) ^ 2 with hα
      set β := 16 * u + 17 * u * (b.val : ℝ) ^ 2 with hβ
      have α0 : 0 ≤ α := by positivity
      have β0 : 0 ≤ β := by positivity
      have e : La * Lb - Na * Nb = (La - Na) * Lb + Na * (Lb - Nb) := by ring
      have h1 : |(La - Na) * Lb| ≤ va * α * (vb * (C + 1 / 10 ^ 10)) := by
        rw [abs_mul]; exact mul_le_mul ea' Fb.2 (abs_nonneg _) (mul_nonneg vap α0)
      have h2 : |Na * (Lb - Nb)| ≤ va * C * (vb * β) := by
        rw [abs_mul]; exact mul_le_mul Fa.1 eb' (abs_nonneg _) (mul_nonneg vap C0.le)
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have e2 : va * α * (vb * (C + 1 / 10 ^ 10)) + va * C * (vb * β)
          = va * vb * (α * (C + 1 / 10 ^ 10) + C * β) := by ring
      rw [e2]
      refine mul_le_mul_of_nonneg_left ?_ vvp
      have e3 : C * (32 + 17 * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)) * (1 + 1 / 10 ^ 10) * u
          = C * α + C * β + 1 / 10 ^ 10 * (C * α) + 1 / 10 ^ 10 * (C * β) := by rw [hα, hβ]; ring
      rw [e3]
      have h3 : α ≤ C * α := le_mul_of_one_le_left α0 C1
      have h4 := mul_nonneg C0.le β0
      linarith
    constructor
    · have tri := abs_sub_le bv (La * Lb) (Na * Nb)
      have m2 := m.2.trans uLL
      rw [mul_add]
      linarith
    · have h1 := abs_sub_abs_le_abs_sub bv (La * Lb)
      have m2 := m.2
      have h5 : |bv| ≤ |La * Lb| + (u * |La * Lb| + etaMin) := by linarith
      have h6 := LL.trans (mul_le_mul_of_nonneg_left C2' vvp)
      have h2 : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ C1
      have h4 : 0 ≤ va * vb * C ^ 2 := mul_nonneg vvp (sq_nonneg _)
      have h7 : va * vb * (C ^ 2 * (101 / 100) * u) ≤ va * vb * C ^ 2 * (1 / 10 ^ 14) := by
        have e : va * vb * (C ^ 2 * (101 / 100) * u) = va * vb * C ^ 2 * (101 / 100 * u) := by ring
        rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) h4
      have e1 : va * vb * (C ^ 2 * (1005 / 1000)) = 1005 / 1000 * (va * vb * C ^ 2) := by ring
      have e2 : va * vb * (C ^ 2 * (1 + 1 / 10 ^ 9)) = va * vb * C ^ 2 * (1 + 1 / 10 ^ 9) := by ring
      -- the modulus of `La Lb` with its rounding stays below `C^2 (1 + 1e-9)`
      have h8 : (C + 1 / 10 ^ 10) ^ 2 ≤ C ^ 2 * (1 + 3 / 10 ^ 10) := by
        have e : (C + 1 / 10 ^ 10) ^ 2 = C ^ 2 + 2 / 10 ^ 10 * C + 1 / 10 ^ 20 := by ring
        have h1 : C ≤ C ^ 2 := by rw [sq]; exact le_mul_of_one_le_left C0.le C1
        rw [e]; linarith
      have h9 := LL.trans (mul_le_mul_of_nonneg_left h8 vvp)
      have e3 : va * vb * (C ^ 2 * (1 + 3 / 10 ^ 10)) = va * vb * C ^ 2 * (1 + 3 / 10 ^ 10) := by ring
      rw [e2]
      linarith
  -- one component
  set κ' : Fin (d + 1) → Fin (d + 1) → ℝ := fun a b =>
    C * (32 + 17 * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)) * (1 + 1 / 10 ^ 10) * u + C ^ 2 * (101 / 100) * u
      + 102011 / 10 * u * (C ^ 2 * (1 + 1 / 10 ^ 9)) with hκ
  set W : Fin (d + 1) → Fin (d + 1) → ℝ := fun a b =>
    nu box.r1 box.r2 a.val * nu box.z1 box.z2 b.val * κ' a b with hW
  have N : (d + 1) * (d + 1) ≤ 10201 := Nat.mul_le_mul (by omega : d + 1 ≤ 101) (by omega : d + 1 ≤ 101)
  have gr := growth_10201 N
  set E0 : ℝ := (((d + 1) * (d + 1) : ℕ) : ℝ) * etaMin * (1 + u) ^ ((d + 1) * (d + 1)) with hE0
  have comp : ∀ c, ‖(V q p h c).val + model_poly box (models q h c) (rho p).val (z p).val‖ ≤
      (∑ a, ∑ b, W a b * ‖(models q h c a b).val‖) + 2 * E0 := by
    intro c
    set β : Fin (d + 1) → Fin (d + 1) → ℝ := fun a b => (M.mul_rn (L.1 p a) (L.2 p b)).val with hβ
    set Nv : Fin (d + 1) → Fin (d + 1) → ℝ := fun a b =>
      Cells.onBasis box.r1.val box.r2.val a.val (rho p).val * Cells.onBasis box.z1.val box.z2.val b.val (z p).val
      with hNv
    have part : ∀ (m : Fin (d + 1) → Fin (d + 1) → Float64Val) (r : Float64Val),
        Checked true (fun n => M.mul_rn (L.1 p (finProdFinEquiv.symm n).1) (L.2 p (finProdFinEquiv.symm n).2))
          (fun n => m (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2) r → r.IsFin →
        |(-r.val) + ∑ a, ∑ b, (m a b).val * Nv a b| ≤ (∑ a, ∑ b, W a b * |(m a b).val|) + E0 := by
      intro m r hr rfin
      have e := (hr.err rfin).2
      have flat : ∀ f : Fin (d + 1) → Fin (d + 1) → ℝ,
          ∑ n : Fin ((d + 1) * (d + 1)), f (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 = ∑ a, ∑ b, f a b := by
        intro f
        rw [← Fintype.sum_prod_type' (f := f)]
        exact Equiv.sum_comp finProdFinEquiv.symm fun x : Fin (d + 1) × Fin (d + 1) => f x.1 x.2
      rw [flat fun a b => β a b * (m a b).val, flat fun a b => |β a b * (m a b).val|, ← hE0] at e
      have g := checked_10201 N
      set S := ∑ a, ∑ b, β a b * (m a b).val with hS
      set T := ∑ a, ∑ b, |β a b * (m a b).val| with hT
      have T0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have e' : |r.val - S| ≤ 102011 / 10 * u * T + E0 := e.trans (add_le_add (mul_le_mul_of_nonneg_right g T0) le_rfl)
      have d1 : |(∑ a, ∑ b, (m a b).val * Nv a b) - S|
          ≤ ∑ a, ∑ b, |(m a b).val| * (nu box.r1 box.r2 a.val * nu box.z1 box.z2 b.val *
            (C * (32 + 17 * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)) * (1 + 1 / 10 ^ 10) * u
              + C ^ 2 * (101 / 100) * u)) := by
        rw [hS, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        have ee : (m a b).val * Nv a b - β a b * (m a b).val = (m a b).val * (Nv a b - β a b) := by ring
        rw [ee, abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (basis a b).1 (abs_nonneg _)
      have d2 : 102011 / 10 * u * T ≤ ∑ a, ∑ b, |(m a b).val| * (nu box.r1 box.r2 a.val * nu box.z1 box.z2 b.val *
          (102011 / 10 * u * (C ^ 2 * (1 + 1 / 10 ^ 9)))) := by
        rw [hT, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul]
        have h1 := mul_le_mul_of_nonneg_right (basis a b).2 (abs_nonneg (m a b).val)
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 102011 / 10 * u by positivity)
        refine h2.trans (le_of_eq ?_)
        ring
      have sum : (∑ a, ∑ b, W a b * |(m a b).val|)
          = (∑ a, ∑ b, |(m a b).val| * (nu box.r1 box.r2 a.val * nu box.z1 box.z2 b.val *
              (C * (32 + 17 * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)) * (1 + 1 / 10 ^ 10) * u
                + C ^ 2 * (101 / 100) * u)))
            + ∑ a, ∑ b, |(m a b).val| * (nu box.r1 box.r2 a.val * nu box.z1 box.z2 b.val *
              (102011 / 10 * u * (C ^ 2 * (1 + 1 / 10 ^ 9)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hW, hκ]; ring
      have tri := abs_sub_le (∑ a, ∑ b, (m a b).val * Nv a b) S r.val
      rw [abs_sub_comm S] at tri
      rw [neg_add_eq_sub, sum]
      linarith
    have Vc : V q p h c = ((X q p h c).1.neg, (X q p h c).2.neg) := by rw [call]
    have Vfc := Vf c
    rw [Vc] at Vfc
    have xf1 : (X q p h c).1.IsFin := isFin_neg_iff.1 Vfc.1
    have xf2 : (X q p h c).2.IsFin := isFin_neg_iff.1 Vfc.2
    have re := part (fun a b => (models q h c a b).1) _ (hX q p h c).1 xf1
    have im := part (fun a b => (models q h c a b).2) _ (hX q p h c).2 xf2
    set Z := (V q p h c).val + model_poly box (models q h c) (rho p).val (z p).val with hZ
    have Vre : (V q p h c).val = ⟨-(X q p h c).1.val, -(X q p h c).2.val⟩ := by
      rw [Vc]
      change (⟨((X q p h c).1.neg).val, ((X q p h c).2.neg).val⟩ : ℂ) = _
      rw [val_neg, val_neg]
    have mre : Z.re = -(X q p h c).1.val + ∑ a, ∑ b, (models q h c a b).1.val * Nv a b := by
      rw [hZ, Complex.add_re, Vre]
      unfold model_poly
      simp only [Complex.re_sum, Complex.re_mul_ofReal]
      rfl
    have mim : Z.im = -(X q p h c).2.val + ∑ a, ∑ b, (models q h c a b).2.val * Nv a b := by
      rw [hZ, Complex.add_im, Vre]
      unfold model_poly
      simp only [Complex.im_sum, Complex.im_mul_ofReal]
      rfl
    rw [← mre] at re
    rw [← mim] at im
    have W0 : ∀ a b, 0 ≤ W a b := by
      intro a b
      have : 0 ≤ κ' a b := by simp only [hκ]; positivity
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) this
    set A := ∑ a, ∑ b, W a b * |(models q h c a b).1.val| with hA
    set B := ∑ a, ∑ b, W a b * |(models q h c a b).2.val| with hB
    have A0 : 0 ≤ A := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (W0 a b) (abs_nonneg _)
    have B0 : 0 ≤ B := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (W0 a b) (abs_nonneg _)
    have E00 : 0 ≤ E0 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) heta.le) (pow_nonneg (by linarith) _)
    have n1 : ‖Z‖ ≤ ‖(⟨A, B⟩ : ℂ)‖ + 2 * E0 := by
      have h1 : ‖Z‖ ≤ ‖(⟨A + E0, B + E0⟩ : ℂ)‖ := by
        rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        rw [Complex.normSq_apply, Complex.normSq_apply]
        have a1 := abs_le.1 re
        have a2 := abs_le.1 im
        exact add_le_add (mul_self_le_mul_self_iff (abs_nonneg _) (add_nonneg A0 E00) |>.1 re |> fun h => by
          rwa [abs_mul_abs_self] at h) (mul_self_le_mul_self_iff (abs_nonneg _) (add_nonneg B0 E00) |>.1 im |> fun h => by
          rwa [abs_mul_abs_self] at h)
      have h2 : (⟨A + E0, B + E0⟩ : ℂ) = ⟨A, B⟩ + ⟨E0, E0⟩ := rfl
      have h3 : ‖(⟨E0, E0⟩ : ℂ)‖ ≤ 2 * E0 := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [abs_of_nonneg E00]; linarith
      rw [h2] at h1
      exact h1.trans ((norm_add_le _ _).trans (add_le_add le_rfl h3))
    have n2 : ‖(⟨A, B⟩ : ℂ)‖ ≤ ∑ a, ∑ b, W a b * ‖(models q h c a b).val‖ := by
      have e : (⟨A, B⟩ : ℂ) = ∑ a, ∑ b, (W a b : ℂ) * ⟨|(models q h c a b).1.val|, |(models q h c a b).2.val|⟩ := by
        apply Complex.ext
        · simp only [Complex.re_sum, Complex.re_ofReal_mul, hA]
        · simp only [Complex.im_sum, Complex.im_ofReal_mul, hB]
      rw [e]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun b _ => le_of_eq ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W0 a b)]
      congr 1
      rw [Complex.norm_def, Complex.norm_def]
      congr 1
      rw [Complex.normSq_apply, Complex.normSq_apply]
      change |_| * |_| + |_| * |_| = (models q h c a b).1.val * (models q h c a b).1.val
        + (models q h c a b).2.val * (models q h c a b).2.val
      rw [abs_mul_abs_self, abs_mul_abs_self]
    linarith
  refine (Finset.sum_le_sum fun c _ => comp c).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
    simp only [omega, hW, hκ]; ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have E00 : 0 ≤ E0 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) heta.le) (pow_nonneg (by linarith) _)
    have h1 : E0 ≤ 10201 * etaMin * 2 := by
      rw [hE0]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast N) heta.le) gr.2 (pow_nonneg (by linarith) _)
        (by positivity)
    have ncr : (nc q : ℝ) ≤ 9 := by exact_mod_cast nc_le q
    have h2 := mul_le_mul ncr (show 2 * E0 ≤ 2 * (10201 * etaMin * 2) by linarith) (by linarith) (by norm_num)
    refine h2.trans ?_
    have h3 : etaMin ≤ 1 / 10 ^ 150 := by
      have e : etaMin ≤ (2 : ℝ) ^ (-500 : ℤ) := by
        unfold etaMin; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      refine e.trans ?_
      have e2 : (2 : ℝ) ^ (-500 : ℤ) = (1 / 2 ^ 250) ^ 2 := by
        rw [div_pow, one_pow, ← pow_mul, zpow_neg, one_div]; norm_cast
      have e3 : (1 : ℝ) / 2 ^ 250 ≤ 1 / 10 ^ 75 := one_div_le_one_div_of_le (by positivity) (by norm_num)
      rw [e2]
      refine (pow_le_pow_left₀ (by positivity) e3 2).trans (le_of_eq ?_)
      rw [div_pow, one_pow, ← pow_mul]
    have h4 : (9 : ℝ) * (2 * (10201 * (1 / 10 ^ 150) * 2)) ≤ 1 / 10 ^ 141 := by norm_num
    linarith

/-- `_model_values`, lines 566-575, both statements of the page. `y` is the exact local coordinate of the double
`rho'`, `z'`. `V_c` must be finite: with finite but huge numbers of the model the sum can overflow, and then nothing
is claimed (the page now says so). `nc <= 9`. The bound is for the sum of the moduli over the components, which is
above the norm that the page takes. The absolute term is `10^-141` (the page has `10^-140`).

The number test of `legendre_values` is not needed: a basis product that underflows is covered, since its absolute
error is far below `u` times `sqrt ((2a+1)(2b+1) / area)`. -/
theorem _model_values.contract (M : ArithModel) (box : Cells.Box) {d : ℕ} (d_le : d ≤ 100) {ι κ Q : Type} {nc : Q → ℕ}
    (nc_le : ∀ q, nc q ≤ 9) (rho z : ι → Float64Val) (side_r : Side box.r1 box.r2) (side_z : Side box.z1 box.z2)
    (models : ∀ q, κ → Fin (nc q) → Fin (d + 1) → Fin (d + 1) → ComplexF)
    {V : ∀ q, ι → κ → Fin (nc q) → ComplexF} (call : V ∈ _model_values M box d rho z models) (q : Q) (p : ι) (h : κ)
    (rf : (rho p).IsFin) (zf : (z p).IsFin) (Vf : ∀ c, (V q p h c).IsFin) :
    (|local_y box.r1 box.r2 (rho p).val| ≤ 1 + 1 / 10 ^ 5 → |local_y box.z1 box.z2 (z p).val| ≤ 1 + 1 / 10 ^ 5 →
      ∑ c, ‖(V q p h c).val + model_poly box (models q h c) (rho p).val (z p).val‖ ≤
        (1102 / 1000) ^ 2 * u * (∑ a, ∑ b, omega box (models q h) a b
          * (10235 + 155 / 10 * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2))) + 1 / 10 ^ 141) ∧
    (|local_y box.r1 box.r2 (rho p).val| ≤ 1 + 1 / 10 ^ 12 → |local_y box.z1 box.z2 (z p).val| ≤ 1 + 1 / 10 ^ 12 →
      ∑ c, ‖(V q p h c).val + model_poly box (models q h c) (rho p).val (z p).val‖ ≤
        10001 / 10000 * u * (∑ a, ∑ b, omega box (models q h) a b
          * (10235 + 17 * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2))) + 1 / 10 ^ 141) := by
  have hu := u_nonneg
  have om : ∀ a b, 0 ≤ omega box (models q h) a b := fun a b =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  -- the sum with the constants of `model_values_bound`, against the constants of the page
  have close : ∀ (C K A B : ℝ), (∀ s : ℝ, 0 ≤ s → C * (32 + 17 * s) * (1 + 1 / 10 ^ 10) + C ^ 2 * (101 / 100)
        + 102011 / 10 * (C ^ 2 * (1 + 1 / 10 ^ 9)) ≤ K * (A + B * s)) →
      (∑ a, ∑ b, omega box (models q h) a b *
        (C * (32 + 17 * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)) * (1 + 1 / 10 ^ 10) * u + C ^ 2 * (101 / 100) * u
          + 102011 / 10 * u * (C ^ 2 * (1 + 1 / 10 ^ 9)))) ≤
      K * u * ∑ a, ∑ b, omega box (models q h) a b * (A + B * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)) := by
    intro C K A B key
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have s0 : 0 ≤ (a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left (key _ s0) (mul_nonneg (om a b) hu)
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_)) <;> ring
  have cosh_bound : ∀ (y e b C : ℝ), 0 ≤ e → |y| ≤ 1 + e → 0 ≤ b → 2 * e * (100 : ℝ) ^ 2 ≤ b ^ 2 → b ≤ 1 →
      1 + b ^ 2 / 2 + b ^ 4 / 24 + b ^ 6 / 600 ≤ C → ∀ a ≤ 100, |Cells.legendre a y| ≤ C := by
    intro y e b C e0 ye b0 hb b1 hC a ha
    exact (holds.fields.abs_legendre_le y a).trans
      ((holds.fields.TA_le_of (K := 100) e0 ye ha b0 (by exact_mod_cast hb) b1).trans hC)
  constructor
  · intro yr yz
    have c := cosh_bound (C := 1102 / 1000) (b := 4473 / 10000) (e := 1 / 10 ^ 5)
    have r := model_values_bound M box d_le nc_le rho z side_r side_z models call q p h rf zf Vf yr yz
      (C := 1102 / 1000) (by norm_num) le_rfl
      (c _ (by norm_num) yr (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (c _ (by norm_num) yz (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    refine r.trans (add_le_add (close _ _ _ _ fun s s0 => ?_) le_rfl)
    nlinarith only [s0]
  · intro yr yz
    have c := cosh_bound (C := 1 + 2 / 10 ^ 8) (b := 15 / 10 ^ 5) (e := 1 / 10 ^ 12)
    have r := model_values_bound M box d_le nc_le rho z side_r side_z models call q p h rf zf Vf
      (yr.trans (by norm_num)) (yz.trans (by norm_num)) (C := 1 + 2 / 10 ^ 8) (by norm_num) (by norm_num)
      (c _ (by norm_num) yr (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (c _ (by norm_num) yz (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    refine r.trans (add_le_add (close _ _ _ _ fun s s0 => ?_) le_rfl)
    nlinarith only [s0]

/-! ### `_model_rounding` -/

/-- `_model_rounding`, lines 578-587, for every quantity `q`. `min` of Python gives the second number if it is
smaller. The power `** .5` of the C library has an error `≤ 8 u`. -/
noncomputable irreducible_def _model_rounding (M : ArithModel) {κ Q : Type} {nc : Q → ℕ} {d : ℕ}
    (models : ∀ q, κ → Fin (nc q) → Fin (d + 1) → Fin (d + 1) → ComplexF) (box : Cells.Box) :
    Prog (Q → κ → Float64Val) := do
  let norms := fun a : Fin (d + 1) => M.sqrt_rn (lit M (2 * (a.val : ℝ) + 1))
  let sq := fun a : Fin (d + 1) => lit M ((a.val : ℝ) ^ 2)
  let dr := M.sub_rn box.r2 box.r1
  let dz := M.sub_rn box.z2 box.z1
  let short := if dz.val < dr.val then dz else dr
  let slope := M.mul_rn (lit M (1 / 10 ^ 14)) (M.add_rn float64One (M.div_rn (M.add_rn box.r2 box.z2) short))
  let prod := M.mul_rn dr dz
  let area ← Lib.rel (prod.IsFin ∧ 0 ≤ prod.val) (8 * u) (Real.sqrt prod.val)
  Prog.each fun q => Prog.each fun h => do
    let modulus ← Prog.each fun c => Prog.each fun a => Prog.each fun b => Assume.cuda.abs M (models q h c a b)
    let inner ← Prog.each fun a => Prog.each fun b => Assume.torch.sum M fun c => modulus c a b
    let total ← Assume.torch.sum M fun n : Fin ((d + 1) * (d + 1)) =>
      M.mul_rn
        (M.mul_rn (inner (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2)
          (M.mul_rn (norms (finProdFinEquiv.symm n).1) (norms (finProdFinEquiv.symm n).2)))
        (M.add_rn (lit M (1 / 10 ^ 12))
          (M.mul_rn slope (M.add_rn (sq (finProdFinEquiv.symm n).1) (sq (finProdFinEquiv.symm n).2))))
    torch_quotient M total area

theorem _model_rounding.exists_result (M : ArithModel) {κ Q : Type} {nc : Q → ℕ} {d : ℕ}
    (models : ∀ q, κ → Fin (nc q) → Fin (d + 1) → Fin (d + 1) → ComplexF) (box : Cells.Box) :
    ∃ out, out ∈ _model_rounding M models box := by
  rw [_model_rounding_def]
  refine Prog.exists_bind (Lib.exists_rel u_le_eight) fun _ _ => ?_
  refine Prog.exists_each fun q => Prog.exists_each fun h => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
    Assume.cuda.exists_abs M _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Assume.torch.exists_sum M _)
    fun _ _ => ?_
  exact Prog.exists_bind (Assume.torch.exists_sum M _) fun _ _ => exists_torch_quotient M _ _

/-- `n` roundings downwards, `n` not too large. The exponent stays a variable: a numeral exponent of this size
must not reach `ring` or `linarith`. -/
lemma loss_half {n : ℕ} (hn : n ≤ 20000) : 1 / 2 ≤ (1 - u) ^ n := by
  have b := pow_bern n
  have nb : (n : ℝ) ≤ 20000 := by exact_mod_cast hn
  have h1 := mul_le_mul_of_nonneg_right nb u_nonneg
  have h2 : (20000 : ℝ) * u ≤ 1 / 2 := by unfold u; norm_num
  linarith

lemma loss_total {n : ℕ} (hn : n ≤ 10224) : (1 - 2 / 10 ^ 12) * (1 + 11 * u) ≤ (1 - u) ^ n * (1 - 6 * u) := by
  have b := pow_bern n
  have nb : (n : ℝ) ≤ 10224 := by exact_mod_cast hn
  have h1 := mul_le_mul_of_nonneg_right nb u_nonneg
  have h2 : 1 - 10224 * u ≤ (1 - u) ^ n := by linarith
  have h6 : 0 ≤ 1 - 6 * u := by unfold u; norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 h6)
  unfold u; norm_num

/-- The quotient with at most two roundings, from below; the numerator may have overflowed. -/
lemma quot_lower (M : ArithModel) {t b r : Float64Val} {p : ℝ} (ht : AtLeast t p) (bf : b.IsFin)
    (blo : (2 : ℝ) ^ (-60 : ℤ) ≤ b.val) (bhi : b.val ≤ 2 ^ (60 : ℤ)) (hp : p = 0 ∨ (2 : ℝ) ^ (-960 : ℤ) ≤ p)
    (hr : r ∈ torch_quotient M t b) : AtLeast r ((1 - u) * ((1 - u) * (p / b.val))) := by
  have hu := u_nonneg
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have half : 1 / 2 ≤ 1 - u := by
    have : u ≤ 1 / 10 ^ 15 := u_le
    linarith
  have b0 : 0 < b.val := lt_of_lt_of_le (zpow_pos two_pos _) blo
  have p0 : 0 ≤ p := by
    rcases hp with rfl | h
    exacts [le_rfl, le_trans (zpow_nonneg zero_le_two _) h]
  have inv_lo : (2 : ℝ) ^ (-60 : ℤ) ≤ 1 / b.val := by
    rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le b0 (by exact_mod_cast bhi)
  have inv_hi : 1 / b.val ≤ 2 ^ (60 : ℤ) := by
    have h := one_div_le_one_div_of_le (zpow_pos two_pos _) blo
    rwa [zpow_neg, one_div ((2 : ℝ) ^ (60 : ℤ))⁻¹, inv_inv] at h
  have inv0 : 0 ≤ 1 / b.val := le_trans (zpow_nonneg zero_le_two _) inv_lo
  have normal : p / b.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 / 2) * (p / b.val) := by
    rcases hp with rfl | h
    · left; rw [zero_div]
    right
    have h1 : (2 : ℝ) ^ (-960 : ℤ) * 2 ^ (-60 : ℤ) ≤ p * (1 / b.val) :=
      mul_le_mul h inv_lo (zpow_nonneg zero_le_two _) p0
    rw [mul_one_div, ← zpow_add₀ two_ne_zero] at h1
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) * 2 ^ ((-960 : ℤ) + -60) := by
      rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    refine h2.trans (mul_le_mul (le_of_eq (by norm_num)) h1 (zpow_nonneg zero_le_two _) (by norm_num))
  have pb0 : 0 ≤ p / b.val := div_nonneg p0 b0.le
  rcases hr with rfl | rfl
  · have i1 : |float64One.val / b.val| ≤ 2 ^ (1000 : ℤ) := by
      rw [val_float64One, abs_of_nonneg inv0]
      exact inv_hi.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
    have q := holds.fields.div_ok M isFin_float64One bf b0.ne' i1
    have qv : (M.div_rn float64One b).val = M.rn (1 / b.val) := by
      rw [div_rn_val M isFin_float64One bf q.1, val_float64One]
    have ql : AtLeast (M.div_rn float64One b) ((1 - u) * (1 / b.val)) := by
      have : (1 - u) * (1 / b.val) ≤ (M.div_rn float64One b).val := by
        rw [qv]
        exact rn_ge_of_normal M
          (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -60)) inv_lo)
      exact atLeast_of_fin q.1 (le_trans (mul_nonneg q0 inv0) this) this
    have prod : p * ((1 - u) * (1 / b.val)) = (1 - u) * (p / b.val) := by ring
    have n' : p * ((1 - u) * (1 / b.val)) = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ p * ((1 - u) * (1 / b.val)) := by
      rw [prod]
      rcases normal with h | h
      · left; rw [h, mul_zero]
      · exact Or.inr (h.trans (mul_le_mul_of_nonneg_right half pb0))
    refine (atLeast_mul M ht ql p0 (mul_nonneg q0 inv0) n').mono (le_of_eq ?_)
    rw [prod]
  · have nn : NonNegOrInf (M.div_rn t b) := by
      cases t with
      | finite x hx =>
        have x0 : 0 ≤ x := ht.1.2 trivial
        rw [div_rn_finite M (a := .finite x hx) trivial bf b0.ne']
        exact nonNegOrInf_round M (div_nonneg x0 b0.le)
      | posInf =>
        obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin bf
        have y0 : 0 < y := b0
        rw [M.div_rn_posInf_fin_ne y hy y0.ne', if_pos y0]
        exact ⟨by simp, fun h => h.elim⟩
      | negInf => exact absurd rfl ht.1.1
      | nan =>
        rw [M.div_rn_nan_left]
        exact ⟨by simp, fun h => h.elim⟩
    refine ⟨nn, fun f => ?_⟩
    have tf := div_rn_isFin_left M f
    rw [div_rn_val M tf bf f]
    have le : p / b.val ≤ t.val / b.val := div_le_div_of_nonneg_right (ht.2 tf) b0.le
    have h1 : (1 - u) * (p / b.val) ≤ M.rn (p / b.val) := by
      rcases normal with h | h
      · rw [h, mul_zero, rn_zero]
      · exact rn_ge_of_normal M (h.trans (mul_le_of_le_one_left pb0 (by norm_num)))
    refine le_trans ?_ (h1.trans (rn_mono M le))
    exact mul_le_of_le_one_left (mul_nonneg q0 pb0) (by linarith)

/-- The rounded `sqrt (2 a + 1)`. -/
lemma norm_spec (M : ArithModel) {a : ℕ} (ha : a ≤ 100) :
    AtLeast (M.sqrt_rn (lit M (2 * (a : ℝ) + 1))) ((1 - u) * Real.sqrt (2 * (a : ℝ) + 1)) := by
  have l2 : lit M (2 * (a : ℝ) + 1) = lit M ((2 * a + 1 : ℕ) : ℝ) := by push_cast; rfl
  have h := lit_nat_small M (k := 2 * a + 1) (by omega)
  have f : (lit M (2 * (a : ℝ) + 1)).IsFin := by rw [l2]; exact h.1
  have v : (lit M (2 * (a : ℝ) + 1)).val = 2 * (a : ℝ) + 1 := by rw [l2, h.2]; push_cast; rfl
  have ar : (a : ℝ) ≤ 100 := by exact_mod_cast ha
  set s := Real.sqrt (2 * (a : ℝ) + 1) with hs
  have s1 : 1 ≤ s := by
    rw [hs, Real.one_le_sqrt]; have := Nat.cast_nonneg (α := ℝ) a; linarith
  have s15 : s ≤ 15 := by rw [hs, Real.sqrt_le_left (by norm_num)]; linarith
  have r := holds.fields.round_ok M (x := s) (by
    rw [abs_of_nonneg (by linarith)]
    refine s15.trans (le_trans ?_ (zpow_le_zpow_right₀ one_le_two (by norm_num : (4 : ℤ) ≤ 1000)))
    norm_num)
  have low : (1 - u) * s ≤ M.rn s :=
    rn_ge_of_normal M (le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)) s1)
  rw [sqrt_rn_finite M f (by rw [v]; positivity), v, ← hs]
  refine atLeast_of_fin r.1 ?_ (by rw [r.2]; exact low)
  rw [r.2]; exact rn_nonneg M (by linarith)

/-- Lines 582-583: the slope of the growth. -/
lemma slope_spec (M : ArithModel) {box : Cells.Box} (sr : Side box.r1 box.r2) (sz : Side box.z1 box.z2)
    (r0 : 0 ≤ box.r1.val) (z0 : 0 ≤ box.z1.val) (r1 : box.r2.val ≤ 10 ^ 12) (z1 : box.z2.val ≤ 10 ^ 12) :
    AtLeast (M.mul_rn (lit M (1 / 10 ^ 14)) (M.add_rn float64One (M.div_rn (M.add_rn box.r2 box.z2)
        (if (M.sub_rn box.z2 box.z1).val < (M.sub_rn box.r2 box.r1).val then M.sub_rn box.z2 box.z1
          else M.sub_rn box.r2 box.r1))))
      ((1 - u) ^ 6 * (1 / 10 ^ 14 * (1 + (box.r2.val + box.z2.val)
        / min (box.r2.val - box.r1.val) (box.z2.val - box.z1.val)))) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have half : 1 / 2 ≤ 1 - u := by linarith
  have big : ∀ x : ℝ, |x| ≤ 10 ^ 30 → |x| ≤ 2 ^ (1000 : ℤ) := fun x hx =>
    hx.trans (le_trans (show (10 : ℝ) ^ 30 ≤ 2 ^ (100 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  set Dr := box.r2.val - box.r1.val with hDr
  set Dz := box.z2.val - box.z1.val with hDz
  have Drlo := sr.lo
  have Dzlo := sz.lo
  rw [← hDr] at Drlo
  rw [← hDz] at Dzlo
  have Drhi : Dr ≤ 10 ^ 12 := hDr ▸ sr.hi
  have Dzhi : Dz ≤ 10 ^ 12 := hDz ▸ sz.hi
  have Dr0 : 0 < Dr := lt_of_lt_of_le (by norm_num) Drlo
  have Dz0 : 0 < Dz := lt_of_lt_of_le (by norm_num) Dzlo
  set m := min Dr Dz with hm
  have m0 : 0 < m := lt_min Dr0 Dz0
  have mlo : 1 / 10 ^ 12 ≤ m := le_min Drlo Dzlo
  have a := holds.fields.sub_ok M sr.b_fin sr.a_fin (big _ (by
    rw [← hDr, abs_of_pos Dr0]; exact Drhi.trans (by norm_num)))
  have b := holds.fields.sub_ok M sz.b_fin sz.a_fin (big _ (by
    rw [← hDz, abs_of_pos Dz0]; exact Dzhi.trans (by norm_num)))
  rw [← hDr, abs_of_pos Dr0] at a
  rw [← hDz, abs_of_pos Dz0] at b
  have al := abs_le.1 a.2
  have bl := abs_le.1 b.2
  set short := (if (M.sub_rn box.z2 box.z1).val < (M.sub_rn box.r2 box.r1).val then M.sub_rn box.z2 box.z1
    else M.sub_rn box.r2 box.r1) with hshort
  have sf : short.IsFin := by
    rw [hshort]; split_ifs
    exacts [b.1, a.1]
  have sv : short.val = min (M.sub_rn box.r2 box.r1).val (M.sub_rn box.z2 box.z1).val := by
    rw [hshort]; split_ifs with c
    · exact (min_eq_right c.le).symm
    · exact (min_eq_left (not_lt.1 c)).symm
  have mDr : m ≤ Dr := min_le_left _ _
  have mDz : m ≤ Dz := min_le_right _ _
  have slo : (1 - u) * m ≤ short.val := by
    rw [sv]
    refine le_min ?_ ?_
    · have h := mul_le_mul_of_nonneg_left mDr q0
      linarith [al.1]
    · have h := mul_le_mul_of_nonneg_left mDz q0
      linarith [bl.1]
  have shi : short.val ≤ (1 + u) * m := by
    rw [sv, hm, mul_min_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ 1 + u)]
    exact min_le_min (by linarith [al.2]) (by linarith [bl.2])
  have um : u * m ≤ 1 / 10 ^ 15 * m := mul_le_mul_of_nonneg_right hu1 m0.le
  have s0 : 0 < short.val := lt_of_lt_of_le (mul_pos one_sub_u_pos m0) slo
  have slow : 1 / 10 ^ 13 ≤ short.val := by
    refine le_trans ?_ slo
    refine le_trans ?_ (mul_le_mul half mlo (by norm_num) q0)
    norm_num
  set R := box.r2.val with hR
  set Z := box.z2.val with hZ
  have RDr : Dr ≤ R := by linarith
  have ZDz : Dz ≤ Z := by linarith
  have RZ0 : 0 < R + Z := by linarith
  have rz := holds.fields.add_ok M sr.b_fin sz.b_fin (big _ (by
    rw [← hR, ← hZ, abs_of_pos RZ0]; exact (add_le_add r1 z1).trans (by norm_num)))
  rw [← hR, ← hZ, abs_of_pos RZ0] at rz
  have rl := abs_le.1 rz.2
  set S := (M.add_rn box.r2 box.z2).val with hS
  have uRZ : u * (R + Z) ≤ 1 / 10 ^ 15 * (R + Z) := mul_le_mul_of_nonneg_right hu1 RZ0.le
  have S0 : 0 < S := by linarith [rl.1]
  have Shi : S ≤ 3 * 10 ^ 12 := by linarith [rl.2]
  set Y := (R + Z) / m with hY
  have Y1 : 1 ≤ Y := by
    rw [hY, one_le_div m0]; linarith
  have quo : (1 - u) ^ 2 * Y ≤ S / short.val := by
    rw [le_div_iff₀ s0]
    have h1 : (1 - u) ^ 2 * Y * short.val ≤ (1 - u) ^ 2 * Y * ((1 + u) * m) :=
      mul_le_mul_of_nonneg_left shi (mul_nonneg (sq_nonneg _) (by linarith))
    have e : (1 - u) ^ 2 * Y * ((1 + u) * m) = ((1 - u) * (1 + u)) * ((1 - u) * (R + Z)) := by
      rw [hY]; field_simp
    have h2 : (1 - u) * (1 + u) ≤ 1 := by
      have e2 : (1 - u) * (1 + u) = 1 - u * u := by ring
      rw [e2]; linarith [mul_nonneg hu hu]
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg q0 RZ0.le)
    have h4 : (1 - u) * (R + Z) ≤ S := by linarith [rl.1]
    linarith
  have qbig : |S / short.val| ≤ 2 ^ (1000 : ℤ) := by
    rw [abs_of_pos (div_pos S0 s0)]
    have h1 : S / short.val ≤ 10 ^ 30 := by
      rw [div_le_iff₀ s0]
      refine Shi.trans (le_trans ?_ (mul_le_mul_of_nonneg_left slow (by norm_num)))
      norm_num
    have := big (S / short.val) (by rwa [abs_of_pos (div_pos S0 s0)])
    rwa [abs_of_pos (div_pos S0 s0)] at this
  have d := holds.fields.div_ok M rz.1 sf s0.ne' (hS ▸ qbig)
  rw [← hS] at d
  have q6 : 1 / 2 ≤ (1 - u) ^ 2 := by
    have := pow_bern 2
    push_cast at this
    linarith
  have qnormal : (2 : ℝ) ^ (-1022 : ℤ) ≤ S / short.val := by
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -1)) (le_trans ?_ quo)
    rw [zpow_neg_one]
    have := mul_le_mul q6 Y1 zero_le_one (sq_nonneg (1 - u))
    linarith
  have qv : (M.div_rn (M.add_rn box.r2 box.z2) short).val = M.rn (S / short.val) :=
    div_rn_val M rz.1 sf d.1
  have ql : AtLeast (M.div_rn (M.add_rn box.r2 box.z2) short) ((1 - u) ^ 3 * Y) := by
    have h : (1 - u) ^ 3 * Y ≤ (M.div_rn (M.add_rn box.r2 box.z2) short).val := by
      rw [qv]
      refine le_trans ?_ (rn_ge_of_normal M qnormal)
      have h1 := mul_le_mul_of_nonneg_left quo q0
      refine le_trans (le_of_eq ?_) h1
      ring
    exact atLeast_of_fin d.1 (le_trans (mul_nonneg (pow_nonneg q0 _) (by linarith)) h) h
  have one : AtLeast float64One 1 := atLeast_of_fin isFin_float64One (by rw [val_float64One]; norm_num)
    (by rw [val_float64One])
  have s1 := atLeast_add M one ql zero_le_one (mul_nonneg (pow_nonneg q0 _) (by linarith))
  have s2 : AtLeast (M.add_rn float64One (M.div_rn (M.add_rn box.r2 box.z2) short)) ((1 - u) ^ 4 * (1 + Y)) := by
    refine s1.mono ?_
    have h1 : (1 - u) ^ 3 ≤ 1 := pow_le_one₀ q0 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add h1 (le_refl ((1 - u) ^ 3 * Y))) q0
    refine le_trans (le_of_eq ?_) h2
    ring
  have c14 := lit_dec M (x := 1 / 10 ^ 14) (ten_pow_ge (by norm_num)) (by norm_num)
  have a14 : AtLeast (lit M (1 / 10 ^ 14)) ((1 - u) * (1 / 10 ^ 14)) :=
    atLeast_of_fin c14.1 (le_trans (mul_nonneg q0 (by norm_num)) c14.2.1) c14.2.1
  have q4 : 1 / 2 ≤ (1 - u) ^ 4 := by
    have := pow_bern 4
    push_cast at this
    linarith
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * (1 / 10 ^ 14) * ((1 - u) ^ 4 * (1 + Y)) := by
    have h1 : 1 / 2 * (1 / 10 ^ 14) * (1 / 2 * 1) ≤ (1 - u) * (1 / 10 ^ 14) * ((1 - u) ^ 4 * (1 + Y)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right half (by norm_num))
        (mul_le_mul q4 (by linarith) zero_le_one (pow_nonneg q0 _)) (by norm_num) (mul_nonneg q0 (by norm_num))
    exact normal_of_le (x := 1 / 2 * (1 / 10 ^ 14) * (1 / 2 * 1)) (tiny_le (n := 100) (by norm_num) (by norm_num)) h1
  refine (atLeast_mul M a14 s2 (mul_nonneg q0 (by norm_num))
    (mul_nonneg (pow_nonneg q0 _) (by linarith)) (Or.inr normal)).mono (le_of_eq ?_)
  ring

/-- One term of the sum over `(a, b)`: line 586, from the sum of the moduli and the slope. -/
lemma term_bound (M : ArithModel) {d : ℕ} {Y : ℝ} (Y0 : 0 ≤ Y) (S γ : Fin (d + 1) → Fin (d + 1) → ℝ)
    (s : Fin (d + 1) → ℝ) (inner : Fin (d + 1) → Fin (d + 1) → Float64Val) (sl : Float64Val)
    (al : ∀ a : Fin (d + 1), a.val ≤ 100) (hs : s = fun a => Real.sqrt (2 * (a.val : ℝ) + 1))
    (hγ : γ = fun a b => 1 / 10 ^ 12 + 1 / 10 ^ 14 * (1 + Y) * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2))
    (S0 : ∀ a b, 0 ≤ S a b) (Sbig : ∀ a b, S a b = 0 ∨ (2 : ℝ) ^ (-900 : ℤ) ≤ S a b)
    (il : ∀ a b, AtLeast (inner a b) ((1 - u) ^ 8 * ((1 - 6 * u) * S a b)))
    (slope : AtLeast sl ((1 - u) ^ 6 * (1 / 10 ^ 14 * (1 + Y)))) (a b : Fin (d + 1)) :
    AtLeast
      (M.mul_rn (M.mul_rn (inner a b) (M.mul_rn (M.sqrt_rn (lit M (2 * (a.val : ℝ) + 1)))
          (M.sqrt_rn (lit M (2 * (b.val : ℝ) + 1)))))
        (M.add_rn (lit M (1 / 10 ^ 12)) (M.mul_rn sl
          (M.add_rn (lit M ((a.val : ℝ) ^ 2)) (lit M ((b.val : ℝ) ^ 2))))))
      ((1 - u) ^ 22 * (1 - 6 * u) * (S a b * (s a * s b) * γ a b)) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have half : 1 / 2 ≤ 1 - u := by linarith
  have q1 : 1 - u ≤ 1 := by linarith
  have pw : ∀ n ≤ 30, 1 / 2 ≤ (1 - u) ^ n := fun n hn => loss_half (by omega)
  have s1 : ∀ a, 1 ≤ s a := fun a => by
    simp only [hs, Real.one_le_sqrt]; have := Nat.cast_nonneg (α := ℝ) a.val; linarith
  have γ0 : ∀ a b, 1 / 10 ^ 12 ≤ γ a b := fun a b => by
    have : 0 ≤ 1 / 10 ^ 14 * (1 + Y) * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
    simp only [hγ]; linarith
  have na : AtLeast (M.sqrt_rn (lit M (2 * (a.val : ℝ) + 1))) ((1 - u) * s a) := by
    rw [hs]; exact norm_spec M (al a)
  have nb : AtLeast (M.sqrt_rn (lit M (2 * (b.val : ℝ) + 1))) ((1 - u) * s b) := by
    rw [hs]; exact norm_spec M (al b)
  have h6 : 0 ≤ 1 - 6 * u := by linarith
  have h6' : 1 / 2 ≤ 1 - 6 * u := by linarith
  have sa0 : 0 ≤ (1 - u) * s a := mul_nonneg q0 (le_trans zero_le_one (s1 a))
  have sb0 : 0 ≤ (1 - u) * s b := mul_nonneg q0 (le_trans zero_le_one (s1 b))
  have ss : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * s a * ((1 - u) * s b) := by
    have h1 : 1 / 2 * 1 * (1 / 2 * 1) ≤ (1 - u) * s a * ((1 - u) * s b) :=
      mul_le_mul (mul_le_mul half (s1 a) zero_le_one q0) (mul_le_mul half (s1 b) zero_le_one q0)
        (by norm_num) sa0
    exact normal_of_le (x := 1 / 2 * 1 * (1 / 2 * 1)) (tiny_le (n := 10) (by norm_num) (by norm_num)) h1
  have outer := atLeast_mul M na nb sa0 sb0 (Or.inr ss)
  have outer' : AtLeast (M.mul_rn (M.sqrt_rn (lit M (2 * (a.val : ℝ) + 1)))
      (M.sqrt_rn (lit M (2 * (b.val : ℝ) + 1)))) ((1 - u) ^ 3 * (s a * s b)) := by
    refine outer.mono (le_of_eq ?_)
    simp only [hs]; ring
  set P := (1 - u) ^ 8 * ((1 - 6 * u) * S a b) with hP
  set R := (1 - u) ^ 3 * (s a * s b) with hR
  have P0 : 0 ≤ P := mul_nonneg (pow_nonneg q0 _) (mul_nonneg h6 (S0 a b))
  have ssab : 1 ≤ s a * s b := by
    have := mul_le_mul (s1 a) (s1 b) zero_le_one (le_trans zero_le_one (s1 a))
    linarith
  have R0 : 0 ≤ R := mul_nonneg (pow_nonneg q0 _) (le_trans zero_le_one ssab)
  have Rh : 1 / 2 ≤ R := by
    have := mul_le_mul (pw 3 (by norm_num)) ssab zero_le_one (pow_nonneg q0 _)
    linarith
  have PR : P * R = 0 ∨ (2 : ℝ) ^ (-960 : ℤ) ≤ P * R := by
    rcases Sbig a b with z | big
    · left; rw [hP, z]; ring
    right
    have h1 : 1 / 2 * (1 / 2 * 2 ^ (-900 : ℤ)) ≤ P :=
      mul_le_mul (pw 8 (by norm_num)) (mul_le_mul h6' big (zpow_nonneg zero_le_two _) h6)
        (mul_nonneg (by norm_num) (zpow_nonneg zero_le_two _)) (pow_nonneg q0 _)
    have h2 := mul_le_mul h1 Rh (by norm_num) P0
    refine le_trans ?_ h2
    have e : (1 : ℝ) / 2 * (1 / 2 * 2 ^ (-900 : ℤ)) * (1 / 2) = 2 ^ (-903 : ℤ) := by
      rw [show (-903 : ℤ) = -900 + -3 by norm_num, zpow_add₀ (two_ne_zero' ℝ)]
      norm_num; ring
    rw [e]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have w1 := atLeast_mul M (il a b) outer' P0 R0
    (PR.imp id fun c => le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -960)) c)
  -- the growth
  have c12 := lit_dec M (x := 1 / 10 ^ 12) (ten_pow_ge (by norm_num)) (by norm_num)
  have a12 : AtLeast (lit M (1 / 10 ^ 12)) ((1 - u) * (1 / 10 ^ 12)) :=
    atLeast_of_fin c12.1 (le_trans (mul_nonneg q0 (by norm_num)) c12.2.1) c12.2.1
  have sqa : ∀ x : Fin (d + 1), AtLeast (lit M ((x.val : ℝ) ^ 2)) ((x.val : ℝ) ^ 2) := by
    intro x
    have h := lit_nat_small M (k := x.val ^ 2) ((Nat.pow_le_pow_left (al x) 2).trans (by norm_num))
    push_cast at h
    exact atLeast_of_fin h.1 (by rw [h.2]; positivity) h.2.symm.le
  have sum := atLeast_add M (sqa a) (sqa b) (sq_nonneg _) (sq_nonneg _)
  set K := (a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2 with hK
  have K0 : 0 ≤ K := by positivity
  set X := 1 / 10 ^ 14 * (1 + Y) with hX
  have X0 : 0 ≤ X := mul_nonneg (by norm_num) (by linarith)
  have slope0 : 0 ≤ (1 - u) ^ 6 * X := mul_nonneg (pow_nonneg q0 _) X0
  have pr0 : 0 ≤ (1 - u) * K := mul_nonneg q0 K0
  have n2 : (1 - u) ^ 6 * X * ((1 - u) * K) = 0 ∨
      (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) ^ 6 * X * ((1 - u) * K) := by
    by_cases k0 : a.val = 0 ∧ b.val = 0
    · left; rw [hK, k0.1, k0.2]; simp
    right
    have K1 : 1 ≤ K := by
      rw [hK]
      rcases Nat.eq_zero_or_pos a.val with e | e
      · have : 1 ≤ b.val := by omega
        have : (1 : ℝ) ≤ (b.val : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast this)
        have := sq_nonneg (a.val : ℝ)
        linarith
      · have : (1 : ℝ) ≤ (a.val : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast e)
        have := sq_nonneg (b.val : ℝ)
        linarith
    have Xlo : 1 / 10 ^ 14 ≤ X := by
      rw [hX]; exact le_mul_of_one_le_right (by norm_num) (by linarith)
    have h1 : 1 / 2 * (1 / 10 ^ 14) * (1 / 2 * 1) ≤ (1 - u) ^ 6 * X * ((1 - u) * K) :=
      mul_le_mul (mul_le_mul (pw 6 (by norm_num)) Xlo (by norm_num) (pow_nonneg q0 _))
        (mul_le_mul half K1 zero_le_one q0) (by norm_num) slope0
    exact normal_of_le (x := 1 / 2 * (1 / 10 ^ 14) * (1 / 2 * 1)) (tiny_le (n := 100) (by norm_num) (by norm_num)) h1
  have pr := atLeast_mul M slope sum slope0 pr0 n2
  have pr' : 0 ≤ (1 - u) * ((1 - u) ^ 6 * X * ((1 - u) * K)) := mul_nonneg q0 (mul_nonneg slope0 pr0)
  have gr := atLeast_add M a12 pr (mul_nonneg q0 (by norm_num)) pr'
  have gr' : AtLeast (M.add_rn (lit M (1 / 10 ^ 12)) (M.mul_rn sl
        (M.add_rn (lit M ((a.val : ℝ) ^ 2)) (lit M ((b.val : ℝ) ^ 2))))) ((1 - u) ^ 9 * γ a b) := by
    refine gr.mono ?_
    have e : γ a b = 1 / 10 ^ 12 + X * K := by simp only [hγ, hX, hK]
    rw [e]
    have h1 : (1 - u) ^ 8 ≤ 1 - u := by
      have := pow_le_pow_of_le_one q0 q1 (show 1 ≤ 8 by norm_num)
      rwa [pow_one] at this
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 / 10 ^ 12 by norm_num)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl ((1 - u) ^ 8 * (X * K)))) q0
    refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_)) <;> ring
  have g0 : 0 ≤ (1 - u) ^ 9 * γ a b := mul_nonneg (pow_nonneg q0 _) (le_trans (by norm_num) (γ0 a b))
  have w1l0 : 0 ≤ (1 - u) * (P * R) := mul_nonneg q0 (mul_nonneg P0 R0)
  have n3 : (1 - u) * (P * R) * ((1 - u) ^ 9 * γ a b) = 0 ∨
      (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * (P * R) * ((1 - u) ^ 9 * γ a b) := by
    rcases PR with z | big
    · left; rw [z]; ring
    right
    have h1 : 1 / 2 * 2 ^ (-960 : ℤ) * (1 / 2 * (1 / 10 ^ 12)) ≤ (1 - u) * (P * R) * ((1 - u) ^ 9 * γ a b) :=
      mul_le_mul (mul_le_mul half big (zpow_nonneg zero_le_two _) q0)
        (mul_le_mul (pw 9 (by norm_num)) (γ0 a b) (by norm_num) (pow_nonneg q0 _)) (by norm_num) w1l0
    refine le_trans ?_ h1
    have h2 : (2 : ℝ) ^ (-50 : ℤ) ≤ 1 / 2 * (1 / 2 * (1 / 10 ^ 12)) := by norm_num
    have h3 := mul_le_mul_of_nonneg_left h2 (zpow_nonneg zero_le_two (-960 : ℤ) : (0 : ℝ) ≤ 2 ^ (-960 : ℤ))
    rw [← zpow_add₀ (two_ne_zero' ℝ)] at h3
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -960 + -50))
      (h3.trans (le_of_eq ?_))
    ring
  have w2 := atLeast_mul M w1 gr' w1l0 g0 n3
  refine w2.mono (le_of_eq ?_)
  simp only [hP, hR]; ring

/-- Line 587: the computed root of the area. -/
lemma area_spec (M : ArithModel) {box : Cells.Box} (sr : Side box.r1 box.r2) (sz : Side box.z1 box.z2)
    {area : Float64Val}
    (harea : area ∈ Lib.rel ((M.mul_rn (M.sub_rn box.r2 box.r1) (M.sub_rn box.z2 box.z1)).IsFin ∧
        0 ≤ (M.mul_rn (M.sub_rn box.r2 box.r1) (M.sub_rn box.z2 box.z1)).val) (8 * u)
      (Real.sqrt (M.mul_rn (M.sub_rn box.r2 box.r1) (M.sub_rn box.z2 box.z1)).val)) :
    area.IsFin ∧ (2 : ℝ) ^ (-60 : ℤ) ≤ area.val ∧ area.val ≤ 2 ^ (60 : ℤ) ∧ 0 < area.val ∧
      area.val ≤ (1 + 11 * u) * Real.sqrt ((box.r2.val - box.r1.val) * (box.z2.val - box.z1.val)) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have pw : ∀ n ≤ 30, 1 / 2 ≤ (1 - u) ^ n := fun n hn => loss_half (by omega)
  set Dr := box.r2.val - box.r1.val with hDr
  set Dz := box.z2.val - box.z1.val with hDz
  have Drlo : 1 / 10 ^ 12 ≤ Dr := hDr ▸ sr.lo
  have Dzlo : 1 / 10 ^ 12 ≤ Dz := hDz ▸ sz.lo
  have Drhi : Dr ≤ 10 ^ 12 := hDr ▸ sr.hi
  have Dzhi : Dz ≤ 10 ^ 12 := hDz ▸ sz.hi
  have Dr0 : 0 < Dr := lt_of_lt_of_le (by norm_num) Drlo
  have Dz0 : 0 < Dz := lt_of_lt_of_le (by norm_num) Dzlo
  -- the root of the area
  have big : ∀ x : ℝ, |x| ≤ 10 ^ 30 → |x| ≤ 2 ^ (1000 : ℤ) := fun x hx =>
    hx.trans (le_trans (show (10 : ℝ) ^ 30 ≤ 2 ^ (100 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  have a := holds.fields.sub_ok M sr.b_fin sr.a_fin (big _ (by
    rw [← hDr, abs_of_pos Dr0]; exact Drhi.trans (by norm_num)))
  have b := holds.fields.sub_ok M sz.b_fin sz.a_fin (big _ (by
    rw [← hDz, abs_of_pos Dz0]; exact Dzhi.trans (by norm_num)))
  rw [← hDr, abs_of_pos Dr0] at a
  rw [← hDz, abs_of_pos Dz0] at b
  have al' := abs_le.1 a.2
  have bl' := abs_le.1 b.2
  set dr := (M.sub_rn box.r2 box.r1).val with hdr
  set dz := (M.sub_rn box.z2 box.z1).val with hdz
  have uDr : u * Dr ≤ 1 / 10 ^ 15 * Dr := mul_le_mul_of_nonneg_right hu1 Dr0.le
  have uDz : u * Dz ≤ 1 / 10 ^ 15 * Dz := mul_le_mul_of_nonneg_right hu1 Dz0.le
  have drlo : (1 - u) * Dr ≤ dr := by linarith [al'.1]
  have dzlo : (1 - u) * Dz ≤ dz := by linarith [bl'.1]
  have drhi : dr ≤ (1 + u) * Dr := by linarith [al'.2]
  have dzhi : dz ≤ (1 + u) * Dz := by linarith [bl'.2]
  have dr0 : 0 ≤ dr := le_trans (mul_nonneg q0 Dr0.le) drlo
  have dz0 : 0 ≤ dz := le_trans (mul_nonneg q0 Dz0.le) dzlo
  set A := Dr * Dz with hA
  have A0 : 0 < A := mul_pos Dr0 Dz0
  have Alo : 1 / 10 ^ 24 ≤ A := le_trans (by norm_num) (mul_le_mul Drlo Dzlo (by norm_num) Dr0.le)
  have Ahi : A ≤ 10 ^ 24 := le_trans (mul_le_mul Drhi Dzhi Dz0.le (by norm_num)) (by norm_num)
  have ddlo : (1 - u) ^ 2 * A ≤ dr * dz := by
    refine le_trans (le_of_eq ?_) (mul_le_mul drlo dzlo (mul_nonneg q0 Dz0.le) dr0)
    rw [hA]; ring
  have ddhi : dr * dz ≤ (1 + u) ^ 2 * A := by
    refine le_trans (mul_le_mul drhi dzhi dz0 (mul_nonneg (by linarith) Dr0.le)) (le_of_eq ?_)
    rw [hA]; ring
  have q2 : 1 / 2 ≤ (1 - u) ^ 2 := pw 2 (by norm_num)
  have ddnormal : (2 : ℝ) ^ (-1022 : ℤ) ≤ dr * dz := by
    have h1 : 1 / 2 * (1 / 10 ^ 24) ≤ dr * dz := le_trans (mul_le_mul q2 Alo (by norm_num) (sq_nonneg _)) ddlo
    exact normal_of_le (x := 1 / 2 * (1 / 10 ^ 24)) (tiny_le (n := 100) (by norm_num) (by norm_num)) h1
  have u2 : (1 + u) ^ 2 ≤ 2 := by
    have h1 : (1 + u) ^ 2 ≤ (1 + 1 / 10 ^ 15) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact h1.trans (by norm_num)
  have ddbig : |dr * dz| ≤ 2 ^ (1000 : ℤ) := by
    refine big _ ?_
    rw [abs_of_nonneg (mul_nonneg dr0 dz0)]
    exact ddhi.trans ((mul_le_mul u2 Ahi A0.le zero_le_two).trans (by norm_num))
  have m := holds.fields.round_ok M ddbig
  have pv : M.mul_rn (M.sub_rn box.r2 box.r1) (M.sub_rn box.z2 box.z1) = roundRNVal M.rn M.rn_mem (dr * dz) :=
    mul_rn_finite M a.1 b.1
  rw [pv] at harea
  set Ah := (roundRNVal M.rn M.rn_mem (dr * dz)).val with hAh
  have Ahv : Ah = M.rn (dr * dz) := m.2
  have Ahlo : (1 - u) ^ 3 * A ≤ Ah := by
    rw [Ahv]
    refine le_trans ?_ (rn_ge_of_normal M ddnormal)
    have h1 := mul_le_mul_of_nonneg_left ddlo q0
    refine le_trans (le_of_eq ?_) h1
    ring
  have Ahhi : Ah ≤ (1 + u) ^ 3 * A := by
    rw [Ahv]
    refine (rn_le_of_normal M ddnormal).trans ?_
    have h1 := mul_le_mul_of_nonneg_left ddhi (show 0 ≤ 1 + u by linarith)
    refine h1.trans (le_of_eq ?_)
    ring
  have Ah0 : 0 < Ah := lt_of_lt_of_le (mul_pos (pow_pos one_sub_u_pos _) A0) Ahlo
  set R := Real.sqrt A with hR
  have R0 : 0 < R := Real.sqrt_pos.2 A0
  have Rlo : 1 / 10 ^ 12 ≤ R := Real.le_sqrt_of_sq_le (le_trans (by norm_num) Alo)
  have Rhi : R ≤ 10 ^ 12 := by rw [hR, Real.sqrt_le_left (by norm_num)]; exact Ahi.trans (by norm_num)
  set W := Real.sqrt Ah with hW
  have W0 : 0 < W := Real.sqrt_pos.2 Ah0
  have Whi : W ≤ (1 + 2 * u) * R := by
    rw [hW, Real.sqrt_le_left (by positivity)]
    have e : ((1 + 2 * u) * R) ^ 2 = (1 + 2 * u) ^ 2 * A := by rw [mul_pow, hR, Real.sq_sqrt A0.le]
    have h1 : (1 + u) ^ 3 ≤ (1 + 2 * u) ^ 2 := by
      have e2 : (1 + 2 * u) ^ 2 - (1 + u) ^ 3 = u * (1 + u - u * u) := by ring
      have h3 : 0 ≤ 1 + u - u * u := by
        have : u * u ≤ 1 * u := mul_le_mul_of_nonneg_right (by linarith) hu
        linarith
      have := mul_nonneg hu h3
      linarith
    rw [e]
    exact Ahhi.trans (mul_le_mul_of_nonneg_right h1 A0.le)
  have Wlo : (1 - 2 * u) * R ≤ W := by
    have h20 : 0 ≤ 1 - 2 * u := by linarith
    refine Real.le_sqrt_of_sq_le ?_
    have e : ((1 - 2 * u) * R) ^ 2 = (1 - 2 * u) ^ 2 * A := by rw [mul_pow, hR, Real.sq_sqrt A0.le]
    have h1 : (1 - 2 * u) ^ 2 ≤ (1 - u) ^ 3 := by
      have e2 : (1 - u) ^ 3 - (1 - 2 * u) ^ 2 = u * (1 - u - u * u) := by ring
      have h3 : 0 ≤ 1 - u - u * u := by
        have : u * u ≤ 1 * u := mul_le_mul_of_nonneg_right (by linarith) hu
        linarith
      have := mul_nonneg hu h3
      linarith
    rw [e]
    exact (mul_le_mul_of_nonneg_right h1 A0.le).trans Ahlo
  have uR : u * R ≤ 1 / 10 ^ 15 * R := mul_le_mul_of_nonneg_right hu1 R0.le
  have Wlo2 : 1 / 10 ^ 13 ≤ W := by linarith
  have Whi2 : W ≤ 2 * 10 ^ 12 := by linarith
  have ar : area.IsFin ∧ |area.val - W| ≤ 8 * u * W := by
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ |W| := by
      rw [abs_of_pos W0]
      exact normal_of_le (x := 1 / 10 ^ 13) (tiny_le (n := 100) (by norm_num) (by norm_num)) Wlo2
    have small : |W| ≤ omegaMax / 2 := by
      rw [abs_of_pos W0, le_div_iff₀ two_pos]
      refine le_trans ?_ holds.fields.big_le
      refine le_trans (le_trans (mul_le_mul_of_nonneg_right Whi2 zero_le_two) ?_)
        (zpow_le_zpow_right₀ one_le_two (by norm_num : (50 : ℤ) ≤ 1000))
      norm_num
    have := harea ⟨m.1, Ah0.le⟩ (Or.inr normal) small
    rwa [abs_of_pos W0] at this
  have rl := abs_le.1 ar.2
  set av := area.val with hav
  have uW : u * W ≤ 1 / 10 ^ 15 * W := mul_le_mul_of_nonneg_right hu1 W0.le
  have av0 : 0 < av := by linarith [rl.1]
  have avhi : av ≤ (1 + 11 * u) * R := by
    have h1 : av ≤ (1 + 8 * u) * W := by linarith [rl.2]
    refine h1.trans ((mul_le_mul_of_nonneg_left Whi (by positivity)).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ R0.le
    have e : (1 + 8 * u) * (1 + 2 * u) = 1 + 10 * u + 16 * (u * u) := by ring
    have : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
    rw [e]; linarith
  have avlo : (2 : ℝ) ^ (-60 : ℤ) ≤ av := by
    refine le_trans (show (2 : ℝ) ^ (-60 : ℤ) ≤ 1 / 10 ^ 14 by norm_num) ?_
    linarith [rl.1]
  have av60 : av ≤ 2 ^ (60 : ℤ) := by
    refine le_trans ?_ (show (10 : ℝ) ^ 14 ≤ 2 ^ (60 : ℤ) by norm_num)
    linarith [rl.2]
  exact ⟨ar.1, avlo, av60, av0, avhi⟩

/-- The part of a modulus that the first bound below keeps: a very small number is left out. -/
noncomputable def kept (p : ComplexF) : ℝ := if (2 : ℝ) ^ (-900 : ℤ) ≤ ‖p.val‖ then ‖p.val‖ else 0

lemma kept_nonneg (p : ComplexF) : 0 ≤ kept p := by
  unfold kept; split_ifs
  · exact norm_nonneg _
  · exact le_rfl

lemma norm_le_kept (p : ComplexF) : ‖p.val‖ ≤ kept p + (2 : ℝ) ^ (-900 : ℤ) := by
  unfold kept; split_ifs with h
  · exact le_add_of_nonneg_right (zpow_nonneg zero_le_two _)
  · rw [zero_add]; exact (not_le.1 h).le

/-- `omega` with the kept parts. -/
noncomputable def omega_kept (box : Cells.Box) {d n : ℕ} (p : Fin n → Fin (d + 1) → Fin (d + 1) → ComplexF)
    (a b : Fin (d + 1)) : ℝ :=
  (∑ c, kept (p c a b)) * (nu box.r1 box.r2 a.val * nu box.z1 box.z2 b.val)

/-- The first statement of `_model_rounding` with the kept parts; the two forms of it follow below. -/
theorem _model_rounding.contract_kept (M : ArithModel) {κ Q : Type} {nc : Q → ℕ} {d : ℕ} (d_le : d ≤ 100)
    (nc_le : ∀ q, nc q ≤ 9) (models : ∀ q, κ → Fin (nc q) → Fin (d + 1) → Fin (d + 1) → ComplexF) (box : Cells.Box)
    (sr : Side box.r1 box.r2) (sz : Side box.z1 box.z2) (r0 : 0 ≤ box.r1.val) (z0 : 0 ≤ box.z1.val)
    (r1 : box.r2.val ≤ 10 ^ 12) (z1 : box.z2.val ≤ 10 ^ 12)
    {out : Q → κ → Float64Val} (call : out ∈ _model_rounding M models box) (q : Q) (h : κ) :
    AtLeast (out q h) ((1 - 2 / 10 ^ 12) * u * ∑ a, ∑ b, omega_kept box (models q h) a b *
      (9007 + 90 * (1 + (box.r2.val + box.z2.val) / min (box.r2.val - box.r1.val) (box.z2.val - box.z1.val))
        * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2))) ∧
    ((out q h).IsFin → ∀ c a b, (models q h c a b).IsFin) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have half : 1 / 2 ≤ 1 - u := by linarith
  have q1 : 1 - u ≤ 1 := by linarith
  rw [_model_rounding_def] at call
  obtain ⟨area, harea, call⟩ := Prog.mem_bind.1 call
  have hq := Prog.mem_each.1 (Prog.mem_each.1 call q) h
  obtain ⟨mo, hmo, hq⟩ := Prog.mem_bind.1 hq
  obtain ⟨inner, hinner, hq⟩ := Prog.mem_bind.1 hq
  obtain ⟨total, htotal, hq⟩ := Prog.mem_bind.1 hq
  have mm : ∀ c a b, mo c a b ∈ Assume.cuda.abs M (models q h c a b) := fun c a b =>
    Prog.mem_each.1 (Prog.mem_each.1 (Prog.mem_each.1 hmo c) a) b
  have mi : ∀ a b, inner a b ∈ Assume.torch.sum M fun c => mo c a b := fun a b =>
    Prog.mem_each.1 (Prog.mem_each.1 hinner a) b
  refine ⟨?_, fun fin c a b => ?_⟩
  swap
  · -- a finite `r` comes from a finite model
    have tf : total.IsFin := by
      rcases hq with e | e
      · rw [e] at fin; exact (mul_rn_isFin_args M fin).1
      · rw [e] at fin; exact div_rn_isFin_left M fin
    have sumfin : ∀ {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val}, r ∈ Assume.torch.sum M x →
        (∀ i, NonNegOrInf (x i)) → r.IsFin → ∀ i, (x i).IsFin :=
      fun hr hx f => ((Assume.torch.sum_lower M hr hx).2 f).1
    have nn_mo : ∀ c a b, NonNegOrInf (mo c a b) := fun c a b => (mm c a b).1
    have nn_in : ∀ a b, NonNegOrInf (inner a b) := fun a b =>
      (Assume.torch.sum_lower M (mi a b) fun c => nn_mo c a b).1
    have al : ∀ a : Fin (d + 1), a.val ≤ 100 := fun a => by have := a.isLt; omega
    have nn_norm : ∀ a : Fin (d + 1), NonNegOrInf (M.sqrt_rn (lit M (2 * (a.val : ℝ) + 1))) :=
      fun a => (norm_spec M (al a)).1
    have nn_slope := (slope_spec M sr sz r0 z0 r1 z1).1
    have nn_sq : ∀ a : Fin (d + 1), NonNegOrInf (lit M ((a.val : ℝ) ^ 2)) := fun a =>
      nonNegOrInf_round M (sq_nonneg _)
    have nn_lit : NonNegOrInf (lit M (1 / 10 ^ 12)) := nonNegOrInf_round M (by norm_num)
    have all := sumfin htotal (fun n => nonNegOrInf_mul_rn M
      (nonNegOrInf_mul_rn M (nn_in _ _) (nonNegOrInf_mul_rn M (nn_norm _) (nn_norm _)))
      (nonNegOrInf_add_rn M nn_lit (nonNegOrInf_mul_rn M nn_slope (nonNegOrInf_add_rn M (nn_sq _) (nn_sq _))))) tf
    have t := all (finProdFinEquiv (a, b))
    simp only [Equiv.symm_apply_apply] at t
    have i := (mul_rn_isFin_args M (mul_rn_isFin_args M t).1).1
    have m := sumfin (mi a b) (fun c => nn_mo c a b) i c
    exact ((mm c a b).2 m).1
  -- the lower bound
  set Dr := box.r2.val - box.r1.val with hDr
  set Dz := box.z2.val - box.z1.val with hDz
  have Drlo : 1 / 10 ^ 12 ≤ Dr := hDr ▸ sr.lo
  have Dzlo : 1 / 10 ^ 12 ≤ Dz := hDz ▸ sz.lo
  have Drhi : Dr ≤ 10 ^ 12 := hDr ▸ sr.hi
  have Dzhi : Dz ≤ 10 ^ 12 := hDz ▸ sz.hi
  have Dr0 : 0 < Dr := lt_of_lt_of_le (by norm_num) Drlo
  have Dz0 : 0 < Dz := lt_of_lt_of_le (by norm_num) Dzlo
  set Y := (box.r2.val + box.z2.val) / min Dr Dz with hY
  have Y0 : 0 ≤ Y := div_nonneg (by linarith) (lt_min Dr0 Dz0).le
  set S : Fin (d + 1) → Fin (d + 1) → ℝ := fun a b => ∑ c, kept (models q h c a b) with hS
  set γ : Fin (d + 1) → Fin (d + 1) → ℝ := fun a b =>
    1 / 10 ^ 12 + 1 / 10 ^ 14 * (1 + Y) * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2) with hγ
  set s : Fin (d + 1) → ℝ := fun a => Real.sqrt (2 * (a.val : ℝ) + 1) with hs
  have al : ∀ a : Fin (d + 1), a.val ≤ 100 := fun a => by have := a.isLt; omega
  have s1 : ∀ a, 1 ≤ s a := fun a => by
    simp only [hs, Real.one_le_sqrt]; have := Nat.cast_nonneg (α := ℝ) a.val; linarith
  have S0 : ∀ a b, 0 ≤ S a b := fun a b => Finset.sum_nonneg fun _ _ => kept_nonneg _
  have Sbig : ∀ a b, S a b = 0 ∨ (2 : ℝ) ^ (-900 : ℤ) ≤ S a b := by
    intro a b
    by_cases z : ∀ c, kept (models q h c a b) = 0
    · left; exact Finset.sum_eq_zero fun c _ => z c
    right
    push Not at z
    obtain ⟨c, hc⟩ := z
    have big : (2 : ℝ) ^ (-900 : ℤ) ≤ kept (models q h c a b) := by
      unfold kept at hc ⊢
      split_ifs at hc ⊢ with hb
      · exact hb
      · exact absurd rfl hc
    exact big.trans (Finset.single_le_sum (f := fun c => kept (models q h c a b)) (fun _ _ => kept_nonneg _)
      (Finset.mem_univ c))
  have γ0 : ∀ a b, 1 / 10 ^ 12 ≤ γ a b := fun a b => by
    have : 0 ≤ 1 / 10 ^ 14 * (1 + Y) * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
    simp only [hγ]; linarith
  -- the modulus and the sum over the components
  have ml : ∀ c a b, AtLeast (mo c a b) ((1 - 6 * u) * kept (models q h c a b)) := by
    intro c a b
    refine ⟨(mm c a b).1, fun f => ?_⟩
    unfold kept
    split_ifs with big
    · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (abs_lower M (mm c a b) f big)
    · rw [mul_zero]; exact (mm c a b).1.2 f
  have il : ∀ a b, AtLeast (inner a b) ((1 - u) ^ 8 * ((1 - 6 * u) * S a b)) := by
    intro a b
    have l := Assume.torch.sum_lower M (mi a b) fun c => (ml c a b).1
    refine ⟨l.1, fun f => ?_⟩
    have t := l.2 f
    have h6 : 0 ≤ 1 - 6 * u := by linarith
    have h1 : (1 - 6 * u) * S a b ≤ ∑ c, (mo c a b).val := by
      simp only [hS, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => (ml c a b).2 (t.1 c)
    have h2 : (1 - u) ^ 8 ≤ (1 - u) ^ (nc q - 1) := pow_le_pow_of_le_one q0 q1 (by have := nc_le q; omega)
    exact (mul_le_mul h2 h1 (mul_nonneg h6 (S0 a b)) (pow_nonneg q0 _)).trans t.2
  have pw : ∀ n ≤ 30, 1 / 2 ≤ (1 - u) ^ n := by
    intro n hn
    have b := pow_bern n
    have nr : (n : ℝ) ≤ 30 := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_right nr hu
    linarith
  -- one term of the sum over `(a, b)`
  have slope := slope_spec M sr sz r0 z0 r1 z1
  rw [← hDr, ← hDz, ← hY] at slope
  have term := term_bound M Y0 S γ s inner _ al hs hγ S0 Sbig il slope
  -- the sum over `(a, b)`
  set T := ∑ a, ∑ b, S a b * (s a * s b) * γ a b with hT
  have T0 : 0 ≤ T := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (S0 a b) (mul_nonneg (le_trans zero_le_one (s1 a)) (le_trans zero_le_one (s1 b))))
      (le_trans (by norm_num) (γ0 a b))
  have Tbig : T = 0 ∨ (2 : ℝ) ^ (-950 : ℤ) ≤ T := by
    by_cases z : ∀ a b, S a b = 0
    · left
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [z a b]; ring
    right
    push Not at z
    obtain ⟨a, b, ne⟩ := z
    have big := (Sbig a b).resolve_left ne
    have one : S a b * (s a * s b) * γ a b ≤ T := by
      have nn : ∀ x y, 0 ≤ S x y * (s x * s y) * γ x y := fun x y =>
        mul_nonneg (mul_nonneg (S0 x y) (mul_nonneg (le_trans zero_le_one (s1 x)) (le_trans zero_le_one (s1 y))))
          (le_trans (by norm_num) (γ0 x y))
      exact (Finset.single_le_sum (f := fun y => S a y * (s a * s y) * γ a y) (fun y _ => nn a y)
        (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun x => ∑ y, S x y * (s x * s y) * γ x y)
        (fun x _ => Finset.sum_nonneg fun y _ => nn x y) (Finset.mem_univ a))
    refine le_trans ?_ one
    have ssab : 1 ≤ s a * s b := by
      have := mul_le_mul (s1 a) (s1 b) zero_le_one (le_trans zero_le_one (s1 a))
      linarith
    have h1 : 2 ^ (-900 : ℤ) * 1 * (1 / 10 ^ 12) ≤ S a b * (s a * s b) * γ a b :=
      mul_le_mul (mul_le_mul big ssab zero_le_one (S0 a b)) (γ0 a b) (by norm_num)
        (mul_nonneg (S0 a b) (le_trans zero_le_one ssab))
    refine le_trans ?_ h1
    have h2 : (2 : ℝ) ^ (-50 : ℤ) ≤ 1 / 10 ^ 12 := by norm_num
    have h3 := mul_le_mul_of_nonneg_left h2 (zpow_nonneg zero_le_two (-900 : ℤ) : (0 : ℝ) ≤ 2 ^ (-900 : ℤ))
    rw [← zpow_add₀ (two_ne_zero' ℝ)] at h3
    rw [mul_one]
    exact h3
  have N : (d + 1) * (d + 1) ≤ 10201 := Nat.mul_le_mul (by omega : d + 1 ≤ 101) (by omega : d + 1 ≤ 101)
  obtain ⟨m0, hm0⟩ : ∃ m : ℕ, m = 10200 := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ n : ℕ, n = m0 + 22 := ⟨_, rfl⟩
  have tl : AtLeast total ((1 - u) ^ n0 * (1 - 6 * u) * T) := by
    have h6 : 0 ≤ 1 - 6 * u := by linarith
    have l := Assume.torch.sum_lower M htotal fun n => (term (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2).1
    refine ⟨l.1, fun f => ?_⟩
    have t := l.2 f
    have h1 : (1 - u) ^ 22 * (1 - 6 * u) * T ≤ ∑ n : Fin ((d + 1) * (d + 1)),
        (1 - u) ^ 22 * (1 - 6 * u) * (S (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2
          * (s (finProdFinEquiv.symm n).1 * s (finProdFinEquiv.symm n).2)
          * γ (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2) := by
      rw [← Finset.mul_sum]
      refine le_of_eq (congrArg _ ?_)
      rw [hT, ← Fintype.sum_prod_type' (f := fun a b => S a b * (s a * s b) * γ a b)]
      exact (Equiv.sum_comp finProdFinEquiv.symm fun x : Fin (d + 1) × Fin (d + 1) =>
        S x.1 x.2 * (s x.1 * s x.2) * γ x.1 x.2).symm
    have h2 := h1.trans (Finset.sum_le_sum fun n _ =>
      (term (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2).2 (t.1 n))
    have h3 : (1 - u) ^ m0 ≤ (1 - u) ^ ((d + 1) * (d + 1) - 1) := pow_le_pow_of_le_one q0 q1 (by omega)
    have h4 := (mul_le_mul h3 h2 (mul_nonneg (mul_nonneg (pow_nonneg q0 _) h6) T0) (pow_nonneg q0 _)).trans t.2
    refine le_trans (le_of_eq ?_) h4
    rw [hn0, pow_add]; ring
  obtain ⟨af, avlo, av60, av0, avhi⟩ := area_spec M sr sz harea
  set av := area.val with hav
  set R := Real.sqrt (Dr * Dz) with hR
  have R0 : 0 < R := Real.sqrt_pos.2 (mul_pos Dr0 Dz0)
  set P := (1 - u) ^ n0 * (1 - 6 * u) * T with hP
  have big_n : 1 / 2 ≤ (1 - u) ^ n0 := loss_half (by omega)
  have Pbig : P = 0 ∨ (2 : ℝ) ^ (-960 : ℤ) ≤ P := by
    rcases Tbig with z | b
    · left; rw [hP, z, mul_zero]
    right
    have h6 : 1 / 2 ≤ 1 - 6 * u := by linarith
    have h1 : 1 / 2 * (1 / 2) * 2 ^ (-950 : ℤ) ≤ P :=
      mul_le_mul (mul_le_mul big_n h6 (by norm_num) (pow_nonneg q0 _)) b (zpow_nonneg zero_le_two _)
        (mul_nonneg (pow_nonneg q0 _) (by linarith))
    refine le_trans ?_ h1
    have h2 : (2 : ℝ) ^ (-10 : ℤ) ≤ 1 / 2 * (1 / 2) := by norm_num
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (zpow_nonneg zero_le_two _))
    rw [← zpow_add₀ (two_ne_zero' ℝ)]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have res := quot_lower M tl af (hav ▸ avlo) (hav ▸ av60) Pbig hq
  rw [← hav] at res
  refine res.mono ?_
  -- the constants
  set Sig := ∑ a, ∑ b, omega_kept box (models q h) a b * (9007 + 90 * (1 + Y) * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2))
    with hSig
  have om : u * Sig ≤ T / R := by
    rw [hSig, hT, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun b _ => ?_
    have ν : nu box.r1 box.r2 a.val * nu box.z1 box.z2 b.val = s a * s b / R := by
      have h1 : (0 : ℝ) ≤ 2 * (a.val : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) ≤ 2 * (b.val : ℝ) + 1 := by positivity
      unfold nu
      rw [← hDr, ← hDz, Real.sqrt_div h1, Real.sqrt_div h2, hR, Real.sqrt_mul Dr0.le]
      simp only [hs]
      rw [div_mul_div_comm]
    have e : omega_kept box (models q h) a b = S a b * (s a * s b) / R := by
      unfold omega_kept
      rw [ν]; simp only [hS]; ring
    rw [e]
    set K := (a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2
    have K0 : 0 ≤ K := by positivity
    have g : u * (9007 + 90 * (1 + Y) * K) ≤ γ a b := by
      have c1 : u * 9007 ≤ 1 / 10 ^ 12 := by unfold u; norm_num
      have c2 : u * 90 ≤ 1 / 10 ^ 14 := by unfold u; norm_num
      have h3 := mul_le_mul_of_nonneg_right c2 (mul_nonneg (show 0 ≤ 1 + Y by linarith) K0)
      have e1 : u * (9007 + 90 * (1 + Y) * K) = u * 9007 + u * 90 * ((1 + Y) * K) := by ring
      have e2 : γ a b = 1 / 10 ^ 12 + 1 / 10 ^ 14 * ((1 + Y) * K) := by
        change 1 / 10 ^ 12 + 1 / 10 ^ 14 * (1 + Y) * K = _; ring
      rw [e1, e2]; linarith
    have w0 : 0 ≤ S a b * (s a * s b) / R :=
      div_nonneg (mul_nonneg (S0 a b) (mul_nonneg (le_trans zero_le_one (s1 a)) (le_trans zero_le_one (s1 b)))) R0.le
    have h4 := mul_le_mul_of_nonneg_left g w0
    refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_))
    · ring
    · ring
  have Sig0 : 0 ≤ u * Sig := by
    refine mul_nonneg hu (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg ?_ ?_)
    · exact mul_nonneg (Finset.sum_nonneg fun _ _ => kept_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · have : 0 ≤ 90 * (1 + Y) * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
      linarith
  set F := (1 - u) * ((1 - u) * ((1 - u) ^ n0 * (1 - 6 * u))) with hF
  have Feq : F = (1 - u) ^ (n0 + 1 + 1) * (1 - 6 * u) := by
    rw [hF, pow_succ, pow_succ]; ring
  have F1 : (1 - 2 / 10 ^ 12) * (1 + 11 * u) ≤ F := by
    rw [Feq]; exact loss_total (by omega)
  have F0 : 0 ≤ F := le_trans (mul_nonneg (by norm_num) (by positivity)) F1
  have goal : (1 - u) * ((1 - u) * (P / av)) = F * T / av := by
    rw [hP, hF]; ring
  rw [goal, le_div_iff₀ av0]
  have h1 : (1 - 2 / 10 ^ 12) * u * Sig * av ≤ (1 - 2 / 10 ^ 12) * (u * Sig) * ((1 + 11 * u) * R) := by
    rw [mul_assoc (1 - 2 / 10 ^ 12 : ℝ) u Sig]
    exact mul_le_mul_of_nonneg_left avhi (mul_nonneg (by norm_num) Sig0)
  have h2 : u * Sig * R ≤ T := (le_div_iff₀ R0).1 om
  refine h1.trans ?_
  have e : (1 - 2 / 10 ^ 12) * (u * Sig) * ((1 + 11 * u) * R)
      = ((1 - 2 / 10 ^ 12) * (1 + 11 * u)) * (u * Sig * R) := by ring
  rw [e]
  exact mul_le_mul F1 h2 (mul_nonneg Sig0 R0.le) F0

/-- `_model_rounding`, lines 578-587, the first statement of the page:
`r ≥ (1 - 2 10^-12) u sum_ab omega_ab (9007 + 90 (1 + Y) (a^2 + b^2))`; and `r` is finite only if the model is.

`not_tiny` is not on the page. The page has here the error of the complex modulus and the range monitor. The shared
model of the modulus (`Assume.cuda.abs`) allows an absolute error `2^-1000`, which is more than
`Audit/Common/Assumptions.md` L1 does, so entries below `2^-900` that are not 0 are excluded here. Nobody supplies this.
`_model_rounding.contract_any` is without it.

`r1`, `z1` are part of the page's "sides in `[10^-12, 10^12]`": the data check `models/exact_checks.py:238-244`
tests every side and every coordinate of a box that is not 0. -/
theorem _model_rounding.contract (M : ArithModel) {κ Q : Type} {nc : Q → ℕ} {d : ℕ} (d_le : d ≤ 100)
    (nc_le : ∀ q, nc q ≤ 9) (models : ∀ q, κ → Fin (nc q) → Fin (d + 1) → Fin (d + 1) → ComplexF) (box : Cells.Box)
    (sr : Side box.r1 box.r2) (sz : Side box.z1 box.z2) (r0 : 0 ≤ box.r1.val) (z0 : 0 ≤ box.z1.val)
    (r1 : box.r2.val ≤ 10 ^ 12) (z1 : box.z2.val ≤ 10 ^ 12)
    {out : Q → κ → Float64Val} (call : out ∈ _model_rounding M models box) (q : Q) (h : κ)
    (not_tiny : ∀ c a b, (models q h c a b).val = 0 ∨ (2 : ℝ) ^ (-900 : ℤ) ≤ ‖(models q h c a b).val‖) :
    AtLeast (out q h) ((1 - 2 / 10 ^ 12) * u * ∑ a, ∑ b, omega box (models q h) a b *
      (9007 + 90 * (1 + (box.r2.val + box.z2.val) / min (box.r2.val - box.r1.val) (box.z2.val - box.z1.val))
        * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2))) ∧
    ((out q h).IsFin → ∀ c a b, (models q h c a b).IsFin) := by
  have e : ∀ a b, omega_kept box (models q h) a b = omega box (models q h) a b := by
    intro a b
    unfold omega_kept omega
    refine congrArg (· * _) (Finset.sum_congr rfl fun c _ => ?_)
    unfold kept
    split_ifs with big
    · rfl
    · rcases not_tiny c a b with z | b'
      · rw [z, norm_zero]
      · exact absurd b' big
  have k := _model_rounding.contract_kept M d_le nc_le models box sr sz r0 z0 r1 z1 call q h
  simp only [e] at k
  exact k

/-- The first statement of the page without `not_tiny`. The very small entries cost less than `10^-200`. -/
theorem _model_rounding.contract_any (M : ArithModel) {κ Q : Type} {nc : Q → ℕ} {d : ℕ} (d_le : d ≤ 100)
    (nc_le : ∀ q, nc q ≤ 9) (models : ∀ q, κ → Fin (nc q) → Fin (d + 1) → Fin (d + 1) → ComplexF) (box : Cells.Box)
    (sr : Side box.r1 box.r2) (sz : Side box.z1 box.z2) (r0 : 0 ≤ box.r1.val) (z0 : 0 ≤ box.z1.val)
    (r1 : box.r2.val ≤ 10 ^ 12) (z1 : box.z2.val ≤ 10 ^ 12)
    {out : Q → κ → Float64Val} (call : out ∈ _model_rounding M models box) (q : Q) (h : κ) :
    AtLeast (out q h) ((1 - 2 / 10 ^ 12) * u * (∑ a, ∑ b, omega box (models q h) a b *
      (9007 + 90 * (1 + (box.r2.val + box.z2.val) / min (box.r2.val - box.r1.val) (box.z2.val - box.z1.val))
        * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2))) - 1 / 10 ^ 200) ∧
    ((out q h).IsFin → ∀ c a b, (models q h c a b).IsFin) := by
  have k := _model_rounding.contract_kept M d_le nc_le models box sr sz r0 z0 r1 z1 call q h
  refine ⟨k.1.mono ?_, k.2⟩
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  set Y := (box.r2.val + box.z2.val) / min (box.r2.val - box.r1.val) (box.z2.val - box.z1.val) with hY
  have Dr0 : 1 / 10 ^ 12 ≤ box.r2.val - box.r1.val := sr.lo
  have Dz0 : 1 / 10 ^ 12 ≤ box.z2.val - box.z1.val := sz.lo
  have m0 : 1 / 10 ^ 12 ≤ min (box.r2.val - box.r1.val) (box.z2.val - box.z1.val) := le_min Dr0 Dz0
  have mpos : 0 < min (box.r2.val - box.r1.val) (box.z2.val - box.z1.val) := lt_of_lt_of_le (by norm_num) m0
  have Y0 : 0 ≤ Y := div_nonneg (by linarith) mpos.le
  have Y1 : Y ≤ 2 * 10 ^ 24 := by
    rw [hY, div_le_iff₀ mpos]
    have := mul_le_mul_of_nonneg_left m0 (show (0 : ℝ) ≤ 2 * 10 ^ 24 by norm_num)
    linarith
  have tiny : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 10 ^ 250 := by
    have e : (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 := by rw [zpow_neg, one_div]; norm_cast
    rw [e]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h4 : (10 : ℝ) ^ 250 ≤ (10 ^ 3) ^ 90 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h5 : ((10 : ℝ) ^ 3) ^ 90 ≤ (2 ^ 10) ^ 90 := pow_le_pow_left₀ (by positivity) (by norm_num) _
    rw [← pow_mul 2] at h5
    exact h4.trans h5
  have nu_le : ∀ (x y : Float64Val) (a : Fin (d + 1)), 1 / 10 ^ 12 ≤ y.val - x.val →
      nu x y a.val ≤ Real.sqrt (201 * 10 ^ 12) := by
    intro x y a D
    have a1 : (a.val : ℝ) ≤ 100 := by
      have := a.isLt
      exact_mod_cast (show a.val ≤ 100 by omega)
    have Dp : 0 < y.val - x.val := lt_of_lt_of_le (by norm_num) D
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ Dp]
    have := mul_le_mul_of_nonneg_left D (show (0 : ℝ) ≤ 201 * 10 ^ 12 by norm_num)
    linarith
  have om : ∀ a b : Fin (d + 1), omega box (models q h) a b
      ≤ omega_kept box (models q h) a b + 9 * (2 : ℝ) ^ (-900 : ℤ) * (201 * 10 ^ 12) := by
    intro a b
    have t0 : (0 : ℝ) ≤ 2 ^ (-900 : ℤ) := zpow_nonneg zero_le_two _
    have va : 0 ≤ nu box.r1 box.r2 a.val := Real.sqrt_nonneg _
    have vb : 0 ≤ nu box.z1 box.z2 b.val := Real.sqrt_nonneg _
    have nn : nu box.r1 box.r2 a.val * nu box.z1 box.z2 b.val ≤ 201 * 10 ^ 12 := by
      refine (mul_le_mul (nu_le _ _ a Dr0) (nu_le _ _ b Dz0) vb (Real.sqrt_nonneg _)).trans ?_
      rw [Real.mul_self_sqrt (by norm_num)]
    have sum : ∑ c, ‖(models q h c a b).val‖ ≤ ∑ c, kept (models q h c a b) + 9 * (2 : ℝ) ^ (-900 : ℤ) := by
      refine (Finset.sum_le_sum fun c _ => norm_le_kept (models q h c a b)).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast nc_le q) t0)
    unfold omega omega_kept
    refine (mul_le_mul_of_nonneg_right sum (mul_nonneg va vb)).trans ?_
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left nn (mul_nonneg (by norm_num) t0))
  have each : ∀ a b : Fin (d + 1),
      (1 - 2 / 10 ^ 12) * u * (omega box (models q h) a b * (9007 + 90 * (1 + Y) * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)))
      ≤ (1 - 2 / 10 ^ 12) * u * (omega_kept box (models q h) a b
          * (9007 + 90 * (1 + Y) * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2))) + 1 / 10 ^ 210 := by
    intro a b
    set f := 9007 + 90 * (1 + Y) * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2) with hf
    have al : (a.val : ℝ) ≤ 100 := by
      have := a.isLt
      exact_mod_cast (show a.val ≤ 100 by omega)
    have bl : (b.val : ℝ) ≤ 100 := by
      have := b.isLt
      exact_mod_cast (show b.val ≤ 100 by omega)
    have K1 : (a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2 ≤ 20000 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) al 2
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) bl 2
      linarith
    have f0 : 0 ≤ f := by
      have : 0 ≤ 90 * (1 + Y) * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
      linarith
    have f1 : f ≤ 4 * 10 ^ 30 := by
      have h1 : 90 * (1 + Y) * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2) ≤ 90 * (1 + 2 * 10 ^ 24) * 20000 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) K1 (by positivity) (by norm_num)
      rw [hf]; linarith
    set e := 9 * (2 : ℝ) ^ (-900 : ℤ) * (201 * 10 ^ 12) with he
    have e0 : 0 ≤ e := mul_nonneg (mul_nonneg (by norm_num) (zpow_nonneg zero_le_two _)) (by norm_num)
    have e1 : e ≤ 9 * (1 / 10 ^ 250) * (201 * 10 ^ 12) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tiny (by norm_num)) (by norm_num)
    have c0 : 0 ≤ (1 - 2 / 10 ^ 12) * u := mul_nonneg (by norm_num) hu
    have c1 : (1 - 2 / 10 ^ 12) * u ≤ 1 / 10 ^ 15 :=
      (mul_le_of_le_one_left hu (by norm_num)).trans hu1
    have step := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (om a b) f0) c0
    refine step.trans ?_
    rw [add_mul, mul_add]
    refine add_le_add le_rfl ?_
    refine (mul_le_mul c1 (mul_le_mul e1 f1 f0 (by norm_num)) (mul_nonneg e0 f0) (by norm_num)).trans ?_
    norm_num
  have all : (1 - 2 / 10 ^ 12) * u * (∑ a, ∑ b, omega box (models q h) a b
        * (9007 + 90 * (1 + Y) * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)))
      ≤ (1 - 2 / 10 ^ 12) * u * (∑ a, ∑ b, omega_kept box (models q h) a b
        * (9007 + 90 * (1 + Y) * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)))
        + ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * (1 / 10 ^ 210)) := by
    simp only [Finset.mul_sum]
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => each a b).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have dn : ((d + 1 : ℕ) : ℝ) ≤ 101 := by exact_mod_cast (show d + 1 ≤ 101 by omega)
  have small : ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * (1 / 10 ^ 210)) ≤ 1 / 10 ^ 200 := by
    refine (mul_le_mul dn (mul_le_mul_of_nonneg_right dn (by positivity)) (by positivity) (by norm_num)).trans ?_
    norm_num
  linarith

/-! ### The assumptions of the last three contracts can all hold -/

lemma unit_side : Side float64Zero float64One := by
  have z : float64Zero.val = 0 := rfl
  exact ⟨isFin_float64Zero, isFin_float64One, by rw [val_float64One, z]; norm_num,
    by rw [val_float64One, z]; norm_num⟩

lemma unit_local : |local_y float64Zero float64One float64Zero.val| ≤ 1 + 1 / 10 ^ 12 := by
  have z : float64Zero.val = 0 := rfl
  unfold local_y
  rw [val_float64One, z]
  norm_num

/-- The model at two near points: the sum over the components of the change. -/
lemma poly_shift (box : Cells.Box) (sr : Side box.r1 box.r2) (sz : Side box.z1 box.z2) {d n : ℕ} (d_le : d ≤ 100)
    (p : Fin n → Fin (d + 1) → Fin (d + 1) → ComplexF) {x y x' y' C Δ : ℝ} (C0 : 0 ≤ C) (Δ0 : 0 ≤ Δ)
    (hx : |local_y box.r1 box.r2 x| ≤ 1 + 2001 / 10 ^ 8) (hx' : |local_y box.r1 box.r2 x'| ≤ 1 + 2001 / 10 ^ 8)
    (hy : |local_y box.z1 box.z2 y| ≤ 1 + 2001 / 10 ^ 8) (hy' : |local_y box.z1 box.z2 y'| ≤ 1 + 2001 / 10 ^ 8)
    (Px : ∀ a ≤ 100, |Cells.legendre a (local_y box.r1 box.r2 x')| ≤ C)
    (Py : ∀ a ≤ 100, |Cells.legendre a (local_y box.z1 box.z2 y)| ≤ C)
    (Δr : |local_y box.r1 box.r2 x - local_y box.r1 box.r2 x'| ≤ Δ)
    (Δz : |local_y box.z1 box.z2 y - local_y box.z1 box.z2 y'| ≤ Δ) :
    ∑ c, ‖model_poly box (p c) x y - model_poly box (p c) x' y'‖ ≤
      ∑ a, ∑ b, omega box p a b * (C * (1208 / 1000) * Δ * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)) := by
  have Dr : box.r2.val - box.r1.val ≠ 0 := by
    have := sr.lo; intro h; rw [h] at this; norm_num at this
  have Dz : box.z2.val - box.z1.val ≠ 0 := by
    have := sz.lo; intro h; rw [h] at this; norm_num at this
  set β : Fin (d + 1) → Fin (d + 1) → ℝ := fun a b => nu box.r1 box.r2 a.val * nu box.z1 box.z2 b.val *
    (C * (1208 / 1000) * Δ * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)) with hβ
  have one : ∀ a b : Fin (d + 1),
      |Cells.onBasis box.r1.val box.r2.val a.val x * Cells.onBasis box.z1.val box.z2.val b.val y
        - Cells.onBasis box.r1.val box.r2.val a.val x' * Cells.onBasis box.z1.val box.z2.val b.val y'| ≤ β a b := by
    intro a b
    have al : a.val ≤ 100 := by have := a.isLt; omega
    have bl : b.val ≤ 100 := by have := b.isLt; omega
    have va : 0 ≤ nu box.r1 box.r2 a.val := Real.sqrt_nonneg _
    have vb : 0 ≤ nu box.z1 box.z2 b.val := Real.sqrt_nonneg _
    rw [onBasis_eq _ _ _ _ Dr, onBasis_eq _ _ _ _ Dr, onBasis_eq _ _ _ _ Dz, onBasis_eq _ _ _ _ Dz]
    have La := (legendre_lipschitz hx hx' al).trans (mul_le_mul_of_nonneg_left Δr
      (show 0 ≤ 1208 / 1000 * (a.val : ℝ) ^ 2 by positivity))
    have Lb := (legendre_lipschitz hy hy' bl).trans (mul_le_mul_of_nonneg_left Δz
      (show 0 ≤ 1208 / 1000 * (b.val : ℝ) ^ 2 by positivity))
    set A := Cells.legendre a.val (local_y box.r1 box.r2 x) with hA
    set A' := Cells.legendre a.val (local_y box.r1 box.r2 x') with hA'
    set B := Cells.legendre b.val (local_y box.z1 box.z2 y) with hB
    set B' := Cells.legendre b.val (local_y box.z1 box.z2 y') with hB'
    have e : nu box.r1 box.r2 a.val * A * (nu box.z1 box.z2 b.val * B)
        - nu box.r1 box.r2 a.val * A' * (nu box.z1 box.z2 b.val * B')
        = nu box.r1 box.r2 a.val * nu box.z1 box.z2 b.val * ((A - A') * B + A' * (B - B')) := by ring
    rw [e, abs_mul, abs_of_nonneg (mul_nonneg va vb), hβ]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg va vb)
    have h1 : |(A - A') * B| ≤ 1208 / 1000 * (a.val : ℝ) ^ 2 * Δ * C := by
      rw [abs_mul]; exact mul_le_mul La (Py _ bl) (abs_nonneg _) (by positivity)
    have h2 : |A' * (B - B')| ≤ C * (1208 / 1000 * (b.val : ℝ) ^ 2 * Δ) := by
      rw [abs_mul]; exact mul_le_mul (Px _ al) Lb (abs_nonneg _) C0
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    ring
  have comp : ∀ c, ‖model_poly box (p c) x y - model_poly box (p c) x' y'‖
      ≤ ∑ a, ∑ b, ‖(p c a b).val‖ * β a b := by
    intro c
    have e : model_poly box (p c) x y - model_poly box (p c) x' y' = ∑ a, ∑ b, (p c a b).val *
        ((Cells.onBasis box.r1.val box.r2.val a.val x * Cells.onBasis box.z1.val box.z2.val b.val y
          - Cells.onBasis box.r1.val box.r2.val a.val x' * Cells.onBasis box.z1.val box.z2.val b.val y' : ℝ) : ℂ) := by
      unfold model_poly
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast; ring
    rw [e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (one a b) (norm_nonneg _)
  refine (Finset.sum_le_sum fun c _ => comp c).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul]
  simp only [omega, hβ]; ring

/-- `_model_rounding`, lines 578-587 with line 646, the further statements of the page: the bound for `|V + p|` at
the real point for which the node stands. Kinds 0 and 1, then kind 2 (`Y = 2`).

`r` must be finite; then the model is finite too. `r1`, `z1` as in `_model_rounding.contract`; `not_tiny` is not
needed here. -/
theorem _model_rounding.contract_sum (M : ArithModel) {κ Q : Type} {nc : Q → ℕ} {d : ℕ} (d_le : d ≤ 100)
    (nc_le : ∀ q, nc q ≤ 9) (models : ∀ q, κ → Fin (nc q) → Fin (d + 1) → Fin (d + 1) → ComplexF) (box : Cells.Box)
    (sr : Side box.r1 box.r2) (sz : Side box.z1 box.z2) (r0 : 0 ≤ box.r1.val) (z0 : 0 ≤ box.z1.val)
    (r1 : box.r2.val ≤ 10 ^ 12) (z1 : box.z2.val ≤ 10 ^ 12) {ι : Type} (rho z : ι → Float64Val)
    {out : Q → κ → Float64Val} (call : out ∈ _model_rounding M models box)
    {V : ∀ q, ι → κ → Fin (nc q) → ComplexF} (callV : V ∈ _model_values M box d rho z models)
    (q : Q) (p : ι) (h : κ)
    (rfin : (out q h).IsFin) (pf : (rho p).IsFin) (zf : (z p).IsFin) (Vf : ∀ c, (V q p h c).IsFin) (ρ ζ : ℝ) :
    (|(rho p).val - ρ| ≤ 21 * u * ρ → |(z p).val - ζ| ≤ 21 * u * ζ →
      |local_y box.r1 box.r2 ρ| ≤ 1 + 1 / 10 ^ 5 → |local_y box.r1 box.r2 (rho p).val| ≤ 1 + 1 / 10 ^ 5 →
      |local_y box.z1 box.z2 ζ| ≤ 1 + 1 / 10 ^ 5 → |local_y box.z1 box.z2 (z p).val| ≤ 1 + 1 / 10 ^ 5 →
      ∑ c, ‖(V q p h c).val + model_poly box (models q h c) ρ ζ‖ ≤ 2 * (out q h).val + 1 / 10 ^ 140) ∧
    ((box.r2.val + box.z2.val) / min (box.r2.val - box.r1.val) (box.z2.val - box.z1.val) = 2 →
      |(rho p).val - ρ| ≤ 24 * u * box.r2.val → |(z p).val - ζ| ≤ 24 * u * box.r2.val →
      |local_y box.r1 box.r2 ρ| ≤ 1 + 1 / 10 ^ 12 → |local_y box.r1 box.r2 (rho p).val| ≤ 1 + 1 / 10 ^ 12 →
      |local_y box.z1 box.z2 ζ| ≤ 1 + 1 / 10 ^ 12 → |local_y box.z1 box.z2 (z p).val| ≤ 1 + 1 / 10 ^ 12 →
      ∑ c, ‖(V q p h c).val + model_poly box (models q h c) ρ ζ‖ ≤
        2 * (out q h).val - 7700 * u * (∑ a, ∑ b, omega box (models q h) a b) + 1 / 10 ^ 140) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have low := ((_model_rounding.contract_any M d_le nc_le models box sr sz r0 z0 r1 z1 call q h).1).2 rfin
  have val := _model_values.contract M box d_le nc_le rho z sr sz models callV q p h pf zf Vf
  set Dr := box.r2.val - box.r1.val with hDr
  set Dz := box.z2.val - box.z1.val with hDz
  have Dr0 : 0 < Dr := lt_of_lt_of_le (by norm_num) (hDr ▸ sr.lo)
  have Dz0 : 0 < Dz := lt_of_lt_of_le (by norm_num) (hDz ▸ sz.lo)
  set m := min Dr Dz with hm
  have m0 : 0 < m := lt_min Dr0 Dz0
  set Y := (box.r2.val + box.z2.val) / m with hY
  set ω := omega box (models q h) with hω
  have om : ∀ a b, 0 ≤ ω a b := fun a b =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have bound : ∀ (y e b C : ℝ), 0 ≤ e → |y| ≤ 1 + e → 0 ≤ b → 2 * e * (100 : ℝ) ^ 2 ≤ b ^ 2 → b ≤ 1 →
      1 + b ^ 2 / 2 + b ^ 4 / 24 + b ^ 6 / 600 ≤ C → ∀ a ≤ 100, |Cells.legendre a y| ≤ C := by
    intro y e b C e0 ye b0 hb b1 hC a ha
    exact (holds.fields.abs_legendre_le y a).trans
      ((holds.fields.TA_le_of (K := 100) e0 ye ha b0 (by exact_mod_cast hb) b1).trans hC)
  -- the change of the local coordinate
  have coord : ∀ (a b : Float64Val) (x x' : ℝ), 0 < b.val - a.val →
      |local_y a b x - local_y a b x'| = 2 * |x' - x| / (b.val - a.val) := by
    intro a b x x' D0
    have e : local_y a b x - local_y a b x' = -(2 * (x' - x) / (b.val - a.val)) := by
      unfold local_y; ring
    rw [e, abs_neg, abs_div, abs_mul, abs_two, abs_of_pos D0]
  -- the two sums over `(a, b)`
  have close : ∀ (K A B E F : ℝ) (G : ℝ), (∀ s : ℝ, 0 ≤ s → K * (A + B * s) + E * s ≤ 2 * G * (9007 + 90 * (1 + Y) * s) - F) →
      K * u * (∑ a, ∑ b, ω a b * (A + B * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)))
        + ∑ a, ∑ b, ω a b * (E * u * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2))
      ≤ 2 * (G * u * ∑ a, ∑ b, ω a b * (9007 + 90 * (1 + Y) * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)))
        - F * u * ∑ a, ∑ b, ω a b := by
    intro K A B E F G key
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have s0 : 0 ≤ (a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left (key _ s0) (mul_nonneg (om a b) hu)
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_)) <;> ring
  have split : ∀ x y : ℝ, ∑ c, ‖(V q p h c).val + model_poly box (models q h c) ρ ζ‖ ≤
      ∑ c, ‖(V q p h c).val + model_poly box (models q h c) x y‖
        + ∑ c, ‖model_poly box (models q h c) ρ ζ - model_poly box (models q h c) x y‖ := by
    intro x y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le _ _)
    ring
  constructor
  · intro nr nz yr yr' yz yz'
    have wide : ∀ t : ℝ, t ≤ 1 + 1 / 10 ^ 5 → t ≤ 1 + 2001 / 10 ^ 8 := fun t ht => ht.trans (by norm_num)
    -- `Y` is above each coordinate over its side
    have zm : m ≤ box.z2.val := (min_le_right _ _).trans (by linarith)
    have rm : m ≤ box.r2.val := (min_le_left _ _).trans (by linarith)
    have Yr : box.r2.val / Dr + 1 ≤ Y := by
      have h1 : box.r2.val / Dr ≤ box.r2.val / m :=
        div_le_div_of_nonneg_left (by linarith) m0 (min_le_left _ _)
      have h2 : 1 ≤ box.z2.val / m := (one_le_div m0).2 zm
      rw [hY, add_div]; linarith
    have Yz : box.z2.val / Dz + 1 ≤ Y := by
      have h1 : box.z2.val / Dz ≤ box.z2.val / m :=
        div_le_div_of_nonneg_left (by linarith) m0 (min_le_right _ _)
      have h2 : 1 ≤ box.r2.val / m := (one_le_div m0).2 rm
      rw [hY, add_div]; linarith
    have Y0 : 0 ≤ Y := le_trans (add_nonneg (div_nonneg (by linarith) Dr0.le) zero_le_one) Yr
    have move : ∀ (a b : Float64Val) (x x' : ℝ), 0 < b.val - a.val → 0 ≤ b.val →
        b.val / (b.val - a.val) + 1 ≤ Y → |x' - x| ≤ 21 * u * x → |local_y a b x| ≤ 1 + 1 / 10 ^ 5 →
        |local_y a b x - local_y a b x'| ≤ 42 * u * Y := by
      intro a b x x' D0 b0 hY' hx hy
      set D := b.val - a.val with hD
      have xD : x ≤ Y * D := by
        have h1 := (abs_le.1 hy).2
        unfold local_y at h1
        rw [← hD] at h1
        have h2 : 2 * (x - a.val) / D ≤ 2 + 1 / 10 ^ 5 := by linarith
        rw [div_le_iff₀ D0] at h2
        have h3 := mul_le_mul_of_nonneg_right hY' D0.le
        rw [add_mul, div_mul_cancel₀ _ D0.ne', one_mul] at h3
        linarith
      rw [coord a b x x' (hD ▸ D0), ← hD, div_le_iff₀ D0]
      have h4 := mul_le_mul_of_nonneg_left xD (show 0 ≤ 42 * u by positivity)
      linarith
    have dr := move box.r1 box.r2 ρ (rho p).val (hDr ▸ Dr0) (by linarith) (hDr ▸ Yr) nr yr
    have dz := move box.z1 box.z2 ζ (z p).val (hDz ▸ Dz0) (by linarith) (hDz ▸ Yz) nz yz
    have shift := poly_shift box sr sz d_le (models q h) (x := ρ) (y := ζ) (x' := (rho p).val) (y' := (z p).val)
      (C := 1102 / 1000) (Δ := 42 * u * Y) (by norm_num) (mul_nonneg (by positivity) Y0)
      (wide _ yr) (wide _ yr') (wide _ yz) (wide _ yz')
      (bound _ (1 / 10 ^ 5) (4473 / 10000) _ (by norm_num) yr' (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      (bound _ (1 / 10 ^ 5) (4473 / 10000) _ (by norm_num) yz (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) dr dz
    have v := val.1 yr' yz'
    have sh : ∑ c, ‖model_poly box (models q h c) ρ ζ - model_poly box (models q h c) (rho p).val (z p).val‖
        ≤ ∑ a, ∑ b, ω a b * (1102 / 1000 * (1208 / 1000) * 42 * Y * u * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)) := by
      refine shift.trans (le_of_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_))
      rw [← hω]; ring
    have c := close ((1102 / 1000) ^ 2) 10235 (155 / 10) (1102 / 1000 * (1208 / 1000) * 42 * Y) 0 (1 - 2 / 10 ^ 12)
      (fun s s0 => by
        have h1 := mul_nonneg Y0 s0
        nlinarith only [s0, h1])
    rw [zero_mul, zero_mul, sub_zero] at c
    have s := split (rho p).val (z p).val
    linarith
  · intro Y2 nr nz yr yr' yz yz'
    have wide : ∀ t : ℝ, t ≤ 1 + 1 / 10 ^ 12 → t ≤ 1 + 2001 / 10 ^ 8 := fun t ht => ht.trans (by norm_num)
    have both : box.r2.val = Dr ∧ box.r2.val = Dz := by
      have e : box.r2.val + box.z2.val = 2 * m := (div_eq_iff m0.ne').1 Y2
      have m1 : m ≤ Dr := min_le_left _ _
      have m2 : m ≤ Dz := min_le_right _ _
      constructor <;> linarith
    have move : ∀ (a b : Float64Val) (x x' : ℝ), b.val - a.val = box.r2.val → |x' - x| ≤ 24 * u * box.r2.val →
        |local_y a b x - local_y a b x'| ≤ 48 * u := by
      intro a b x x' hD hx
      have D0 : 0 < b.val - a.val := by rw [hD, both.1]; exact Dr0
      rw [coord a b x x' D0, div_le_iff₀ D0, hD]
      linarith
    have dr := move box.r1 box.r2 ρ (rho p).val (by rw [← hDr]; exact both.1.symm) nr
    have dz := move box.z1 box.z2 ζ (z p).val (by rw [← hDz]; exact both.2.symm) nz
    have shift := poly_shift box sr sz d_le (models q h) (x := ρ) (y := ζ) (x' := (rho p).val) (y' := (z p).val)
      (C := 1 + 2 / 10 ^ 8) (Δ := 48 * u) (by norm_num) (by positivity)
      (wide _ yr) (wide _ yr') (wide _ yz) (wide _ yz')
      (bound _ (1 / 10 ^ 12) (15 / 10 ^ 5) _ (by norm_num) yr' (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))
      (bound _ (1 / 10 ^ 12) (15 / 10 ^ 5) _ (by norm_num) yz (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) dr dz
    have v := val.2 yr' yz'
    have sh : ∑ c, ‖model_poly box (models q h c) ρ ζ - model_poly box (models q h c) (rho p).val (z p).val‖
        ≤ ∑ a, ∑ b, ω a b * ((1 + 2 / 10 ^ 8) * (1208 / 1000) * 48 * u * ((a.val : ℝ) ^ 2 + (b.val : ℝ) ^ 2)) := by
      refine shift.trans (le_of_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_))
      rw [← hω]; ring
    have c := close (10001 / 10000) 10235 17 ((1 + 2 / 10 ^ 8) * (1208 / 1000) * 48) 7700 (1 - 2 / 10 ^ 12)
      (fun s s0 => by
        rw [Y2]
        linarith)
    have s := split (rho p).val (z p).val
    linarith

/-- The assumptions of `_model_rounding.contract_sum` can all hold: a model of zeros on `[0, 1]^2`, one node. -/
example (M : ArithModel) : ∃ (box : Cells.Box) (out : Unit → Fin 1 → Float64Val),
    out ∈ _model_rounding M (κ := Fin 1) (nc := fun _ : Unit => 1) (d := 0)
        (fun _ _ _ _ _ => (float64Zero, float64Zero)) box ∧ (out () 0).IsFin ∧
      (box.r2.val + box.z2.val) / min (box.r2.val - box.r1.val) (box.z2.val - box.z1.val) = 2 ∧
      |float64Zero.val - (0 : ℝ)| ≤ 21 * u * 0 := by
  have z : float64Zero.val = 0 := rfl
  set box : Cells.Box := ⟨float64Zero, float64One, float64Zero, float64One⟩ with hbox
  have big : ∀ x : ℝ, |x| ≤ 100 → |x| ≤ 2 ^ (1000 : ℤ) := fun x hx =>
    hx.trans (le_trans (show (100 : ℝ) ≤ 2 ^ (10 : ℤ) by norm_num)
      (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  -- the modulus and the sums of zeros
  have abs0 : float64Zero ∈ Assume.cuda.abs M (float64Zero, float64Zero) := by
    have v0 : ComplexF.val (float64Zero, float64Zero) = 0 := rfl
    refine ⟨nonNegOrInf_zero, fun _ => ⟨⟨isFin_float64Zero, isFin_float64Zero⟩, ?_⟩⟩
    rw [v0, norm_zero, rn_zero, z, sub_zero, abs_zero, mul_zero, zero_add]
    exact zpow_nonneg zero_le_two _
  have one : ∀ x : Fin 1 → Float64Val, x 0 ∈ Assume.torch.sum M x := fun x =>
    Or.inl ⟨.leaf (x 0), List.Perm.refl _, rfl⟩
  -- the root of the area
  obtain ⟨area, harea⟩ := Lib.exists_rel (ok := (M.mul_rn (M.sub_rn box.r2 box.r1) (M.sub_rn box.z2 box.z1)).IsFin ∧
      0 ≤ (M.mul_rn (M.sub_rn box.r2 box.r1) (M.sub_rn box.z2 box.z1)).val) (e := 8 * u)
    (y := Real.sqrt (M.mul_rn (M.sub_rn box.r2 box.r1) (M.sub_rn box.z2 box.z1)).val) u_le_eight
  obtain ⟨af, _, _, av0, _⟩ := area_spec M (box := box) unit_side unit_side harea
  -- the finite numbers of the sum
  have fin : ∀ x y : Float64Val, x.IsFin → y.IsFin → |x.val| ≤ 10 → |y.val| ≤ 10 →
      (M.mul_rn x y).IsFin ∧ (M.add_rn x y).IsFin := by
    intro x y xf yf xs ys
    refine ⟨(holds.fields.mul_ok M xf yf (big _ ?_)).1, (holds.fields.add_ok M xf yf (big _ ?_)).1⟩
    · rw [abs_mul]; exact (mul_le_mul xs ys (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · exact (abs_add_le _ _).trans (by linarith)
  have nrm : (M.sqrt_rn (lit M (2 * (((0 : Fin 1).val : ℕ) : ℝ) + 1))).IsFin := by
    have := (root_degree M (k := 0) (by norm_num)).1
    simpa using this
  set N := M.sqrt_rn (lit M (2 * (((0 : Fin 1).val : ℕ) : ℝ) + 1)) with hN
  have lit0 : lit M ((((0 : Fin 1).val : ℕ) : ℝ) ^ 2) = lit M ((0 : ℕ) : ℝ) := by simp
  have sq0 := lit_nat_small M (k := 0) (by norm_num)
  set sl := M.mul_rn (lit M (1 / 10 ^ 14)) (M.add_rn float64One (M.div_rn (M.add_rn box.r2 box.z2)
    (if (M.sub_rn box.z2 box.z1).val < (M.sub_rn box.r2 box.r1).val then M.sub_rn box.z2 box.z1
      else M.sub_rn box.r2 box.r1))) with hsl
  set g := M.add_rn (lit M (1 / 10 ^ 12)) (M.mul_rn sl (M.add_rn (lit M ((((0 : Fin 1).val : ℕ) : ℝ) ^ 2))
    (lit M ((((0 : Fin 1).val : ℕ) : ℝ) ^ 2)))) with hg
  set t := M.mul_rn (M.mul_rn float64Zero (M.mul_rn N N)) g with ht
  have small : ∀ (x : Float64Val) (v e : ℝ), |x.val - v| ≤ e → |v| + e ≤ 10 → |x.val| ≤ 10 := by
    intro x v e h1 h2
    have := abs_sub_abs_le_abs_sub x.val v
    linarith
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have hu := u_nonneg
  -- the slope is finite
  have o := val_float64One
  have dr := holds.fields.sub_ok M isFin_float64One isFin_float64Zero (big _ (by rw [o, z]; norm_num))
  rw [o, z, sub_zero, abs_one, mul_one] at dr
  set D := M.sub_rn float64One float64Zero with hD
  have Dl := abs_le.1 dr.2
  have S := holds.fields.add_ok M isFin_float64One isFin_float64One (big _ (by rw [o]; norm_num))
  rw [o, show |(1 : ℝ) + 1| = 2 by norm_num] at S
  have Sl := abs_le.1 S.2
  have Q : |(M.add_rn float64One float64One).val / D.val| ≤ 8 := by
    rw [abs_div, abs_of_pos (show 0 < D.val by linarith [Dl.1]), div_le_iff₀ (by linarith [Dl.1]),
      abs_of_pos (show 0 < (M.add_rn float64One float64One).val by linarith [Sl.1])]
    linarith [Sl.2, Dl.1]
  have qd := holds.fields.div_ok M S.1 dr.1 (show D.val ≠ 0 by intro h; rw [h] at Dl; linarith [Dl.1])
    (big _ (Q.trans (by norm_num)))
  have qs : |(M.div_rn (M.add_rn float64One float64One) D).val| ≤ 10 := by
    refine small _ _ _ qd.2 ?_
    have h1 := mul_le_mul hu1 Q (abs_nonneg _) (by norm_num)
    have h2 : etaMin ≤ 1 / 10 ^ 9 := eta_le_u.trans (by unfold u; norm_num)
    linarith
  have w := holds.fields.add_ok M isFin_float64One qd.1 (big _ (by
    rw [o]; exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)))
  have ws : |(M.add_rn float64One (M.div_rn (M.add_rn float64One float64One) D)).val| ≤ 20 := by
    have h1 : |float64One.val + (M.div_rn (M.add_rn float64One float64One) D).val| ≤ 11 := by
      rw [o]; exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    have h2 := abs_sub_abs_le_abs_sub (M.add_rn float64One (M.div_rn (M.add_rn float64One float64One) D)).val
      (float64One.val + (M.div_rn (M.add_rn float64One float64One) D).val)
    have h3 := w.2.trans (mul_le_mul hu1 h1 (abs_nonneg _) (by norm_num))
    linarith
  have c14 := lit_dec M (x := 1 / 10 ^ 14) (ten_pow_ge (by norm_num)) (by norm_num)
  have c14s : |(lit M (1 / 10 ^ 14)).val| ≤ 1 / 10 ^ 13 := by
    have h0 : 0 ≤ (lit M (1 / 10 ^ 14)).val := le_trans (mul_nonneg one_sub_u_pos.le (by norm_num)) c14.2.1
    rw [abs_of_nonneg h0]
    refine c14.2.2.trans ?_
    exact (mul_le_mul_of_nonneg_right (show 1 + u ≤ 2 by linarith) (by norm_num)).trans (by norm_num)
  have slv : sl = M.mul_rn (lit M (1 / 10 ^ 14))
      (M.add_rn float64One (M.div_rn (M.add_rn float64One float64One) D)) := by
    rw [hsl]
    change M.mul_rn (lit M (1 / 10 ^ 14)) (M.add_rn float64One (M.div_rn (M.add_rn float64One float64One)
      (if D.val < D.val then D else D))) = _
    rw [ite_self]
  have p14 : |(lit M (1 / 10 ^ 14)).val
      * (M.add_rn float64One (M.div_rn (M.add_rn float64One float64One) D)).val| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul c14s ws (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have slf := holds.fields.mul_ok M c14.1 w.1 (big _ (p14.trans (by norm_num)))
  rw [← slv] at slf
  have sls : |sl.val| ≤ 10 := by
    refine small _ _ _ slf.2 ?_
    have h1 := mul_le_mul hu1 p14 (abs_nonneg _) (by norm_num)
    have h2 : etaMin ≤ 1 / 10 ^ 9 := eta_le_u.trans (by unfold u; norm_num)
    linarith
  -- the growth
  have zero : ∀ x y : Float64Val, x.IsFin → y.IsFin → x.val * y.val = 0 →
      (M.mul_rn x y).IsFin ∧ (M.mul_rn x y).val = 0 := by
    intro x y xf yf h
    have m := holds.fields.mul_ok M xf yf (big _ (by rw [h, abs_zero]; norm_num))
    exact ⟨m.1, by rw [mul_rn_val M m.1, h, rn_zero]⟩
  have sqf : (lit M ((((0 : Fin 1).val : ℕ) : ℝ) ^ 2)).IsFin ∧ (lit M ((((0 : Fin 1).val : ℕ) : ℝ) ^ 2)).val = 0 := by
    rw [lit0]; exact ⟨sq0.1, by rw [sq0.2]; simp⟩
  have sum0 := holds.fields.add_ok M sqf.1 sqf.1 (big _ (by rw [sqf.2]; norm_num))
  rw [sqf.2, add_zero, abs_zero, mul_zero, sub_zero] at sum0
  have sum0v := abs_eq_zero.1 (le_antisymm sum0.2 (abs_nonneg _))
  have msq := zero sl _ slf.1 sum0.1 (by rw [sum0v, mul_zero])
  have c12 := lit_dec M (x := 1 / 10 ^ 12) (ten_pow_ge (by norm_num)) (by norm_num)
  have gf : g.IsFin := by
    refine (holds.fields.add_ok M c12.1 msq.1 (big _ ?_)).1
    have h0 : 0 ≤ (lit M (1 / 10 ^ 12)).val := le_trans (mul_nonneg one_sub_u_pos.le (by norm_num)) c12.2.1
    rw [msq.2, add_zero, abs_of_nonneg h0]
    refine c12.2.2.trans ?_
    exact (mul_le_mul_of_nonneg_right (show 1 + u ≤ 2 by linarith) (by norm_num)).trans (by norm_num)
  -- the norms
  have Ns : |N.val| ≤ 2 := by
    have r := (root_degree M (k := 0) (by norm_num)).2
    have r' : |N.val - 1| ≤ u := by simpa [hN] using r
    have := abs_sub_abs_le_abs_sub N.val 1
    rw [abs_one] at this
    linarith
  have NN : |N.val * N.val| ≤ 4 := by
    rw [abs_mul]; exact (mul_le_mul Ns Ns (abs_nonneg _) zero_le_two).trans (by norm_num)
  have nn := holds.fields.mul_ok M nrm nrm (big _ (NN.trans (by norm_num)))
  have znn := zero float64Zero _ isFin_float64Zero nn.1 (by rw [z, zero_mul])
  have tz := zero _ g znn.1 gf (by rw [znn.2, zero_mul])
  have tf : t.IsFin := tz.1
  have t0 : t.val = 0 := tz.2
  have qf : (M.div_rn t area).IsFin ∧ True := by
    refine ⟨(holds.fields.div_ok M tf af av0.ne' (big _ ?_)).1, trivial⟩
    rw [t0, zero_div, abs_zero]; norm_num
  refine ⟨box, fun _ _ => M.div_rn t area, ?_, qf.1, ?_, ?_⟩
  · rw [_model_rounding_def]
    refine Prog.mem_bind.2 ⟨area, harea, Prog.mem_each.2 fun _ => Prog.mem_each.2 fun _ => ?_⟩
    refine Prog.mem_bind.2 ⟨fun _ _ _ => float64Zero,
      Prog.mem_each.2 fun _ => Prog.mem_each.2 fun _ => Prog.mem_each.2 fun _ => abs0, ?_⟩
    refine Prog.mem_bind.2 ⟨fun _ _ => float64Zero,
      Prog.mem_each.2 fun _ => Prog.mem_each.2 fun _ => one _, ?_⟩
    refine Prog.mem_bind.2 ⟨t, ?_, Or.inr rfl⟩
    exact one _
  · change (float64One.val + float64One.val) / min (float64One.val - float64Zero.val)
      (float64One.val - float64Zero.val) = 2
    rw [val_float64One, z]; norm_num
  · rw [z]; simp

/-- `orthonormal_legendre`, and `_model_values` with a model of zeros: a box `[0, 1]^2`, one node, degree 0. -/
example (M : ArithModel) : ∃ (box : Cells.Box) (V : Unit → Fin 1 → Fin 1 → Fin 1 → ComplexF),
    Side box.r1 box.r2 ∧ Side box.z1 box.z2 ∧
      V ∈ _model_values M box 0 (ι := Fin 1) (κ := Fin 1) (nc := fun _ : Unit => 1) (fun _ => float64Zero)
        (fun _ => float64Zero) (fun _ _ _ _ _ => (float64Zero, float64Zero)) ∧
      (∀ c, ComplexF.IsFin (V () 0 0 c)) ∧ |local_y box.r1 box.r2 float64Zero.val| ≤ 1 + 1 / 10 ^ 12 := by
  have z : float64Zero.val = 0 := rfl
  set box : Cells.Box := ⟨float64Zero, float64One, float64Zero, float64One⟩ with hbox
  obtain ⟨L, hL⟩ := orthonormal_legendre.exists_result M box 0 (ι := Fin 1) (fun _ => float64Zero)
    (fun _ => float64Zero)
  have con := orthonormal_legendre.contract M box (d := 0) (Nat.zero_le _) (ι := Fin 1) (fun _ => float64Zero)
    (fun _ => float64Zero) unit_side unit_side hL 0 0
  have y2 : |local_y float64Zero float64One float64Zero.val| ≤ 1 + 2 / 10 ^ 5 := unit_local.trans (by norm_num)
  obtain ⟨_, e1⟩ := con.1 isFin_float64Zero y2
  obtain ⟨_, e2⟩ := con.2 isFin_float64Zero y2
  have f1 := (con.1 isFin_float64Zero y2).1
  have f2 := (con.2 isFin_float64Zero y2).1
  have nu1 : nu float64Zero float64One 0 = 1 := by
    unfold nu; rw [val_float64One, z]; norm_num
  have on1 : ∀ x, Cells.onBasis float64Zero.val float64One.val 0 x = 1 := by
    intro x
    rw [onBasis_eq _ _ _ _ (by rw [val_float64One, z]; norm_num), nu1, one_mul]
    exact holds.fields.legendre_zero _
  have small : ∀ v : Float64Val, |v.val - 1| ≤ 16 * u → |v.val| ≤ 2 := by
    intro v h
    have hu1 : u ≤ 1 / 10 ^ 15 := u_le
    have l := abs_le.1 h
    exact abs_le.2 ⟨by linarith [l.1], by linarith [l.2]⟩
  have s1 : |(L.1 0 0).val| ≤ 2 := by
    refine small _ ?_
    have h := e1 float64Zero.val y2
    change |(L.1 0 0).val - Cells.onBasis float64Zero.val float64One.val 0 float64Zero.val|
      ≤ nu float64Zero float64One 0 * (16 * u + 17 * u * ((0 : ℕ) : ℝ) ^ 2 + 121 / 100 * ((0 : ℕ) : ℝ) ^ 2
        * (2 * |float64Zero.val - float64Zero.val| / (float64One.val - float64Zero.val))) at h
    rw [on1, nu1] at h
    simpa using h
  have s2 : |(L.2 0 0).val| ≤ 2 := by
    refine small _ ?_
    have h := e2 float64Zero.val y2
    change |(L.2 0 0).val - Cells.onBasis float64Zero.val float64One.val 0 float64Zero.val|
      ≤ nu float64Zero float64One 0 * (16 * u + 17 * u * ((0 : ℕ) : ℝ) ^ 2 + 121 / 100 * ((0 : ℕ) : ℝ) ^ 2
        * (2 * |float64Zero.val - float64Zero.val| / (float64One.val - float64Zero.val))) at h
    rw [on1, nu1] at h
    simpa using h
  have big : ∀ x : ℝ, |x| ≤ 4 → |x| ≤ 2 ^ (1000 : ℤ) := fun x hx =>
    hx.trans (le_trans (show (4 : ℝ) ≤ 2 ^ (2 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  set b := M.mul_rn (L.1 0 0) (L.2 0 0) with hb
  have bf : b.IsFin := (holds.fields.mul_ok M f1 f2 (big _ (by
    rw [abs_mul]; exact (mul_le_mul s1 s2 (abs_nonneg _) zero_le_two).trans (by norm_num)))).1
  set t := M.mul_rn b float64Zero with ht
  have tf : t.IsFin := (holds.fields.mul_ok M bf isFin_float64Zero (big _ (by
    rw [z, mul_zero, abs_zero]; norm_num))).1
  refine ⟨box, fun _ _ _ _ => (t.neg, t.neg), unit_side, unit_side, ?_,
    fun _ => ⟨isFin_neg_iff.2 tf, isFin_neg_iff.2 tf⟩, unit_local⟩
  rw [_model_values_def]
  refine Prog.mem_bind.2 ⟨L, hL, Prog.mem_bind.2 ⟨fun _ _ _ _ => (t, t), ?_, Prog.mem_pure.2 rfl⟩⟩
  rw [Prog.mem_any]
  intro q p h c
  obtain rfl : p = 0 := Subsingleton.elim _ _
  have one : Checked true (fun n : Fin ((0 + 1) * (0 + 1)) =>
      M.mul_rn (L.1 0 (finProdFinEquiv.symm n).1) (L.2 0 (finProdFinEquiv.symm n).2)) (fun _ => float64Zero) t :=
    Checked.of_matmul M (by norm_num) ⟨.prod b float64Zero, List.Perm.refl _, rfl⟩
  exact ⟨one, one⟩

/-- `_model_rounding` with a model of zeros on the box `[0, 1]^2`. -/
example (M : ArithModel) : ∃ (box : Cells.Box) (out : Unit → Fin 1 → Float64Val),
    Side box.r1 box.r2 ∧ Side box.z1 box.z2 ∧ 0 ≤ box.r1.val ∧ 0 ≤ box.z1.val ∧ box.r2.val ≤ 10 ^ 12 ∧
      box.z2.val ≤ 10 ^ 12 ∧
      out ∈ _model_rounding M (κ := Fin 1) (nc := fun _ : Unit => 1) (d := 0)
        (fun _ _ _ _ _ => (float64Zero, float64Zero)) box ∧
      ComplexF.val (float64Zero, float64Zero) = 0 := by
  have z : float64Zero.val = 0 := rfl
  obtain ⟨out, h⟩ := _model_rounding.exists_result M (κ := Fin 1) (nc := fun _ : Unit => 1) (d := 0)
    (fun _ _ _ _ _ => (float64Zero, float64Zero)) ⟨float64Zero, float64One, float64Zero, float64One⟩
  refine ⟨_, out, unit_side, unit_side, z.ge, z.ge, ?_, ?_, h, rfl⟩ <;>
    · change float64One.val ≤ _
      rw [val_float64One]; norm_num

/-! ### `chebyshev_values` (lines 56-65) -/

/-- `chebyshev_values`, lines 56-65: `T 0 = 1`, `T 1 = x`, `T (k+1) = RN (RN (2x T k) - T (k-1))`. -/
noncomputable def chebyshev_values (M : ArithModel) {ι : Type} (x : ι → Float64Val) (n : ℕ) :
    ι → Fin n → Float64Val :=
  fun p k => NSOrbit.Rnd3b.chebyshevValues M (x p) k.val

/-- **`chebyshev_values`** (lines 56-65), on `|x| ≤ 1 + 1.1e-7` and for `n ≤ 101`: every entry is finite and within
`1.6 u k^2` of `T_k (x)`; the entries 0 and 1 are exact. -/
theorem chebyshev_values.contract (M : ArithModel) {ι : Type} (x : ι → Float64Val) {n : ℕ} (n_le : n ≤ 101)
    (p : ι) (xf : (x p).IsFin) (xs : |(x p).val| ≤ 1 + 11 / 10 ^ 8) (k : Fin n) :
    (chebyshev_values M x n p k).IsFin ∧
      |(chebyshev_values M x n p k).val - (Chebyshev.T ℝ (k.val : ℤ)).eval (x p).val|
        ≤ 16 / 10 * u * (k.val : ℝ) ^ 2 ∧
      (k.val = 0 → (chebyshev_values M x n p k).val = 1) ∧
      (k.val = 1 → chebyshev_values M x n p k = x p) := by
  have kl : k.val ≤ 100 := by have := k.isLt; omega
  have b := chebyshev_bound M (x p) (49 / 10 ^ 8) xf (by norm_num) (by norm_num)
    (xs.trans (by norm_num)) k.val kl
  have C1 : NSOrbit.Rnd3b.chebGrowthC 100 (49 / 10 ^ 8) ≤ 1005 / 1000 := by
    have h := NSOrbit.rnd_250.2.1
    have e : (49 / 10 ^ 8 : ℝ) = 4.9 / 10 ^ 7 := by norm_num
    rw [e]; exact h.trans (by norm_num)
  have C0 : 0 ≤ NSOrbit.Rnd3b.chebGrowthC 100 (49 / 10 ^ 8) := (Real.cosh_pos _).le
  refine ⟨b.1, b.2.trans ?_, fun h => ?_, fun h => ?_⟩
  · have sq := pow_le_pow_left₀ C0 C1 2
    have : (152 / 100 : ℝ) * NSOrbit.Rnd3b.chebGrowthC 100 (49 / 10 ^ 8) ^ 2 ≤ 16 / 10 := by
      nlinarith only [sq]
    have e : (1.52 : ℝ) = 152 / 100 := by norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this u_nonneg) (sq_nonneg _)
  · simp only [chebyshev_values, h, NSOrbit.Rnd3b.chebyshevValues, val_float64One]
  · simp only [chebyshev_values, h, NSOrbit.Rnd3b.chebyshevValues]

/-! ### `StatePolynomials.__init__`, one step: `1 - t`, the half widths, the radii (lines 80, 83-86, 92) -/

/-- `(hi - lo) / 2`, lines 83-86. -/
noncomputable def half_diff (M : ArithModel) (hi lo : Float64Val) : Float64Val :=
  M.div_rn (M.sub_rn hi lo) float64Two

open Classical in
/-- Line 86: the difference of `1 - t` where `t_i >= .5`, else the difference of `t`. -/
noncomputable def half_t_of (M : ArithModel) {nt : ℕ} (tk : Fin (nt + 1) → Float64Val) (i : Fin nt) : Float64Val :=
  if Float64Val.le (lit M (1 / 2)) (tk i.castSucc) then
    half_diff M (M.sub_rn float64One (tk i.castSucc)) (M.sub_rn float64One (tk i.succ))
  else half_diff M (tk i.succ) (tk i.castSucc)

open Classical in
/-- `StatePolynomials.__init__`, the step of lines 80, 83-92: `s_knots`, the half widths, the test of lines 87-89,
and `r_knots`. A quotient by the number `+0` (the last knot, `1 - 1 = +0` by IEEE 754) is `+∞`; the model of the
arithmetic does not keep the sign of 0, so this is written here. -/
noncomputable irreducible_def StatePolynomials.__init__ (M : ArithModel) (L0 : Float64Val) {nt nx : ℕ}
    (tk : Fin (nt + 1) → Float64Val) (xk : Fin (nx + 1) → Float64Val) :
    Prog (Mesh × (Fin (nt + 1) → Float64Val)) := do
  let s := fun i => M.sub_rn float64One (tk i)
  let ht := half_t_of M tk
  let hx := fun j : Fin nx => half_diff M (xk j.succ) (xk j.castSucc)
  Prog.require ((tk 0).IsFin ∧ (tk 0).val = 0 ∧ (tk (Fin.last nt)).IsFin ∧ (tk (Fin.last nt)).val = 1 ∧
    (xk 0).IsFin ∧ (xk 0).val = 0 ∧ (xk (Fin.last nx)).IsFin ∧ (xk (Fin.last nx)).val = 1 ∧
    (∀ i, float64Zero.lt (ht i)) ∧ ∀ j, float64Zero.lt (hx j))
  pure (⟨nt, nx, L0, tk, xk, s, ht, hx⟩,
    fun i => if (s i).IsFin ∧ (s i).val = 0 then .posInf else M.div_rn (M.mul_rn L0 (tk i)) (s i))

/-- A difference that is not positive: one of the two numbers is not a number, or the difference is `-∞`. -/
lemma not_pos_half (M : ArithModel) {a b : Float64Val} (h : a = .nan ∨ b = .nan ∨ a = .negInf ∨ b = .posInf) :
    ¬float64Zero.lt (half_diff M a b) := by
  have key : M.sub_rn a b = .nan ∨ M.sub_rn a b = .negInf := by
    rw [M.sub_rn_eq]
    rcases h with rfl | rfl | rfl | rfl
    · left; cases b <;> rfl
    · left; cases a <;> rfl
    · cases b <;> simp [ieeeAdd, Float64Val.neg]
    · cases a <;> simp [ieeeAdd, Float64Val.neg]
  unfold half_diff
  rcases key with e | e
  · rw [e, M.div_rn_nan_left]; exact id
  · rw [e, show float64Two = .finite 2 RoundingBallsAux.isFloat64_two from rfl,
      M.div_rn_negInf_fin_ne 2 RoundingBallsAux.isFloat64_two (by norm_num)]
    simp [Float64Val.lt, float64Zero]

lemma eq_half {a : Float64Val} (hf : a.IsFin) (hv : a.val = 1 / 2) : a = .finite (1 / 2) isFloat64_half := by
  obtain ⟨y, hy, e⟩ := exists_finite_of_isFin hf
  subst e
  simp only [Float64Val.val] at hv
  subst hv
  rfl

lemma knots_fin (M : ArithModel) {nt : ℕ} (tk : Fin (nt + 1) → Float64Val) (h0 : (tk 0).IsFin)
    (hl : (tk (Fin.last nt)).IsFin) (pos : ∀ i, float64Zero.lt (half_t_of M tk i)) (j : Fin (nt + 1)) :
    (tk j).IsFin := by
  by_contra bad
  have j0 : j ≠ 0 := fun e => bad (e ▸ h0)
  have jl : j ≠ Fin.last nt := fun e => bad (e ▸ hl)
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 j0
  obtain ⟨i', hi'⟩ := Fin.exists_castSucc_eq.2 jl
  have nan1 : M.sub_rn float64One .nan = .nan := by rw [M.sub_rn_eq]; rfl
  have half_le : lit M (1 / 2) = .finite (1 / 2) isFloat64_half := by
    have h : |(1 / 2 : ℝ)| ≤ omegaMax := by
      rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax
    obtain ⟨hf, hv⟩ := lit_val M h
    rw [rn_of_isFloat64 M isFloat64_half] at hv
    exact eq_half hf hv
  have p := pos i
  have p' := pos i'
  unfold half_t_of at p p'
  rw [hi] at p
  rw [hi'] at p'
  cases e : tk j with
  | finite v hv => exact bad (e ▸ trivial)
  | nan =>
    rw [e] at p
    split_ifs at p
    · exact not_pos_half M (Or.inr (Or.inl nan1)) p
    · exact not_pos_half M (Or.inl rfl) p
  | negInf =>
    rw [e] at p
    split_ifs at p
    · have : M.sub_rn float64One .negInf = .posInf := by rw [M.sub_rn_eq]; rfl
      exact not_pos_half M (Or.inr (Or.inr (Or.inr this))) p
    · exact not_pos_half M (Or.inr (Or.inr (Or.inl rfl))) p
  | posInf =>
    rw [e] at p'
    have le : Float64Val.le (lit M (1 / 2)) .posInf := by rw [half_le]; trivial
    rw [if_pos le] at p'
    have : M.sub_rn float64One .posInf = .negInf := by rw [M.sub_rn_eq]; rfl
    exact not_pos_half M (Or.inr (Or.inr (Or.inl this))) p'

/-- A multiple of `2^-53` of size at most 1 is a double. -/
lemma unb_of_grid {z : ℝ} (m : ℤ) (e : z = (m : ℝ) * 2 ^ (-53 : ℤ)) (h : |z| ≤ 1 / 2) : IsFloat64Unbounded z := by
  refine e ▸ isFloat64Unbounded_dyadic ?_ (by norm_num)
  have h1 : |(m : ℝ)| ≤ 2 ^ 52 := by
    rw [e, abs_mul, abs_of_pos (zpow_pos (two_pos : (0 : ℝ) < 2) (-53 : ℤ))] at h
    have p : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [p] at h
    have h2 := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    rw [mul_assoc, one_div_mul_cancel (by positivity), mul_one] at h2
    exact h2.trans (le_of_eq (by norm_num))
  have h3 : |m| ≤ 2 ^ 52 := by exact_mod_cast h1
  exact h3.trans (by norm_num)

/-- A double in `[1/2, 1]` is a multiple of `2^-53`. -/
lemma grid_of_half {t : ℝ} (ht : IsFloat64Unbounded t) (lo : 1 / 2 ≤ t) (hi : t ≤ 1) :
    ∃ m : ℤ, t = (m : ℝ) * 2 ^ (-53 : ℤ) := by
  obtain ⟨m, e, hm, _, rfl⟩ := ht
  have eb : -53 ≤ e := by
    by_contra h
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
    have m1 : (m : ℝ) ≤ 2 ^ 53 := by
      have : m ≤ 2 ^ 53 := le_trans (le_abs_self m) (le_trans hm (by norm_num))
      exact_mod_cast this
    have : (m : ℝ) * 2 ^ e ≤ 2 ^ 53 * 2 ^ (-54 : ℤ) - 0 := by
      rw [sub_zero]
      rcases le_total 0 (m : ℝ) with h0 | h0
      · exact mul_le_mul m1 h1 (zpow_nonneg zero_le_two _) (by positivity)
      · exact (mul_nonpos_of_nonpos_of_nonneg h0 (zpow_nonneg zero_le_two _)).trans (by positivity)
    have v : (2 : ℝ) ^ 53 * 2 ^ (-54 : ℤ) = 1 / 2 := by norm_num
    rw [v, sub_zero] at this
    have eq : (m : ℝ) * 2 ^ e = 1 / 2 := le_antisymm this lo
    have lt : (m : ℝ) * 2 ^ e < 2 ^ 53 * 2 ^ (-54 : ℤ) := by
      have : (m : ℝ) < 2 ^ 53 := by
        have : m < 2 ^ 53 := lt_of_le_of_lt (le_trans (le_abs_self m) hm) (by norm_num)
        exact_mod_cast this
      have m0 : 0 < (m : ℝ) := by
        by_contra h0
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) (zpow_nonneg (zero_le_two (α := ℝ)) e)
        linarith
      calc (m : ℝ) * 2 ^ e ≤ (m : ℝ) * 2 ^ (-54 : ℤ) := mul_le_mul_of_nonneg_left h1 m0.le
        _ < 2 ^ 53 * 2 ^ (-54 : ℤ) := mul_lt_mul_of_pos_right this (zpow_pos two_pos _)
    rw [v] at lt
    exact absurd eq lt.ne
  obtain ⟨d, hd⟩ : ∃ d : ℕ, e = -53 + d := ⟨(e + 53).toNat, by omega⟩
  refine ⟨m * 2 ^ d, ?_⟩
  rw [hd, zpow_add₀ two_ne_zero, zpow_natCast]
  push_cast; ring

/-- `1 - t` is exact for a double `t` in `[1/2, 1]`. -/
lemma unb_one_sub {t : ℝ} (ht : IsFloat64Unbounded t) (lo : 1 / 2 ≤ t) (hi : t ≤ 1) :
    IsFloat64Unbounded (1 - t) := by
  obtain ⟨m, e⟩ := grid_of_half ht lo hi
  refine unb_of_grid (2 ^ 53 - m) ?_ (by rw [abs_of_nonneg (by linarith)]; linarith)
  have p : (9007199254740992 : ℝ) * 2 ^ (-53 : ℤ) = 1 := by norm_num
  push_cast
  rw [sub_mul, p, ← e]

/-- **`StatePolynomials.__init__`**, lines 80, 83-92. The knots are finite and increase from 0 to 1; `s_knots` is
`1 - t` rounded once and exact for `t >= 1/2`; the half widths have a relative error `u` and are positive, `half_t` is
exact for `t_i >= 1/2`; the radii have a relative error `3.1 u`, the first is 0 and the last `+∞`; and every cell of the
mesh has the facts that `local_coordinates`, `_prepare` and `amplitudes` take. -/
theorem StatePolynomials.__init__.contract (M : ArithModel) {L0 : Float64Val} (L0f : L0.IsFin)
    (L0lo : 10 ≤ L0.val) (L0hi : L0.val ≤ 100) {nt nx : ℕ} (tk : Fin (nt + 1) → Float64Val)
    (xk : Fin (nx + 1) → Float64Val)
    (tw : ∀ i : Fin nt, 1 / 10 ^ 12 ≤ (tk i.succ).val - (tk i.castSucc).val)
    (xw : ∀ j : Fin nx, 1 / 10 ^ 12 ≤ (xk j.succ).val - (xk j.castSucc).val)
    {out : Mesh × (Fin (nt + 1) → Float64Val)} (call : out ∈ StatePolynomials.__init__ M L0 tk xk) :
    (∀ i, (tk i).IsFin ∧ 0 ≤ (tk i).val ∧ (tk i).val ≤ 1) ∧ (∀ j, (xk j).IsFin ∧ 0 ≤ (xk j).val ∧ (xk j).val ≤ 1) ∧
      StrictMono (fun i => (tk i).val) ∧ StrictMono (fun j => (xk j).val) ∧
      (∀ i : Fin (nt + 1), (out.2 i).IsFin → |(out.2 i).val - L0.val * (tk i).val / (1 - (tk i).val)|
          ≤ 31 / 10 * u * (L0.val * (tk i).val / (1 - (tk i).val))) ∧
      (∀ i : Fin (nt + 1), i ≠ Fin.last nt → (out.2 i).IsFin) ∧ (out.2 0).val = 0 ∧ out.2 (Fin.last nt) = .posInf ∧
      ∃ (G : Mesh), out.1 = G ∧ ∃ (en : G.nt = nt) (ex : G.nx = nx),
        G.L0 = L0 ∧ (∀ i, G.t_knots i = tk (Fin.cast (by rw [en]) i)) ∧
        (∀ j, G.x_knots j = xk (Fin.cast (by rw [ex]) j)) ∧
        (∀ i, G.s_knots i = M.sub_rn float64One (G.t_knots i)) ∧
        (∀ i, 1 / 2 ≤ (G.t_knots i).val → (G.s_knots i).val = 1 - (G.t_knots i).val) ∧
        (∀ i : Fin G.nt, 0 < (G.half_t i).val ∧ |(G.half_t i).val - G.Ht i| ≤ u * G.Ht i ∧
          (1 / 2 ≤ (G.t_knots i.castSucc).val → (G.half_t i).val = G.Ht i)) ∧
        (∀ j : Fin G.nx, 0 < (G.half_x j).val ∧ |(G.half_x j).val - G.Hx j| ≤ u * G.Hx j) ∧
        ∀ i j, G.CellFacts i j := by
  rw [StatePolynomials.__init___def] at call
  obtain ⟨_, test, call⟩ := Prog.mem_bind.1 call
  rw [Prog.mem_require] at test
  rw [Prog.mem_pure] at call
  subst call
  obtain ⟨t0f, t0, tlf, tl, x0f, x0, xlf, xl, htpos, hxpos⟩ := test
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have tfin := knots_fin M tk t0f tlf htpos
  have xfin : ∀ j, (xk j).IsFin := by
    intro j
    by_contra bad
    have j0 : j ≠ 0 := fun e => bad (e ▸ x0f)
    have jl : j ≠ Fin.last nx := fun e => bad (e ▸ xlf)
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 j0
    obtain ⟨i', hi'⟩ := Fin.exists_castSucc_eq.2 jl
    have p := hxpos i
    have p' := hxpos i'
    dsimp only at p p'
    rw [hi] at p
    rw [hi'] at p'
    cases e : xk j with
    | finite v hv => exact bad (e ▸ trivial)
    | nan => rw [e] at p; exact not_pos_half M (Or.inl rfl) p
    | negInf => rw [e] at p; exact not_pos_half M (Or.inr (Or.inr (Or.inl rfl))) p
    | posInf => rw [e] at p'; exact not_pos_half M (Or.inr (Or.inr (Or.inr rfl))) p'
  have tmono : StrictMono (fun i => (tk i).val) :=
    Fin.strictMono_iff_lt_succ.2 fun i => by
      show (tk i.castSucc).val < (tk i.succ).val
      have := tw i; linarith
  have xmono : StrictMono (fun j => (xk j).val) :=
    Fin.strictMono_iff_lt_succ.2 fun i => by
      show (xk i.castSucc).val < (xk i.succ).val
      have := xw i; linarith
  have trange : ∀ i, 0 ≤ (tk i).val ∧ (tk i).val ≤ 1 := fun i =>
    ⟨t0 ▸ tmono.monotone (Fin.zero_le i), tl ▸ tmono.monotone (Fin.le_last i)⟩
  have xrange : ∀ j, 0 ≤ (xk j).val ∧ (xk j).val ≤ 1 := fun j =>
    ⟨x0 ▸ xmono.monotone (Fin.zero_le j), xl ▸ xmono.monotone (Fin.le_last j)⟩
  have big : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := one_le_zpow₀ one_le_two (by norm_num)
  -- the numbers `1 - t`
  have sfact : ∀ i, (M.sub_rn float64One (tk i)).IsFin ∧
      (M.sub_rn float64One (tk i)).val = M.rn (1 - (tk i).val) := by
    intro i
    have h : |float64One.val - (tk i).val| ≤ 2 ^ (1000 : ℤ) := by
      rw [val_float64One, abs_of_nonneg (by linarith [(trange i).2])]
      exact le_trans (show 1 - (tk i).val ≤ 1 by linarith [(trange i).1]) big
    have f := (holds.fields.sub_ok M isFin_float64One (tfin i) h).1
    exact ⟨f, by rw [sub_rn_val M f, val_float64One]⟩
  have s_err : ∀ i, |(M.sub_rn float64One (tk i)).val - (1 - (tk i).val)| ≤ u * (1 - (tk i).val) := by
    intro i
    rw [(sfact i).2, sub_eq_add_neg]
    have h := rn_add_err M (isFloat64Unbounded_one) (isFloat64Unbounded_neg (isFloat64Unbounded_val (tfin i)))
    rwa [abs_of_nonneg (by linarith [(trange i).2] : (0 : ℝ) ≤ 1 + -(tk i).val)] at h
  have s_exact : ∀ i, 1 / 2 ≤ (tk i).val → (M.sub_rn float64One (tk i)).val = 1 - (tk i).val := by
    intro i h
    rw [(sfact i).2]
    exact rn_of_unbounded M (unb_one_sub (isFloat64Unbounded_val (tfin i)) h (trange i).2)
  have s_range : ∀ i, 0 ≤ (M.sub_rn float64One (tk i)).val ∧ (M.sub_rn float64One (tk i)).val ≤ 1 := by
    intro i
    rw [(sfact i).2]
    exact ⟨rn_nonneg M (by linarith [(trange i).2]),
      rn_le_of_le M isFloat64Unbounded_one (by linarith [(trange i).1])⟩
  -- the halves of a difference
  have halves : ∀ (a b : Float64Val) (w : ℝ), a.IsFin → b.IsFin → a.val - b.val = w → 1 / 10 ^ 13 ≤ w → w ≤ 1 →
      (half_diff M a b).IsFin ∧ (half_diff M a b).val = M.rn (M.rn w / 2) ∧
        |(half_diff M a b).val - w / 2| ≤ u * (w / 2) ∧ (IsFloat64Unbounded w → (half_diff M a b).val = w / 2) := by
    intro a b w af bf e wlo whi
    have h : |a.val - b.val| ≤ 2 ^ (1000 : ℤ) := by
      rw [e, abs_of_nonneg (le_trans (by norm_num) wlo)]; exact whi.trans big
    have f := (holds.fields.sub_ok M af bf h).1
    have v : (M.sub_rn a b).val = M.rn w := by rw [sub_rn_val M f, e]
    have w0 : 0 ≤ w := le_trans (by norm_num) wlo
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ w :=
      le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -44)) (by norm_num)) wlo
    have err : |M.rn w - w| ≤ u * w := rn_rel_err_pos M normal
    have rw_lo : 1 / 10 ^ 14 ≤ M.rn w := by
      have := (abs_le.1 err).1
      have h2 := mul_le_mul_of_nonneg_right hu1 w0
      linarith
    have rw_hi : M.rn w ≤ 1 := rn_le_of_le M isFloat64Unbounded_one whi
    have halfu : IsFloat64Unbounded (M.rn w / 2) := by
      obtain ⟨m, k, hm, hk, em⟩ := M.rn_mem w
      have k1 : -1074 ≤ k - 1 := by
        by_contra hc
        have k2 : k = -1074 := by omega
        have m1 : (m : ℝ) ≤ 2 ^ 53 := by
          have : m ≤ 2 ^ 53 := le_trans (le_abs_self m) (le_trans hm (by norm_num))
          exact_mod_cast this
        have h1 : M.rn w ≤ 2 ^ 53 * 2 ^ (-1074 : ℤ) := by
          rw [em, k2]; exact mul_le_mul_of_nonneg_right m1 (zpow_nonneg zero_le_two _)
        have h2 : (2 : ℝ) ^ 53 * 2 ^ (-1074 : ℤ) < 1 / 10 ^ 14 := by
          have : (2 : ℝ) ^ 53 * 2 ^ (-1074 : ℤ) = 2 ^ (-1021 : ℤ) := by
            rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
          rw [this]
          exact lt_of_le_of_lt (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1021 : ℤ) ≤ -60)) (by norm_num)
        linarith
      have e2 : M.rn w / 2 = (m : ℝ) * 2 ^ (k - 1) := by
        rw [em, zpow_sub_one₀ two_ne_zero]; ring
      rw [e2]; exact isFloat64Unbounded_dyadic hm k1
    have i2 : |(M.sub_rn a b).val / float64Two.val| ≤ 2 ^ (1000 : ℤ) := by
      rw [v, val_float64Two, abs_of_nonneg (by linarith)]
      exact le_trans (show M.rn w / 2 ≤ 1 by linarith) big
    have d := holds.fields.div_ok M f isFin_float64Two (by rw [val_float64Two]; norm_num) i2
    have dv : (half_diff M a b).val = M.rn (M.rn w / 2) := by
      unfold half_diff
      rw [div_rn_val M f isFin_float64Two d.1, v, val_float64Two]
    have dv2 : (half_diff M a b).val = M.rn w / 2 := by rw [dv, rn_of_unbounded M halfu]
    refine ⟨d.1, dv, ?_, fun wf => by rw [dv2, rn_of_unbounded M wf]⟩
    rw [dv2]
    have : M.rn w / 2 - w / 2 = (M.rn w - w) / 2 := by ring
    rw [this, abs_div, abs_two]
    linarith
  have thalf : ∀ i : Fin nt, (half_t_of M tk i).IsFin ∧
      |(half_t_of M tk i).val - ((tk i.succ).val - (tk i.castSucc).val) / 2|
        ≤ u * (((tk i.succ).val - (tk i.castSucc).val) / 2) ∧
      (1 / 2 ≤ (tk i.castSucc).val → (half_t_of M tk i).val = ((tk i.succ).val - (tk i.castSucc).val) / 2) := by
    intro i
    have w := tw i
    have a := trange i.castSucc
    have b := trange i.succ
    have half_le : lit M (1 / 2) = .finite (1 / 2) isFloat64_half := by
      have h : |(1 / 2 : ℝ)| ≤ omegaMax := by
        rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax
      obtain ⟨hf, hv⟩ := lit_val M h
      rw [rn_of_isFloat64 M isFloat64_half] at hv
      exact eq_half hf hv
    have le_iff : Float64Val.le (lit M (1 / 2)) (tk i.castSucc) ↔ 1 / 2 ≤ (tk i.castSucc).val := by
      obtain ⟨y, hy, e⟩ := exists_finite_of_isFin (tfin i.castSucc)
      rw [half_le, e]; rfl
    unfold half_t_of
    split_ifs with h
    · have h1 := le_iff.1 h
      have h2 : 1 / 2 ≤ (tk i.succ).val := by linarith
      have h3 := halves _ _ ((tk i.succ).val - (tk i.castSucc).val) (sfact i.castSucc).1 (sfact i.succ).1
        (by rw [s_exact _ h1, s_exact _ h2]; ring) (le_trans (by norm_num) w) (by linarith)
      have wu : IsFloat64Unbounded ((tk i.succ).val - (tk i.castSucc).val) := by
        obtain ⟨m1, e1⟩ := grid_of_half (isFloat64Unbounded_val (tfin i.succ)) h2 b.2
        obtain ⟨m0, e0⟩ := grid_of_half (isFloat64Unbounded_val (tfin i.castSucc)) h1 a.2
        refine unb_of_grid (m1 - m0) (by push_cast; rw [sub_mul, ← e1, ← e0]) ?_
        rw [abs_of_nonneg (le_trans (by norm_num) w)]; linarith
      exact ⟨h3.1, h3.2.2.1, fun _ => h3.2.2.2 wu⟩
    · have h3 := halves _ _ ((tk i.succ).val - (tk i.castSucc).val) (tfin i.succ) (tfin i.castSucc) rfl
        (le_trans (by norm_num) w) (by linarith)
      exact ⟨h3.1, h3.2.2.1, fun c => absurd (le_iff.2 c) h⟩
  have xhalf : ∀ j : Fin nx, (half_diff M (xk j.succ) (xk j.castSucc)).IsFin ∧
      |(half_diff M (xk j.succ) (xk j.castSucc)).val - ((xk j.succ).val - (xk j.castSucc).val) / 2|
        ≤ u * (((xk j.succ).val - (xk j.castSucc).val) / 2) := by
    intro j
    have w := xw j
    have h3 := halves _ _ ((xk j.succ).val - (xk j.castSucc).val) (xfin j.succ) (xfin j.castSucc) rfl
      (le_trans (by norm_num) w) (by linarith [(xrange j.succ).2, (xrange j.castSucc).1])
    exact ⟨h3.1, h3.2.2.1⟩
  -- the radii
  have inner : ∀ i : Fin (nt + 1), i ≠ Fin.last nt → 1 / 10 ^ 13 ≤ (M.sub_rn float64One (tk i)).val ∧
      1 / 10 ^ 12 ≤ 1 - (tk i).val := by
    intro i hi
    obtain ⟨i', e⟩ := Fin.exists_castSucc_eq.2 hi
    have w := tw i'
    have b := (trange i'.succ).2
    rw [e] at w
    have h1 : 1 / 10 ^ 12 ≤ 1 - (tk i).val := by linarith
    refine ⟨?_, h1⟩
    have := (abs_le.1 (s_err i)).1
    have h2 := mul_le_mul_of_nonneg_right hu1 (le_trans (by norm_num) h1 : (0 : ℝ) ≤ 1 - (tk i).val)
    linarith
  have s_last : (M.sub_rn float64One (tk (Fin.last nt))).val = 0 := by
    rw [(sfact _).2, tl, sub_self, rn_zero]
  have radius : ∀ i : Fin (nt + 1), i ≠ Fin.last nt →
      (M.div_rn (M.mul_rn L0 (tk i)) (M.sub_rn float64One (tk i))).IsFin ∧
      |(M.div_rn (M.mul_rn L0 (tk i)) (M.sub_rn float64One (tk i))).val - L0.val * (tk i).val / (1 - (tk i).val)|
        ≤ 31 / 10 * u * (L0.val * (tk i).val / (1 - (tk i).val)) := by
    intro i hi
    have ⟨s13, w12⟩ := inner i hi
    have t01 := trange i
    by_cases tz : (tk i).val = 0
    · have m : |L0.val * (tk i).val| ≤ 2 ^ (1000 : ℤ) := by
        rw [tz, mul_zero, abs_zero]; exact zpow_nonneg zero_le_two _
      have f := (holds.fields.mul_ok M L0f (tfin i) m).1
      have v : (M.mul_rn L0 (tk i)).val = 0 := by rw [mul_rn_val M f, tz, mul_zero, rn_zero]
      have s0 : (M.sub_rn float64One (tk i)).val ≠ 0 := by
        have : (0 : ℝ) < 1 / 10 ^ 13 := by norm_num
        linarith
      have d := holds.fields.div_ok M f (sfact i).1 s0 (by
        rw [v, zero_div, abs_zero]; exact zpow_nonneg zero_le_two _)
      refine ⟨d.1, ?_⟩
      rw [div_rn_val M f (sfact i).1 d.1, v, zero_div, rn_zero, tz]
      simp
    · have t12 : 1 / 10 ^ 12 ≤ (tk i).val := by
        have i0 : i ≠ 0 := fun e => tz (e ▸ t0)
        obtain ⟨i', e⟩ := Fin.exists_succ_eq.2 i0
        have w := tw i'
        have b := (trange i'.castSucc).1
        rw [e] at w
        linarith
      set t := (tk i).val with ht
      set W := 1 - t with hW
      have W0 : 0 < W := lt_of_lt_of_le (by norm_num) w12
      set P := L0.val * t with hP
      have P0 : 1 / 10 ^ 11 ≤ P := by
        have := mul_le_mul L0lo t12 (by norm_num) (by linarith)
        linarith
      have P1 : P ≤ 100 := by
        have := mul_le_mul L0hi t01.2 t01.1 (by norm_num)
        linarith
      have normalP : (2 : ℝ) ^ (-1022 : ℤ) ≤ P :=
        le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -40)) (by norm_num)) P0
      have m : |L0.val * (tk i).val| ≤ 2 ^ (1000 : ℤ) := by
        rw [← ht, ← hP, abs_of_nonneg (le_trans (by norm_num) P0)]
        exact P1.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (10 : ℤ) ≤ 1000)))
      have f := (holds.fields.mul_ok M L0f (tfin i) m).1
      have v : (M.mul_rn L0 (tk i)).val = M.rn P := mul_rn_val M f
      have errP : |M.rn P - P| ≤ u * P := rn_rel_err_pos M normalP
      set S := (M.sub_rn float64One (tk i)).val with hS
      have errS : |S - W| ≤ u * W := s_err i
      have S0 : 0 < S := lt_of_lt_of_le (by norm_num) s13
      set N := M.rn P with hN
      have N0 : 0 ≤ N := rn_nonneg M (le_trans (by norm_num) P0)
      set R := P / W with hR
      have R0 : 0 < R := div_pos (lt_of_lt_of_le (by norm_num) P0) W0
      have PR : P = R * W := by rw [hR, div_mul_cancel₀ _ W0.ne']
      have Rlo : 1 / 10 ^ 11 ≤ R := by
        rw [hR, le_div_iff₀ W0]
        have : W ≤ 1 := by linarith [t01.1]
        nlinarith only [this, P0]
      have Rhi : R ≤ 10 ^ 14 := by
        rw [hR, div_le_iff₀ W0]
        have h := mul_le_mul_of_nonneg_left w12 (show (0 : ℝ) ≤ 10 ^ 14 by positivity)
        have e : (10 : ℝ) ^ 14 * (1 / 10 ^ 12) = 100 := by norm_num
        rw [e] at h
        exact P1.trans h
      have qlo : R * (1 - 201 / 100 * u) ≤ N / S := by
        rw [le_div_iff₀ S0]
        have h1 : S ≤ (1 + u) * W := by linarith [(abs_le.1 errS).2]
        have h2 : (1 - u) * P ≤ N := by linarith [(abs_le.1 errP).1]
        have c : (1 - 201 / 100 * u) * (1 + u) ≤ 1 - u := by nlinarith only [hu, sq_nonneg u]
        have c0 : 0 ≤ 1 - 201 / 100 * u := by linarith
        calc R * (1 - 201 / 100 * u) * S ≤ R * (1 - 201 / 100 * u) * ((1 + u) * W) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg R0.le c0)
          _ = ((1 - 201 / 100 * u) * (1 + u)) * P := by rw [PR]; ring
          _ ≤ (1 - u) * P := mul_le_mul_of_nonneg_right c (le_trans (by norm_num) P0)
          _ ≤ N := h2
      have qhi : N / S ≤ R * (1 + 201 / 100 * u) := by
        rw [div_le_iff₀ S0]
        have h1 : (1 - u) * W ≤ S := by linarith [(abs_le.1 errS).1]
        have h2 : N ≤ (1 + u) * P := by linarith [(abs_le.1 errP).2]
        have c : 1 + u ≤ (1 + 201 / 100 * u) * (1 - u) := by
          have : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
          nlinarith only [hu, this]
        calc N ≤ (1 + u) * P := h2
          _ ≤ ((1 + 201 / 100 * u) * (1 - u)) * P := mul_le_mul_of_nonneg_right c (le_trans (by norm_num) P0)
          _ = R * (1 + 201 / 100 * u) * ((1 - u) * W) := by rw [PR]; ring
          _ ≤ R * (1 + 201 / 100 * u) * S := mul_le_mul_of_nonneg_left h1 (mul_nonneg R0.le (by linarith))
      have qpos : R / 2 ≤ N / S := by
        refine le_trans ?_ qlo
        have : 1 / 2 ≤ 1 - 201 / 100 * u := by linarith
        have := mul_le_mul_of_nonneg_left this R0.le
        linarith
      have qup : N / S ≤ 2 * R := by
        refine qhi.trans ?_
        have : 1 + 201 / 100 * u ≤ 2 := by linarith
        have := mul_le_mul_of_nonneg_left this R0.le
        linarith
      have qnormal : (2 : ℝ) ^ (-1022 : ℤ) ≤ N / S := by
        refine le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -40)) ?_) qpos
        exact le_trans (by norm_num) (div_le_div_of_nonneg_right Rlo zero_le_two)
      have qsize : |N / S| ≤ 2 ^ (1000 : ℤ) := by
        rw [abs_of_nonneg (le_trans (by linarith) qpos)]
        exact qup.trans (le_trans (mul_le_mul_of_nonneg_left Rhi zero_le_two)
          (le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (60 : ℤ) ≤ 1000))))
      have d := holds.fields.div_ok M f (sfact i).1 (hS ▸ S0.ne') (by rw [v, ← hS]; exact qsize)
      refine ⟨d.1, ?_⟩
      have dv : (M.div_rn (M.mul_rn L0 (tk i)) (M.sub_rn float64One (tk i))).val = M.rn (N / S) := by
        rw [div_rn_val M f (sfact i).1 d.1, v, ← hS]
      rw [dv]
      have e := abs_le.1 (rn_rel_err_pos M qnormal)
      have q0 : 0 ≤ N / S := le_trans (by linarith) qpos
      have m1 := mul_le_mul_of_nonneg_left qhi hu
      have small : u * (R * (1 + 201 / 100 * u)) ≤ 1001 / 1000 * (u * R) := by
        have h2 := mul_le_mul_of_nonneg_left (show 1 + 201 / 100 * u ≤ 1001 / 1000 by linarith) (mul_nonneg hu R0.le)
        linarith
      rw [abs_le]
      have ur : 0 ≤ u * R := mul_nonneg hu R0.le
      constructor
      · have := e.1
        have := qlo
        linarith
      · have := e.2
        have := qhi
        linarith
  have out_ne : ∀ i : Fin (nt + 1), i ≠ Fin.last nt →
      ¬((M.sub_rn float64One (tk i)).IsFin ∧ (M.sub_rn float64One (tk i)).val = 0) := by
    intro i hi h
    have := (inner i hi).1
    rw [h.2] at this
    exact absurd this (by norm_num)
  have out_last : (M.sub_rn float64One (tk (Fin.last nt))).IsFin ∧
      (M.sub_rn float64One (tk (Fin.last nt))).val = 0 := ⟨(sfact _).1, s_last⟩
  refine ⟨fun i => ⟨tfin i, trange i⟩, fun j => ⟨xfin j, xrange j⟩, tmono, xmono, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hf
    dsimp only at hf ⊢
    by_cases hi : i = Fin.last nt
    · subst hi; rw [if_pos out_last] at hf; exact hf.elim
    · rw [if_neg (out_ne i hi)]; exact (radius i hi).2
  · intro i hi
    dsimp only
    rw [if_neg (out_ne i hi)]; exact (radius i hi).1
  · dsimp only
    by_cases h0 : (0 : Fin (nt + 1)) = Fin.last nt
    · rw [h0] at t0; rw [t0] at tl; exact absurd tl (by norm_num)
    · rw [if_neg (out_ne 0 h0)]
      have h := (radius 0 h0).2
      rw [t0, mul_zero, zero_div, mul_zero, sub_zero] at h
      exact abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
  · dsimp only
    rw [if_pos out_last]
  · have pos : ∀ (h w : ℝ), 1 / 10 ^ 12 ≤ w → |h - w / 2| ≤ u * (w / 2) → 0 < h := by
      intro h w hw e
      have w0 : 0 < w := lt_of_lt_of_le (by norm_num) hw
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 2 by linarith) (show 0 ≤ w / 2 by linarith)
      linarith [(abs_le.1 e).1]
    refine ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun i h => s_exact i h,
      fun i => ⟨pos _ _ (tw i) (thalf i).2.1, (thalf i).2.1, (thalf i).2.2⟩,
      fun j => ⟨pos _ _ (xw j) (xhalf j).2, (xhalf j).2⟩, fun i j => ?_⟩
    have ti := thalf i
    have xj := xhalf j
    exact
      { L0_fin := L0f, L0_lo := L0lo, L0_hi := L0hi
        t0_fin := tfin _, t1_fin := tfin _, t0_nonneg := (trange _).1, t1_le := (trange _).2, t_width := tw i
        s0_fin := (sfact _).1, s0_nonneg := (s_range _).1, s0_le := (s_range _).2, s0_err := s_err _
        s1_fin := (sfact _).1, s1_nonneg := (s_range _).1, s1_le := (s_range _).2
        s1_exact := fun h => s_exact _ h.le
        ht_fin := ti.1, ht_err := ti.2.1
        x0_fin := xfin _, x1_fin := xfin _, x0_nonneg := (xrange _).1, x1_le := (xrange _).2, x_width := xw j
        hx_fin := xj.1, hx_err := xj.2 }

/-! ### `radial_phase` (lines 282-284) -/

/-- `radial_phase`, lines 282-284. `r / rc` is a quotient by a number of Python (at most two roundings), the square is
one rounded product (L5), `log1p` of the card has a relative error `4 u` (N11; near 0 an absolute loss is allowed),
and `beta * .5` is formed first, on the host. -/
noncomputable irreducible_def radial_phase (M : ArithModel) (beta rc : Float64Val) {ι : Type} (r : ι → Float64Val) :
    Prog (ι → Float64Val) :=
  Prog.each fun p => do
    let q ← torch_quotient M (r p) rc
    let L ← Lib.approx ((M.mul_rn q q).IsFin ∧ -1 < (M.mul_rn q q).val) (4 * u) ((2 : ℝ) ^ (-1000 : ℤ))
      (Real.log (1 + (M.mul_rn q q).val))
    pure (M.mul_rn (M.mul_rn beta (lit M (1 / 2))) L)

theorem radial_phase.exists_result (M : ArithModel) (beta rc : Float64Val) {ι : Type} (r : ι → Float64Val) :
    ∃ out, out ∈ radial_phase M beta rc r := by
  rw [radial_phase_def]
  refine Prog.exists_each fun p => Prog.exists_bind (exists_torch_quotient M _ _) fun q _ => ?_
  have h1 : u ≤ 4 * u := by linarith [u_nonneg]
  have h2 : etaMin ≤ (2 : ℝ) ^ (-1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  exact Prog.exists_bind (Lib.exists_approx h1 h2) fun _ _ => Prog.exists_pure _

lemma radial_sq (M : ArithModel) {q : Float64Val} (qf : q.IsFin) {z a : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 10 ^ 6)
    (qz : |q.val - z| ≤ 261 / 10 * u * z + 2 * etaMin) (q0 : |q.val| ≤ 2 * 10 ^ 6) (a0 : 0 < a)
    (eta_a : etaMin * 2 ^ 70 ≤ a) :
    (M.mul_rn q q).IsFin ∧ 0 ≤ (M.mul_rn q q).val ∧ |(M.mul_rn q q).val - z ^ 2| ≤ 563 / 10 * u * z ^ 2 + a := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have eta0 := etaMin_pos
  -- the square
  have q2 : |q.val * q.val| ≤ 4 * 10 ^ 12 := by
    rw [abs_mul]
    exact (mul_le_mul q0 q0 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have big2 : (4 * 10 ^ 12 : ℝ) ≤ 2 ^ (1000 : ℤ) :=
    le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (60 : ℤ) ≤ 1000))
  have yy := holds.fields.mul_ok M qf qf (q2.trans big2)
  set y := (M.mul_rn q q).val with hy
  have yv : y = M.rn (q.val * q.val) := mul_rn_val M yy.1
  have y0 : 0 ≤ y := by rw [yv]; exact rn_nonneg M (mul_self_nonneg _)
  have yz : |y - z ^ 2| ≤ 563 / 10 * u * z ^ 2 + a := by
    set d := q.val - z with hd
    have dq : q.val = z + d := by rw [hd]; ring
    have h1 : |q.val * q.val - z ^ 2| ≤ 2 * z * |d| + |d| ^ 2 := by
      have e : q.val * q.val - z ^ 2 = 2 * z * d + d ^ 2 := by rw [dq]; ring
      rw [e]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * z), abs_pow]
    have dz : |d| ≤ 261 / 10 * u * z + 2 * etaMin := qz
    have eta1 : etaMin ≤ u / 10 ^ 40 := holds.fields.eta_le_u
    have h2 : 2 * z * |d| + |d| ^ 2 ≤ 523 / 10 * u * z ^ 2 + a / 4 := by
      have d0 := abs_nonneg d
      have s := pow_le_pow_left₀ d0 dz 2
      have c1 : 2 * z * |d| ≤ 2 * z * (261 / 10 * u * z + 2 * etaMin) :=
        mul_le_mul_of_nonneg_left dz (by linarith)
      have zeta : z * etaMin ≤ 10 ^ 6 * etaMin := mul_le_mul_of_nonneg_right z1 eta0.le
      have s2 : (261 / 10 * u * z + 2 * etaMin) ^ 2 ≤ 1 / 10 * u * z ^ 2 + 8 * etaMin := by
        have e1 : (261 / 10 * u * z + 2 * etaMin) ^ 2 ≤ 2 * (261 / 10 * u * z) ^ 2 + 2 * (2 * etaMin) ^ 2 := by
          nlinarith only [sq_nonneg (261 / 10 * u * z - 2 * etaMin)]
        have e2 : 2 * (261 / 10 * u * z) ^ 2 ≤ 1 / 10 * u * z ^ 2 := by
          have : 2 * (261 / 10) ^ 2 * u ≤ 1 / 10 := by unfold u; norm_num
          have := mul_le_mul_of_nonneg_right this (mul_nonneg hu (sq_nonneg z))
          nlinarith only [this]
        have e3 : 2 * (2 * etaMin) ^ 2 ≤ 8 * etaMin := by
          have := mul_le_mul_of_nonneg_left holds.fields.eta_le_one eta0.le
          nlinarith only [this]
        linarith
      have small : 4 * (10 ^ 6 * etaMin) + 8 * etaMin ≤ a / 4 := by
        have : (4 * 10 ^ 6 + 8) * 4 * etaMin ≤ etaMin * 2 ^ 70 := by
          have := mul_le_mul_of_nonneg_right (show ((4 * 10 ^ 6 + 8) * 4 : ℝ) ≤ 2 ^ 70 by norm_num) eta0.le
          linarith
        linarith
      nlinarith only [c1, s, s2, zeta, small, hu, sq_nonneg z]
    have qq0 : 0 ≤ q.val * q.val := mul_self_nonneg _
    have h3 := yy.2
    rw [abs_of_nonneg qq0] at h3
    have h4 : q.val * q.val ≤ z ^ 2 + (523 / 10 * u * z ^ 2 + a / 4) := by
      have := (abs_le.1 (h1.trans h2)).2
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hu
    have h6 : u * (z ^ 2 + (523 / 10 * u * z ^ 2 + a / 4)) ≤ 2 * u * z ^ 2 + a / 4 := by
      have c : 1 + 523 / 10 * u ≤ 2 := by linarith
      have h7 := mul_le_mul_of_nonneg_right c (mul_nonneg hu (sq_nonneg z))
      have h8 := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (show 0 ≤ a / 4 by linarith)
      linarith
    have h9 : etaMin ≤ a / 4 := by
      have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ 2 ^ 70 by norm_num) eta0.le
      linarith
    have := abs_sub_le y (q.val * q.val) (z ^ 2)
    have h10 := h1.trans h2
    have uz : 0 ≤ u * z ^ 2 := mul_nonneg hu (sq_nonneg z)
    linarith
  exact ⟨yy.1, y0, yz⟩

lemma radial_log {y z a : ℝ} (y0 : 0 ≤ y) (yz : |y - z ^ 2| ≤ 563 / 10 * u * z ^ 2 + a) (a0 : 0 < a)
    (a1 : a ≤ u / 10 ^ 40) : |Real.log (1 + y) - Real.log (1 + z ^ 2)| ≤ 564 / 10 * u + 4 * a := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have uu : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
  set Lz := Real.log (1 + z ^ 2) with hLz
  have key : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → Real.log (1 + s) - Real.log (1 + t) ≤ (s - t) / (1 + t) := by
    intro s t s0 t0
    have s1 : (0 : ℝ) < 1 + s := by linarith
    have t1 : (0 : ℝ) < 1 + t := by linarith
    rw [← Real.log_div s1.ne' t1.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos s1 t1)).trans (le_of_eq ?_)
    field_simp
    ring
  set e := 563 / 10 * u with he
  have e0 : 0 ≤ e := by rw [he]; positivity
  have e1 : e ≤ 1 / 10 ^ 13 := by rw [he]; linarith
  have z20 := sq_nonneg z
  have yz' := abs_le.1 yz
  have c : (e * z ^ 2 + a) ≤ (564 / 10 * u) * ((1 - e) * z ^ 2 + 1 - a) := by
    have h1 : e ≤ (564 / 10 * u) * (1 - e) := by
      rw [he]; nlinarith only [uu, hu]
    have h2 : e * z ^ 2 ≤ (564 / 10 * u) * (1 - e) * z ^ 2 := mul_le_mul_of_nonneg_right h1 z20
    have h3 : a ≤ 564 / 10 * u * (1 - a) := by
      have au : a ≤ u := a1.trans (div_le_self hu (by norm_num))
      have h4 : a ≤ 1 / 2 := by linarith
      have h5 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - a by linarith) (show (0 : ℝ) ≤ 564 / 10 * u by positivity)
      linarith
    linarith
  have den : (0 : ℝ) < (1 - e) * z ^ 2 + 1 - a := by
    have h1 : 0 ≤ (1 - e) * z ^ 2 := mul_nonneg (by linarith) z20
    have au : a ≤ u := a1.trans (div_le_self hu (by norm_num))
    linarith
  have half : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s - t ≤ e * z ^ 2 + a → (1 - e) * z ^ 2 - a ≤ t →
      Real.log (1 + s) - Real.log (1 + t) ≤ 564 / 10 * u := by
    intro s t s0 t0 h1 h2
    refine (key s t s0 t0).trans ?_
    rw [div_le_iff₀ (by linarith)]
    refine h1.trans (c.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  have ylo : (1 - e) * z ^ 2 - a ≤ y := by linarith [yz'.1]
  have zlo : (1 - e) * z ^ 2 - a ≤ z ^ 2 := by
    have := mul_nonneg e0 z20
    linarith
  have h1 := half y (z ^ 2) y0 z20 (by linarith [yz'.2]) zlo
  have h2 := half (z ^ 2) y z20 y0 (by linarith [yz'.1]) ylo
  rw [← hLz] at h1 h2
  rw [abs_le]
  constructor <;> linarith

lemma radial_half (M : ArithModel) {beta : Float64Val} (bf : beta.IsFin) {B h : ℝ} (hB : B = beta.val / 2)
    (B0 : 0 < B) (hv : h = M.rn (beta.val / 2)) : h = B ∨ |h - B| ≤ etaMin := by
  have hu := u_nonneg
  -- `h` against `B`
  have hB' : h = B ∨ |h - B| ≤ etaMin := by
    by_cases normal : (2 : ℝ) ^ (-1021 : ℤ) ≤ beta.val
    · left
      rw [hv, ← hB]
      refine rn_of_unbounded M ?_
      obtain ⟨m, k, hm, hk, em⟩ := isFloat64Unbounded_val bf
      by_cases k1 : -1074 ≤ k - 1
      · have e3 : B = (m : ℝ) * 2 ^ (k - 1) := by
          rw [hB, em, zpow_sub_one₀ two_ne_zero]; ring
        rw [e3]; exact isFloat64Unbounded_dyadic hm k1
      · exfalso
        have k2 : k = -1074 := by omega
        have m1 : (m : ℝ) < 2 ^ 53 := by
          have : m < 2 ^ 53 := lt_of_le_of_lt (le_trans (le_abs_self m) hm) (by norm_num)
          exact_mod_cast this
        have h1 : beta.val < 2 ^ 53 * 2 ^ (-1074 : ℤ) := by
          rw [em, k2]; exact mul_lt_mul_of_pos_right m1 (zpow_pos two_pos _)
        have h2 : (2 : ℝ) ^ 53 * 2 ^ (-1074 : ℤ) = 2 ^ (-1021 : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
        linarith
    · right
      have small : beta.val ≤ 2 ^ (-1021 : ℤ) := (not_le.1 normal).le
      have e1 := abs_rn_sub_le M B
      rw [abs_of_pos B0] at e1
      have h1 : u * B ≤ etaMin / 2 := by
        have h2 : B ≤ 2 ^ (-1022 : ℤ) := by
          have e : (2 : ℝ) ^ (-1021 : ℤ) = 2 * 2 ^ (-1022 : ℤ) := by
            rw [show (-1021 : ℤ) = 1 + -1022 by norm_num, zpow_add₀ two_ne_zero]; norm_num
          rw [hB]; linarith
        rw [etaMin_half_eq_u_mul]
        exact mul_le_mul_of_nonneg_left h2 hu
      rw [hv, ← hB]
      linarith
  exact hB'

lemma radial_err (M : ArithModel) {B Lz h L a : ℝ} (B0 : 0 < B) (Lz0 : 0 ≤ Lz) (Lerr : |L - Lz| ≤ 4 * u * Lz + 566 / 10 * u)
    (L1 : |L| ≤ 30) (hB' : h = B ∨ |h - B| ≤ etaMin) (eta_small : 100 * etaMin ≤ a) :
    |M.rn (h * L) - B * Lz| ≤ B * (57 * u + 51 / 10 * u * Lz) + 2 * a := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have eta0 := etaMin_pos
  have main : |M.rn (h * L) - B * Lz| ≤ B * (57 * u + 51 / 10 * u * Lz) + 2 * a := by
    have e1 := abs_rn_sub_le M (h * L)
    have hBL : |h * L - B * L| ≤ 30 * etaMin := by
      rcases hB' with e | e
      · rw [e, sub_self, abs_zero]; positivity
      · rw [← sub_mul, abs_mul]
        exact (mul_le_mul e L1 (abs_nonneg _) eta0.le).trans (le_of_eq (by ring))
    have BL : |B * L - B * Lz| ≤ B * (4 * u * Lz + 566 / 10 * u) := by
      rw [← mul_sub, abs_mul, abs_of_pos B0]
      exact mul_le_mul_of_nonneg_left Lerr B0.le
    have size : |h * L| ≤ B * Lz + B * (4 * u * Lz + 566 / 10 * u) + 30 * etaMin := by
      have h1 := abs_sub_abs_le_abs_sub (h * L) (B * Lz)
      rw [abs_of_nonneg (mul_nonneg B0.le Lz0)] at h1
      have h2 := abs_sub_le (h * L) (B * L) (B * Lz)
      linarith
    have us : u * |h * L| ≤ B * (u * Lz * (1 + 1 / 10 ^ 10)) + B * (u * u * 57) + etaMin := by
      refine (mul_le_mul_of_nonneg_left size hu).trans ?_
      have h1 : u * (30 * etaMin) ≤ etaMin := by
        have := mul_le_mul_of_nonneg_right (show u * 30 ≤ 1 by linarith) eta0.le
        linarith
      have h2 : u * (4 * u * Lz) ≤ u * Lz * (1 / 10 ^ 10) := by
        have := mul_le_mul_of_nonneg_right (show u * 4 ≤ 1 / 10 ^ 10 by linarith) (mul_nonneg hu Lz0)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 B0.le
      have h4 : B * (u * u * (566 / 10)) ≤ B * (u * u * 57) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg hu hu)) B0.le
      have e : u * (B * Lz + B * (4 * u * Lz + 566 / 10 * u) + 30 * etaMin)
          = B * (u * Lz) + B * (u * (4 * u * Lz)) + B * (u * u * (566 / 10)) + u * (30 * etaMin) := by ring
      rw [e]
      linarith
    have tri1 := abs_sub_le (M.rn (h * L)) (h * L) (B * Lz)
    have tri2 := abs_sub_le (h * L) (B * L) (B * Lz)
    have h57 : B * (u * u * 57) ≤ B * (u / 10 ^ 10) := by
      refine mul_le_mul_of_nonneg_left ?_ B0.le
      have := mul_le_mul_of_nonneg_right (show u * 57 ≤ 1 / 10 ^ 10 by linarith) hu
      linarith
    have room : B * (4 * u * Lz + 566 / 10 * u) + B * (u * Lz * (1 + 1 / 10 ^ 10)) + B * (u / 10 ^ 10)
        ≤ B * (57 * u + 51 / 10 * u * Lz) := by
      have uL : 0 ≤ u * Lz := mul_nonneg hu Lz0
      have : 4 * u * Lz + 566 / 10 * u + u * Lz * (1 + 1 / 10 ^ 10) + u / 10 ^ 10 ≤ 57 * u + 51 / 10 * u * Lz := by
        linarith
      have := mul_le_mul_of_nonneg_left this B0.le
      linarith
    linarith
  exact main

/-- **`radial_phase`** (lines 282-284). For `0 < beta <= 40`, `10 <= rc <= 200`, `0 <= r <= 10^7` and a computed radius
within `24 u r`: the phase is finite, its error is at most `(beta/2)(57 u + 5.1 u log (1 + r^2/rc^2))`, up to
`2^-999` for results below the normal range, and at most `4000 u`. -/
theorem radial_phase.contract (M : ArithModel) {beta rc : Float64Val} (bf : beta.IsFin) (b0 : 0 < beta.val)
    (b1 : beta.val ≤ 40) (cf : rc.IsFin) (c0 : 10 ≤ rc.val) (c1 : rc.val ≤ 200) {ι : Type} (r' : ι → Float64Val)
    {out : ι → Float64Val} (call : out ∈ radial_phase M beta rc r') (p : ι) (rf : (r' p).IsFin) (r : ℝ)
    (r0 : 0 ≤ r) (r1 : r ≤ 10 ^ 7) (re : |(r' p).val - r| ≤ 24 * u * r) :
    (out p).IsFin ∧
      |(out p).val - beta.val / 2 * Real.log (1 + r ^ 2 / rc.val ^ 2)|
        ≤ beta.val / 2 * (57 * u + 51 / 10 * u * Real.log (1 + r ^ 2 / rc.val ^ 2)) + (2 : ℝ) ^ (-999 : ℤ) ∧
      |(out p).val - beta.val / 2 * Real.log (1 + r ^ 2 / rc.val ^ 2)| ≤ 4000 * u := by
  rw [radial_phase_def] at call
  have call := Prog.mem_each.1 call p
  obtain ⟨q, hq, call⟩ := Prog.mem_bind.1 call
  obtain ⟨L, hL, call⟩ := Prog.mem_bind.1 call
  rw [Prog.mem_pure] at call
  rw [call]
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have uu : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
  set a : ℝ := (2 : ℝ) ^ (-1000 : ℤ) with ha
  have a0 : 0 < a := zpow_pos two_pos _
  have a1 : a ≤ u / 10 ^ 40 := by
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -200)) ?_
    unfold u; norm_num
  have eta_a : etaMin * 2 ^ 70 ≤ a := by
    have e : etaMin * 2 ^ 70 = (2 : ℝ) ^ (-1004 : ℤ) := by
      rw [etaMin_eq, ← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
    rw [e]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have eta0 := etaMin_pos
  have re' := abs_le.1 re
  have rc0 : 0 < rc.val := by linarith
  set w := (r' p).val / rc.val with hw
  set z := r / rc.val with hz
  have z0 : 0 ≤ z := div_nonneg r0 rc0.le
  have z1 : z ≤ 10 ^ 6 := by
    rw [hz, div_le_iff₀ rc0]
    have := mul_le_mul_of_nonneg_left c0 (show (0 : ℝ) ≤ 10 ^ 6 by positivity)
    linarith
  have wz : |w - z| ≤ 24 * u * z := by
    have e : w - z = ((r' p).val - r) / rc.val := by rw [hw, hz]; ring
    have e2 : 24 * u * z = 24 * u * r / rc.val := by rw [hz]; ring
    rw [e, e2, abs_div, abs_of_pos rc0]
    exact div_le_div_of_nonneg_right re rc0.le
  have w0 : 0 ≤ w := by
    have h1 := (abs_le.1 wz).1
    have h2 := mul_le_mul_of_nonneg_right (show 24 * u ≤ 1 by linarith) z0
    linarith
  have w1 : w ≤ 2 * 10 ^ 6 := by
    have h1 := (abs_le.1 wz).2
    have h2 := mul_le_mul_of_nonneg_right (show 24 * u ≤ 1 by linarith) z0
    linarith
  -- the quotient
  have big : (2 : ℝ) ^ (60 : ℤ) ≤ 2 ^ (998 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have qq := holds.fields.quot_ok M rf cf
    (le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-900 : ℤ) ≤ 0))
      (by rw [zpow_zero, abs_of_pos rc0]; linarith))
    (by
      rw [abs_of_pos rc0]
      exact c1.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (10 : ℤ) ≤ 900))))
    (by
      rw [← hw, abs_of_nonneg w0]
      exact le_trans w1 (le_trans (by norm_num) big)) hq
  rw [← hw, abs_of_nonneg w0] at qq
  obtain ⟨qf, qe⟩ := qq
  have qz : |q.val - z| ≤ 261 / 10 * u * z + 2 * etaMin := by
    have h1 : (2 * u + u ^ 2) * w ≤ 2001 / 1000 * u * ((1 + 24 * u) * z) := by
      refine mul_le_mul (by nlinarith only [uu, hu]) ?_ w0 (by positivity)
      linarith [(abs_le.1 wz).2]
    have h2 : 2001 / 1000 * u * ((1 + 24 * u) * z) ≤ 21 / 10 * u * z := by
      have h3 : 2001 / 1000 * ((1 + 24 * u)) ≤ 21 / 10 := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hu z0)
      linarith
    have := abs_sub_le q.val w z
    linarith
  have q0 : |q.val| ≤ 2 * 10 ^ 6 := by
    have h1 := abs_sub_abs_le_abs_sub q.val z
    rw [abs_of_nonneg z0] at h1
    have h2 := mul_le_mul_of_nonneg_right (show 261 / 10 * u ≤ 1 / 2 by linarith) z0
    have h3 : etaMin ≤ 1 := holds.fields.eta_le_one
    linarith
  have sqs := radial_sq M qf z0 z1 qz q0 a0 eta_a
  obtain ⟨ysf, y0, yz⟩ := sqs
  set y := (M.mul_rn q q).val with hy
  -- the logarithm
  set Lz := Real.log (1 + z ^ 2) with hLz
  have Lz0 : 0 ≤ Lz := Real.log_nonneg (by linarith [sq_nonneg z])
  have Lz1 : Lz ≤ 28 := by
    have h1 : 1 + z ^ 2 ≤ 2 ^ 40 := by
      have := pow_le_pow_left₀ z0 z1 2
      refine le_trans (add_le_add le_rfl this) (by norm_num)
    have h2 := Real.log_le_log (by positivity : (0 : ℝ) < 1 + z ^ 2) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_lt_d9
    push_cast at h2
    linarith
  have e2 : r ^ 2 / rc.val ^ 2 = z ^ 2 := by rw [hz, div_pow]
  rw [e2, ← hLz]
  have logs : |Real.log (1 + y) - Lz| ≤ 564 / 10 * u + 4 * a := radial_log y0 yz a0 a1
  have Ly0 : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith)
  have au : a ≤ u := a1.trans (div_le_self hu (by norm_num))
  have Ly1 : Real.log (1 + y) ≤ 29 := by
    have := (abs_le.1 logs).2
    linarith
  have omega : (100 : ℝ) ≤ omegaMax / 2 := by
    have : (2 : ℝ) ^ (10 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
    norm_num at this
    linarith
  have Lr := hL ⟨ysf, lt_of_lt_of_le (by norm_num) y0⟩ (by
    rw [abs_of_nonneg Ly0]; linarith)
  rw [abs_of_nonneg Ly0] at Lr
  obtain ⟨Lf, Le⟩ := Lr
  have Lerr : |L.val - Lz| ≤ 4 * u * Lz + 566 / 10 * u := by
    have h1 := abs_sub_le L.val (Real.log (1 + y)) Lz
    have h2 := (abs_le.1 logs).2
    have h3 : 4 * u * Real.log (1 + y) ≤ 4 * u * (Lz + (564 / 10 * u + 4 * a)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 4 * u * (564 / 10 * u + 4 * a) ≤ u / 10 := by
      have c : 4 * (564 / 10 * u + 4 * a) ≤ 1 / 10 := by linarith
      have := mul_le_mul_of_nonneg_left c hu
      linarith
    linarith
  have L1 : |L.val| ≤ 30 := by
    have h1 := abs_sub_abs_le_abs_sub L.val Lz
    rw [abs_of_nonneg Lz0] at h1
    have h2 := mul_le_mul_of_nonneg_left Lz1 (show (0 : ℝ) ≤ 4 * u by positivity)
    linarith
  -- the factor `beta * .5`
  have half_lit : (lit M (1 / 2)).IsFin ∧ (lit M (1 / 2)).val = 1 / 2 := by
    have h : |(1 / 2 : ℝ)| ≤ omegaMax := by
      rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax
    obtain ⟨hf, hv⟩ := lit_val M h
    exact ⟨hf, by rw [hv, rn_of_isFloat64 M isFloat64_half]⟩
  have hb : |beta.val * (lit M (1 / 2)).val| ≤ 2 ^ (1000 : ℤ) := by
    rw [half_lit.2, abs_of_nonneg (by linarith)]
    exact le_trans (by linarith : beta.val * (1 / 2) ≤ 20)
      (le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (10 : ℤ) ≤ 1000)))
  have hh := holds.fields.mul_ok M bf half_lit.1 hb
  set h := (M.mul_rn beta (lit M (1 / 2))).val with hh'
  have hv : h = M.rn (beta.val / 2) := by
    rw [hh', mul_rn_val M hh.1, half_lit.2]; ring_nf
  have h0 : 0 ≤ h := by rw [hv]; exact rn_nonneg M (by linarith)
  have h20 : h ≤ 20 := by
    rw [hv]
    have tw : IsFloat64Unbounded (20 : ℝ) := by
      have := isFloat64Unbounded_int (n := 20) (by norm_num)
      simpa using this
    exact rn_le_of_le M tw (by linarith)
  have hL30 : |h * L.val| ≤ 600 := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul h20 L1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have ff := holds.fields.mul_ok M hh.1 Lf (hL30.trans
    (le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (10 : ℤ) ≤ 1000))))
  refine ⟨ff.1, ?_⟩
  have fv : (M.mul_rn (M.mul_rn beta (lit M (1 / 2))) L).val = M.rn (h * L.val) := by
    rw [mul_rn_val M ff.1, ← hh']
  rw [fv]
  set B := beta.val / 2 with hB
  have B0 : 0 < B := by rw [hB]; linarith
  have B1 : B ≤ 20 := by rw [hB]; linarith
  have p999 : (2 : ℝ) ^ (-999 : ℤ) = 2 * a := by
    rw [ha, show (-999 : ℤ) = 1 + -1000 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have eta_small : 100 * etaMin ≤ a := by
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ 2 ^ 70 by norm_num) eta0.le
    linarith
  have hB' : h = B ∨ |h - B| ≤ etaMin := radial_half M bf hB B0 hv
  have main : |M.rn (h * L.val) - B * Lz| ≤ B * (57 * u + 51 / 10 * u * Lz) + 2 * a :=
    radial_err M B0 Lz0 Lerr L1 hB' eta_small
  have p4 : 0 ≤ (2 : ℝ) ^ (-999 : ℤ) := zpow_nonneg zero_le_two _
  rw [p999]
  refine ⟨main, main.trans ?_⟩
  have h1 : B * (57 * u + 51 / 10 * u * Lz) ≤ 20 * (57 * u + 51 / 10 * u * 28) := by
    refine mul_le_mul B1 (add_le_add le_rfl (mul_le_mul_of_nonneg_left Lz1 (by positivity))) ?_ (by norm_num)
    have := mul_nonneg hu Lz0
    linarith
  linarith

/-! ### `_frobenius_along` (lines 287-289) -/

/-- `_frobenius_along`, lines 287-289: the rounded squares (one rounded product, L5), their sum in some order, the
rounded root. -/
noncomputable irreducible_def _frobenius_along (M : ArithModel) {n : ℕ} (v : Fin n → Float64Val) :
    Prog Float64Val := do
  let s ← Assume.torch.sum M fun i => M.mul_rn (v i) (v i)
  pure (M.sqrt_rn s)

theorem _frobenius_along.exists_result (M : ArithModel) {n : ℕ} (v : Fin n → Float64Val) :
    ∃ r, r ∈ _frobenius_along M v := by
  rw [_frobenius_along_def]
  exact Prog.exists_bind (Assume.torch.exists_sum M _) fun _ _ => Prog.exists_pure _

lemma tree_nan (M : ArithModel) (T : SumTree) (h : Float64Val.nan ∈ T.leafVals) : T.evalRN M = .nan := by
  induction T with
  | leaf v => simp [SumTree.leafVals] at h; simp [SumTree.evalRN, ← h]
  | add t1 t2 ih1 ih2 =>
    simp only [SumTree.leafVals, List.mem_append] at h
    change M.add_rn (t1.evalRN M) (t2.evalRN M) = .nan
    rw [M.add_rn_eq]
    rcases h with h | h
    · rw [ih1 h]; cases t2.evalRN M <;> rfl
    · rw [ih2 h]; cases t1.evalRN M <;> rfl

lemma tree_nni_upper (M : ArithModel) (T : SumTree) (hl : ∀ v ∈ T.leafVals, NonNegOrInf v ∧ v ≠ .nan) :
    (NonNegOrInf (T.evalRN M) ∧ T.evalRN M ≠ .nan) ∧ 1 ≤ T.leafVals.length ∧
      (Float64Val.posInf ∈ T.leafVals → T.evalRN M = .posInf) ∧
      ((T.evalRN M).IsFin → (T.evalRN M).val ≤ (1 + u) ^ (T.leafVals.length - 1)
        * (T.leafVals.map Float64Val.val).sum ∧ 0 ≤ (T.leafVals.map Float64Val.val).sum) := by
  induction T with
  | leaf v =>
    have h := hl v (by simp [SumTree.leafVals])
    refine ⟨h, by simp [SumTree.leafVals], fun m => ?_, fun f => ?_⟩
    · simp [SumTree.leafVals] at m; simp [SumTree.evalRN, ← m]
    · simpa [SumTree.leafVals, SumTree.evalRN] using h.1.2 f
  | add t1 t2 ih1 ih2 =>
    obtain ⟨a1, b1, c1, d1⟩ := ih1 fun v hv => hl v (by simp [SumTree.leafVals, hv])
    obtain ⟨a2, b2, c2, d2⟩ := ih2 fun v hv => hl v (by simp [SumTree.leafVals, hv])
    have nan' : M.add_rn (t1.evalRN M) (t2.evalRN M) ≠ .nan := by
      rw [M.add_rn_eq]
      have h1 := a1.1.1
      have h2 := a2.1.1
      have n1 := a1.2
      have n2 := a2.2
      revert h1 h2 n1 n2
      cases t1.evalRN M <;> cases t2.evalRN M <;> intro h1 h2 n1 n2 <;>
        first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | exact absurd rfl n1
        | exact absurd rfl n2
        | (simp only [ieeeAdd]; unfold roundRNVal; split_ifs <;> simp)
        | simp [ieeeAdd]
    change (NonNegOrInf (M.add_rn (t1.evalRN M) (t2.evalRN M)) ∧ M.add_rn (t1.evalRN M) (t2.evalRN M) ≠ .nan) ∧ _ ∧
      (_ → M.add_rn (t1.evalRN M) (t2.evalRN M) = .posInf) ∧
      ((M.add_rn (t1.evalRN M) (t2.evalRN M)).IsFin → _)
    refine ⟨⟨nonNegOrInf_add_rn M a1.1 a2.1, nan'⟩, by simp [SumTree.leafVals]; omega, fun m => ?_, fun f => ?_⟩
    · simp only [SumTree.leafVals, List.mem_append] at m
      rw [M.add_rn_eq]
      have h1 := a1.1.1
      have h2 := a2.1.1
      have n1 := a1.2
      have n2 := a2.2
      rcases m with m | m
      · rw [c1 m]
        revert h2 n2
        cases t2.evalRN M <;> intro h2 n2 <;> first | exact absurd rfl h2 | exact absurd rfl n2 | rfl
      · rw [c2 m]
        revert h1 n1
        cases t1.evalRN M <;> intro h1 n1 <;> first | exact absurd rfl h1 | exact absurd rfl n1 | rfl
    · have hab := add_rn_isFin_args M f
      obtain ⟨e1, p1⟩ := d1 hab.1
      obtain ⟨e2, p2⟩ := d2 hab.2
      have q1 := a1.1.2 hab.1
      have q2 := a2.1.2 hab.2
      have hu := u_nonneg
      have one : (1 : ℝ) ≤ 1 + u := by linarith
      simp only [SumTree.leafVals, List.length_append, List.map_append, List.sum_append]
      refine ⟨?_, add_nonneg p1 p2⟩
      set n := t1.leafVals.length with hn
      set m := t2.leafVals.length with hm
      have h1 := rn_add_le M (isFloat64Unbounded_val hab.1) (isFloat64Unbounded_val hab.2) (add_nonneg q1 q2)
      change (M.add_rn (t1.evalRN M) (t2.evalRN M)).val ≤ _
      rw [add_rn_val M f]
      refine h1.trans ?_
      have s : n + m - 1 = (n + m - 2) + 1 := by omega
      rw [s, pow_succ', mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [mul_add]
      exact add_le_add (e1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by omega)) p1))
        (e2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by omega)) p2))

lemma tree_len (T : SumTree) : 1 ≤ T.leafVals.length := by
  induction T with
  | leaf w => simp [SumTree.leafVals]
  | add t1 t2 ih1 ih2 =>
    simp only [SumTree.leafVals, List.length_append]
    omega

/-- **`_frobenius_along`** (lines 287-289). The entries are `>= 10^-150`, `+∞` or not a number, at most 9. The result
is not negative. If it is finite, all entries are, and it is within `8 u` of the Euclidean norm. It is not a number if
an entry is not, and `+∞` if no entry is but a square is `+∞` (an entry `+∞`, or a square too large). -/
theorem _frobenius_along.contract (M : ArithModel) {n : ℕ} (n_le : n ≤ 9) (v : Fin n → Float64Val)
    (hv : ∀ i, v i ≠ .negInf ∧ ((v i).IsFin → 1 / 10 ^ 150 ≤ (v i).val)) {f : Float64Val}
    (call : f ∈ _frobenius_along M v) :
    NonNegOrInf f ∧
      (f.IsFin → (∀ i, (v i).IsFin) ∧
        |f.val - Real.sqrt (∑ i, (v i).val ^ 2)| ≤ 8 * u * Real.sqrt (∑ i, (v i).val ^ 2)) ∧
      ((∃ i, v i = .nan) → f = .nan) ∧
      ((∀ i, v i ≠ .nan) → (∃ i, M.mul_rn (v i) (v i) = .posInf) → f = .posInf) ∧
      (∀ i, v i = .posInf → M.mul_rn (v i) (v i) = .posInf) := by
  rw [_frobenius_along_def] at call
  obtain ⟨s, hs, call⟩ := Prog.mem_bind.1 call
  rw [Prog.mem_pure] at call
  subst call
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have small : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 300 := by
    have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    have e : (2 : ℝ) ^ (-1000 : ℤ) = ((2 : ℝ) ^ (1000 : ℕ))⁻¹ := by rw [zpow_neg]; rfl
    rw [e] at h
    rw [one_div]
    refine h.trans (inv_anti₀ (by positivity) ?_)
    rw [show (10 : ℝ) ^ 300 = (10 ^ 3) ^ 100 by rw [← pow_mul], show (2 : ℝ) ^ 1000 = (2 ^ 10) ^ 100 by rw [← pow_mul]]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 100
  -- the squares
  have sqf : ∀ i, NonNegOrInf (M.mul_rn (v i) (v i)) ∧ (v i ≠ .nan → M.mul_rn (v i) (v i) ≠ .nan) ∧
      ((M.mul_rn (v i) (v i)).IsFin → (v i).IsFin ∧ 1 / 10 ^ 150 ≤ (v i).val ∧
        |(M.mul_rn (v i) (v i)).val - (v i).val ^ 2| ≤ u * (v i).val ^ 2) := by
    intro i
    have h := hv i
    refine ⟨?_, ?_, fun f => ?_⟩
    · have nn : NonNegOrInf (v i) := ⟨h.1, fun g => le_trans (by positivity) (h.2 g)⟩
      exact nonNegOrInf_mul_rn M nn nn
    · intro nn
      cases e : v i with
      | finite x hx =>
        rw [M.mul_rn_eq]
        change roundRNVal M.rn M.rn_mem (x * x) ≠ .nan
        unfold roundRNVal; split_ifs <;> simp
      | posInf => rw [M.mul_rn_eq]; simp [ieeeMul]
      | negInf => exact absurd e h.1
      | nan => exact absurd e nn
    · have a := (mul_rn_isFin_args M f).1
      have lo := h.2 a
      refine ⟨a, lo, ?_⟩
      rw [mul_rn_val M f, pow_two (v i).val]
      have nz : (2 : ℝ) ^ (-1022 : ℤ) ≤ (v i).val * (v i).val := by
        have := mul_le_mul lo lo (by positivity) (le_trans (by positivity) lo)
        have e : (1 : ℝ) / 10 ^ 300 = (1 / 10 ^ 150) * (1 / 10 ^ 150) := by
          rw [div_mul_div_comm, one_mul, ← pow_add]
        exact small.trans (e.le.trans this)
      exact rn_rel_err_pos M nz
  have low := Assume.torch.sum_lower M hs fun i => (sqf i).1
  have snn : NonNegOrInf s := low.1
  have out_nn : NonNegOrInf (M.sqrt_rn s) := by
    rw [M.sqrt_rn_eq]
    cases e : s with
    | finite x hx =>
      have x0 : 0 ≤ x := by have := snn.2 (e ▸ trivial); rw [e] at this; exact this
      change NonNegOrInf (if 0 ≤ x then roundRNVal M.rn M.rn_mem (Real.sqrt x) else .nan)
      rw [if_pos x0]
      exact nonNegOrInf_round M (Real.sqrt_nonneg _)
    | posInf => exact ⟨by simp, fun h => h.elim⟩
    | negInf => exact absurd e snn.1
    | nan => exact ⟨by simp, fun h => h.elim⟩
  have tree : (∀ i, v i ≠ .nan) → (∃ i, M.mul_rn (v i) (v i) = .posInf) → s = .posInf := by
    rintro nn ⟨i, hi⟩
    rcases hs with ⟨T, hp, rfl⟩ | ⟨rfl, _⟩
    · have leaves : ∀ w ∈ T.leafVals, NonNegOrInf w ∧ w ≠ .nan := fun w hw => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.1 hw)
        exact ⟨(sqf j).1, (sqf j).2.1 (nn j)⟩
      exact (tree_nni_upper M T leaves).2.2.1 (hp.mem_iff.2 (List.mem_ofFn.2 ⟨i, hi⟩))
    · exact i.elim0
  refine ⟨out_nn, fun f => ?_, fun ⟨i, hi⟩ => ?_, fun nn ex => ?_, fun i hi => ?_⟩
  · have args := sqrt_rn_isFin_args M f
    obtain ⟨fin, lo⟩ := low.2 args.1
    have vf : ∀ i, (v i).IsFin := fun i => ((sqf i).2.2 (fin i)).1
    refine ⟨vf, ?_⟩
    rw [sqrt_rn_val M f]
    set F2 := ∑ i, (v i).val ^ 2 with hF2
    have F20 : 0 ≤ F2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have term : ∀ i, (1 - u) * (v i).val ^ 2 ≤ (M.mul_rn (v i) (v i)).val ∧
        (M.mul_rn (v i) (v i)).val ≤ (1 + u) * (v i).val ^ 2 := by
      intro i
      have h := abs_le.1 ((sqf i).2.2 (fin i)).2.2
      constructor
      · linarith [h.1]
      · linarith [h.2]
    rcases Nat.eq_zero_or_pos n with n0 | npos
    · subst n0
      have s0 : s.val = 0 := by
        rcases hs with ⟨T, hp, rfl⟩ | ⟨_, rfl⟩
        · have : T.leafVals = [] := by
            have := hp.length_eq
            simpa using this
          have l := tree_len T
          rw [this] at l; simp at l
        · rfl
      have F0 : F2 = 0 := by rw [hF2]; simp
      rw [s0, F0, Real.sqrt_zero, rn_zero]; simp
    · have up : s.val ≤ (1 + u) ^ (n - 1) * ∑ i, (M.mul_rn (v i) (v i)).val := by
        rcases hs with ⟨T, hp, rfl⟩ | ⟨h, _⟩
        · have leaves : ∀ w ∈ T.leafVals, NonNegOrInf w ∧ w ≠ .nan := fun w hw => by
            obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.1 hw)
            refine ⟨(sqf j).1, fun e => ?_⟩
            have := fin j
            rw [e] at this; exact this
          have h := ((tree_nni_upper M T leaves).2.2.2 args.1).1
          have len : T.leafVals.length = n := by rw [hp.length_eq, List.length_ofFn]
          have sm : (T.leafVals.map Float64Val.val).sum = ∑ i, (M.mul_rn (v i) (v i)).val := by
            rw [(hp.map _).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
          rwa [len, sm] at h
        · omega
      have sumlo : (1 - u) * F2 ≤ ∑ i, (M.mul_rn (v i) (v i)).val := by
        rw [hF2, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => (term i).1
      have sumhi : ∑ i, (M.mul_rn (v i) (v i)).val ≤ (1 + u) * F2 := by
        rw [hF2, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => (term i).2
      have n8 : n - 1 ≤ 8 := by omega
      have pl : (1 - 8 * u) ≤ (1 - u) ^ (n - 1) := by
        have h1 : (1 - u) ^ 8 ≤ (1 - u) ^ (n - 1) := pow_le_pow_of_le_one one_sub_u_nonneg one_sub_u_le_one n8
        refine le_trans ?_ h1
        have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) 8
        have e1 : (1 : ℝ) + -u = 1 - u := by ring
        rw [e1] at h2
        push_cast at h2; linarith
      have pu : (1 + u) ^ (n - 1) ≤ 1 + 81 / 10 * u := by
        have h1 : (1 + u) ^ (n - 1) ≤ (1 + u) ^ 8 := pow_le_pow_right₀ (by linarith) n8
        refine h1.trans ?_
        have h2 : (1 + u) ^ 2 ≤ 1 + 2001 / 1000 * u := by
          have := mul_le_mul_of_nonneg_right hu1 hu
          nlinarith only [this, hu]
        have h4 : (1 + u) ^ 4 ≤ 1 + 4003 / 1000 * u := by
          have e : (1 + u) ^ 4 = ((1 + u) ^ 2) ^ 2 := by ring
          rw [e]
          refine (pow_le_pow_left₀ (sq_nonneg _) h2 2).trans ?_
          have := mul_le_mul_of_nonneg_right hu1 hu
          nlinarith only [this, hu]
        have e : (1 + u) ^ 8 = ((1 + u) ^ 4) ^ 2 := by ring
        rw [e]
        refine (pow_le_pow_left₀ (by positivity) h4 2).trans ?_
        have := mul_le_mul_of_nonneg_right hu1 hu
        nlinarith only [this, hu]
      have slo : (1 - 9 * u) * F2 ≤ s.val := by
        refine le_trans ?_ lo
        refine le_trans ?_ (mul_le_mul_of_nonneg_left sumlo (pow_nonneg one_sub_u_nonneg _))
        have c : 1 - 9 * u ≤ (1 - 8 * u) * (1 - u) := by nlinarith only [sq_nonneg u]
        have h1 := mul_le_mul_of_nonneg_right pl one_sub_u_nonneg
        have h2 := mul_le_mul_of_nonneg_right (c.trans h1) F20
        linarith
      have shi : s.val ≤ (1 + 92 / 10 * u) * F2 := by
        refine up.trans ?_
        refine (mul_le_mul pu sumhi (Finset.sum_nonneg fun i _ => (((sqf i).1).2 (fin i))) (by positivity)).trans ?_
        have c : (1 + 81 / 10 * u) * (1 + u) ≤ 1 + 92 / 10 * u := by
          have := mul_le_mul_of_nonneg_right hu1 hu
          nlinarith only [this, hu]
        have := mul_le_mul_of_nonneg_right c F20
        linarith
      set F := Real.sqrt F2 with hF
      have F0 : 0 ≤ F := Real.sqrt_nonneg _
      have FF : F ^ 2 = F2 := Real.sq_sqrt F20
      have rlo : (1 - 5 * u) * F ≤ Real.sqrt s.val := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, FF]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ F20) slo
        have := mul_le_mul_of_nonneg_right hu1 hu
        nlinarith only [this, hu]
      have rhi : Real.sqrt s.val ≤ (1 + 5 * u) * F := by
        refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) F0, ?_⟩
        rw [mul_pow, FF]
        refine shi.trans (mul_le_mul_of_nonneg_right ?_ F20)
        nlinarith only [sq_nonneg u, hu]
      rcases eq_or_lt_of_le F0 with z | Fpos
      · rw [← z] at rlo rhi
        rw [mul_zero] at rhi
        have r0 : Real.sqrt s.val = 0 := le_antisymm rhi (Real.sqrt_nonneg _)
        rw [r0, rn_zero, ← z]; simp
      · have Flo : 1 / 10 ^ 151 ≤ F := by
          have i : Fin n := ⟨0, npos⟩
          have h1 : (v i).val ^ 2 ≤ F2 := Finset.single_le_sum (fun j _ => sq_nonneg (v j).val) (Finset.mem_univ i)
          have lo1 := ((sqf i).2.2 (fin i)).2.1
          have : (v i).val ≤ F := by
            rw [hF]; exact Real.le_sqrt_of_sq_le h1
          exact le_trans (by norm_num) (lo1.trans this)
        have h5 : 1 / 2 ≤ 1 - 5 * u := by linarith
        have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt s.val := by
          have h1 := mul_le_mul h5 Flo (by positivity) (by linarith : (0 : ℝ) ≤ 1 - 5 * u)
          have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-600 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
          have h3 : (2 : ℝ) ^ (-600 : ℤ) ≤ 1 / 2 * (1 / 10 ^ 151) := by
            have e : (2 : ℝ) ^ (-600 : ℤ) = ((2 : ℝ) ^ (600 : ℕ))⁻¹ := by rw [zpow_neg]; rfl
            rw [e, div_mul_div_comm, one_mul, one_div]
            refine inv_anti₀ (by positivity) ?_
            have h1 : (2 : ℝ) * 10 ^ 151 ≤ (10 ^ 4) ^ 38 := by
              rw [← pow_mul, show 4 * 38 = 151 + 1 by norm_num, pow_succ, mul_comm (2 : ℝ)]
              exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
            have h2 : ((10 : ℝ) ^ 4) ^ 38 ≤ (2 ^ 14) ^ 38 := pow_le_pow_left₀ (by positivity) (by norm_num) 38
            refine h1.trans (h2.trans ?_)
            rw [← pow_mul]
            exact pow_le_pow_right₀ one_le_two (by norm_num)
          exact h2.trans (h3.trans (h1.trans rlo))
        have e := abs_le.1 (rn_rel_err_pos M normal)
        have m := mul_le_mul_of_nonneg_left rhi hu
        have uuF : u * ((1 + 5 * u) * F) ≤ 1001 / 1000 * (u * F) := by
          have h1 := mul_le_mul_of_nonneg_left (show 1 + 5 * u ≤ 1001 / 1000 by linarith) (mul_nonneg hu F0)
          linarith
        have uF := mul_nonneg hu F0
        rw [abs_le]
        constructor
        · linarith [e.1]
        · linarith [e.2]
  · have : s = .nan := by
      rcases hs with ⟨T, hp, rfl⟩ | ⟨rfl, _⟩
      · refine tree_nan M T (hp.mem_iff.2 (List.mem_ofFn.2 ⟨i, ?_⟩))
        rw [hi, M.mul_rn_eq]; rfl
      · exact i.elim0
    rw [this, M.sqrt_rn_eq]
  · rw [tree nn ex, M.sqrt_rn_eq]
  · rw [hi, M.mul_rn_eq]; rfl

/-! ### `quantities` with `symmetric_part`, lines 270-279 -/

/-- `symmetric_part`, lines 270-273: `(M + M^T) * .5`, part by part. -/
noncomputable def symmetric_part (M : ArithModel) (D : Fin 3 → Fin 3 → ComplexF) : Fin 3 → Fin 3 → ComplexF :=
  fun a b => (M.mul_rn (M.add_rn (D a b).1 (D b a).1) (lit M (1 / 2)),
    M.mul_rn (M.add_rn (D a b).2 (D b a).2) (lit M (1 / 2)))

/-- The four quantities of one point and one harmonic. -/
structure Quantities where
  W : Fin 3 → ComplexF
  O : Fin 3 → ComplexF
  S : Fin 3 → Fin 3 → ComplexF
  G : Fin 9 → ComplexF

/-- The components 6-14 of the amplitudes: the gradient of the velocity, row after row. -/
def gradient {α : Type} (v : Fin 24 → α) (a b : Fin 3) : α := v ⟨6 + 3 * a.val + b.val, by omega⟩

/-- `quantities`, lines 276-279. -/
noncomputable def quantities (M : ArithModel) (v : Fin 24 → ComplexF) : Quantities where
  W i := v ⟨i.val, by omega⟩
  O i := v ⟨3 + i.val, by omega⟩
  S := symmetric_part M (gradient v)
  G i := v ⟨15 + i.val, by omega⟩

lemma add_rn_comm' (M : ArithModel) (a b : Float64Val) : M.add_rn a b = M.add_rn b a := by
  rw [M.add_rn_eq, M.add_rn_eq]
  cases a <;> cases b <;> simp [ieeeAdd, add_comm]

/-- Halving a double loses at most `etaMin / 2`. -/
lemma rn_half (M : ArithModel) {s : ℝ} (hs : IsFloat64Unbounded s) : |M.rn (s / 2) - s / 2| ≤ etaMin / 2 := by
  obtain ⟨m, k, hm, hk, rfl⟩ := hs
  by_cases k1 : -1074 ≤ k - 1
  · have e : (m : ℝ) * 2 ^ k / 2 = (m : ℝ) * 2 ^ (k - 1) := by
      rw [zpow_sub_one₀ two_ne_zero]; ring
    rw [e, rn_of_unbounded M (isFloat64Unbounded_dyadic hm k1), sub_self, abs_zero]
    exact div_nonneg etaMin_nonneg zero_le_two
  · have k2 : k = -1074 := by omega
    subst k2
    have fl : IsFloat64Unbounded (((m / 2 : ℤ) : ℝ) * 2 ^ (-1074 : ℤ)) := by
      refine isFloat64Unbounded_dyadic ?_ le_rfl
      have := abs_le.1 hm
      rw [abs_le]; omega
    refine (M.rn_nearest _ _ fl).trans ?_
    have d : (m : ℤ) = 2 * (m / 2) + m % 2 := by omega
    have r0 : 0 ≤ m % 2 := Int.emod_nonneg _ (by norm_num)
    have r1 : m % 2 ≤ 1 := by omega
    have dr : (m : ℝ) = 2 * ((m / 2 : ℤ) : ℝ) + ((m % 2 : ℤ) : ℝ) := by exact_mod_cast d
    have e : ((m / 2 : ℤ) : ℝ) * 2 ^ (-1074 : ℤ) - (m : ℝ) * 2 ^ (-1074 : ℤ) / 2
        = -(((m % 2 : ℤ) : ℝ) * etaMin / 2) := by
      rw [etaMin_eq]
      linear_combination (-(2 : ℝ) ^ (-1074 : ℤ) / 2) * dr
    have r0' : (0 : ℝ) ≤ ((m % 2 : ℤ) : ℝ) := by exact_mod_cast r0
    have r1' : ((m % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast r1
    rw [e, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg r0' etaMin_nonneg) zero_le_two)]
    have := mul_le_mul_of_nonneg_right r1' etaMin_nonneg
    linarith

/-- One part of one entry of the symmetric part. -/
lemma sym_part_err (M : ArithModel) {a b : Float64Val} (h : (M.mul_rn (M.add_rn a b) (lit M (1 / 2))).IsFin) :
    a.IsFin ∧ b.IsFin ∧ |(M.mul_rn (M.add_rn a b) (lit M (1 / 2))).val - (a.val + b.val) / 2|
      ≤ u * |(M.mul_rn (M.add_rn a b) (lit M (1 / 2))).val| + etaMin := by
  have args := mul_rn_isFin_args M h
  have ab := add_rn_isFin_args M args.1
  have half : (lit M (1 / 2)).val = 1 / 2 := by
    have h : |(1 / 2 : ℝ)| ≤ omegaMax := by
      rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax
    obtain ⟨_, hv⟩ := lit_val M h
    rw [hv, rn_of_isFloat64 M isFloat64_half]
  refine ⟨ab.1, ab.2, ?_⟩
  have sv : (M.add_rn a b).val = M.rn (a.val + b.val) := add_rn_val M args.1
  have hv : (M.mul_rn (M.add_rn a b) (lit M (1 / 2))).val = M.rn ((M.add_rn a b).val / 2) := by
    rw [mul_rn_val M h, half]; ring_nf
  have err : |a.val + b.val - M.rn (a.val + b.val)| ≤ u * |M.rn (a.val + b.val)| :=
    ((Facts.facts M).2.2.2.2 a.val b.val (isFloat64Unbounded_val ab.1) (isFloat64Unbounded_val ab.2)).2.2.2.1
  have he := rn_half M (isFloat64Unbounded_val args.1)
  rw [← hv] at he
  rw [← sv] at err
  set s := (M.add_rn a b).val with hs
  set r := (M.mul_rn (M.add_rn a b) (lit M (1 / 2))).val with hr
  have s2 : |s| ≤ 2 * |r| + etaMin := by
    have h1 := abs_sub_abs_le_abs_sub (s / 2) r
    rw [abs_sub_comm (s / 2), abs_div, abs_two] at h1
    linarith
  have h1 := abs_sub_le r (s / 2) ((a.val + b.val) / 2)
  have h2 : |s / 2 - (a.val + b.val) / 2| = |a.val + b.val - s| / 2 := by
    rw [← sub_div, abs_div, abs_two, abs_sub_comm]
  have h3 := mul_le_mul_of_nonneg_left s2 u_nonneg
  have h4 := mul_le_mul_of_nonneg_right u_lt_one.le etaMin_nonneg
  have eta0 := etaMin_nonneg
  linarith

/-- The Euclidean norm of a finite family. -/
noncomputable def l2 {ι : Type} [Fintype ι] (f : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖f i‖ ^ 2)

lemma l2_eq {ι : Type} [Fintype ι] (f : ι → ℂ) : l2 f = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

lemma l2_add_le {ι : Type} [Fintype ι] (f g : ι → ℂ) : l2 (fun i => f i + g i) ≤ l2 f + l2 g := by
  rw [l2_eq, l2_eq, l2_eq]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ ι) (WithLp.toLp 2 g)

lemma l2_mono {ι : Type} [Fintype ι] {f g : ι → ℂ} (h : ∀ i, ‖f i‖ ≤ ‖g i‖) : l2 f ≤ l2 g :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)

lemma l2_nonneg {ι : Type} [Fintype ι] (f : ι → ℂ) : 0 ≤ l2 f := Real.sqrt_nonneg _

/-- **`quantities`** (lines 276-279, with `symmetric_part`). `W`, `O`, `G` are the components unchanged, `S'` is
exactly symmetric, and its distance from the symmetric part of any exact gradient `D°` is at most the Euclidean sum of
the nine bounds, plus `u |S'|`, plus `10^-320`, when `S'` is finite. -/
theorem quantities.contract (M : ArithModel) (v : Fin 24 → ComplexF) :
    (∀ i, (quantities M v).W i = v ⟨i.val, by omega⟩) ∧ (∀ i, (quantities M v).O i = v ⟨3 + i.val, by omega⟩) ∧
      (∀ i, (quantities M v).G i = v ⟨15 + i.val, by omega⟩) ∧
      (∀ a b, (quantities M v).S a b = (quantities M v).S b a) ∧
      ∀ (v0 : Fin 24 → ℂ) (bd : Fin 24 → ℝ), (∀ c, ‖(v c).val - v0 c‖ ≤ bd c) →
        (∀ a b, ComplexF.IsFin ((quantities M v).S a b)) →
        l2 (fun p : Fin 3 × Fin 3 => ((quantities M v).S p.1 p.2).val - (gradient v0 p.1 p.2 + gradient v0 p.2 p.1) / 2)
          ≤ Real.sqrt (∑ p : Fin 3 × Fin 3, gradient bd p.1 p.2 ^ 2)
            + u * l2 (fun p : Fin 3 × Fin 3 => ((quantities M v).S p.1 p.2).val) + 1 / 10 ^ 320 := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun a b => ?_, fun v0 bd near fin => ?_⟩
  · change symmetric_part M (gradient v) a b = symmetric_part M (gradient v) b a
    unfold symmetric_part
    rw [add_rn_comm' M (gradient v a b).1, add_rn_comm' M (gradient v a b).2]
  set S := fun p : Fin 3 × Fin 3 => ((quantities M v).S p.1 p.2).val with hS
  set D : Fin 3 × Fin 3 → ℂ := fun p => (gradient v p.1 p.2).val with hD
  set D0 : Fin 3 × Fin 3 → ℂ := fun p => gradient v0 p.1 p.2 with hD0
  set sw : (Fin 3 × Fin 3 → ℂ) → (Fin 3 × Fin 3 → ℂ) := fun f p => f (p.2, p.1) with hsw
  set e1 : Fin 3 × Fin 3 → ℂ := fun p => S p - (D p + D (p.2, p.1)) / 2 with he1
  set e2 : Fin 3 × Fin 3 → ℂ := fun p => ((D p - D0 p) + (D (p.2, p.1) - D0 (p.2, p.1))) / 2 with he2
  have split : (fun p : Fin 3 × Fin 3 => S p - (gradient v0 p.1 p.2 + gradient v0 p.2 p.1) / 2)
      = fun p => e1 p + e2 p := by
    funext p
    simp only [he1, he2, hD0]; ring
  change l2 (fun p : Fin 3 × Fin 3 => S p - (gradient v0 p.1 p.2 + gradient v0 p.2 p.1) / 2) ≤ _
  rw [split]
  refine (l2_add_le _ _).trans ?_
  have swap_l2 : ∀ f : Fin 3 × Fin 3 → ℂ, l2 (fun p : Fin 3 × Fin 3 => f (p.2, p.1)) = l2 f := by
    intro f
    unfold l2
    congr 1
    exact Equiv.sum_comp (Equiv.prodComm (Fin 3) (Fin 3)) fun p => ‖f p‖ ^ 2
  have half_l2 : ∀ f : Fin 3 × Fin 3 → ℂ, l2 (fun p => f p / 2) = l2 f / 2 := by
    intro f
    unfold l2
    have e : ∑ p, ‖f p / 2‖ ^ 2 = (∑ p, ‖f p‖ ^ 2) / 2 ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => by rw [norm_div, Complex.norm_two, div_pow]
    rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have second : l2 e2 ≤ Real.sqrt (∑ p : Fin 3 × Fin 3, gradient bd p.1 p.2 ^ 2) := by
    set d : Fin 3 × Fin 3 → ℂ := fun p => D p - D0 p with hd
    have h1 : l2 e2 = l2 (fun p => d p + d (p.2, p.1)) / 2 := half_l2 fun p => d p + d (p.2, p.1)
    have h2 := l2_add_le d fun p => d (p.2, p.1)
    rw [swap_l2 d] at h2
    have h3 : l2 d ≤ Real.sqrt (∑ p : Fin 3 × Fin 3, gradient bd p.1 p.2 ^ 2) := by
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun p _ => ?_)
      exact pow_le_pow_left₀ (norm_nonneg _) (near _) 2
    linarith
  have first : l2 e1 ≤ u * l2 S + 1 / 10 ^ 320 := by
    set g : Fin 3 × Fin 3 → ℂ := fun p => ((u * ‖S p‖ : ℝ) : ℂ) with hg
    set c : Fin 3 × Fin 3 → ℂ := fun _ => ((2 * etaMin : ℝ) : ℂ) with hc
    have entry : ∀ p, ‖e1 p‖ ≤ ‖g p + c p‖ := by
      intro p
      have f := fin p.1 p.2
      have r := sym_part_err M (a := (gradient v p.1 p.2).1) (b := (gradient v p.2 p.1).1) f.1
      have i := sym_part_err M (a := (gradient v p.1 p.2).2) (b := (gradient v p.2 p.1).2) f.2
      have gc : ‖g p + c p‖ = u * ‖S p‖ + 2 * etaMin := by
        have : g p + c p = ((u * ‖S p‖ + 2 * etaMin : ℝ) : ℂ) := by simp only [hg, hc]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        exact add_nonneg (mul_nonneg u_nonneg (norm_nonneg _)) (mul_nonneg zero_le_two etaMin_nonneg)
      rw [gc]
      set z : ℂ := ⟨(S p).re, (S p).im⟩ with hz
      have rre : |(e1 p).re| ≤ u * |(S p).re| + etaMin := by
        have e : (e1 p).re = (S p).re - ((gradient v p.1 p.2).1.val + (gradient v p.2 p.1).1.val) / 2 := by
          simp only [he1, hD, Complex.sub_re, Complex.div_ofNat_re, Complex.add_re]; rfl
        rw [e]; exact r.2.2
      have iim : |(e1 p).im| ≤ u * |(S p).im| + etaMin := by
        have e : (e1 p).im = (S p).im - ((gradient v p.1 p.2).2.val + (gradient v p.2 p.1).2.val) / 2 := by
          simp only [he1, hD, Complex.sub_im, Complex.div_ofNat_im, Complex.add_im]; rfl
        rw [e]; exact i.2.2
      set q : ℂ := ⟨u * |(S p).re|, u * |(S p).im|⟩ with hq
      set t : ℂ := ⟨etaMin, etaMin⟩ with ht
      have eta0 := etaMin_nonneg
      have h1 : ‖e1 p‖ ≤ ‖q + t‖ := by
        rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        rw [Complex.normSq_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im]
        have a1 := mul_self_le_mul_self (abs_nonneg _) rre
        have a2 := mul_self_le_mul_self (abs_nonneg _) iim
        rw [abs_mul_abs_self] at a1 a2
        exact add_le_add a1 a2
      have h2 : ‖q‖ = u * ‖S p‖ := by
        have e : q = (u : ℂ) * ⟨|(S p).re|, |(S p).im|⟩ := by
          apply Complex.ext <;> simp [hq]
        have e2 : ‖(⟨|(S p).re|, |(S p).im|⟩ : ℂ)‖ = ‖S p‖ := by
          rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
          simp only [abs_mul_abs_self]
        rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg u_nonneg, e2]
      have h3 : ‖t‖ ≤ 2 * etaMin := by
        refine (Complex.norm_le_abs_re_add_abs_im t).trans (le_of_eq ?_)
        simp only [ht, abs_of_nonneg eta0]; ring
      exact h1.trans ((norm_add_le _ _).trans (by linarith))
    have h1 := (l2_mono entry).trans (l2_add_le g c)
    have h2 : l2 g = u * l2 S := by
      unfold l2
      have e : ∑ p, ‖g p‖ ^ 2 = u ^ 2 * ∑ p, ‖S p‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [hg, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (mul_nonneg u_nonneg (norm_nonneg _)), mul_pow]
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq u_nonneg]
    have h3 : l2 c ≤ 1 / 10 ^ 320 := by
      unfold l2
      have e : ∑ p : Fin 3 × Fin 3, ‖c p‖ ^ 2 = (6 * etaMin) ^ 2 := by
        simp only [hc, Complex.norm_real, Real.norm_eq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]
        rw [abs_of_nonneg (mul_nonneg zero_le_two etaMin_nonneg)]; push_cast; ring
      rw [e, Real.sqrt_sq (mul_nonneg (by norm_num) etaMin_nonneg), etaMin_eq]
      have e1 : (2 : ℝ) ^ (-1074 : ℤ) = ((2 : ℝ) ^ (1074 : ℕ))⁻¹ := by rw [zpow_neg]; rfl
      have big : (6 : ℝ) * 10 ^ 320 ≤ 2 ^ 1074 := by
        have h1 : (10 : ℝ) ^ 320 = (10 ^ 3) ^ 106 * 100 := by
          rw [← pow_mul, show 320 = 3 * 106 + 2 by norm_num, pow_add]; norm_num
        have h2 : ((10 : ℝ) ^ 3) ^ 106 ≤ (2 ^ 10) ^ 106 := pow_le_pow_left₀ (by positivity) (by norm_num) 106
        have h3 : (2 : ℝ) ^ 1074 = (2 ^ 10) ^ 106 * 2 ^ 14 := by
          rw [← pow_mul, ← pow_add]
        rw [h1, h3]
        have h4 : (6 : ℝ) * 100 ≤ 2 ^ 14 := by norm_num
        have h5 := mul_le_mul h2 h4 (by norm_num) (by positivity)
        calc (6 : ℝ) * ((10 ^ 3) ^ 106 * 100) = (10 ^ 3) ^ 106 * (6 * 100) := by ring
          _ ≤ (2 ^ 10) ^ 106 * 2 ^ 14 := h5
      rw [e1, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact big
    linarith
  linarith

/-! ### `_truncation` (lines 546-558) -/

/-- `torch.log` of the card (N11): relative error `4 u`; `+∞` and "not a number" are handed on. -/
def torch_log (x : Float64Val) : Prog Float64Val := Prog.any fun r =>
  (x.IsFin → 0 < x.val → r.IsFin ∧ |r.val - Real.log x.val| ≤ 4 * u * |Real.log x.val|) ∧
    (x = .posInf → r = .posInf) ∧ (x = .nan → r = .nan)

/-- `torch.ceil`: exact. -/
def torch_ceil (x : Float64Val) : Prog Float64Val := Prog.any fun r =>
  (x.IsFin → r.IsFin ∧ r.val = (⌈x.val⌉ : ℝ)) ∧ (x = .posInf → r = .posInf) ∧ (x = .negInf → r = .negInf) ∧
    (x = .nan → r = .nan)

lemma exists_torch_log (x : Float64Val) : ∃ r, r ∈ torch_log x := by
  obtain ⟨M⟩ := arith_exists
  cases x with
  | finite v hv =>
    by_cases h0 : 0 < v
    · have h := Lib.exists_approx (ok := True) (e := 4 * u) (a := etaMin) (y := Real.log v)
        (by linarith [u_nonneg]) le_rfl
      have big : |Real.log v| ≤ omegaMax / 2 := by
        have lo : (2 : ℝ) ^ (-1074 : ℤ) ≤ v := by
          obtain ⟨m, k, hm, hk, e⟩ := hv.1
          have m0 : 0 < (m : ℝ) := by
            by_contra c
            have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) (zpow_nonneg (zero_le_two (α := ℝ)) k)
            linarith
          have m1 : (1 : ℝ) ≤ m := by
            have : (0 : ℤ) < m := by exact_mod_cast m0
            exact_mod_cast this
          rw [e]
          calc (2 : ℝ) ^ (-1074 : ℤ) = 1 * 2 ^ (-1074 : ℤ) := (one_mul _).symm
            _ ≤ m * 2 ^ k := mul_le_mul m1 (zpow_le_zpow_right₀ one_le_two hk) (zpow_nonneg zero_le_two _) m0.le
        have hi : v ≤ 2 ^ (1024 : ℤ) := ((le_abs_self v).trans hv.2).trans omegaMax_lt_two_zpow.le
        have l2' := Real.log_two_lt_d9
        have l20 : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos one_lt_two).le
        have h1 := Real.log_le_log h0 hi
        have h2 := Real.log_le_log (zpow_pos (two_pos : (0 : ℝ) < 2) _) lo
        rw [Real.log_zpow] at h1 h2
        push_cast at h1 h2
        have : (2000 : ℝ) ≤ omegaMax / 2 := by
          have : (2 : ℝ) ^ (20 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
          norm_num at this; linarith
        refine le_trans (abs_le.2 ⟨?_, ?_⟩) this <;> linarith
      obtain ⟨f, hf⟩ := h
      have r := hf trivial big
      -- a rounded value with relative error
      have h' := Lib.exists_rel (ok := True) (e := 4 * u) (y := Real.log v) (by linarith [u_nonneg])
      refine ⟨lit M (Real.log v), fun _ _ => ?_, by simp, by simp⟩
      have om : (0 : ℝ) ≤ omegaMax := omegaMax_nonneg
      obtain ⟨lf, lv⟩ := lit_val M (x := Real.log v) (big.trans (by linarith))
      refine ⟨lf, ?_⟩
      rw [lv]
      change |M.rn (Real.log v) - Real.log v| ≤ 4 * u * |Real.log v|
      have normal : Real.log v = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |Real.log v| := by
        by_cases h1 : v = 1
        · left; rw [h1, Real.log_one]
        · right
          have far : (2 : ℝ) ^ (-60 : ℤ) ≤ |v - 1| := by
            have hb : IsFloat64Unbounded v := hv.1
            by_contra c
            have c' := not_le.1 c
            have near : |v - 1| < 2 ^ (-54 : ℤ) :=
              lt_of_lt_of_le c' (zpow_le_zpow_right₀ one_le_two (by norm_num))
            have h2 := abs_lt.1 near
            have p54 : (2 : ℝ) ^ (-54 : ℤ) ≤ 1 / 2 := by norm_num
            obtain ⟨m, em⟩ := grid_of_half hb (by
              generalize (2 : ℝ) ^ (-54 : ℤ) = d at h2 p54
              linarith [h2.1]) (by
              by_contra c2
              have vg : 1 < v := not_le.1 c2
              have up : 1 + 2 ^ (-52 : ℤ) ≤ v := by
                have one : IsFloat64Unbounded (1 : ℝ) := isFloat64Unbounded_one
                obtain ⟨m, k, hm, hk, e⟩ := hb
                have kb : -52 ≤ k := by
                  by_contra kc
                  have h3 : (2 : ℝ) ^ k ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
                  have m1 : (m : ℝ) ≤ 2 ^ 53 - 1 := by
                    have : m ≤ 2 ^ 53 - 1 := le_trans (le_abs_self m) hm
                    exact_mod_cast this
                  have h4 : v ≤ (2 ^ 53 - 1) * 2 ^ (-53 : ℤ) := by
                    rw [e]
                    rcases le_total 0 (m : ℝ) with s | s
                    · exact mul_le_mul m1 h3 (zpow_nonneg zero_le_two _) (by norm_num)
                    · exact (mul_nonpos_of_nonpos_of_nonneg s (zpow_nonneg zero_le_two _)).trans (by positivity)
                  have : ((2 : ℝ) ^ 53 - 1) * 2 ^ (-53 : ℤ) ≤ 1 := by norm_num
                  linarith
                obtain ⟨d, hd⟩ : ∃ d : ℕ, k = -52 + d := ⟨(k + 52).toNat, by omega⟩
                have e2 : v = ((m * 2 ^ d : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
                  rw [e, hd, zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring
                have p : (2 : ℝ) ^ (52 : ℕ) * 2 ^ (-52 : ℤ) = 1 := by norm_num
                have gt : (2 : ℤ) ^ 52 < m * 2 ^ d := by
                  have h5 : (2 : ℝ) ^ (52 : ℕ) * 2 ^ (-52 : ℤ) < ((m * 2 ^ d : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
                    rw [p, ← e2]; exact vg
                  exact_mod_cast lt_of_mul_lt_mul_right h5 (zpow_nonneg zero_le_two _)
                have ge : ((2 : ℤ) ^ 52 + 1) ≤ m * 2 ^ d := by omega
                have geR : ((2 : ℝ) ^ (52 : ℕ) + 1) ≤ ((m * 2 ^ d : ℤ) : ℝ) := by exact_mod_cast ge
                have := mul_le_mul_of_nonneg_right geR (zpow_nonneg (zero_le_two (α := ℝ)) (-52))
                rw [add_mul, p, one_mul, ← e2] at this
                exact this
              have q : (2 : ℝ) ^ (-54 : ℤ) < 2 ^ (-52 : ℤ) := zpow_lt_zpow_right₀ one_lt_two (by norm_num)
              linarith [h2.2])
            have p53 : (9007199254740992 : ℝ) * 2 ^ (-53 : ℤ) = 1 := by norm_num
            have ne : (9007199254740992 : ℤ) - m ≠ 0 := by
              intro h0'
              have : m = 9007199254740992 := by omega
              apply h1
              rw [em, this]; push_cast; exact p53
            have ab : (1 : ℝ) ≤ |((9007199254740992 - m : ℤ) : ℝ)| := by
              exact_mod_cast Int.one_le_abs ne
            have dist : |v - 1| = |((9007199254740992 - m : ℤ) : ℝ)| * 2 ^ (-53 : ℤ) := by
              rw [abs_sub_comm]
              have : 1 - v = ((9007199254740992 - m : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
                push_cast; rw [sub_mul, p53, ← em]
              rw [this, abs_mul, abs_of_pos (zpow_pos (two_pos : (0 : ℝ) < 2) _)]
            have := mul_le_mul_of_nonneg_right ab (zpow_nonneg (zero_le_two (α := ℝ)) (-53))
            rw [one_mul, ← dist] at this
            have q : (2 : ℝ) ^ (-60 : ℤ) ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
            linarith
          have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-60 : ℤ) / 2 := by
            have h3 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-61 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
            have h4 : (2 : ℝ) ^ (-61 : ℤ) = 2 ^ (-60 : ℤ) / 2 := by
              rw [show (-61 : ℤ) = -60 - 1 by norm_num, zpow_sub_one₀ two_ne_zero]; ring
            exact h3.trans h4.le
          refine low.trans ?_
          have small : (2 : ℝ) ^ (-60 : ℤ) / 2 ≤ 1 / 2 := by
            have h5 : (2 : ℝ) ^ (-60 : ℤ) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
            rw [zpow_zero] at h5
            exact div_le_div_of_nonneg_right h5 zero_le_two
          have p60 : (0 : ℝ) < 2 ^ (-60 : ℤ) := zpow_pos two_pos _
          generalize (2 : ℝ) ^ (-60 : ℤ) = d at small p60 far ⊢
          rcases le_total v 1 with s | s
          · have h5 := Real.log_le_sub_one_of_pos h0
            rw [abs_of_nonpos (by linarith : v - 1 ≤ 0)] at far
            rw [abs_of_nonpos (by linarith : Real.log v ≤ 0)]
            linarith
          · have h5 := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
            rw [Real.log_inv] at h5
            rw [abs_of_nonneg (by linarith : 0 ≤ v - 1)] at far
            rw [abs_of_nonneg (Real.log_nonneg s)]
            have h6 : 1 - v⁻¹ ≤ Real.log v := by linarith
            refine le_trans ?_ h6
            rcases le_total v 2 with t | t
            · have e : 1 - v⁻¹ = (v - 1) / v := by field_simp
              rw [e, div_le_div_iff₀ two_pos h0]
              have m1 := mul_le_mul_of_nonneg_left t p60.le
              linarith
            · have : v⁻¹ ≤ 1 / 2 := by
                rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos t
              linarith
      refine (rn_rel_err M normal).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      linarith [u_nonneg]
    · exact ⟨.nan, fun _ c => absurd c h0, by simp, by simp⟩
  | posInf => exact ⟨.posInf, fun c => c.elim, fun _ => rfl, by simp⟩
  | negInf => exact ⟨.nan, fun c => c.elim, by simp, by simp⟩
  | nan => exact ⟨.nan, fun c => c.elim, by simp, fun _ => rfl⟩

lemma exists_torch_ceil (x : Float64Val) : ∃ r, r ∈ torch_ceil x := by
  cases x with
  | finite v hv =>
    have fl : IsFloat64 ((⌈v⌉ : ℤ) : ℝ) := by
      obtain ⟨m, k, hm, hk, e⟩ := hv.1
      by_cases k0 : 0 ≤ k
      · obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d := ⟨k.toNat, by omega⟩
        have ev : v = ((m * 2 ^ d : ℤ) : ℝ) := by rw [e, zpow_natCast]; push_cast; ring
        have c : ((⌈v⌉ : ℤ) : ℝ) = v := by rw [ev, Int.ceil_intCast]
        rw [c]; exact hv
      · have half : |v| ≤ 2 ^ 52 := by
          have h1 : (2 : ℝ) ^ k ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
          have m1 : |(m : ℝ)| ≤ 2 ^ 53 := by
            have : |m| ≤ 2 ^ 53 := le_trans hm (by norm_num)
            exact_mod_cast this
          rw [e, abs_mul, abs_of_pos (zpow_pos (two_pos : (0 : ℝ) < 2) k)]
          exact (mul_le_mul m1 h1 (zpow_nonneg zero_le_two _) (by positivity)).trans (by norm_num)
        have h2 := abs_le.1 half
        have c1 : ⌈v⌉ ≤ 2 ^ 52 := Int.ceil_le.2 (by push_cast; linarith [h2.2])
        have c2 : -(2 ^ 52) ≤ ⌈v⌉ := by
          have h3 : ((-(2 ^ 52) : ℤ) : ℝ) ≤ (⌈v⌉ : ℝ) := by
            push_cast; linarith [h2.1, Int.le_ceil v]
          exact_mod_cast h3
        refine isFloat64_int (le_trans (abs_le.2 ⟨c2, c1⟩) (by norm_num))
    exact ⟨.finite _ fl, fun _ => ⟨trivial, rfl⟩, by simp, by simp, by simp⟩
  | posInf => exact ⟨.posInf, fun c => c.elim, fun _ => rfl, by simp, by simp⟩
  | negInf => exact ⟨.negInf, fun c => c.elim, by simp, fun _ => rfl, by simp⟩
  | nan => exact ⟨.nan, fun c => c.elim, by simp, by simp, fun _ => rfl⟩

/-- `clamp(min=a)` of PyTorch: "not a number" stays. -/
noncomputable def clampLow (a x : Float64Val) : Float64Val := open Classical in if Float64Val.lt x a then a else x

/-- `clamp(max=a)` of PyTorch. -/
noncomputable def clampHigh (a x : Float64Val) : Float64Val := open Classical in if Float64Val.lt a x then a else x

/-- `min` over one axis with its place (lines 554): the entry at `at`, which is "not a number" or not above any
other; "not a number" is handed on (L6). -/
def torch_argmin {n : ℕ} (x : Fin n → Float64Val) : Prog (Fin n) :=
  Prog.any fun a => (x a = .nan ∨ ∀ i, (x a).le (x i)) ∧ ((∃ i, x i = .nan) → x a = .nan)

lemma exists_torch_argmin {n : ℕ} (hn : 0 < n) (x : Fin n → Float64Val) : ∃ a, a ∈ torch_argmin x := by
  by_cases hnan : ∃ i, x i = .nan
  · obtain ⟨i, hi⟩ := hnan
    exact ⟨i, Or.inl hi, fun _ => hi⟩
  · let e : Float64Val → EReal := fun | .finite v _ => (v : EReal) | .posInf => ⊤ | .negInf => ⊥ | .nan => ⊥
    have he : ∀ a b : Float64Val, a ≠ .nan → b ≠ .nan → e a ≤ e b → a.le b := by
      intro a b ha hb h
      rcases a with ⟨v, hv⟩ | _ | _ | _ <;> rcases b with ⟨w, hw⟩ | _ | _ | _ <;> simp_all [e, Float64Val.le]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨a, ha⟩ := Finite.exists_min fun i => e (x i)
    exact ⟨a, Or.inr fun j => he _ _ (fun h => hnan ⟨a, h⟩) (fun h => hnan ⟨j, h⟩) (ha j), fun h => absurd h hnan⟩

/-- What `_truncation` computes for one variable and one piece; `tol` is the row `tol / (2 or 12)`. -/
noncomputable irreducible_def truncation_at (M : ArithModel) {H : ℕ} (maj : Fin 6 → Fin H → Fin 4 → Float64Val)
    (w : Fin 2 → Fin H → Float64Val) (target : Fin 2 → Fin 4 → Float64Val) (rho_e log_rho : Fin 6 → Float64Val) :
    Prog (Float64Val × (Fin H → Fin 4 → Float64Val)) := do
  let ok : Fin 6 → Prop := fun k => ∀ h q, (maj k h q).IsFin
  let maj' : Fin 6 → Fin H → Fin 4 → Float64Val := fun k h q =>
    open Classical in if ok k then maj k h q else float64Zero
  let sums ← Prog.each fun k => Prog.each fun g => Prog.each fun q =>
    Assume.torch.sum M fun h => M.mul_rn (maj' k h q) (w g h)
  let grouped : Fin 6 → Fin 2 → Fin 4 → Float64Val := fun k g q =>
    open Classical in if ok k then sums k g q else .posInf
  let ratio : Fin 6 → Fin (2 * 4) → Float64Val := fun k n =>
    clampLow float64One (M.div_rn (M.div_rn (M.mul_rn float64Two
      (grouped k (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2)) (M.sub_rn (rho_e k) float64One))
      (target (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2))
  let logs ← Prog.each fun k => Prog.each fun n => torch_log (ratio k n)
  let amax ← Prog.each fun k => Assume.torch.max (logs k)
  let deg ← Prog.each fun k => do
    let c ← torch_ceil (M.div_rn (amax k) (log_rho k))
    pure (clampLow float64Two c)
  let chosen ← torch_argmin deg
  let decay ← Prog.each fun k => Lib.rel
    ((clampHigh (lit M 300) (M.mul_rn (deg k) (log_rho k))).IsFin) (100 * u)
    (Real.exp (-(clampHigh (lit M 300) (M.mul_rn (deg k) (log_rho k))).val))
  pure (deg chosen, fun h q => M.mul_rn (M.mul_rn (M.div_rn (M.mul_rn float64Two (maj' chosen h q))
    (M.sub_rn (rho_e chosen) float64One)) (decay chosen)) (one_plus M (1 / 10 ^ 12)))

/-- `_truncation`, lines 546-558, for both variables and all pieces. -/
noncomputable def _truncation (M : ArithModel) {π : Type} {H : ℕ}
    (maj : Fin 2 → Fin 6 → π → Fin H → Fin 4 → Float64Val) (w : Fin 2 → Fin H → Float64Val)
    (tol : Fin 2 → Fin 4 → Float64Val) (rho_e log_rho : Fin 6 → Float64Val) :
    Prog (Fin 2 → π → Float64Val × (Fin H → Fin 4 → Float64Val)) :=
  Prog.each fun v => Prog.each fun p =>
    truncation_at M (fun k => maj v k p) w
      (fun g q => M.div_rn (tol g q) (lit M (if v = 0 then 2 else 12))) rho_e log_rho

theorem truncation_at.exists_result (M : ArithModel) {H : ℕ} (maj : Fin 6 → Fin H → Fin 4 → Float64Val)
    (w : Fin 2 → Fin H → Float64Val) (target : Fin 2 → Fin 4 → Float64Val) (rho_e log_rho : Fin 6 → Float64Val) :
    ∃ r, r ∈ truncation_at M maj w target rho_e log_rho := by
  rw [truncation_at_def]
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
    Assume.torch.exists_sum M _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => exists_torch_log _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_max (by norm_num) _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ =>
    Prog.exists_bind (exists_torch_ceil _) fun _ _ => Prog.exists_pure _) fun _ _ => ?_
  refine Prog.exists_bind (exists_torch_argmin (by norm_num) _) fun _ _ => ?_
  have h : u ≤ 100 * u := by linarith [u_nonneg]
  exact Prog.exists_bind (Prog.exists_each fun _ => Lib.exists_rel h) fun _ _ => Prog.exists_pure _

theorem _truncation.exists_result (M : ArithModel) {π : Type} {H : ℕ}
    (maj : Fin 2 → Fin 6 → π → Fin H → Fin 4 → Float64Val) (w : Fin 2 → Fin H → Float64Val)
    (tol : Fin 2 → Fin 4 → Float64Val) (rho_e log_rho : Fin 6 → Float64Val) :
    ∃ r, r ∈ _truncation M maj w tol rho_e log_rho :=
  Prog.exists_each fun _ => Prog.exists_each fun _ => truncation_at.exists_result M _ _ _ _ _

/-- The terms after degree `n` of the Chebyshev series of a function that is analytic near the ellipse `E_κ` and at
most `B` on its boundary. -/
lemma cheb_tail {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {κ B : ℝ} {U : Set ℂ}
    {f : ℂ → E} (κ1 : 1 < κ) (B0 : 0 ≤ B) (hU : IsOpen U) (sub : bernsteinRegion κ ⊆ U) (hf : AnalyticOnNhd ℂ f U)
    (bound : ∀ z ∈ bernsteinEllipse κ, ‖f z‖ ≤ B) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖f (x : ℂ) - ∑ k ∈ Finset.range (n + 1), (Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) • chebCoeff κ f k‖
      ≤ 2 * B * (κ ^ n)⁻¹ / (κ - 1) := by
  obtain ⟨series, _, _, coeff⟩ := NSOrbit.sup_46a E κ B U f κ1 B0 hU sub hf bound
  have s := series x hx
  set g := fun k : ℕ => (Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) • chebCoeff κ f k with hg
  have κ0 : 0 < κ := by linarith
  set q := κ⁻¹ with hq
  have q0 : 0 ≤ q := inv_nonneg.2 κ0.le
  have q1 : q < 1 := inv_lt_one_of_one_lt₀ κ1
  have term : ∀ k, ‖g (k + (n + 1))‖ ≤ 2 * B * q ^ (n + 1) * q ^ k := by
    intro k
    have c := coeff (k + (n + 1)) (by omega)
    have t : ‖(Chebyshev.T ℂ ((k + (n + 1) : ℕ) : ℤ)).eval (x : ℂ)‖ ≤ 1 := by
      rw [← Chebyshev.complex_ofReal_eval_T, Complex.norm_real, Real.norm_eq_abs]
      exact Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hx)
    have p : κ ^ (-((k + (n + 1) : ℕ) : ℤ)) = q ^ (n + 1) * q ^ k := by
      rw [zpow_neg, zpow_natCast, hq, ← pow_add, inv_pow, add_comm k]
    simp only [hg]
    rw [norm_smul]
    refine (mul_le_mul t c (norm_nonneg _) zero_le_one).trans (le_of_eq ?_)
    rw [one_mul, p]; ring
  have geo : HasSum (fun k => 2 * B * q ^ (n + 1) * q ^ k) (2 * B * q ^ (n + 1) * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one q0 q1).mul_left _
  have tail : HasSum (fun k => g (k + (n + 1))) (f (x : ℂ) - ∑ k ∈ Finset.range (n + 1), g k) :=
    (hasSum_nat_add_iff' (n + 1)).2 s
  have h := tail.norm_le_of_bounded geo term
  refine h.trans (le_of_eq ?_)
  have κ10 : κ - 1 ≠ 0 := by linarith
  have e : (1 - q)⁻¹ = κ / (κ - 1) := by
    rw [hq]; field_simp
  rw [e, hq, pow_succ, inv_pow]
  field_simp

/-- **`_truncation`** (lines 546-558). The weights are finite and `>= 0`; `rho_e` holds numbers in `[3/2, 15]` and
`log_rho` their logarithms within `4 u`; `tol` has no entry below `10^-10` but `+∞` and "not a number" (line 601:
`ABS_TOL`); the majorants are `>= 0`, `+∞` or not a number. For each variable and piece: the degree is not a number,
`+∞` or a whole number `>= 2`; the errors are `>= 0`; and if the degree `n` is finite, one of the six ellipses `κ` has
finite majorants `B`, `e >= 2 B κ^-n / (κ - 1) - 2^-1000`, and every function that is analytic near `E_κ` and at most
`B` on its boundary is within `e + 2^-1000` of its Chebyshev series up to degree `n`, on all of `[-1, 1]`. -/
theorem _truncation.contract (M : ArithModel) {π : Type} {H : ℕ}
    (maj : Fin 2 → Fin 6 → π → Fin H → Fin 4 → Float64Val) (w : Fin 2 → Fin H → Float64Val)
    (tol : Fin 2 → Fin 4 → Float64Val) (rho_e log_rho : Fin 6 → Float64Val)
    (wok : ∀ g h, (w g h).IsFin ∧ 0 ≤ (w g h).val) (maj_ok : ∀ v k p h q, NonNegOrInf (maj v k p h q))
    (rho_ok : ∀ k, (rho_e k).IsFin ∧ 3 / 2 ≤ (rho_e k).val ∧ (rho_e k).val ≤ 15)
    (log_ok : ∀ k, (log_rho k).IsFin ∧ |(log_rho k).val - Real.log (rho_e k).val| ≤ 4 * u * Real.log (rho_e k).val)
    (tol_ok : ∀ g q, tol g q ≠ .negInf ∧ ((tol g q).IsFin → 1 / 10 ^ 10 ≤ (tol g q).val))
    {out : Fin 2 → π → Float64Val × (Fin H → Fin 4 → Float64Val)}
    (call : out ∈ _truncation M maj w tol rho_e log_rho) (v : Fin 2) (p : π) :
    ((out v p).1 = .nan ∨ (out v p).1 = .posInf ∨
        ((out v p).1.IsFin ∧ ∃ n : ℕ, 2 ≤ n ∧ (out v p).1.val = n)) ∧
      (∀ n : ℕ, (out v p).1.IsFin → (out v p).1.val = n →
        ∃ k : Fin 6, (∀ h q, (maj v k p h q).IsFin) ∧ ∀ h q,
          NonNegOrInf ((out v p).2 h q) ∧ UpperOf ((out v p).2 h q)
              (2 * (maj v k p h q).val * ((rho_e k).val ^ n)⁻¹ / ((rho_e k).val - 1) - (2 : ℝ) ^ (-1000 : ℤ)) ∧
            (((out v p).2 h q).IsFin → ∀ (m : ℕ) (U : Set ℂ) (f : ℂ → EuclideanSpace ℂ (Fin m)), IsOpen U →
              bernsteinRegion (rho_e k).val ⊆ U → AnalyticOnNhd ℂ f U →
              (∀ z ∈ bernsteinEllipse (rho_e k).val, ‖f z‖ ≤ (maj v k p h q).val) →
              ∀ x ∈ Set.Icc (-1 : ℝ) 1,
                ‖f (x : ℂ) - ∑ j ∈ Finset.range (n + 1),
                    (Chebyshev.T ℂ (j : ℤ)).eval (x : ℂ) • chebCoeff (rho_e k).val f j‖
                  ≤ ((out v p).2 h q).val + (2 : ℝ) ^ (-1000 : ℤ))) := by
  have call := Prog.mem_each.1 (Prog.mem_each.1 call v) p
  rw [truncation_at_def] at call
  obtain ⟨sums, hsums, call⟩ := Prog.mem_bind.1 call
  obtain ⟨logs, hlogs, call⟩ := Prog.mem_bind.1 call
  obtain ⟨amax, hamax, call⟩ := Prog.mem_bind.1 call
  obtain ⟨deg, hdeg, call⟩ := Prog.mem_bind.1 call
  obtain ⟨c, hc, call⟩ := Prog.mem_bind.1 call
  obtain ⟨decay, hdecay, call⟩ := Prog.mem_bind.1 call
  rw [Prog.mem_pure] at call
  rw [call]
  dsimp only
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have one_f : float64One.IsFin := isFin_float64One
  have two_f : float64Two.IsFin := isFin_float64Two
  -- `2` as a smallest degree
  have degree : ∀ k, deg k = .nan ∨ deg k = .posInf ∨ ((deg k).IsFin ∧ ∃ n : ℕ, 2 ≤ n ∧ (deg k).val = n) := by
    intro k
    have h := Prog.mem_each.1 hdeg k
    obtain ⟨c0, hc0, h⟩ := Prog.mem_bind.1 h
    rw [Prog.mem_pure] at h
    rw [h]
    have two : ∀ {x : Float64Val}, x = float64Two → x.IsFin ∧ ∃ n : ℕ, 2 ≤ n ∧ x.val = n := by
      intro x e; subst e; exact ⟨two_f, 2, le_rfl, by rw [val_float64Two]; norm_num⟩
    set y := M.div_rn (amax k) (log_rho k) with hy
    unfold clampLow
    cases e : y with
    | nan =>
      left
      have := hc0.2.2.2 e
      rw [this, if_neg (by exact id)]
    | posInf =>
      right; left
      have := hc0.2.1 e
      rw [this, if_neg (by exact id)]
    | negInf =>
      right; right
      have := hc0.2.2.1 e
      rw [this, if_pos (by trivial)]
      exact two rfl
    | finite x hx =>
      right; right
      obtain ⟨cf, cv⟩ := hc0.1 (e ▸ trivial)
      split_ifs with lt
      · exact two rfl
      · obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin cf
        have two_le : (2 : ℝ) ≤ c0.val := by
          rw [ez] at lt ⊢
          exact not_lt.1 lt
        rw [e] at cv
        have ci : (2 : ℤ) ≤ ⌈x⌉ := by
          have : (2 : ℝ) ≤ (⌈x⌉ : ℝ) := two_le.trans (le_of_eq cv)
          exact_mod_cast this
        refine ⟨cf, ⌈x⌉.toNat, by omega, cv.trans ?_⟩
        have : ((⌈x⌉.toNat : ℤ)) = ⌈x⌉ := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this.symm
  refine ⟨degree c, fun n nf nv => ?_⟩
  -- the chosen ellipse has finite majorants
  have logr : ∀ k, 4 / 10 ≤ (log_rho k).val ∧ (log_rho k).val ≤ 3 := by
    intro k
    have r := rho_ok k
    have l := log_ok k
    have l32 : (405 : ℝ) / 1000 ≤ Real.log (3 / 2) := by
      have h := Real.le_log_iff_exp_le (x := 405 / 1000) (y := 3 / 2) (by norm_num)
      rw [h]
      have b := Real.exp_bound' (x := 405 / 1000) (by norm_num) (by norm_num) (n := 6) (by norm_num)
      refine b.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have l15 : Real.log 15 ≤ 28 / 10 := by
      have h1 : Real.log 15 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      have h2 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      have h3 := Real.log_two_lt_d9
      linarith
    have lo : 405 / 1000 ≤ Real.log (rho_e k).val := l32.trans (Real.log_le_log (by norm_num) r.2.1)
    have hi : Real.log (rho_e k).val ≤ 28 / 10 := (Real.log_le_log (by linarith [r.2.1]) r.2.2).trans l15
    have e := abs_le.1 l.2
    have m := mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ 4 * u by positivity)
    constructor
    · linarith [e.1]
    · linarith [e.2]
  have nnlog : ∀ k m, logs k m = .nan ∨ logs k m = .posInf ∨ ((logs k m).IsFin ∧ 0 ≤ (logs k m).val) := by
    intro k m
    have h := Prog.mem_each.1 (Prog.mem_each.1 hlogs k) m
    have key : ∀ x : Float64Val, logs k m ∈ torch_log (clampLow float64One x) →
        logs k m = .nan ∨ logs k m = .posInf ∨ ((logs k m).IsFin ∧ 0 ≤ (logs k m).val) := by
      intro x h
      unfold clampLow at h
      cases x with
      | nan => left; rw [if_neg (by exact id)] at h; exact h.2.2 rfl
      | posInf => right; left; rw [if_neg (by exact id)] at h; exact h.2.1 rfl
      | negInf =>
        right; right
        rw [if_pos (by trivial)] at h
        have := h.1 one_f (by rw [val_float64One]; exact one_pos)
        rw [val_float64One, Real.log_one, abs_zero, mul_zero] at this
        refine ⟨this.1, ?_⟩
        have := abs_nonpos_iff.1 this.2
        linarith
      | finite y hy =>
        right; right
        have ge1 : ∀ z : Float64Val, z.IsFin → 1 ≤ z.val → z ∈ Prog.any (fun _ => True) → logs k m ∈ torch_log z →
            (logs k m).IsFin ∧ 0 ≤ (logs k m).val := by
          intro z zf z1 _ hl
          have r := hl.1 zf (by linarith)
          have l0 := Real.log_nonneg z1
          rw [abs_of_nonneg l0] at r
          refine ⟨r.1, ?_⟩
          have e := (abs_le.1 r.2).1
          have m1 := mul_le_mul_of_nonneg_right (show 4 * u ≤ 1 by linarith) l0
          linarith
        split_ifs at h with lt
        · exact ge1 _ one_f (by rw [val_float64One]) trivial h
        · refine ge1 _ (by exact trivial) ?_ trivial h
          exact not_lt.1 lt
    exact key _ h
  have allfin : ∀ h q, (maj v c p h q).IsFin := by
    by_contra bad
    -- the degree at `c` is finite, so all eight logarithms are
    have dc : (deg c).IsFin := nf
    have hmax := Prog.mem_each.1 hamax c
    have amf : (amax c).IsFin := by
      have h := Prog.mem_each.1 hdeg c
      obtain ⟨c0, hc0, h⟩ := Prog.mem_bind.1 h
      rw [Prog.mem_pure] at h
      obtain ⟨i, ei⟩ := hmax.1
      have l0 := logr c
      rcases nnlog c i with e | e | ⟨e, _⟩
      · exfalso
        have q : M.div_rn (amax c) (log_rho c) = .nan := by rw [ei, e, M.div_rn_nan_left]
        have := hc0.2.2.2 q
        rw [this] at h
        unfold clampLow at h
        rw [if_neg (by exact id)] at h
        rw [h] at dc; exact dc
      · exfalso
        have q : M.div_rn (amax c) (log_rho c) = .posInf := by
          obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin (log_ok c).1
          have zpos : 0 < z := by
            have := l0.1; rw [ez] at this; exact lt_of_lt_of_le (by norm_num) this
          rw [ei, e, ez, M.div_rn_posInf_fin_ne z hz zpos.ne', if_pos zpos]
        have := hc0.2.1 q
        rw [this] at h
        unfold clampLow at h
        rw [if_neg (by exact id)] at h
        rw [h] at dc; exact dc
      · rw [ei]; exact e
    have logfin : ∀ m, (logs c m).IsFin := by
      intro m
      rcases hmax.2 with e | e
      · rw [e] at amf; exact amf.elim
      · have h := e m
        obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin amf
        rcases nnlog c m with g | g | ⟨g, _⟩
        · rw [g, ez] at h; exact h.elim
        · rw [g, ez] at h; exact h.elim
        · exact g
    have h := Prog.mem_each.1 (Prog.mem_each.1 hlogs c) (finProdFinEquiv (0, 0))
    have lf := logfin (finProdFinEquiv (0, 0))
    simp only [Equiv.symm_apply_apply, if_neg bad] at h
    have r := rho_ok c
    have dk : (M.sub_rn (rho_e c) float64One).IsFin ∧ 0 < (M.sub_rn (rho_e c) float64One).val := by
      have s : |(rho_e c).val - float64One.val| ≤ 2 ^ (1000 : ℤ) := by
        rw [val_float64One, abs_of_nonneg (by linarith [r.2.1])]
        refine le_trans (show (rho_e c).val - 1 ≤ 2 ^ (4 : ℤ) by norm_num; linarith [r.2.2]) ?_
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have f := holds.fields.sub_ok M r.1 one_f s
      rw [val_float64One] at f
      refine ⟨f.1, ?_⟩
      have h0 : (0 : ℝ) ≤ (rho_e c).val - 1 := by linarith [r.2.1]
      rw [abs_of_nonneg h0] at f
      have e := (abs_le.1 f.2).1
      have m1 := mul_le_mul_of_nonneg_right (show u ≤ 1 / 2 by linarith) h0
      linarith [r.2.1]
    have inf2 : M.mul_rn float64Two .posInf = .posInf := by
      rw [M.mul_rn_eq]
      change ieeeMul _ (.finite 2 _) .posInf = .posInf
      simp [ieeeMul]
    have inf3 : M.div_rn .posInf (M.sub_rn (rho_e c) float64One) = .posInf := by
      obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin dk.1
      have zpos : 0 < z := by have := dk.2; rwa [ez] at this
      rw [ez, M.div_rn_posInf_fin_ne z hz zpos.ne', if_pos zpos]
    rw [inf2, inf3] at h
    have tg : ∀ t : Float64Val, t ≠ .negInf → (t.IsFin → 1 / 10 ^ 10 ≤ t.val) → ∀ d : ℝ, d = 2 ∨ d = 12 →
        M.div_rn .posInf (M.div_rn t (lit M d)) = .nan ∨ M.div_rn .posInf (M.div_rn t (lit M d)) = .posInf := by
      intro t tn tlo d hd
      have dl : (lit M d).IsFin ∧ (lit M d).val = d := by
        rcases hd with rfl | rfl
        · simpa using holds.fields.lit_nat M (k := 2) (by norm_num)
        · simpa using holds.fields.lit_nat M (k := 12) (by norm_num)
      have d0 : 0 < d ∧ d ≤ 12 := by rcases hd with rfl | rfl <;> norm_num
      obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin dl.1
      have zd : z = d := by have := dl.2; rwa [ez] at this
      cases e : t with
      | nan => left; rw [M.div_rn_nan_left, M.div_rn_nan_right]
      | negInf => exact absurd e tn
      | posInf =>
        left
        have zpos : 0 < z := by rw [zd]; exact d0.1
        rw [ez, M.div_rn_posInf_fin_ne z hz zpos.ne', if_pos zpos, M.div_rn_posInf_posInf]
      | finite y hy =>
        right
        have ylo : 1 / 10 ^ 10 ≤ y := by have := tlo (e ▸ trivial); rwa [e] at this
        have yhi : y ≤ omegaMax := (le_abs_self y).trans hy.2
        have yd : 1 / 10 ^ 12 ≤ y / d := by
          rw [le_div_iff₀ d0.1]
          have := mul_le_mul_of_nonneg_left d0.2 (show (0 : ℝ) ≤ 1 / 10 ^ 12 by positivity)
          have e2 : (1 : ℝ) / 10 ^ 12 * 12 ≤ 1 / 10 ^ 10 := by norm_num
          linarith
        have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ y / d := by
          have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
          exact (h1.trans (by norm_num)).trans yd
        have ydom : |y / d| ≤ omegaMax := by
          rw [abs_of_nonneg (le_trans (by norm_num) yd)]
          refine le_trans (div_le_self (le_trans (by norm_num) ylo) ?_) yhi
          rcases hd with rfl | rfl <;> norm_num
        have q : M.div_rn (.finite y hy) (lit M d) = roundRNVal M.rn M.rn_mem (y / d) := by
          rw [ez, M.div_rn_fin y hy z hz (by rw [zd]; exact d0.1.ne'), zd]
        have qf : (roundRNVal M.rn M.rn_mem (y / d)).IsFin :=
          (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M ydom)
        have qv := roundRNVal_val M qf
        have qpos : 0 < (roundRNVal M.rn M.rn_mem (y / d)).val := by
          rw [qv]
          have h1 := rn_ge_of_normal M normal
          have h2 : 0 < (1 - u) * (y / d) := mul_pos one_sub_u_pos (lt_of_lt_of_le (by norm_num) yd)
          linarith
        obtain ⟨z2, hz2, ez2⟩ := exists_finite_of_isFin qf
        have z2pos : 0 < z2 := by rw [ez2] at qpos; exact qpos
        rw [q, ez2, M.div_rn_posInf_fin_ne z2 hz2 z2pos.ne', if_pos z2pos]
    have dval : (if v = 0 then (2 : ℝ) else 12) = 2 ∨ (if v = 0 then (2 : ℝ) else 12) = 12 := by
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    unfold clampLow at h
    rcases tg (tol 0 0) (tol_ok 0 0).1 (tol_ok 0 0).2 _ dval with e | e
    · rw [e, if_neg (by exact id)] at h
      rw [h.2.2 rfl] at lf; exact lf
    · rw [e, if_neg (by exact id)] at h
      rw [h.2.1 rfl] at lf; exact lf
  refine ⟨c, allfin, fun h q => ?_⟩
  simp only [if_pos allfin]
  set κ := (rho_e c).val with hκ
  have r := rho_ok c
  rw [← hκ] at r
  have κ1 : 1 < κ := by linarith [r.2.1]
  set B := (maj v c p h q).val with hB
  have B0 : 0 ≤ B := (maj_ok v c p h q).2 (allfin h q)
  -- the degree
  have n2 : 2 ≤ n := by
    rcases degree c with e | e | ⟨_, m, m2, em⟩
    · rw [e] at nf; exact nf.elim
    · rw [e] at nf; exact nf.elim
    · rw [nv] at em
      have : n = m := by exact_mod_cast em
      omega
  have dk : (M.sub_rn (rho_e c) float64One).IsFin ∧ (M.sub_rn (rho_e c) float64One).val ≤ (1 + u) * (κ - 1) ∧
      0 < (M.sub_rn (rho_e c) float64One).val := by
    have s : |(rho_e c).val - float64One.val| ≤ 2 ^ (1000 : ℤ) := by
      rw [val_float64One, ← hκ, abs_of_nonneg (by linarith)]
      refine le_trans (show κ - 1 ≤ 2 ^ (4 : ℤ) by norm_num; linarith [r.2.2]) ?_
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have f := holds.fields.sub_ok M r.1 one_f s
    rw [val_float64One, ← hκ] at f
    have h0 : (0 : ℝ) ≤ κ - 1 := by linarith
    rw [abs_of_nonneg h0] at f
    have e := abs_le.1 f.2
    have m1 := mul_le_mul_of_nonneg_right (show u ≤ 1 / 2 by linarith) h0
    exact ⟨f.1, by linarith [e.2], by linarith [e.1, r.2.1]⟩
  set cd := (M.sub_rn (rho_e c) float64One).val with hcd
  -- the decay
  set y := clampHigh (lit M 300) (M.mul_rn (deg c) (log_rho c)) with hy
  have l300 : (lit M 300).IsFin ∧ (lit M 300).val = 300 := by
    simpa using holds.fields.lit_nat M (k := 300) (by norm_num)
  have lc := logr c
  have lc2 := log_ok c
  rw [← hκ] at lc2
  have Lk0 : 0 ≤ Real.log κ := Real.log_nonneg κ1.le
  have prodnn : NonNegOrInf (M.mul_rn (deg c) (log_rho c)) :=
    nonNegOrInf_mul_rn M (nonNegOrInf_of_fin nf (by rw [nv]; exact Nat.cast_nonneg n))
      (nonNegOrInf_of_fin lc2.1 (le_trans (by norm_num) lc.1))
  have prod_cases : M.mul_rn (deg c) (log_rho c) = .posInf ∨ (M.mul_rn (deg c) (log_rho c)).IsFin := by
    have h1 := prodnn.1
    have h2 : M.mul_rn (deg c) (log_rho c) ≠ .nan := by
      obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin nf
      obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin lc2.1
      rw [ea, eb, M.mul_rn_eq]
      change roundRNVal M.rn M.rn_mem (a * b) ≠ .nan
      unfold roundRNVal; split_ifs <;> simp
    revert h1 h2
    cases M.mul_rn (deg c) (log_rho c) <;> simp [Float64Val.IsFin]
  have yfacts : y.IsFin ∧ 0 ≤ y.val ∧ y.val ≤ 300 ∧ y.val ≤ n * Real.log κ + 2000 * u := by
    obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin l300.1
    have a3 : a = 300 := by have := l300.2; rwa [ea] at this
    have nl0 : 0 ≤ (n : ℝ) * Real.log κ := mul_nonneg (Nat.cast_nonneg n) Lk0
    rcases prod_cases with e | e
    · have yv : y = lit M 300 := by
        rw [hy, e]; unfold clampHigh
        rw [if_pos (by rw [ea]; trivial)]
      -- the product overflows only if `n log κ` is large
      have big : 300 ≤ n * Real.log κ := by
        by_contra small
        have small' := not_le.1 small
        have h1 : (deg c).val * (log_rho c).val ≤ 600 := by
          rw [nv]
          have e2 := (abs_le.1 lc2.2).2
          have m1 := mul_le_mul_of_nonneg_left (show (log_rho c).val ≤ 2 * Real.log κ by
            have := mul_le_mul_of_nonneg_right (show 4 * u ≤ 1 by linarith) Lk0
            linarith) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
          linarith
        have h0 : 0 ≤ (deg c).val * (log_rho c).val :=
          mul_nonneg (by rw [nv]; exact Nat.cast_nonneg n) (le_trans (by norm_num) lc.1)
        have f := (holds.fields.mul_ok M nf lc2.1 (by
          rw [abs_of_nonneg h0]
          exact h1.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (10 : ℤ) ≤ 1000))))).1
        rw [e] at f; exact f
      refine ⟨yv ▸ l300.1, ?_, ?_, ?_⟩ <;> rw [yv, l300.2]
      · norm_num
      · linarith
    · have pv : (M.mul_rn (deg c) (log_rho c)).val = M.rn (n * (log_rho c).val) := by
        rw [mul_rn_val M e, nv]
      have l0 : 0 ≤ (log_rho c).val := le_trans (by norm_num) lc.1
      have nl : (0 : ℝ) ≤ n * (log_rho c).val := mul_nonneg (Nat.cast_nonneg n) l0
      have p0 : 0 ≤ (M.mul_rn (deg c) (log_rho c)).val := by rw [pv]; exact rn_nonneg M nl
      obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin e
      have zv : z = M.rn (n * (log_rho c).val) := by rw [ez] at pv; exact pv
      have yv : y = if 300 < z then lit M 300 else M.mul_rn (deg c) (log_rho c) := by
        rw [hy]; unfold clampHigh
        by_cases s : 300 < z
        · rw [if_pos s, if_pos]; subst a3; rw [ea, ez]; exact s
        · rw [if_neg s, if_neg]; subst a3; rw [ea, ez]; exact s
      have n2r : (2 : ℝ) ≤ n := by exact_mod_cast n2
      have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ n * (log_rho c).val := by
        have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
        have h2 := mul_le_mul n2r lc.1 (by norm_num) (Nat.cast_nonneg n)
        exact (h1.trans (by norm_num)).trans h2
      have rerr := abs_le.1 (rn_rel_err_pos M normal)
      rw [← zv] at rerr
      have lrho : (n : ℝ) * (log_rho c).val ≤ n * Real.log κ * (1 + 4 * u) := by
        have e2 := (abs_le.1 lc2.2).2
        have := mul_le_mul_of_nonneg_left (show (log_rho c).val ≤ Real.log κ * (1 + 4 * u) by linarith)
          (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
        linarith
      have zup : z ≤ n * Real.log κ * (1 + 6 * u) := by
        have h1 : z ≤ (1 + u) * (n * (log_rho c).val) := by linarith [rerr.2]
        have h2 := mul_le_mul_of_nonneg_left lrho (show (0 : ℝ) ≤ 1 + u by linarith)
        have h3 : (1 + u) * (1 + 4 * u) ≤ 1 + 6 * u := by
          have := mul_le_mul_of_nonneg_right hu1 hu
          nlinarith only [this, hu]
        have h4 := mul_le_mul_of_nonneg_left h3 nl0
        linarith
      split_ifs at yv with s
      · refine ⟨yv ▸ l300.1, ?_, ?_, ?_⟩ <;> rw [yv, l300.2]
        · norm_num
        · have h1 : 300 ≤ n * Real.log κ * (1 + 6 * u) := s.le.trans zup
          have h2 : 299 ≤ n * Real.log κ ∨ n * Real.log κ < 299 := le_or_gt _ _
          rcases h2 with h2 | h2
          · by_cases h3 : 300 ≤ n * Real.log κ
            · linarith
            · have h4 := mul_le_mul_of_nonneg_right (not_le.1 h3).le (show (0 : ℝ) ≤ 6 * u by positivity)
              linarith
          · have h4 := mul_le_mul_of_nonneg_right h2.le (show (0 : ℝ) ≤ 6 * u by positivity)
            linarith
      · have zle : z ≤ 300 := not_lt.1 s
        refine ⟨yv ▸ e, yv ▸ p0, ?_, ?_⟩ <;> rw [yv, ez] <;> change z ≤ _
        · exact zle
        · by_cases h3 : n * Real.log κ ≤ 301
          · have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 6 * u by positivity)
            linarith
          · linarith [not_le.1 h3]
  have dec := Prog.mem_each.1 hdecay c
  rw [← hy] at dec
  have ex_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.exp (-y.val) := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.exp (-300) := by
      have h2 : Real.exp 300 ≤ 2 ^ 1022 := by
        have e1 : Real.exp 300 = Real.exp 1 ^ 300 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 := Real.exp_one_lt_d9
        rw [e1]
        refine (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1 ≤ 2 ^ 3 by linarith) 300).trans ?_
        rw [← pow_mul]
        exact pow_le_pow_right₀ one_le_two (by norm_num)
      rw [Real.exp_neg, zpow_neg]
      exact inv_anti₀ (Real.exp_pos _) (by exact_mod_cast h2)
    exact h1.trans (Real.exp_le_exp.2 (by linarith [yfacts.2.2.1]))
  have ex_hi : Real.exp (-y.val) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith [yfacts.2.1]
  have om1 : (2 : ℝ) ≤ omegaMax := two_le_omegaMax
  have dec' := dec yfacts.1 (Or.inr (by rw [abs_of_pos (Real.exp_pos _)]; exact ex_lo))
    (by rw [abs_of_pos (Real.exp_pos _)]; linarith)
  rw [abs_of_pos (Real.exp_pos _)] at dec'
  set d := (decay c).val with hd
  have dlo : (1 - 2100 * u) * (κ ^ n)⁻¹ ≤ d := by
    have e1 : Real.exp (-(n * Real.log κ + 2000 * u)) = (κ ^ n)⁻¹ * Real.exp (-(2000 * u)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (n * Real.log κ), Real.exp_nat_mul,
        Real.exp_log (by linarith : (0 : ℝ) < κ)]
    have e2 : (κ ^ n)⁻¹ * (1 - 2000 * u) ≤ Real.exp (-y.val) := by
      refine le_trans ?_ (Real.exp_le_exp.2 (neg_le_neg yfacts.2.2.2))
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_nonneg (by linarith) _))
      have := Real.add_one_le_exp (-(2000 * u))
      linarith
    have h1 := (abs_le.1 dec'.2).1
    have h2 := mul_le_mul_of_nonneg_left e2 (show (0 : ℝ) ≤ 1 - 100 * u by linarith)
    have κn : 0 ≤ (κ ^ n)⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
    have h3 : (1 - 2100 * u) ≤ (1 - 100 * u) * (1 - 2000 * u) := by nlinarith only [sq_nonneg u]
    have h4 := mul_le_mul_of_nonneg_right h3 κn
    linarith
  have d0 : 0 ≤ d := le_trans (mul_nonneg (by linarith) (inv_nonneg.2 (pow_nonneg (by linarith) _))) dlo
  have d2 : d ≤ 2 := by
    have h1 := (abs_le.1 dec'.2).2
    have h2 := mul_le_mul_of_nonneg_right (show 100 * u ≤ 1 by linarith) (Real.exp_pos (-y.val)).le
    linarith
  have one12 := one_plus_twelve M
  set o := (one_plus M (1 / 10 ^ 12)).val with ho
  have o_lo : 1 + 9000 * u ≤ o := one12.2.1
  have o_hi : o ≤ 2 := by
    refine one12.2.2.trans ?_
    norm_num
  -- the bound
  have nonneg : NonNegOrInf (M.mul_rn (M.mul_rn (M.div_rn (M.mul_rn float64Two (maj v c p h q))
      (M.sub_rn (rho_e c) float64One)) (decay c)) (one_plus M (1 / 10 ^ 12))) := by
    have nn : NonNegOrInf (M.mul_rn float64Two (maj v c p h q)) :=
      nonNegOrInf_mul_rn M (nonNegOrInf_of_fin two_f (by rw [val_float64Two]; norm_num)) (maj_ok v c p h q)
    have dnn : NonNegOrInf (decay c) := nonNegOrInf_of_fin dec'.1 d0
    have qnn : NonNegOrInf (M.div_rn (M.mul_rn float64Two (maj v c p h q)) (M.sub_rn (rho_e c) float64One)) := by
      obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin dk.1
      have zpos : 0 < z := by have := dk.2.2; rw [hcd, ez] at this; exact this
      revert nn
      cases e : M.mul_rn float64Two (maj v c p h q) with
      | finite a ha =>
        intro nn
        have a0 : 0 ≤ a := nn.2 trivial
        rw [ez, M.div_rn_fin a ha z hz zpos.ne']
        exact nonNegOrInf_round M (div_nonneg a0 zpos.le)
      | posInf =>
        intro _
        rw [ez, M.div_rn_posInf_fin_ne z hz zpos.ne', if_pos zpos]
        exact ⟨by simp, fun h => h.elim⟩
      | negInf => intro nn; exact absurd rfl nn.1
      | nan => intro _; rw [M.div_rn_nan_left]; exact ⟨by simp, fun h => h.elim⟩
    exact nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M qnn dnn)
      (nonNegOrInf_of_fin one12.1 (le_trans (by linarith) o_lo))
  have main : UpperOf (M.mul_rn (M.mul_rn (M.div_rn (M.mul_rn float64Two (maj v c p h q))
      (M.sub_rn (rho_e c) float64One)) (decay c)) (one_plus M (1 / 10 ^ 12)))
      (2 * B * (κ ^ n)⁻¹ / (κ - 1) - (2 : ℝ) ^ (-1000 : ℤ)) := by
    have nn : NonNegOrInf (M.mul_rn float64Two (maj v c p h q)) :=
      nonNegOrInf_mul_rn M (nonNegOrInf_of_fin two_f (by rw [val_float64Two]; norm_num)) (maj_ok v c p h q)
    refine ⟨nonneg.1, fun f => ?_⟩
    · have a1 := mul_rn_isFin_args M f
      have a2 := mul_rn_isFin_args M a1.1
      have a3 := div_rn_isFin_left M a2.1
      have a4 := (mul_rn_isFin_args M a3).2
      have m2 : (M.mul_rn float64Two (maj v c p h q)).val = 2 * B := by
        rw [mul_rn_val M a3, val_float64Two, ← hB]
        refine rn_of_unbounded M ?_
        obtain ⟨m, k, hm, hk, em⟩ := isFloat64Unbounded_val a4
        rw [← hB] at em
        refine em ▸ ?_
        have e2 : 2 * ((m : ℝ) * 2 ^ k) = (m : ℝ) * 2 ^ (k + 1) := by
          rw [zpow_add_one₀ two_ne_zero]; ring
        rw [e2]; exact isFloat64Unbounded_dyadic hm (by omega)
      have qv : (M.div_rn (M.mul_rn float64Two (maj v c p h q)) (M.sub_rn (rho_e c) float64One)).val
          = M.rn (2 * B / cd) := by
        rw [div_rn_val M a3 dk.1 a2.1, m2]
      have evv : (M.mul_rn (M.div_rn (M.mul_rn float64Two (maj v c p h q)) (M.sub_rn (rho_e c) float64One))
          (decay c)).val = M.rn (M.rn (2 * B / cd) * d) := by
        rw [mul_rn_val M a1.1, qv]
      rw [mul_rn_val M f, evv, ← ho]
      have cd0 : 0 < cd := dk.2.2
      set Q := 2 * B / cd with hQ
      have Q0 : 0 ≤ Q := div_nonneg (by linarith) cd0.le
      have q1 := rn_ge M Q0
      have rQ0 : 0 ≤ M.rn Q := rn_nonneg M Q0
      have q2 := rn_ge M (mul_nonneg rQ0 d0)
      have r20 : 0 ≤ M.rn (M.rn Q * d) := rn_nonneg M (mul_nonneg rQ0 d0)
      have o0 : 0 ≤ o := le_trans (by linarith) o_lo
      have q3 := rn_ge M (mul_nonneg r20 o0)
      have eta0 := etaMin_nonneg
      set T := 2 * B * (κ ^ n)⁻¹ / (κ - 1) with hT
      have κn : 0 ≤ (κ ^ n)⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
      have κm : 0 < κ - 1 := by linarith
      have T0 : 0 ≤ T := div_nonneg (mul_nonneg (by linarith) κn) κm.le
      have Qd : T * ((1 - 2100 * u) / (1 + u)) ≤ Q * d := by
        have h1 : 2 * B / ((1 + u) * (κ - 1)) ≤ Q :=
          div_le_div_of_nonneg_left (by linarith) cd0 dk.2.1
        have h2 := mul_le_mul h1 dlo (mul_nonneg (by linarith) κn) Q0
        refine le_trans (le_of_eq ?_) h2
        rw [hT]; field_simp
      have Qd0 : 0 ≤ Q * d := mul_nonneg Q0 d0
      have s1 : (1 - 2 * u) * (Q * d) - etaMin * 2 ≤ M.rn (M.rn Q * d) := by
        have h1 := mul_le_mul_of_nonneg_right q1 d0
        have h2 : etaMin / 2 * d ≤ etaMin := by
          have := mul_le_mul_of_nonneg_left d2 (show 0 ≤ etaMin / 2 by linarith)
          linarith
        have h3 : (1 - u) * ((1 - u) * (Q * d) - etaMin) ≤ (1 - u) * (M.rn Q * d) :=
          mul_le_mul_of_nonneg_left (by linarith) one_sub_u_nonneg
        have h4 : (1 - u) * etaMin ≤ etaMin := by
          have := mul_le_mul_of_nonneg_right one_sub_u_le_one eta0
          linarith
        have h5 : (1 - 2 * u) * (Q * d) ≤ (1 - u) * ((1 - u) * (Q * d)) := by
          have := mul_le_mul_of_nonneg_right (show 1 - 2 * u ≤ (1 - u) * (1 - u) by nlinarith only [sq_nonneg u]) Qd0
          linarith
        linarith
      set R2 := M.rn (M.rn Q * d) with hR2
      have s2 : ((1 - 2 * u) * (Q * d) - etaMin * 2) * (1 + 9000 * u) ≤ R2 * o :=
        (mul_le_mul_of_nonneg_right s1 (by linarith)).trans (mul_le_mul_of_nonneg_left o_lo r20)
      set c := (1 - u) * (1 + 9000 * u) with hc
      have uu : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
      have c0 : 0 ≤ c := mul_nonneg one_sub_u_nonneg (by linarith)
      have c2 : c ≤ 2 := by rw [hc]; nlinarith only [hu, hu1, sq_nonneg u]
      have c3 : 1 + 7000 * u ≤ c * (1 - 2 * u) := by
        have h1 : 1 + 8000 * u ≤ c := by rw [hc]; nlinarith only [uu, hu]
        have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - 2 * u by linarith)
        nlinarith only [uu, hu, h2]
      have s3 : (1 + 7000 * u) * (Q * d) - etaMin * 5 ≤ M.rn (R2 * o) := by
        have h1 := mul_le_mul_of_nonneg_left s2 one_sub_u_nonneg
        have h2 : (1 - u) * (((1 - 2 * u) * (Q * d) - etaMin * 2) * (1 + 9000 * u))
            = (c * (1 - 2 * u)) * (Q * d) - c * (etaMin * 2) := by rw [hc]; ring
        have h3 := mul_le_mul_of_nonneg_right c3 Qd0
        have h4 := mul_le_mul_of_nonneg_right c2 (show 0 ≤ etaMin * 2 by linarith)
        linarith
      have s4 : T ≤ (1 + 7000 * u) * (Q * d) := by
        have h1 := mul_le_mul_of_nonneg_left Qd (show (0 : ℝ) ≤ 1 + 7000 * u by linarith)
        have h2 : 1 ≤ (1 + 7000 * u) * ((1 - 2100 * u) / (1 + u)) := by
          rw [mul_div_assoc', le_div_iff₀ (by linarith)]
          nlinarith only [uu, hu]
        have h3 := mul_le_mul_of_nonneg_left h2 T0
        linarith
      have s5 : etaMin * 5 ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
        have h1 : etaMin * 8 ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
          have e : etaMin * 8 = (2 : ℝ) ^ (-1071 : ℤ) := by
            rw [etaMin_eq, show (-1071 : ℤ) = -1074 + 3 by norm_num, zpow_add₀ two_ne_zero]; norm_num
          rw [e]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
        linarith
      linarith
  refine ⟨nonneg, main, fun ef m U f hU sub hf bound x hx => ?_⟩
  have t := cheb_tail κ1 B0 hU sub hf bound n hx
  have := main.2 ef
  linarith

/-! ### `amplitudes` (lines 209-242) -/

/-- The absolute value of a double (`.abs()`): exact. -/
noncomputable def absF (x : Float64Val) : Float64Val := open Classical in if x.val < 0 then x.neg else x

/-- `log` of the card: relative error `6 u` (N11), with a loss of at most `2^-1000` for results near 0. -/
def card_log (x : Float64Val) : Prog Float64Val :=
  Lib.approx (x.IsFin ∧ 0 < x.val) (6 * u) ((2 : ℝ) ^ (-1000 : ℤ)) (Real.log x.val)

lemma exists_card_log (x : Float64Val) : ∃ r, r ∈ card_log x :=
  Lib.exists_approx (by linarith [u_nonneg]) (zpow_le_zpow_right₀ one_le_two (by norm_num))

/-- `amplitudes`, lines 209-242, for the stored record of one cell: `ex` the four powers, `al` the allowances, `C`
the coefficients, all as `_prepare` leaves them. Lines 223, 229 and 231 are products of cuBLAS: only `Checked`. -/
noncomputable irreducible_def amplitudes (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) {ι : Type}
    {h nc nt nx : ℕ} (rc : Float64Val) (ex : Fin h → Fin nc → Fin 4 → Float64Val) (al : Fin h → Fin nc → Float64Val)
    (C : Fin h → Fin nc → Fin nt → Fin nx → ComplexF) (r x Q : ι → Float64Val) :
    Prog ((ι → Fin h → Fin nc → ComplexF) × (ι → Fin h → Fin nc → Float64Val)) := do
  let xe ← local_coordinates M G i j r x
  Prog.require (∀ p, (xe p).1.IsFin ∧ |(xe p).1.val| < (one_plus M (1 / 10 ^ 7)).val ∧
    (xe p).2.IsFin ∧ |(xe p).2.val| < (one_plus M (1 / 10 ^ 7)).val)
  let basis : ι → Fin (nt * nx) → Float64Val := fun p n =>
    M.mul_rn (chebyshev_values M (fun q => (xe q).1) nt p (finProdFinEquiv.symm n).1)
      (chebyshev_values M (fun q => (xe q).2) nx p (finProdFinEquiv.symm n).2)
  let X0 ← Prog.any fun X : ι → Fin h → Fin nc → ComplexF => ∀ p a c,
    Checked true (basis p) (fun n => (C a c (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2).1)
        (X p a c).1 ∧
      Checked true (basis p) (fun n => (C a c (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2).2)
        (X p a c).2
  let t : ι → Float64Val := fun p => M.div_rn (r p) (M.add_rn (r p) G.L0)
  let s ← Prog.each fun p => torch_quotient M G.L0 (M.add_rn (r p) G.L0)
  let lt ← Prog.each fun p => card_log (t p)
  let ls ← Prog.each fun p => card_log (s p)
  let ld ← Prog.each fun p => card_log (M.add_rn
    (M.mul_rn (M.mul_rn G.L0 (t p)) (M.mul_rn G.L0 (t p))) (M.mul_rn (M.mul_rn rc (s p)) (M.mul_rn rc (s p))))
  let lq ← Prog.each fun p => card_log (clamp_min (Q p) (lit M (1 / 10 ^ 300)))
  let logs : ι → Fin 4 → Float64Val := fun p => ![lt p, ls p, (ld p).neg, M.mul_rn float64Two (lq p)]
  let expo ← Prog.any fun E : ι → Fin h → Fin nc → Float64Val => ∀ p a c,
    Checked true (logs p) (ex a c) (E p a c)
  let spread ← Prog.any fun S : ι → Fin h → Fin nc → Float64Val => ∀ p a c,
    Checked true (fun m => absF (logs p m)) (fun m => absF (ex a c m)) (S p a c)
  Prog.require (∀ p a c, (¬Float64Val.lt (expo p a c) (lit M (-230)) → Float64Val.le (spread p a c) (lit M 2000)) ∧
    Float64Val.le (expo p a c) (lit M 230))
  let pre ← Prog.each fun p => Prog.each fun a => Prog.each fun c =>
    Lib.rel (clampLow (lit M (-230)) (expo p a c)).IsFin (100 * u)
      (Real.exp (clampLow (lit M (-230)) (expo p a c)).val)
  let X ← Prog.each fun p => Prog.each fun a => Prog.each fun c => do
    let re ← Lib.approx ((X0 p a c).1.IsFin ∧ (pre p a c).IsFin) (4 * u) ((2 : ℝ) ^ (-1000 : ℤ))
      ((X0 p a c).1.val * (pre p a c).val)
    let im ← Lib.approx ((X0 p a c).2.IsFin ∧ (pre p a c).IsFin) (4 * u) ((2 : ℝ) ^ (-1000 : ℤ))
      ((X0 p a c).2.val * (pre p a c).val)
    pure ((re, im) : ComplexF)
  let modX ← Prog.each fun p => Prog.each fun a => Prog.each fun c => Assume.cuda.abs M (X p a c)
  let mu : ι → Fin h → Fin nc → Float64Val := fun p a c => clamp_min (modX p a c) (lit M (1 / 10 ^ 140))
  let sg : ι → Fin h → Fin nc → Float64Val := fun p a c =>
    clamp_min (M.mul_rn (pre p a c) (al a c)) (lit M (1 / 10 ^ 140))
  pure (X, fun p a c => M.add_rn (M.add_rn (M.mul_rn (sg p a c) (one_plus M (1 / 10 ^ 11)))
      (M.mul_rn (lit M (1 / 10 ^ 11)) (mu p a c)))
    (open Classical in if Float64Val.lt (expo p a c) (lit M (-230)) then
      M.mul_rn float64Two (M.add_rn (mu p a c) (sg p a c)) else float64Zero))

/-! #### The polynomials -/

/-- `T_k` for `k <= 100` near `[-1, 1]`: size and slope. -/
lemma cheb_near (k : ℕ) (hk : k ≤ 100) {x x' : ℝ} (hx : |x| ≤ 1 + 51 / 10 ^ 8) (hx' : |x'| ≤ 1 + 51 / 10 ^ 8) :
    |(Chebyshev.T ℝ (k : ℤ)).eval x| ≤ 100512 / 100000 ∧
      |(Chebyshev.T ℝ (k : ℤ)).eval x - (Chebyshev.T ℝ (k : ℤ)).eval x'|
        ≤ (k : ℝ) ^ 2 * (100512 / 100000) * |x - x'| := by
  set P := Chebyshev.T ℝ (k : ℤ) with hP
  set c : Fin (k + 1) → ℂ := fun m => (P.coeff m.val : ℂ) with hc
  have deg : P.natDegree = k := by
    rw [hP, Chebyshev.natDegree_T]; simp
  have ev : ∀ y : ℝ, ∑ m : Fin (k + 1), ((y : ℂ) ^ m.val) • c m = ((P.eval y : ℝ) : ℂ) := by
    intro y
    rw [Polynomial.eval_eq_sum_range' (n := k + 1) (by omega), Fin.sum_univ_eq_sum_range
      (fun m => ((y : ℂ) ^ m) • (P.coeff m : ℂ))]
    push_cast
    exact Finset.sum_congr rfl fun m _ => by rw [smul_eq_mul, mul_comm]
  have sup : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖∑ m : Fin (k + 1), ((y : ℂ) ^ m.val) • c m‖ ≤ 1 := by
    intro y hy
    rw [ev, Complex.norm_real, Real.norm_eq_abs, hP]
    exact Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 hy)
  have r := NSOrbit.rnd_250.1 k (51 / 10 ^ 8) (by norm_num) ℂ c 1 zero_le_one sup
  have growth : NSOrbit.Rnd3b.chebGrowthC k (51 / 10 ^ 8) ≤ 100512 / 100000 := by
    unfold NSOrbit.Rnd3b.chebGrowthC
    refine (Real.cosh_le_exp_half_sq _).trans ?_
    have e : ((k : ℝ) * Real.sqrt (2 * (51 / 10 ^ 8))) ^ 2 / 2 = (k : ℝ) ^ 2 * (51 / 10 ^ 8) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [e]
    have k2 : (k : ℝ) ^ 2 * (51 / 10 ^ 8) ≤ 51 / 10000 := by
      have : (k : ℝ) ≤ 100 := by exact_mod_cast hk
      have := pow_le_pow_left₀ (Nat.cast_nonneg k) this 2
      have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 51 / 10 ^ 8 by norm_num)
      refine this.trans (by norm_num)
    refine (Real.exp_le_exp.2 k2).trans ?_
    have b := Real.exp_bound' (x := 51 / 10000) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine b.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  constructor
  · have h : ‖∑ m : Fin (k + 1), ((x : ℂ) ^ m.val) • c m‖ ≤ NSOrbit.Rnd3b.chebGrowthC k (51 / 10 ^ 8) * 1 := r.1 x hx
    rw [ev, Complex.norm_real, Real.norm_eq_abs, mul_one] at h
    exact h.trans growth
  · have h : ‖∑ m : Fin (k + 1), ((x : ℂ) ^ m.val) • c m - ∑ m : Fin (k + 1), ((x' : ℂ) ^ m.val) • c m‖
        ≤ (k : ℝ) ^ 2 * NSOrbit.Rnd3b.chebGrowthC k (51 / 10 ^ 8) * 1 * |x - x'| := r.2 x x' hx hx'
    rw [ev, ev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left growth (sq_nonneg _)) (abs_nonneg _))

/-- A double below `1 + 1e-7` as the program forms it is at most `1 + 1e-7`. -/
lemma below_test (M : ArithModel) {v : Float64Val} (vf : v.IsFin) (h : |v.val| < (one_plus M (1 / 10 ^ 7)).val) :
    |v.val| ≤ 1 + 1 / 10 ^ 7 := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have l := lit_dec M (x := 1 / 10 ^ 7) (ten_pow_ge (by norm_num)) (by norm_num)
  have size : |float64One.val + (lit M (1 / 10 ^ 7)).val| ≤ 2 ^ (1000 : ℤ) := by
    rw [val_float64One, abs_of_nonneg (by
      have := mul_nonneg one_sub_u_nonneg (show (0 : ℝ) ≤ 1 / 10 ^ 7 by norm_num)
      linarith [l.2.1])]
    refine le_trans ?_ (show (2 : ℝ) ^ (2 : ℤ) ≤ 2 ^ (1000 : ℤ) from
      zpow_le_zpow_right₀ one_le_two (by norm_num))
    have : u * (1 / 10 ^ 7) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (show (0 : ℝ) ≤ 1 / 10 ^ 7 by norm_num)
      linarith
    norm_num
    linarith [l.2.2]
  have a := holds.fields.add_ok M isFin_float64One l.1 size
  have av : (one_plus M (1 / 10 ^ 7)).val = M.rn (1 + (lit M (1 / 10 ^ 7)).val) := by
    unfold one_plus
    rw [add_rn_val M a.1, val_float64One]
  by_contra c
  have big := not_le.1 c
  set D := (one_plus M (1 / 10 ^ 7)).val with hD
  have Df : (one_plus M (1 / 10 ^ 7)).IsFin := a.1
  -- both are multiples of `2^-52`
  have grid : ∀ z : ℝ, IsFloat64Unbounded z → 1 < z → ∃ n : ℤ, z = (n : ℝ) * 2 ^ (-52 : ℤ) := by
    intro z hz z1
    obtain ⟨m, e, hm, _, rfl⟩ := hz
    have eb : -52 ≤ e := by
      by_contra c
      have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      have m1 : (m : ℝ) ≤ 2 ^ 53 := by
        have : m ≤ 2 ^ 53 := le_trans (le_abs_self m) (le_trans hm (by norm_num))
        exact_mod_cast this
      have : (m : ℝ) * 2 ^ e ≤ 2 ^ 53 * 2 ^ (-53 : ℤ) := by
        rcases le_total 0 (m : ℝ) with h0 | h0
        · exact mul_le_mul m1 h1 (zpow_nonneg zero_le_two _) (by positivity)
        · exact (mul_nonpos_of_nonpos_of_nonneg h0 (zpow_nonneg zero_le_two _)).trans (by positivity)
      have v1 : (2 : ℝ) ^ 53 * 2 ^ (-53 : ℤ) = 1 := by norm_num
      linarith
    obtain ⟨d, hd⟩ : ∃ d : ℕ, e = -52 + d := ⟨(e + 52).toNat, by omega⟩
    refine ⟨m * 2 ^ d, ?_⟩
    rw [hd, zpow_add₀ two_ne_zero, zpow_natCast]
    push_cast; ring
  have z1 : 1 < |v.val| := lt_trans (by norm_num) big
  have zu : IsFloat64Unbounded |v.val| := by
    rcases abs_choice v.val with e | e <;> rw [e]
    · exact isFloat64Unbounded_val vf
    · exact isFloat64Unbounded_neg (isFloat64Unbounded_val vf)
  obtain ⟨n, en⟩ := grid _ zu z1
  obtain ⟨n', en'⟩ := grid _ (isFloat64Unbounded_val Df) (z1.trans h)
  rw [← hD] at en'
  have p52 : (0 : ℝ) < 2 ^ (-52 : ℤ) := zpow_pos two_pos _
  have nn : n + 1 ≤ n' := by
    have : (n : ℝ) < n' := by
      rw [en, en'] at h
      exact lt_of_mul_lt_mul_right h p52.le
    exact_mod_cast this
  have gap : |v.val| + 2 ^ (-52 : ℤ) ≤ D := by
    rw [en, en']
    have : ((n + 1 : ℤ) : ℝ) ≤ (n' : ℝ) := by exact_mod_cast nn
    have := mul_le_mul_of_nonneg_right this p52.le
    push_cast at this
    linarith
  have Dup : D ≤ (1 + u) * (1 + (1 + u) * (1 / 10 ^ 7)) := by
    rw [av]
    have lo : (1 : ℝ) ≤ 1 + (lit M (1 / 10 ^ 7)).val := by
      have := mul_nonneg one_sub_u_nonneg (show (0 : ℝ) ≤ 1 / 10 ^ 7 by norm_num)
      linarith [l.2.1]
    refine (rn_le_of_normal M ((show (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 from
      zpow_le_one_of_nonpos₀ one_le_two (by norm_num)).trans lo)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [l.2.2]) (by linarith)
  have two52 : (2 : ℝ) ^ (-52 : ℤ) = 2 * u := by unfold u; norm_num
  have u7 : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
  have : (1 + u) * (1 + (1 + u) * (1 / 10 ^ 7)) ≤ 1 + 1 / 10 ^ 7 + 2 * u := by
    nlinarith only [hu, hu1, u7]
  linarith

/-! #### Finiteness of matrix products -/

/-- A matrix product of numbers whose products are at most `B` does not overflow. -/
lemma matmul_small (_ : ArithModel) {N : ℕ} (N_le : N ≤ 2500) {a b : Fin N → Float64Val} {r : Float64Val}
    (h : Checked true a b r) {B : ℝ} (B0 : 0 ≤ B) (B1 : B ≤ 2 ^ (500 : ℤ))
    (hl : ∀ i, (a i).IsFin ∧ (b i).IsFin ∧ |(a i).val * (b i).val| ≤ B) :
    r.IsFin ∧ |r.val| ≤ 5001 * (B + etaMin) := by
  have d := h.small (N_le.trans (by norm_num)) B0 (B1.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))) hl
  have Nr : (N : ℝ) ≤ 2500 := by exact_mod_cast N_le
  exact ⟨d.1, d.2.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg B0 etaMin_nonneg))⟩

/-! #### The sum -/

/-- One term: the computed product of the two computed polynomials against the exact product. -/
lemma basis_term (M : ArithModel) {T1 T2 : Float64Val} {V1 V2 e1 e2 : ℝ} (f1 : T1.IsFin) (f2 : T2.IsFin)
    (h1 : |T1.val - V1| ≤ e1) (h2 : |T2.val - V2| ≤ e2) (b1 : |V1| ≤ 100512 / 100000)
    (b2 : |V2| ≤ 100512 / 100000) (s1 : e1 ≤ 1 / 10 ^ 4) (s2 : e2 ≤ 42 / 10 ^ 4) :
    (M.mul_rn T1 T2).IsFin ∧ |(M.mul_rn T1 T2).val| ≤ 102 / 100 ∧
      |(M.mul_rn T1 T2).val - V1 * V2| ≤ 102 / 100 * u + 101 / 100 * e1 + 1006 / 1000 * e2 := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have e10 : 0 ≤ e1 := (abs_nonneg _).trans h1
  have e20 : 0 ≤ e2 := (abs_nonneg _).trans h2
  have t1 : |T1.val| ≤ 100512 / 100000 + e1 := by
    have := abs_sub_abs_le_abs_sub T1.val V1; linarith
  have t2 : |T2.val| ≤ 100512 / 100000 + e2 := by
    have := abs_sub_abs_le_abs_sub T2.val V2; linarith
  have prod : |T1.val * T2.val| ≤ 1015 / 1000 := by
    rw [abs_mul]
    refine (mul_le_mul (t1.trans (show _ ≤ (100522 / 100000 : ℝ) by linarith))
      (t2.trans (show _ ≤ (100932 / 100000 : ℝ) by linarith)) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have size : |T1.val * T2.val| ≤ 2 ^ (1000 : ℤ) :=
    prod.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (1 : ℤ) ≤ 1000)))
  have m := holds.fields.mul_ok M f1 f2 size
  have v : (M.mul_rn T1 T2).val = M.rn (T1.val * T2.val) := mul_rn_val M m.1
  have err : |(M.mul_rn T1 T2).val - T1.val * T2.val| ≤ 1016 / 1000 * u := by
    rw [v]
    refine (abs_rn_sub_le M _).trans ?_
    have h3 := mul_le_mul_of_nonneg_left prod hu
    have h4 : etaMin / 2 ≤ u / 10 ^ 10 := by
      have := eta_le_u
      have h5 : u / 10 ^ 40 ≤ u / 10 ^ 10 := div_le_div_of_nonneg_left hu (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
      linarith [etaMin_nonneg]
    linarith
  have diff : |T1.val * T2.val - V1 * V2| ≤ 101 / 100 * e1 + 100512 / 100000 * e2 := by
    have e : T1.val * T2.val - V1 * V2 = (T1.val - V1) * T2.val + V1 * (T2.val - V2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm (101 / 100 : ℝ)]
      exact mul_le_mul h1 (t2.trans (by linarith)) (abs_nonneg _) e10
    · rw [abs_mul]
      exact mul_le_mul b1 h2 (abs_nonneg _) (by norm_num)
  refine ⟨m.1, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (M.mul_rn T1 T2).val (T1.val * T2.val)
    linarith
  · have := abs_sub_le (M.mul_rn T1 T2).val (T1.val * T2.val) (V1 * V2)
    linarith

lemma growth_2500 {N : ℕ} (hN : N ≤ 2500) : (1 + u) ^ N - 1 ≤ 2501 * u := by
  have hu := u_nonneg
  have h1 : (1 + u) ^ N ≤ Real.exp (2500 * u) := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 + u by linarith)
      (show 1 + u ≤ Real.exp u by rw [add_comm]; exact Real.add_one_le_exp u) N
    rw [← Real.exp_nat_mul] at h
    refine h.trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hu
  have x0 : 0 ≤ 2500 * u := by positivity
  have x1 : |2500 * u| ≤ 1 := by
    rw [abs_of_nonneg x0]; unfold u; norm_num
  have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le x1)).2
  have h4 : (2500 * u) ^ 2 ≤ u := by
    have e : (2500 * u) ^ 2 = u * (2500 ^ 2 * u) := by ring
    have s : 2500 ^ 2 * u ≤ 1 := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left s hu
    rw [e]; linarith
  linarith

/-- The constant of the check for at most 2500 terms. -/
lemma checked_2500 {N : ℕ} (hN : N ≤ 2500) : ((N : ℝ) + 1 / 20) * u ≤ 2501 * u := by
  have h : (N : ℝ) ≤ 2500 := by exact_mod_cast hN
  exact mul_le_mul_of_nonneg_right (by linarith) u_nonneg

/-- The norm of a complex number whose parts are bounded by the parts of a sum of weighted parts. -/
lemma norm_parts {N : ℕ} (z : ℂ) (w : Fin N → ℝ) (C : Fin N → ℂ) {g t : ℝ} (w0 : ∀ n, 0 ≤ w n) (g0 : 0 ≤ g)
    (t0 : 0 ≤ t) (hre : |z.re| ≤ g * ∑ n, w n * |(C n).re| + t) (him : |z.im| ≤ g * ∑ n, w n * |(C n).im| + t) :
    ‖z‖ ≤ g * ∑ n, w n * ‖C n‖ + 2 * t := by
  set A : ℂ := ∑ n, (w n : ℂ) * ⟨|(C n).re|, |(C n).im|⟩ with hA
  have Are : A.re = ∑ n, w n * |(C n).re| := by
    rw [hA, Complex.re_sum]; exact Finset.sum_congr rfl fun n _ => by simp [Complex.mul_re]
  have Aim : A.im = ∑ n, w n * |(C n).im| := by
    rw [hA, Complex.im_sum]; exact Finset.sum_congr rfl fun n _ => by simp [Complex.mul_im]
  have An : ‖A‖ ≤ ∑ n, w n * ‖C n‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => le_of_eq ?_)
    have e : ‖(⟨|(C n).re|, |(C n).im|⟩ : ℂ)‖ = ‖C n‖ := by
      rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
      simp only [abs_mul_abs_self]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w0 n), e]
  set B : ℂ := (g : ℂ) * A + ⟨t, t⟩ with hB
  have zB : ‖z‖ ≤ ‖B‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [Complex.normSq_apply, Complex.normSq_apply]
    have Bre : B.re = g * ∑ n, w n * |(C n).re| + t := by
      rw [hB, Complex.add_re, Complex.re_ofReal_mul, Are]
    have Bim : B.im = g * ∑ n, w n * |(C n).im| + t := by
      rw [hB, Complex.add_im, Complex.im_ofReal_mul, Aim]
    have a1 := mul_self_le_mul_self (abs_nonneg _) hre
    have a2 := mul_self_le_mul_self (abs_nonneg _) him
    rw [abs_mul_abs_self, ← Bre] at a1
    rw [abs_mul_abs_self, ← Bim] at a2
    exact add_le_add a1 a2
  have tn : ‖(⟨t, t⟩ : ℂ)‖ ≤ 2 * t := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    simp only [abs_of_nonneg t0]; ring
  refine zB.trans ((norm_add_le _ _).trans (add_le_add ?_ tn))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg g0]
  exact mul_le_mul_of_nonneg_left An g0

/-- The matrix product of the values of the basis with the stored coefficients against the exact polynomial with the
exact coefficients. `E n` is the exact value of the `n`-th basis function, `C n` the stored, `c n` the exact
coefficient, `gm n` the number `gamma` of the page. -/
lemma sum_bound (M : ArithModel) {N : ℕ} (N_le : N ≤ 2500) (a : Fin N → Float64Val) (E gm : Fin N → ℝ)
    (C : Fin N → ComplexF) (c : Fin N → ℂ) (X : ComplexF) (e al : ℝ)
    (a_fin : ∀ n, (a n).IsFin) (a_le : ∀ n, |(a n).val| ≤ 102 / 100) (E_le : ∀ n, |E n| ≤ 10103 / 10000)
    (E_le2 : ∀ n, |E n| ≤ (100512 / 100000) ^ 2)
    (C_fin : ∀ n, (C n).IsFin) (C_le : ∀ n, ‖(C n).val‖ ≤ 2 ^ (403 : ℤ))
    (near : ∀ n, 2501 * u * (102 / 100) + |(a n).val - E n| ≤ 58 / 100 * gm n)
    (e0 : 0 ≤ e) (near_c : ∑ n, ‖(C n).val - c n‖ ≤ e) (al_lo : 1 / 10 ^ 100 ≤ al)
    (al_sum : e + ∑ n, ‖(C n).val‖ * gm n ≤ al)
    (hre : Checked true a (fun n => (C n).1) X.1) (him : Checked true a (fun n => (C n).2) X.2) :
    X.IsFin ∧ ‖X.val‖ ≤ 2 ^ (420 : ℤ) ∧ ‖X.val - ∑ n, (E n : ℂ) * c n‖ ≤ 10103 / 10000 * al := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have eta0 := etaMin_nonneg
  have Cre : ∀ n, |(C n).1.val| ≤ 2 ^ (403 : ℤ) := fun n => by
    refine le_trans ?_ (C_le n)
    have : (C n).val.re = (C n).1.val := rfl
    rw [← this]; exact Complex.abs_re_le_norm _
  have Cim : ∀ n, |(C n).2.val| ≤ 2 ^ (403 : ℤ) := fun n => by
    refine le_trans ?_ (C_le n)
    have : (C n).val.im = (C n).2.val := rfl
    rw [← this]; exact Complex.abs_im_le_norm _
  have big : (102 / 100 : ℝ) * 2 ^ (403 : ℤ) ≤ 2 ^ (404 : ℤ) := by
    have e : (2 : ℝ) ^ (404 : ℤ) = 2 * 2 ^ (403 : ℤ) := by
      rw [show (404 : ℤ) = 1 + 403 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg zero_le_two _)
  have B500 : (2 : ℝ) ^ (404 : ℤ) ≤ 2 ^ (500 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have fin : ∀ (b : Fin N → Float64Val) (r : Float64Val), Checked true a b r → (∀ n, (b n).IsFin) →
      (∀ n, |(b n).val| ≤ 2 ^ (403 : ℤ)) → r.IsFin ∧ |r.val| ≤ 5001 * (2 ^ (404 : ℤ) + etaMin) := by
    intro b r h bf bl
    refine matmul_small M N_le h (zpow_nonneg zero_le_two _) B500 fun n => ⟨a_fin n, bf n, ?_⟩
    rw [abs_mul]
    exact (mul_le_mul (a_le n) (bl n) (abs_nonneg _) (by norm_num)).trans big
  have r1 := fin _ _ hre (fun n => (C_fin n).1) Cre
  have r2 := fin _ _ him (fun n => (C_fin n).2) Cim
  have Xf : X.IsFin := ⟨r1.1, r2.1⟩
  have size : 5001 * (2 ^ (404 : ℤ) + etaMin) ≤ 2 ^ (418 : ℤ) := by
    have h1 : etaMin ≤ 2 ^ (404 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    have e : (2 : ℝ) ^ (418 : ℤ) = 16384 * 2 ^ (404 : ℤ) := by
      rw [show (418 : ℤ) = 14 + 404 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    rw [e]
    have h0 := zpow_nonneg (zero_le_two (α := ℝ)) 404
    generalize (2 : ℝ) ^ (404 : ℤ) = Y at h0 h1 ⊢
    linarith
  refine ⟨Xf, ?_, ?_⟩
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |X.val.re| ≤ 2 ^ (418 : ℤ) := (r1.2.trans size)
    have h2 : |X.val.im| ≤ 2 ^ (418 : ℤ) := (r2.2.trans size)
    have e : (2 : ℝ) ^ (420 : ℤ) = 4 * 2 ^ (418 : ℤ) := by
      rw [show (420 : ℤ) = 2 + 418 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    rw [e]
    have h0 := zpow_nonneg (zero_le_two (α := ℝ)) 418
    generalize (2 : ℝ) ^ (418 : ℤ) = Y at h0 h1 h2 ⊢
    linarith
  set t : ℝ := N * etaMin * (1 + u) ^ N with ht
  have t0 : 0 ≤ t := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) eta0) (pow_nonneg (by linarith) _)
  set d : ℂ := X.val - ∑ n, ((a n).val : ℂ) * (C n).val with hd
  have dre : d.re = X.1.val - ∑ n, (a n).val * (C n).1.val := by
    rw [hd, Complex.sub_re, Complex.re_sum]
    exact congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun n _ => by rw [Complex.re_ofReal_mul]; rfl)
  have dim : d.im = X.2.val - ∑ n, (a n).val * (C n).2.val := by
    rw [hd, Complex.sub_im, Complex.im_sum]
    exact congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun n _ => by rw [Complex.im_ofReal_mul]; rfl)
  have part : ∀ (b : Fin N → Float64Val) (r : Float64Val), Checked true a b r → r.IsFin →
      |r.val - ∑ n, (a n).val * (b n).val| ≤ 2501 * u * (∑ n, |(a n).val| * |(b n).val|) + t := by
    intro b r h rf
    have e := (h.err rf).2
    refine e.trans (add_le_add ?_ le_rfl)
    refine mul_le_mul (checked_2500 N_le) (le_of_eq (Finset.sum_congr rfl fun n _ => abs_mul _ _))
      (Finset.sum_nonneg fun n _ => abs_nonneg _) (by positivity)
  have dn : ‖d‖ ≤ 2501 * u * (∑ n, |(a n).val| * ‖(C n).val‖) + 2 * t := by
    refine norm_parts d (fun n => |(a n).val|) (fun n => (C n).val) (fun n => abs_nonneg _) (by positivity) t0 ?_ ?_
    · rw [dre]; exact part _ _ hre r1.1
    · rw [dim]; exact part _ _ him r2.1
  have split : X.val - ∑ n, (E n : ℂ) * c n
      = d + ∑ n, ((((a n).val - E n : ℝ) : ℂ) * (C n).val) + ∑ n, (E n : ℂ) * ((C n).val - c n) := by
    have e1 : ∑ n, ((((a n).val - E n : ℝ) : ℂ) * (C n).val)
        = ∑ n, ((a n).val : ℂ) * (C n).val - ∑ n, (E n : ℂ) * (C n).val := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by push_cast; ring
    have e2 : ∑ n, (E n : ℂ) * ((C n).val - c n) = ∑ n, (E n : ℂ) * (C n).val - ∑ n, (E n : ℂ) * c n := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e1, e2, hd]; ring
  have s2 : ‖∑ n, ((((a n).val - E n : ℝ) : ℂ) * (C n).val)‖ ≤ ∑ n, |(a n).val - E n| * ‖(C n).val‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have s3 : ‖∑ n, (E n : ℂ) * ((C n).val - c n)‖ ≤ (100512 / 100000) ^ 2 * e := by
    have h1 : ‖∑ n, (E n : ℂ) * ((C n).val - c n)‖ ≤ ∑ n, (100512 / 100000) ^ 2 * ‖(C n).val - c n‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (E_le2 n) (norm_nonneg _)
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left near_c (by positivity))
  have both : 2501 * u * (∑ n, |(a n).val| * ‖(C n).val‖) + ∑ n, |(a n).val - E n| * ‖(C n).val‖
      ≤ 58 / 100 * ∑ n, ‖(C n).val‖ * gm n := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    have h1 : 2501 * u * |(a n).val| + |(a n).val - E n| ≤ 58 / 100 * gm n := by
      refine le_trans (add_le_add ?_ le_rfl) (near n)
      exact mul_le_mul_of_nonneg_left (a_le n) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (C n).val)
    linarith
  have S0 : 0 ≤ ∑ n, ‖(C n).val‖ * gm n := by
    refine Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) ?_
    have h1 := near n
    have h2 := abs_nonneg ((a n).val - E n)
    have h3 : 0 ≤ 2501 * u * (102 / 100) := by positivity
    linarith
  have tsmall : 2 * t ≤ 1 / 10 ^ 300 := by
    have p2 : (1 + u) ^ N ≤ 2 := (growth_10201 (by omega)).2
    have Nr : (N : ℝ) ≤ 2500 := by exact_mod_cast N_le
    have h1 : t ≤ 2500 * etaMin * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right Nr eta0) p2 (pow_nonneg (by linarith) _) (by positivity)
    have h2 : 10000 * etaMin ≤ 1 / 10 ^ 300 := by
      have h3 : 10000 * etaMin ≤ 2 ^ (-1060 : ℤ) := by
        have e : (2 : ℝ) ^ (-1060 : ℤ) = 16384 * etaMin := by
          rw [etaMin_eq, show (-1060 : ℤ) = 14 + -1074 by norm_num, zpow_add₀ two_ne_zero]; norm_num
        rw [e]; exact mul_le_mul_of_nonneg_right (by norm_num) eta0
      refine h3.trans ?_
      have e : (2 : ℝ) ^ (-1060 : ℤ) = ((2 : ℝ) ^ (1060 : ℕ))⁻¹ := by rw [zpow_neg]; rfl
      rw [e, one_div]
      refine inv_anti₀ (by positivity) ?_
      rw [show (10 : ℝ) ^ 300 = (10 ^ 3) ^ 100 by rw [← pow_mul]]
      refine le_trans (pow_le_pow_left₀ (by positivity) (show (10 : ℝ) ^ 3 ≤ 2 ^ 10 by norm_num) 100) ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by norm_num)
    linarith
  have tal : (1 : ℝ) / 10 ^ 300 ≤ 1 / 30000 * (1 / 10 ^ 100) := by
    rw [div_mul_div_comm, one_mul]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [show (300 : ℕ) = 100 + 200 by norm_num, pow_add, mul_comm (30000 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (show (30000 : ℝ) ≤ 10 ^ 5 by norm_num) ?_
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have al0 : 0 ≤ al := le_trans (by positivity) al_lo
  have tl : 2 * t ≤ 1 / 30000 * al :=
    (tsmall.trans tal).trans (mul_le_mul_of_nonneg_left al_lo (by norm_num))
  have sq : (100512 / 100000 : ℝ) ^ 2 = 10102662144 / 10000000000 := by norm_num
  rw [sq] at s3
  have main : 58 / 100 * (∑ n, ‖(C n).val‖ * gm n) + 10102662144 / 10000000000 * e
      ≤ 10102662144 / 10000000000 * al := by
    have := mul_le_mul_of_nonneg_left al_sum (show (0 : ℝ) ≤ 10102662144 / 10000000000 by norm_num)
    linarith
  linarith

/-! #### The exponent -/

/-- A logarithm of a computed number against the logarithm of the exact one. -/
lemma log_near {x x' k : ℝ} (x0 : 0 < x) (k0 : 0 ≤ k) (k1 : k ≤ 63) (h : |x' - x| ≤ k * u * x) :
    |Real.log x' - Real.log x| ≤ (k + 1 / 10) * u := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  set d := (x' - x) / x with hd
  have dk : |d| ≤ k * u := by
    rw [hd, abs_div, abs_of_pos x0, div_le_iff₀ x0]; exact h
  have ku : k * u ≤ 1 / 10 ^ 13 := by
    have := mul_le_mul k1 hu1 hu (by norm_num : (0 : ℝ) ≤ 63)
    linarith
  have d1 : -(1 / 10 ^ 13) ≤ d ∧ d ≤ 1 / 10 ^ 13 := abs_le.1 (dk.trans ku)
  have pos : 0 < 1 + d := by linarith [d1.1]
  have x'e : x' = x * (1 + d) := by rw [hd]; field_simp; ring
  have e : Real.log x' - Real.log x = Real.log (1 + d) := by
    rw [x'e, Real.log_mul x0.ne' pos.ne']; ring
  rw [e]
  have up := Real.log_le_sub_one_of_pos pos
  have lo := Real.one_sub_inv_le_log_of_pos pos
  have inv : -(|d| / (1 - 1 / 10 ^ 13)) ≤ 1 - (1 + d)⁻¹ := by
    have e2 : 1 - (1 + d)⁻¹ = d / (1 + d) := by field_simp; ring
    rw [e2, neg_le, ← neg_div]
    refine (div_le_div_of_nonneg_right (neg_le_abs d) pos.le).trans ?_
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith [d1.1])
  have small : |d| / (1 - 1 / 10 ^ 13) ≤ (k + 1 / 10) * u := by
    rw [div_le_iff₀ (by norm_num)]
    refine dk.trans ?_
    have := mul_le_mul_of_nonneg_left (show (k : ℝ) + 1 / 10 ≤ 64 by linarith) hu
    have e3 : (k + 1 / 10) * u * (1 - 1 / 10 ^ 13) = k * u + u / 10 - ((k + 1 / 10) * u) / 10 ^ 13 := by ring
    rw [e3]
    linarith
  rw [abs_le]
  constructor
  · linarith
  · refine le_trans up ?_
    have h1 : d ≤ k * u := (le_abs_self d).trans dk
    linarith

/-- One of the logarithms of lines 225-228. -/
lemma log_node (M : ArithModel) {X L : Float64Val} {x k B : ℝ} (Xf : X.IsFin) (X0 : 0 < X.val) (x0 : 0 < x)
    (k0 : 0 ≤ k) (k1 : k ≤ 625 / 10) (h : |X.val - x| ≤ k * u * x) (size : |Real.log X.val| ≤ B) (B1 : B ≤ 1000)
    (hL : L ∈ card_log X) :
    L.IsFin ∧ |L.val| ≤ B + 1 ∧ |L.val - Real.log x| ≤ 63 * u + 601 / 100 * u * |L.val| ∧
      |L.val - Real.log X.val| ≤ 6 * u * |Real.log X.val| + (2 : ℝ) ^ (-1000 : ℤ) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  set a := (2 : ℝ) ^ (-1000 : ℤ) with ha
  have a0 : 0 < a := zpow_pos two_pos _
  have a1 : a ≤ u / 10 ^ 40 := by
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -200)) ?_
    unfold u; norm_num
  have au : a ≤ u := a1.trans (div_le_self hu (by norm_num))
  have B0 : 0 ≤ B := (abs_nonneg _).trans size
  have omega : (2000 : ℝ) ≤ omegaMax / 2 := by
    have : (2 : ℝ) ^ (20 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
    norm_num at this; linarith
  have r := hL ⟨Xf, X0⟩ (size.trans (B1.trans (le_trans (by norm_num) omega)))
  rw [← ha] at r
  obtain ⟨Lf, e⟩ := r
  have e' : |L.val - Real.log X.val| ≤ 6 * u * |Real.log X.val| + a := e
  have near := log_near x0 k0 (le_trans k1 (by norm_num)) h
  have small : 6 * u * |Real.log X.val| + a ≤ 1 / 10 ^ 11 := by
    have h1 := mul_le_mul_of_nonneg_left (size.trans B1) (show (0 : ℝ) ≤ 6 * u by positivity)
    linarith
  have Lle : |L.val| ≤ B + 1 := by
    have h1 := abs_sub_abs_le_abs_sub L.val (Real.log X.val)
    linarith
  refine ⟨Lf, Lle, ?_, e'⟩
  have logL : |Real.log X.val| ≤ |L.val| + (6 * u * |Real.log X.val| + a) := by
    have h1 := abs_sub_abs_le_abs_sub (Real.log X.val) L.val
    rw [abs_sub_comm] at h1
    linarith
  have err : 6 * u * |Real.log X.val| + a ≤ 601 / 100 * u * |L.val| + 2 * a := by
    set l := |Real.log X.val| with hl
    set m := |L.val| with hm
    have m0 : 0 ≤ m := abs_nonneg _
    have l0 : 0 ≤ l := abs_nonneg _
    have h1 : l * (1 - 6 * u) ≤ m + a := by linarith
    have h2 : 6 * u ≤ (601 / 100 * u) * (1 - 6 * u) := by
      have := mul_le_mul_of_nonneg_right hu1 hu
      nlinarith only [this, hu]
    have h3 := mul_le_mul_of_nonneg_right h2 l0
    have h4 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 601 / 100 * u by positivity)
    have h5 := mul_le_mul_of_nonneg_right (show 601 / 100 * u ≤ 1 by linarith) a0.le
    linarith
  have tri := abs_sub_le L.val (Real.log X.val) (Real.log x)
  have k2 : (k + 1 / 10) * u ≤ 626 / 10 * u := mul_le_mul_of_nonneg_right (by linarith) hu
  linarith

/-- Logarithms of numbers in `[2^-1009, 2]`. -/
lemma log_size {x : ℝ} (lo : (2 : ℝ) ^ (-1009 : ℤ) ≤ x) (hi : x ≤ 2) : |Real.log x| ≤ 700 := by
  have x0 : 0 < x := lt_of_lt_of_le (zpow_pos two_pos _) lo
  have l2 := Real.log_two_lt_d9
  have l20 : (0 : ℝ) ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have h1 := Real.log_le_log x0 hi
  have h2 := Real.log_le_log (zpow_pos (two_pos : (0 : ℝ) < 2) _) lo
  rw [Real.log_zpow] at h2
  push_cast at h2
  rw [abs_le]; constructor <;> linarith

/-- Two relative errors after each other. -/
lemma rel_comp (x y z e1 e2 e3 : ℝ) (z0 : 0 ≤ z) (p1 : 0 ≤ e1) (p2 : 0 ≤ e2)
    (h1 : |y - z| ≤ e1 * z) (h2 : |x - y| ≤ e2 * y) (h3 : e1 + e2 + e1 * e2 ≤ e3) : |x - z| ≤ e3 * z := by
  have y1 : y ≤ (1 + e1) * z := by linarith [(abs_le.1 h1).2]
  have h4 := mul_le_mul_of_nonneg_left y1 p2
  have h5 := mul_le_mul_of_nonneg_right h3 z0
  have := abs_sub_le x y z
  linarith

/-- `t` of line 222. -/
lemma t_node (M : ArithModel) {L0 R : Float64Val} (Lf : L0.IsFin) (L10 : 10 ≤ L0.val) (L100 : L0.val ≤ 100)
    (Rf : R.IsFin) (Rlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ R.val) (Rhi : R.val ≤ 2 ^ (1000 : ℤ)) {r : ℝ}
    (re : |R.val - r| ≤ 24 * u * r) (r0 : 0 < r) :
    let t' := M.div_rn R (M.add_rn R L0)
    let t := r / (r + L0.val)
    t'.IsFin ∧ 0 < t'.val ∧ |t'.val - t| ≤ 261 / 10 * u * t ∧ (2 : ℝ) ^ (-1009 : ℤ) ≤ t'.val ∧ t'.val ≤ 2 := by
  intro t' t
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have uu : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
  set a := R.val with ha
  set L := L0.val with hL
  have a0 : 0 < a := lt_of_lt_of_le (zpow_pos two_pos _) Rlo
  have re' := abs_le.1 re
  have ur : 24 * u * r ≤ r / 10 ^ 13 := by
    have := mul_le_mul_of_nonneg_right (show 24 * u ≤ 1 / 10 ^ 13 by linarith) r0.le
    linarith
  have Lp : 0 < L := by linarith
  have rL : 0 < r + L := by linarith
  have aL : 0 < a + L := by linarith
  have t0 : 0 < t := div_pos r0 rL
  have t1 : t ≤ 1 := by
    change r / (r + L) ≤ 1
    rw [div_le_one rL]; linarith
  have dd := sum_radius M Rf Lf L10 L100 Rlo Rhi
  rw [← ha, ← hL] at dd
  set D := M.add_rn R L0 with hD
  have D0 : 0 < D.val := lt_of_lt_of_le (by norm_num) dd.2.2.1
  -- t'
  have Dn : D.val ≠ 0 := D0.ne'
  have Dlo : a ≤ D.val * 2 := by
    have h1 := (abs_le.1 dd.2.1).1
    have h2 := mul_le_mul_of_nonneg_right (show u ≤ 1 / 2 by linarith) aL.le
    linarith
  have qsize : |a / D.val| ≤ 2 ^ (1000 : ℤ) := by
    rw [abs_of_nonneg (div_nonneg a0.le D0.le)]
    refine le_trans (show a / D.val ≤ 2 by rw [div_le_iff₀ D0]; linarith) ?_
    exact le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (1 : ℤ) ≤ 1000))
  have tf := (holds.fields.div_ok M Rf dd.1 Dn qsize).1
  have tv : t'.val = M.rn (a / D.val) := div_rn_val M Rf dd.1 tf
  have q0 : 0 < a / D.val := div_pos a0 D0
  have qlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ a / D.val := by
    rw [le_div_iff₀ D0]
    have Dup : D.val ≤ (1 + u) * (a + L) := by linarith [(abs_le.1 dd.2.1).2]
    have p : (2 : ℝ) ^ (-1022 : ℤ) * (2 ^ (1001 : ℤ)) ≤ 1 := by
      rw [← zpow_add₀ two_ne_zero]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
    have p8 : (2 : ℝ) ^ (-1022 : ℤ) * 256 ≤ 2 ^ (-1000 : ℤ) := by
      have e : (256 : ℝ) = 2 ^ (8 : ℤ) := by norm_num
      rw [e, ← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have z0 : (0 : ℝ) < 2 ^ (-1022 : ℤ) := zpow_pos two_pos _
    have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 1000 := by
      refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -10)) (by norm_num)
    refine (mul_le_mul_of_nonneg_left Dup z0.le).trans ?_
    have uaL := mul_le_mul_of_nonneg_right u_lt_one.le aL.le
    have h2 : (1 + u) * (a + L) ≤ 2 * a + 200 := by linarith
    refine (mul_le_mul_of_nonneg_left h2 z0.le).trans ?_
    have h3 := mul_le_mul_of_nonneg_right big a0.le
    have h4 : (2 : ℝ) ^ (-1022 : ℤ) * 200 ≤ a * (200 / 256) := by
      have h5 := p8.trans Rlo
      linarith
    linarith
  have terr : |t'.val - a / D.val| ≤ u * (a / D.val) := by rw [tv]; exact rn_rel_err_pos M qlo
  have shift_t := sum_shift D0 aL dd.2.1 a a0.le
  have at_t : |a / (a + L) - t| ≤ 24 * u * t := by
    have e : a / (a + L) - t = (L / (a + L)) * ((a - r) / (r + L)) := by
      change a / (a + L) - r / (r + L) = _
      field_simp; ring
    have La : L / (a + L) ≤ 1 := by rw [div_le_one aL]; linarith
    have La0 : 0 ≤ L / (a + L) := div_nonneg Lp.le aL.le
    have h1 : |(a - r) / (r + L)| ≤ 24 * u * t := by
      rw [abs_div, abs_of_pos rL]
      have e2 : 24 * u * t = 24 * u * r / (r + L) := by change 24 * u * (r / (r + L)) = _; ring
      rw [e2]; exact div_le_div_of_nonneg_right re rL.le
    rw [e, abs_mul, abs_of_nonneg La0]
    exact (mul_le_mul La h1 (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  have tq : |a / D.val - t| ≤ (2505 / 100 * u) * t := by
    refine rel_comp _ _ _ (24 * u) (10001 / 10000 * u) _ t0.le (by positivity) (by positivity)
      at_t shift_t ?_
    nlinarith only [hu, uu]
  have tt : |t'.val - t| ≤ 261 / 10 * u * t := by
    refine rel_comp _ _ _ (2505 / 100 * u) u _ t0.le (by positivity) hu tq terr ?_
    nlinarith only [hu, uu]
  have tpos : 0 < t'.val := by
    have h1 := (abs_le.1 terr).1
    have h2 := mul_le_mul_of_nonneg_right (show u ≤ 1 / 2 by linarith) q0.le
    linarith
  have tlo : (2 : ℝ) ^ (-1009 : ℤ) ≤ t'.val := by
    have h1 := (abs_le.1 tt).1
    have h2 := mul_le_mul_of_nonneg_right (show 261 / 10 * u ≤ 1 / 2 by linarith) t0.le
    have h3 : (2 : ℝ) ^ (-1008 : ℤ) ≤ t := by
      change _ ≤ r / (r + L)
      rw [le_div_iff₀ rL]
      have rlo : (2 : ℝ) ^ (-1001 : ℤ) ≤ r := by
        have h4 : (2 : ℝ) ^ (-1000 : ℤ) = 2 * 2 ^ (-1001 : ℤ) := by
          rw [show (-1000 : ℤ) = 1 + -1001 by norm_num, zpow_add₀ two_ne_zero]; norm_num
        linarith [re'.2, Rlo, ur]
      have z0 : (0 : ℝ) < 2 ^ (-1008 : ℤ) := zpow_pos two_pos _
      have big : (2 : ℝ) ^ (-1008 : ℤ) ≤ 1 / 1000 := by
        refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1008 : ℤ) ≤ -10)) (by norm_num)
      have p7 : (2 : ℝ) ^ (-1008 : ℤ) * 128 = 2 ^ (-1001 : ℤ) := by
        have e : (128 : ℝ) = 2 ^ (7 : ℤ) := by norm_num
        rw [e, ← zpow_add₀ two_ne_zero]; norm_num
      have h5 := mul_le_mul_of_nonneg_right big r0.le
      have h6 := mul_le_mul_of_nonneg_left L100 z0.le
      linarith
    have e : (2 : ℝ) ^ (-1008 : ℤ) = 2 * 2 ^ (-1009 : ℤ) := by
      rw [show (-1008 : ℤ) = 1 + -1009 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    linarith
  have thi : t'.val ≤ 2 := by
    have h1 := (abs_le.1 tt).2
    have h2 := mul_le_mul_of_nonneg_right (show 261 / 10 * u ≤ 1 by linarith) t0.le
    linarith
  exact ⟨tf, tpos, tt, tlo, thi⟩

/-- `s` of line 223. -/
lemma s_node (M : ArithModel) {L0 R s' : Float64Val} (Lf : L0.IsFin) (L10 : 10 ≤ L0.val) (L100 : L0.val ≤ 100)
    (Rf : R.IsFin) (Rlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ R.val) (Rhi : R.val ≤ 2 ^ (1000 : ℤ)) {r : ℝ}
    (re : |R.val - r| ≤ 24 * u * r) (r0 : 0 < r) (hs : s' ∈ torch_quotient M L0 (M.add_rn R L0)) :
    let s := L0.val / (r + L0.val)
    s'.IsFin ∧ 0 < s'.val ∧ |s'.val - s| ≤ 273 / 10 * u * s ∧ (2 : ℝ) ^ (-1009 : ℤ) ≤ s'.val ∧ s'.val ≤ 2 := by
  intro s
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have uu : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
  set a := R.val with ha
  set L := L0.val with hL
  have a0 : 0 < a := lt_of_lt_of_le (zpow_pos two_pos _) Rlo
  have re' := abs_le.1 re
  have ur : 24 * u * r ≤ r / 10 ^ 13 := by
    have := mul_le_mul_of_nonneg_right (show 24 * u ≤ 1 / 10 ^ 13 by linarith) r0.le
    linarith
  have Lp : 0 < L := by linarith
  have rL : 0 < r + L := by linarith
  have aL : 0 < a + L := by linarith
  have s0 : 0 < s := div_pos Lp rL
  have s1 : s ≤ 1 := by
    change L / (r + L) ≤ 1
    rw [div_le_one rL]; linarith
  have dd := sum_radius M Rf Lf L10 L100 Rlo Rhi
  rw [← ha, ← hL] at dd
  set D := M.add_rn R L0 with hD
  have D0 : 0 < D.val := lt_of_lt_of_le (by norm_num) dd.2.2.1
  have S := num_over M Lf dd.1 (hL ▸ L10) (hL ▸ L100) dd.2.2.1 dd.2.2.2 hs
  rw [← hL] at S
  have shift_s := sum_shift D0 aL dd.2.1 L Lp.le
  have at_s : |L / (a + L) - s| ≤ 241 / 10 * u * s := by
    have e : L / (a + L) - s = s * ((r - a) / (a + L)) := by
      change L / (a + L) - L / (r + L) = L / (r + L) * _
      field_simp; ring
    have h1 : |(r - a) / (a + L)| ≤ 241 / 10 * u := by
      rw [abs_div, abs_of_pos aL, div_le_iff₀ aL, abs_sub_comm]
      refine re.trans ?_
      have h2 : r * (1 - 1 / 10 ^ 13) ≤ a := by linarith [re'.1]
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 241 / 10 * u by positivity)
      have h4 := mul_le_mul_of_nonneg_left (show a ≤ a + L by linarith) (show (0 : ℝ) ≤ 241 / 10 * u by positivity)
      have h5 := mul_nonneg hu r0.le
      linarith
    rw [e, abs_mul, abs_of_nonneg s0.le, mul_comm (241 / 10 * u)]
    exact mul_le_mul_of_nonneg_left h1 s0.le
  have sq : |L / D.val - s| ≤ (252 / 10 * u) * s := by
    refine rel_comp _ _ _ (241 / 10 * u) (10001 / 10000 * u) _ s0.le (by positivity) (by positivity)
      at_s shift_s ?_
    nlinarith only [hu, uu]
  have ss : |s'.val - s| ≤ 273 / 10 * u * s := by
    refine rel_comp _ _ _ (252 / 10 * u) (2 * u + u ^ 2) _ s0.le (by positivity) (by positivity)
      sq S.2 ?_
    have : u ^ 2 = u * u := pow_two u
    nlinarith only [hu, uu, hu1, this]
  have spos : 0 < s'.val := by
    have h1 := (abs_le.1 ss).1
    have h2 := mul_le_mul_of_nonneg_right (show 273 / 10 * u ≤ 1 / 2 by linarith) s0.le
    linarith
  have slo : (2 : ℝ) ^ (-1009 : ℤ) ≤ s'.val := by
    have h1 := (abs_le.1 ss).1
    have h2 := mul_le_mul_of_nonneg_right (show 273 / 10 * u ≤ 1 / 2 by linarith) s0.le
    have h3 : (2 : ℝ) ^ (-1008 : ℤ) ≤ s := by
      change _ ≤ L / (r + L)
      rw [le_div_iff₀ rL]
      have rhi : r ≤ 2 ^ (1001 : ℤ) := by
        have h4 : (2 : ℝ) ^ (1001 : ℤ) = 2 * 2 ^ (1000 : ℤ) := by
          rw [show (1001 : ℤ) = 1 + 1000 by norm_num, zpow_add₀ two_ne_zero]; norm_num
        have h6 : r * (1 - 1 / 10 ^ 13) ≤ R.val := by linarith [re'.1, ur]
        rw [h4]
        generalize (2 : ℝ) ^ (1000 : ℤ) = Y at Rhi ⊢
        linarith
      have z0 : (0 : ℝ) < 2 ^ (-1008 : ℤ) := zpow_pos two_pos _
      have big : (2 : ℝ) ^ (-1008 : ℤ) ≤ 1 / 1000 := by
        refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1008 : ℤ) ≤ -10)) (by norm_num)
      have p7 : (2 : ℝ) ^ (-1008 : ℤ) * 2 ^ (1001 : ℤ) ≤ 1 := by
        rw [← zpow_add₀ two_ne_zero]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
      have h5 := mul_le_mul_of_nonneg_left rhi z0.le
      have h6 := mul_le_mul_of_nonneg_right big Lp.le
      generalize (2 : ℝ) ^ (-1008 : ℤ) = Z at z0 h5 h6 p7 ⊢
      generalize (2 : ℝ) ^ (1001 : ℤ) = Y at h5 p7
      linarith
    have e : (2 : ℝ) ^ (-1008 : ℤ) = 2 * 2 ^ (-1009 : ℤ) := by
      rw [show (-1008 : ℤ) = 1 + -1009 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    linarith
  have shi : s'.val ≤ 2 := by
    have h1 := (abs_le.1 ss).2
    have h2 := mul_le_mul_of_nonneg_right (show 273 / 10 * u ≤ 1 by linarith) s0.le
    linarith
  exact ⟨S.1, spos, ss, slo, shi⟩

lemma small_size {x : ℝ} (h : |x| ≤ 10 ^ 6) : |x| ≤ 2 ^ (1000 : ℤ) :=
  h.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (20 : ℤ) ≤ 1000)))

/-- One of the two squares of line 224. -/
lemma sq_leg (M : ArithModel) (C S' : Float64Val) (w : ℝ) (Cf : C.IsFin) (Sf : S'.IsFin) (C10 : 10 ≤ C.val)
    (C200 : C.val ≤ 200) (w0 : 0 < w) (w1 : w ≤ 1) (Slo : (2 : ℝ) ^ (-1009 : ℤ) ≤ S'.val) (Shi : S'.val ≤ 2)
    (Se : |S'.val - w| ≤ 273 / 10 * u * w) :
    (M.mul_rn (M.mul_rn C S') (M.mul_rn C S')).IsFin ∧ 0 ≤ (M.mul_rn (M.mul_rn C S') (M.mul_rn C S')).val ∧
      |(M.mul_rn (M.mul_rn C S') (M.mul_rn C S')).val - (C.val * w) ^ 2| ≤ 58 * u * (C.val * w) ^ 2 + etaMin := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have uu : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
  have eta0 := etaMin_nonneg
  have small : ∀ x : ℝ, |x| ≤ 10 ^ 6 → |x| ≤ 2 ^ (1000 : ℤ) := fun _ h => small_size h
  have S0 : 0 < S'.val := lt_of_lt_of_le (zpow_pos two_pos _) Slo
  have Cp : 0 < C.val := by linarith
  have p0 : 0 < C.val * S'.val := mul_pos Cp S0
  have pn : (2 : ℝ) ^ (-1022 : ℤ) ≤ C.val * S'.val := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1009 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right (show 1 ≤ C.val by linarith) S0.le
    linarith
  have p1 : C.val * S'.val ≤ 400 := by
    have := mul_le_mul C200 Shi S0.le (by norm_num : (0 : ℝ) ≤ 200)
    linarith
  have m1 := holds.fields.mul_ok M Cf Sf (small _ (by rw [abs_of_nonneg p0.le]; linarith))
  set P := M.mul_rn C S' with hP
  have Pv : P.val = M.rn (C.val * S'.val) := mul_rn_val M m1.1
  have Pe : |P.val - C.val * S'.val| ≤ u * (C.val * S'.val) := by rw [Pv]; exact rn_rel_err_pos M pn
  have Cw : 0 < C.val * w := mul_pos Cp w0
  have Sw : |C.val * S'.val - C.val * w| ≤ 273 / 10 * u * (C.val * w) := by
    rw [← mul_sub, abs_mul, abs_of_pos Cp]
    have := mul_le_mul_of_nonneg_left Se Cp.le
    linarith
  have Pw : |P.val - C.val * w| ≤ 284 / 10 * u * (C.val * w) := by
    refine rel_comp _ _ _ (273 / 10 * u) u _ Cw.le (by positivity) hu Sw Pe ?_
    nlinarith only [hu, uu]
  have Pb : |P.val| ≤ 401 := by
    have h1 := (abs_le.1 Pe)
    have h2 := mul_le_mul_of_nonneg_right (show u ≤ 1 / 1000 by linarith) p0.le
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have m2 := holds.fields.mul_ok M m1.1 m1.1 (small _ (by
    rw [abs_mul]; exact (mul_le_mul Pb Pb (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  set Z := M.mul_rn P P with hZ
  have Zv : Z.val = M.rn (P.val * P.val) := mul_rn_val M m2.1
  have Z0 : 0 ≤ Z.val := by rw [Zv]; exact rn_nonneg M (mul_self_nonneg _)
  refine ⟨m2.1, Z0, ?_⟩
  have W0 : 0 ≤ (C.val * w) ^ 2 := sq_nonneg _
  have PP : |P.val * P.val - (C.val * w) ^ 2| ≤ 569 / 10 * u * (C.val * w) ^ 2 := by
    have e : P.val * P.val - (C.val * w) ^ 2 = (P.val - C.val * w) * (P.val - C.val * w + 2 * (C.val * w)) := by
      ring
    have h1 : |P.val - C.val * w + 2 * (C.val * w)| ≤ 20001 / 10000 * (C.val * w) := by
      have h2 := abs_le.1 Pw
      have h3 := mul_le_mul_of_nonneg_right (show 284 / 10 * u ≤ 1 / 10000 by linarith) Cw.le
      rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
    rw [e, abs_mul]
    refine (mul_le_mul Pw h1 (abs_nonneg _) (by positivity)).trans ?_
    have h4 : (284 : ℝ) / 10 * (20001 / 10000) * u ≤ 569 / 10 * u := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 W0
    linarith
  have e1 := abs_rn_sub_le M (P.val * P.val)
  rw [← Zv, abs_of_nonneg (mul_self_nonneg P.val)] at e1
  have PPu : P.val * P.val ≤ 1001 / 1000 * (C.val * w) ^ 2 := by
    have h1 := (abs_le.1 PP).2
    have h2 := mul_le_mul_of_nonneg_right (show 569 / 10 * u ≤ 1 / 1000 by linarith) W0
    linarith
  have e2 := mul_le_mul_of_nonneg_left PPu hu
  have := abs_sub_le Z.val (P.val * P.val) ((C.val * w) ^ 2)
  have uW := mul_nonneg hu W0
  linarith

/-- `t`, `s` and `d` of one point, lines 222-224. -/
lemma tsd (M : ArithModel) {L0 rc R s' : Float64Val} (Lf : L0.IsFin) (L10 : 10 ≤ L0.val) (L100 : L0.val ≤ 100)
    (cf : rc.IsFin) (c10 : 10 ≤ rc.val) (c200 : rc.val ≤ 200) (Rf : R.IsFin)
    (Rlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ R.val) (Rhi : R.val ≤ 2 ^ (1000 : ℤ)) {r : ℝ} (re : |R.val - r| ≤ 24 * u * r)
    (hs : s' ∈ torch_quotient M L0 (M.add_rn R L0)) :
    let t' := M.div_rn R (M.add_rn R L0)
    let d' := M.add_rn (M.mul_rn (M.mul_rn L0 t') (M.mul_rn L0 t')) (M.mul_rn (M.mul_rn rc s') (M.mul_rn rc s'))
    let t := r / (r + L0.val)
    let s := L0.val / (r + L0.val)
    let d := (L0.val * t) ^ 2 + (rc.val * s) ^ 2
    0 < r ∧ (0 < t ∧ 0 < s ∧ 0 < d) ∧
      (t'.IsFin ∧ 0 < t'.val ∧ |t'.val - t| ≤ 261 / 10 * u * t ∧ |Real.log t'.val| ≤ 700) ∧
      (s'.IsFin ∧ 0 < s'.val ∧ |s'.val - s| ≤ 273 / 10 * u * s ∧ |Real.log s'.val| ≤ 700) ∧
      (d'.IsFin ∧ 0 < d'.val ∧ |d'.val - d| ≤ 62 * u * d ∧ |Real.log d'.val| ≤ 700) := by
  intro t' d' t s d
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have eta0 := etaMin_nonneg
  have a0 : 0 < R.val := lt_of_lt_of_le (zpow_pos two_pos _) Rlo
  have r0 : 0 < r := by
    by_contra h
    have h1 := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 24 * u by positivity) (not_lt.1 h)
    linarith [(abs_le.1 re).2, not_lt.1 h]
  have T : t'.IsFin ∧ 0 < t'.val ∧ |t'.val - t| ≤ 261 / 10 * u * t ∧ (2 : ℝ) ^ (-1009 : ℤ) ≤ t'.val ∧ t'.val ≤ 2 :=
    t_node M Lf L10 L100 Rf Rlo Rhi re r0
  have S : s'.IsFin ∧ 0 < s'.val ∧ |s'.val - s| ≤ 273 / 10 * u * s ∧ (2 : ℝ) ^ (-1009 : ℤ) ≤ s'.val ∧ s'.val ≤ 2 :=
    s_node M Lf L10 L100 Rf Rlo Rhi re r0 hs
  obtain ⟨tf, tpos, tt, tlo, thi⟩ := T
  obtain ⟨sf, spos, ss, slo, shi⟩ := S
  set L := L0.val with hL
  set c := rc.val with hc
  have Lp : 0 < L := by linarith
  have rL : 0 < r + L := by linarith
  have t0 : 0 < t := div_pos r0 rL
  have s0 : 0 < s := div_pos Lp rL
  have ts : t + s = 1 := by
    change r / (r + L) + L / (r + L) = 1
    rw [← add_div, div_self rL.ne']
  have t1 : t ≤ 1 := by linarith
  have s1 : s ≤ 1 := by linarith
  have tt' : |t'.val - t| ≤ 273 / 10 * u * t :=
    tt.trans (mul_le_mul_of_nonneg_right (by linarith) t0.le)
  have A := sq_leg M L0 t' t Lf tf (hL ▸ L10) (by rw [← hL]; linarith) t0 t1 tlo thi tt'
  have B := sq_leg M rc s' s cf sf (hc ▸ c10) (hc ▸ c200) s0 s1 slo shi ss
  rw [← hL] at A
  rw [← hc] at B
  have small : ∀ x : ℝ, |x| ≤ 10 ^ 6 → |x| ≤ 2 ^ (1000 : ℤ) := fun _ h => small_size h
  set A' := M.mul_rn (M.mul_rn L0 t') (M.mul_rn L0 t') with hA'
  set B' := M.mul_rn (M.mul_rn rc s') (M.mul_rn rc s') with hB'
  have dlo : 49 ≤ d := by
    change 49 ≤ (L * t) ^ 2 + (c * s) ^ 2
    have h1 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right L10 t0.le) 2
    have h2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right c10 s0.le) 2
    have e : s = 1 - t := by linarith
    rw [e] at h2 ⊢
    nlinarith only [h1, h2, sq_nonneg (t - 1 / 2)]
  have dhi : d ≤ 40000 := by
    change (L * t) ^ 2 + (c * s) ^ 2 ≤ 40000
    have h1 := pow_le_pow_left₀ (mul_nonneg Lp.le t0.le)
      (mul_le_mul_of_nonneg_right (show L ≤ 200 by linarith) t0.le) 2
    have h2 := pow_le_pow_left₀ (mul_nonneg (by linarith : (0 : ℝ) ≤ c) s0.le)
      (mul_le_mul_of_nonneg_right c200 s0.le) 2
    have h3 := mul_nonneg t0.le s0.le
    have h4 : t ^ 2 + s ^ 2 ≤ 1 := by
      have : (t + s) ^ 2 = 1 := by rw [ts]; norm_num
      nlinarith only [this, h3]
    nlinarith only [h1, h2, h4]
  have d0 : 0 < d := lt_of_lt_of_le (by norm_num) dlo
  have legs : |A'.val + B'.val - d| ≤ 58 * u * d + 2 * etaMin := by
    have e : A'.val + B'.val - d = (A'.val - (L * t) ^ 2) + (B'.val - (c * s) ^ 2) := by
      change _ - ((L * t) ^ 2 + (c * s) ^ 2) = _
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have e2 : 58 * u * d = 58 * u * (L * t) ^ 2 + 58 * u * (c * s) ^ 2 := by
      change 58 * u * ((L * t) ^ 2 + (c * s) ^ 2) = _
      ring
    linarith [A.2.2, B.2.2]
  have eta1 : etaMin ≤ u / 10 ^ 40 := eta_le_u
  have legu : |A'.val + B'.val - d| ≤ 59 * u * d := by
    refine legs.trans ?_
    have h1 := mul_le_mul_of_nonneg_left dlo hu
    have h2 : u / 10 ^ 40 ≤ u := div_le_self hu (by norm_num)
    linarith
  have sumsize : |A'.val + B'.val| ≤ 10 ^ 6 := by
    rw [abs_of_nonneg (add_nonneg A.2.1 B.2.1)]
    have h1 := (abs_le.1 legu).2
    have h2 := mul_le_mul_of_nonneg_right (show 59 * u ≤ 1 by linarith) d0.le
    linarith
  have F := holds.fields.add_ok M A.1 B.1 (small _ sumsize)
  have dv : d'.val = M.rn (A'.val + B'.val) := add_rn_val M F.1
  have de : |d'.val - d| ≤ 62 * u * d := by
    have h1 := F.2
    change |d'.val - (A'.val + B'.val)| ≤ _ at h1
    rw [abs_of_nonneg (add_nonneg A.2.1 B.2.1)] at h1
    have h2 : A'.val + B'.val ≤ 1001 / 1000 * d := by
      have h3 := (abs_le.1 legu).2
      have h4 := mul_le_mul_of_nonneg_right (show 59 * u ≤ 1 / 1000 by linarith) d0.le
      linarith
    have h5 := mul_le_mul_of_nonneg_left h2 hu
    have := abs_sub_le d'.val (A'.val + B'.val) d
    have ud := mul_nonneg hu d0.le
    linarith
  have d'r : 1 ≤ d'.val ∧ d'.val ≤ 50000 := by
    have h1 := abs_le.1 de
    have h2 := mul_le_mul_of_nonneg_right (show 62 * u ≤ 1 / 100 by linarith) d0.le
    constructor <;> linarith [h1.1, h1.2]
  have logd : |Real.log d'.val| ≤ 700 := by
    have h1 : 0 ≤ Real.log d'.val := Real.log_nonneg d'r.1
    have h2 := Real.log_le_log (lt_of_lt_of_le one_pos d'r.1)
      (d'r.2.trans (show (50000 : ℝ) ≤ 2 ^ 16 by norm_num))
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_lt_d9
    push_cast at h2
    rw [abs_of_nonneg h1]; linarith
  exact ⟨r0, ⟨t0, s0, d0⟩, ⟨tf, tpos, tt, log_size tlo thi⟩, ⟨sf, spos, ss, log_size slo shi⟩,
    ⟨F.1, lt_of_lt_of_le one_pos d'r.1, de, logd⟩⟩

/-! #### The contract -/

/-- `A(r,x,Q)` of the page, with `n = 2 p_q`. -/
noncomputable def amp_exact (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (rc : ℝ) (pt ps : ℤ) (pd n : ℕ) {nt nx : ℕ}
    (coef : Fin nt → Fin nx → ℂ) (r x Q : ℝ) : ℂ :=
  (((r / (r + G.L0.val)) ^ pt * (G.L0.val / (r + G.L0.val)) ^ ps
      * (((G.L0.val * (r / (r + G.L0.val))) ^ 2 + (rc * (G.L0.val / (r + G.L0.val))) ^ 2) ^ pd)⁻¹ * Q ^ n : ℝ) : ℂ)
    * ∑ k : Fin nt, ∑ l : Fin nx,
      coef k l * (((Chebyshev.T ℝ (k.val : ℤ)).eval (G.xi i (r / (r + G.L0.val)))
        * (Chebyshev.T ℝ (l.val : ℤ)).eval (G.eta j x) : ℝ) : ℂ)

lemma sum_fin_prod {β : Type} [AddCommMonoid β] {nt nx : ℕ} (f : Fin nt → Fin nx → β) :
    ∑ n : Fin (nt * nx), f (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 = ∑ k, ∑ l, f k l := by
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun q : Fin nt × Fin nx => f q.1 q.2), Fintype.sum_prod_type]

/-- The values of the basis at one node against `T_k (xi) T_l (eta)` with the exact coordinates: the data that
`sum_bound` takes. -/
lemma amp_basis (M : ArithModel) {ι : Type} (x1 x2 : ι → Float64Val) (p : ι) {nt nx : ℕ} (nt_le : nt ≤ 100)
    (nx_le : nx ≤ 100) {xi eta rt rx : ℝ} (rt0 : 0 ≤ rt) (rt1 : rt ≤ 201 * 10 ^ 4) (rx0 : 0 ≤ rx)
    (rx1 : rx ≤ 72 * 10 ^ 6) (f1 : (x1 p).IsFin) (f2 : (x2 p).IsFin) (s1 : |(x1 p).val| ≤ 1 + 1 / 10 ^ 7)
    (s2 : |(x2 p).val| ≤ 1 + 1 / 10 ^ 7) (d1 : |(x1 p).val - xi| ≤ 32 * u * rt)
    (d2 : |(x2 p).val - eta| ≤ 51 * u * rx) (k : Fin nt) (l : Fin nx) :
    let a := M.mul_rn (chebyshev_values M x1 nt p k) (chebyshev_values M x2 nx p l)
    let E := (Chebyshev.T ℝ (k.val : ℤ)).eval xi * (Chebyshev.T ℝ (l.val : ℤ)).eval eta
    a.IsFin ∧ |a.val| ≤ 102 / 100 ∧ |E| ≤ (100512 / 100000) ^ 2 ∧
      2501 * u * (102 / 100) + |a.val - E| ≤ 58 / 100 * gamma rt rx k.val l.val := by
  intro a E
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have kl : k.val ≤ 100 := by have := k.isLt; omega
  have ll : l.val ≤ 100 := by have := l.isLt; omega
  have u32 : 32 * u * rt ≤ 72 / 10 ^ 10 := by
    have h1 := mul_le_mul_of_nonneg_left rt1 (show (0 : ℝ) ≤ 32 * u by positivity)
    have h2 : 32 * u * (201 * 10 ^ 4) ≤ 72 / 10 ^ 10 := by unfold u; norm_num
    linarith
  have u51 : 51 * u * rx ≤ 408 / 10 ^ 9 := by
    have h1 := mul_le_mul_of_nonneg_left rx1 (show (0 : ℝ) ≤ 51 * u by positivity)
    have h2 : 51 * u * (72 * 10 ^ 6) ≤ 408 / 10 ^ 9 := by unfold u; norm_num
    linarith
  have c1 := chebyshev_values.contract M x1 (n := nt) (by omega) p f1 (s1.trans (by norm_num)) k
  have c2 := chebyshev_values.contract M x2 (n := nx) (by omega) p f2 (s2.trans (by norm_num)) l
  have a1 : |(x1 p).val| ≤ 1 + 51 / 10 ^ 8 := s1.trans (by norm_num)
  have a2 : |(x2 p).val| ≤ 1 + 51 / 10 ^ 8 := s2.trans (by norm_num)
  have b1 : |xi| ≤ 1 + 51 / 10 ^ 8 := by
    have h := abs_sub_abs_le_abs_sub xi (x1 p).val
    rw [abs_sub_comm] at h
    have e : (1 : ℝ) + 1 / 10 ^ 7 + 72 / 10 ^ 10 ≤ 1 + 51 / 10 ^ 8 := by norm_num
    linarith
  have b2 : |eta| ≤ 1 + 51 / 10 ^ 8 := by
    have h := abs_sub_abs_le_abs_sub eta (x2 p).val
    rw [abs_sub_comm] at h
    have e : (1 : ℝ) + 1 / 10 ^ 7 + 408 / 10 ^ 9 ≤ 1 + 51 / 10 ^ 8 := by norm_num
    linarith
  have g1 := cheb_near k.val kl a1 b1
  have g2 := cheb_near l.val ll a2 b2
  have h1 := cheb_near k.val kl b1 b1
  have h2 := cheb_near l.val ll b2 b2
  have k2 : (k.val : ℝ) ^ 2 ≤ 10 ^ 4 := by
    have : (k.val : ℝ) ≤ 100 := by exact_mod_cast kl
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) this 2).trans (by norm_num)
  have l2 : (l.val : ℝ) ^ 2 ≤ 10 ^ 4 := by
    have : (l.val : ℝ) ≤ 100 := by exact_mod_cast ll
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) this 2).trans (by norm_num)
  set e1 := u * (k.val : ℝ) ^ 2 * (3217 / 100 * rt + 16 / 10) with he1
  set e2 := u * (l.val : ℝ) ^ 2 * (5127 / 100 * rx + 16 / 10) with he2
  have slope : ∀ (n2 T' V0 V d rho C D : ℝ), 0 ≤ n2 → |T' - V0| ≤ 16 / 10 * u * n2 →
      |V0 - V| ≤ n2 * (100512 / 100000) * d → d ≤ C * u * rho → 100512 / 100000 * C ≤ D → 0 ≤ rho →
      |T' - V| ≤ u * n2 * (D * rho + 16 / 10) := by
    intro n2 T' V0 V d rho C D n0 h3 h4 h5 h6 h7
    have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ n2 * (100512 / 100000) by positivity)
    have h9 := mul_le_mul_of_nonneg_right h6 (mul_nonneg (mul_nonneg n0 hu) h7)
    have := abs_sub_le T' V0 V
    linarith
  have t1 : |(chebyshev_values M x1 nt p k).val - (Chebyshev.T ℝ (k.val : ℤ)).eval xi| ≤ e1 :=
    slope _ _ _ _ _ rt 32 (3217 / 100) (sq_nonneg _) c1.2.1 g1.2 d1 (by norm_num) rt0
  have t2 : |(chebyshev_values M x2 nx p l).val - (Chebyshev.T ℝ (l.val : ℤ)).eval eta| ≤ e2 :=
    slope _ _ _ _ _ rx 51 (5127 / 100) (sq_nonneg _) c2.2.1 g2.2 d2 (by norm_num) rx0
  have s10 : e1 ≤ 1 / 10 ^ 4 := by
    have h3 : (k.val : ℝ) ^ 2 * (3217 / 100 * rt + 16 / 10) ≤ 10 ^ 4 * (3217 / 100 * (201 * 10 ^ 4) + 16 / 10) :=
      mul_le_mul k2 (add_le_add (mul_le_mul_of_nonneg_left rt1 (by norm_num)) le_rfl)
        (by linarith) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 hu
    have h5 : u * (10 ^ 4 * (3217 / 100 * (201 * 10 ^ 4) + 16 / 10)) ≤ 1 / 10 ^ 4 := by unfold u; norm_num
    rw [he1, mul_assoc]; linarith
  have s20 : e2 ≤ 42 / 10 ^ 4 := by
    have h3 : (l.val : ℝ) ^ 2 * (5127 / 100 * rx + 16 / 10) ≤ 10 ^ 4 * (5127 / 100 * (72 * 10 ^ 6) + 16 / 10) :=
      mul_le_mul l2 (add_le_add (mul_le_mul_of_nonneg_left rx1 (by norm_num)) le_rfl)
        (by linarith) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 hu
    have h5 : u * (10 ^ 4 * (5127 / 100 * (72 * 10 ^ 6) + 16 / 10)) ≤ 42 / 10 ^ 4 := by unfold u; norm_num
    rw [he2, mul_assoc]; linarith
  have B := basis_term M c1.1 c2.1 t1 t2 h1.1 h2.1 s10 s20
  refine ⟨B.1, B.2.1, ?_, ?_⟩
  · change |_ * _| ≤ _
    rw [abs_mul, pow_two]
    exact mul_le_mul h1.1 h2.1 (abs_nonneg _) (by norm_num)
  · have h3 := B.2.2
    have q1 : 101 / 100 * e1 ≤ 522 / 10 * u * (rt + 2) * (k.val : ℝ) ^ 2 := by
      have h4 : 101 / 100 * (3217 / 100 * rt + 16 / 10) ≤ 522 / 10 * (rt + 2) := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hu (sq_nonneg (k.val : ℝ)))
      rw [he1]; linarith
    have q2 : 1006 / 1000 * e2 ≤ 522 / 10 * u * (rx + 2) * (l.val : ℝ) ^ 2 := by
      have h4 : 1006 / 1000 * (5127 / 100 * rx + 16 / 10) ≤ 522 / 10 * (rx + 2) := by linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hu (sq_nonneg (l.val : ℝ)))
      rw [he2]; linarith
    have c0 : 2501 * u * (102 / 100) + 102 / 100 * u ≤ 58 / 100 * (1 / 10 ^ 12) := by unfold u; norm_num
    have c14 : 522 / 10 * u ≤ 58 / 100 * (1 / 10 ^ 14) := by unfold u; norm_num
    have m1 := mul_le_mul_of_nonneg_right c14 (mul_nonneg (by linarith : (0 : ℝ) ≤ rt + 2) (sq_nonneg (k.val : ℝ)))
    have m2 := mul_le_mul_of_nonneg_right c14 (mul_nonneg (by linarith : (0 : ℝ) ≤ rx + 2) (sq_nonneg (l.val : ℝ)))
    unfold gamma
    change 2501 * u * (102 / 100) + |a.val - E| ≤ _
    linarith

/-- The exponent of the prefactor, lines 225-234, against the exact one. -/
lemma amp_expo (M : ArithModel) (L P : Fin 4 → Float64Val) (E' S : Float64Val) (l : Fin 4 → ℝ)
    (Lf : ∀ m, (L m).IsFin) (Lb : ∀ m, |(L m).val| ≤ 1500) (Le : ∀ m, |(L m).val - l m| ≤ 63 * u
      + 601 / 100 * u * |(L m).val|) (Pf : ∀ m, (P m).IsFin) (Ps : ∑ m, |(P m).val| ≤ 147)
    (hE : Checked true L P E')
    (hS : Checked true (fun m => absF (L m)) (fun m => absF (P m)) S) :
    E'.IsFin ∧ S.IsFin ∧ |E'.val| ≤ 250000 ∧
      (S.val ≤ 2000 → |E'.val - ∑ m, (P m).val * l m| ≤ 29500 * u) ∧
      |E'.val - ∑ m, (P m).val * l m| ≤ 1 / 10 ^ 9 := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have eta0 := etaMin_nonneg
  have eta1 : etaMin ≤ u / 10 ^ 40 := eta_le_u
  have absf : ∀ x : Float64Val, x.IsFin → (absF x).IsFin ∧ (absF x).val = |x.val| := by
    intro x xf
    unfold absF
    split_ifs with h
    · exact ⟨isFin_neg_iff.2 xf, by rw [val_neg, abs_of_neg h]⟩
    · exact ⟨xf, (abs_of_nonneg (not_lt.1 h)).symm⟩
  have P147 : ∀ m, |(P m).val| ≤ 147 := fun m =>
    (Finset.single_le_sum (fun m _ => abs_nonneg (P m).val) (Finset.mem_univ m)).trans Ps
  have prod : ∀ m, |(L m).val * (P m).val| ≤ 220500 := fun m => by
    rw [abs_mul]; exact (mul_le_mul (Lb m) (P147 m) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have B500 : (220500 : ℝ) ≤ 2 ^ (500 : ℤ) :=
    le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (20 : ℤ) ≤ 500))
  have f1 := matmul_small M (by norm_num : 4 ≤ 2500) hE (by norm_num) B500
    (fun m => ⟨Lf m, Pf m, prod m⟩)
  have f2 := matmul_small M (by norm_num : 4 ≤ 2500) hS (by norm_num) B500
    (fun m => ⟨(absf _ (Lf m)).1, (absf _ (Pf m)).1, by
      rw [(absf _ (Lf m)).2, (absf _ (Pf m)).2, ← abs_mul, abs_abs]; exact prod m⟩)
  set T := ∑ m, |(L m).val * (P m).val| with hT
  have T0 : 0 ≤ T := Finset.sum_nonneg fun m _ => abs_nonneg _
  have TS : T ≤ 220500 * 4 := by
    refine (Finset.sum_le_sum fun m _ => prod m).trans (le_of_eq ?_)
    simp; ring
  have T1 : T ≤ 220500 := by
    have h1 : T ≤ ∑ m, 1500 * |(P m).val| := Finset.sum_le_sum fun m _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (Lb m) (abs_nonneg _)
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left Ps (show (0 : ℝ) ≤ 1500 by norm_num)
    linarith
  have growth : (((4 : ℕ) : ℝ) + 1 / 20) * u ≤ 41 / 10 * u ∧ (1 + u) ^ 4 ≤ 2 := by
    have u2 : u ^ 2 ≤ u / 10 ^ 10 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 10 by linarith) hu
      linarith [pow_two u]
    have u3 : u ^ 3 ≤ u / 10 ^ 10 := (pow_le_pow_of_le_one hu (by linarith) (by norm_num : 2 ≤ 3)).trans u2
    have u4 : u ^ 4 ≤ u / 10 ^ 10 := (pow_le_pow_of_le_one hu (by linarith) (by norm_num : 2 ≤ 4)).trans u2
    have e : (1 + u) ^ 4 = 1 + 4 * u + 6 * u ^ 2 + 4 * u ^ 3 + u ^ 4 := by ring
    exact ⟨mul_le_mul_of_nonneg_right (by norm_num) hu, by rw [e]; linarith⟩
  have tiny : ((4 : ℕ) : ℝ) * etaMin * (1 + u) ^ 4 ≤ u / 10 := by
    have h1 := mul_le_mul_of_nonneg_left growth.2 (show (0 : ℝ) ≤ 4 * etaMin by linarith)
    push_cast
    linarith
  have e1 := (hE.err f1.1).2
  have e2 := (hS.err f2.1).2
  rw [← hT] at e1
  have e3 : (∑ m, |(absF (L m)).val * (absF (P m)).val|) = T := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [(absf _ (Lf m)).2, (absf _ (Pf m)).2, ← abs_mul, abs_abs]
  have e4 : (∑ m, (absF (L m)).val * (absF (P m)).val) = T := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [(absf _ (Lf m)).2, (absf _ (Pf m)).2, ← abs_mul]
  rw [e3, e4] at e2
  have gT := mul_le_mul_of_nonneg_right growth.1 T0
  have d1 : |E'.val - ∑ m, (L m).val * (P m).val| ≤ 41 / 10 * u * T + u / 10 := e1.trans (add_le_add gT tiny)
  have d2 : |S.val - T| ≤ 41 / 10 * u * T + u / 10 := e2.trans (add_le_add gT tiny)
  have d3 : |∑ m, (L m).val * (P m).val - ∑ m, (P m).val * l m| ≤ 63 * u * 147 + 601 / 100 * u * T := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ m, |(L m).val * (P m).val - (P m).val * l m|
        ≤ 63 * u * |(P m).val| + 601 / 100 * u * |(L m).val * (P m).val| := by
      intro m
      have e : (L m).val * (P m).val - (P m).val * l m = (P m).val * ((L m).val - l m) := by ring
      rw [e, abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_left (Le m) (abs_nonneg (P m).val)
      linarith
    refine (Finset.sum_le_sum fun m _ => h1 m).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hT]
    exact add_le_add (mul_le_mul_of_nonneg_left Ps (by positivity)) le_rfl
  have tri := abs_sub_le E'.val (∑ m, (L m).val * (P m).val) (∑ m, (P m).val * l m)
  have uT : u * T ≤ u * 220500 := mul_le_mul_of_nonneg_left T1 hu
  refine ⟨f1.1, f2.1, ?_, fun small => ?_, ?_⟩
  · have h1 := abs_sub_abs_le_abs_sub E'.val (∑ m, (L m).val * (P m).val)
    have h2 : |∑ m, (L m).val * (P m).val| ≤ T := Finset.abs_sum_le_sum_abs _ _
    linarith
  · have h1 : T ≤ 2001 := by
      have h2 := (abs_le.1 d2).1
      have h3 := mul_le_mul_of_nonneg_right (show 41 / 10 * u ≤ 1 / 10 ^ 6 by linarith) T0
      linarith
    have uT2 : u * T ≤ u * 2001 := mul_le_mul_of_nonneg_left h1 hu
    linarith
  · have h1 : u * 2300000 ≤ 1 / 10 ^ 9 := by unfold u; norm_num
    linarith

/-- Simple facts on the moduli of line 239. -/
lemma amp_end_facts {XX g al sg mu F : ℝ} (XX0 : 0 ≤ XX) (g0 : 0 ≤ g) (al0 : 0 ≤ al) (F0 : 0 < F)
    (s1 : (1 - u) * (g * al) ≤ sg) (s2 : (1 - u) * F ≤ sg) (m1 : (1 - 6 * u) * XX ≤ mu) (m2 : (1 - u) * F ≤ mu) :
    0 ≤ sg ∧ 0 ≤ mu ∧ F / 2 ≤ sg ∧ g * al ≤ 100001 / 100000 * sg ∧ XX ≤ (1 + 7 * u) * mu := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have sg0 : 0 ≤ sg := le_trans (mul_nonneg (by linarith) F0.le) s2
  have mu0 : 0 ≤ mu := le_trans (mul_nonneg (by linarith) F0.le) m2
  have ga0 : 0 ≤ g * al := mul_nonneg g0 al0
  have F2 : F / 2 ≤ sg := by
    have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - u by linarith) F0.le
    linarith
  have gas : g * al ≤ 100001 / 100000 * sg := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ 100001 / 100000 * (1 - u) by linarith) ga0
    have := mul_le_mul_of_nonneg_left s1 (show (0 : ℝ) ≤ 100001 / 100000 by norm_num)
    linarith
  have XXmu : XX ≤ (1 + 7 * u) * mu := by
    have h3 : 1 ≤ (1 + 7 * u) * (1 - 6 * u) := by
      have := mul_le_mul_of_nonneg_right (show 42 * u ≤ 1 / 2 by linarith) hu
      nlinarith only [this, hu]
    have h6 := mul_le_mul_of_nonneg_right h3 XX0
    have h7 := mul_le_mul_of_nonneg_left m1 (show (0 : ℝ) ≤ 1 + 7 * u by linarith)
    linarith
  exact ⟨sg0, mu0, F2, gas, XXmu⟩

lemma amp_end_gY {XX Y g X1 a : ℝ} (XX0 : 0 ≤ XX) (gY0 : 0 ≤ g * Y) (a0 : 0 ≤ a) (h2 : X1 ≤ 4 * u * g * Y + 2 * a)
    (h5 : g * Y ≤ XX + X1) : g * Y ≤ (1 + 5 * u) * (XX + 2 * a) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have h1 : (1 - 4 * u) * (g * Y) ≤ XX + 2 * a := by linarith
  have h3 : 1 ≤ (1 + 5 * u) * (1 - 4 * u) := by
      have := mul_le_mul_of_nonneg_right (show 20 * u ≤ 1 / 2 by linarith) hu
      nlinarith only [this, hu]
  have h6 := mul_le_mul_of_nonneg_right h3 gY0
  have h7 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 5 * u by linarith)
  linarith

/-- The end of the proof where the term is not tiny: `D` the error, `XX = |X'|`, `Y = |X0|`, `Pn = |P|`, `g` the
computed prefactor, `al` the allowance, `sg` and `mu` the two moduli of line 239, `F = 10^-140`. -/
lemma amp_end_plain {D XX Y Pn g al sg mu b F a X1 rho : ℝ} (XX0 : 0 ≤ XX) (Y0 : 0 ≤ Y) (g0 : 0 ≤ g) (al0 : 0 ≤ al)
    (F0 : 0 < F) (a0 : 0 ≤ a) (aF : a ≤ F / 10 ^ 20) (h2 : X1 ≤ 4 * u * g * Y + 2 * a)
    (h4 : Pn ≤ Y + 10103 / 10000 * al) (h5 : g * Y ≤ XX + X1) (s1 : (1 - u) * (g * al) ≤ sg)
    (s2 : (1 - u) * F ≤ sg) (m1 : (1 - 6 * u) * XX ≤ mu) (m2 : (1 - u) * F ≤ mu) (r10 : rho ≤ 1 / 10 ^ 10)
    (r0 : 0 ≤ rho) (hD : D ≤ X1 + g * (10103 / 10000 * al) + rho * g * Pn)
    (hb : (1 - 5 * u) * (sg + 1 / 10 ^ 11 * mu) ≤ b) :
    (rho ≤ 42 / 10 ^ 13 → D ≤ 102 / 100 * b) ∧ (rho ≤ 198 / 10 ^ 13 → D ≤ 2 * b) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨sg0, mu0, F2, gas, XXmu⟩ := amp_end_facts XX0 g0 al0 F0 s1 s2 m1 m2
  have ga0 : 0 ≤ g * al := mul_nonneg g0 al0
  have gY0 : 0 ≤ g * Y := mul_nonneg g0 Y0
  have gY : g * Y ≤ (1 + 5 * u) * (XX + 2 * a) := amp_end_gY XX0 gY0 a0 h2 h5
  have X10 : g * (10103 / 10000 * al) = 10103 / 10000 * (g * al) := by ring
  have h6 : rho * g * Pn ≤ rho * (g * Y) + rho * (10103 / 10000 * (g * al)) := by
    have := mul_le_mul_of_nonneg_left h4 (mul_nonneg r0 g0)
    linarith
  have rsmall : rho * (10103 / 10000 * (g * al)) ≤ 1 / 10 ^ 9 * (g * al) := by
    have := mul_le_mul_of_nonneg_right
      (show rho * (10103 / 10000) ≤ 1 / 10 ^ 9 by linarith) ga0
    linarith
  have D1 : D ≤ (rho + 4 * u) * (g * Y) + (10103 / 10000 + 1 / 10 ^ 9) * (g * al) + 2 * a := by linarith
  have D2 : D ≤ (rho + 4 * u) * (1 + 5 * u) * XX + 10104 / 10000 * (g * al) + 3 * a := by
    have c0 : 0 ≤ rho + 4 * u := by linarith
    have h7 := mul_le_mul_of_nonneg_left gY c0
    have h8 : (rho + 4 * u) * ((1 + 5 * u) * (2 * a)) ≤ a := by
      have h9 : (rho + 4 * u) * (1 + 5 * u) ≤ 1 / 4 := by
        have := mul_le_mul (show rho + 4 * u ≤ 1 / 8 by linarith) (show 1 + 5 * u ≤ 2 by linarith)
          (by linarith) (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_right h9 (show 0 ≤ 2 * a by linarith)
      linarith
    have h10 : (10103 / 10000 + 1 / 10 ^ 9) * (g * al) ≤ 10104 / 10000 * (g * al) :=
      mul_le_mul_of_nonneg_right (by norm_num) ga0
    linarith
  have D3 : D ≤ (rho + 4 * u) * (1 + 13 * u) * mu + 10106 / 10000 * sg + 3 * a := by
    have c0 : 0 ≤ (rho + 4 * u) * (1 + 5 * u) := mul_nonneg (by linarith) (by linarith)
    have h7 := mul_le_mul_of_nonneg_left XXmu c0
    have h8 : (rho + 4 * u) * (1 + 5 * u) * ((1 + 7 * u) * mu) ≤ (rho + 4 * u) * (1 + 13 * u) * mu := by
      have h9 : (1 + 5 * u) * (1 + 7 * u) ≤ 1 + 13 * u := by
        have := mul_le_mul_of_nonneg_right (show 35 * u ≤ 1 by linarith) hu
        nlinarith only [this, hu]
      have := mul_le_mul_of_nonneg_left h9 (mul_nonneg (show 0 ≤ rho + 4 * u by linarith) mu0)
      linarith
    have h10 := mul_le_mul_of_nonneg_left gas (show (0 : ℝ) ≤ 10104 / 10000 by norm_num)
    linarith
  have a3 : 3 * a ≤ sg / 10 ^ 10 := by linarith
  have u5 : (102 : ℝ) / 100 * (1019 / 1020) ≤ 102 / 100 * (1 - 5 * u) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    linarith
  have bb : (1 - 5 * u) * (sg + 1 / 10 ^ 11 * mu) = (1 - 5 * u) * sg + (1 - 5 * u) * (1 / 10 ^ 11) * mu := by ring
  constructor
  · intro ra
    have c1 : (rho + 4 * u) * (1 + 13 * u) ≤ 43 / 10 ^ 13 := by
      have h1 : rho + 4 * u ≤ 425 / 10 ^ 14 := by
        have h2 : 4 * u ≤ 5 / 10 ^ 14 := by unfold u; norm_num
        linarith
      refine (mul_le_mul h1 (show 1 + 13 * u ≤ 1001 / 1000 by linarith) (by linarith) (by norm_num)).trans ?_
      norm_num
    have c2 := mul_le_mul_of_nonneg_right c1 mu0
    have h11 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 102 / 100 by norm_num)
    rw [bb] at h11
    have h12 := mul_le_mul_of_nonneg_right (show (101 : ℝ) / 100 * (1 / 10 ^ 11) ≤ 102 / 100 * ((1 - 5 * u)
      * (1 / 10 ^ 11)) by
        have : (101 : ℝ) / 100 ≤ 102 / 100 * (1 - 5 * u) := by linarith
        have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / 10 ^ 11 by norm_num)
        linarith) mu0
    have h13 := mul_le_mul_of_nonneg_right (show (1018 : ℝ) / 1000 ≤ 102 / 100 * (1 - 5 * u) by linarith) sg0
    linarith
  · intro rb
    have c1 : (rho + 4 * u) * (1 + 13 * u) ≤ 199 / 10 ^ 13 := by
      have h1 : rho + 4 * u ≤ 19845 / 10 ^ 15 := by
        have h2 : 4 * u ≤ 45 / 10 ^ 17 := by unfold u; norm_num
        linarith
      refine (mul_le_mul h1 (show 1 + 13 * u ≤ 1001 / 1000 by linarith) (by linarith) (by norm_num)).trans ?_
      norm_num
    have c2 := mul_le_mul_of_nonneg_right c1 mu0
    have h11 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 by norm_num)
    rw [bb] at h11
    have h12 := mul_le_mul_of_nonneg_right (show (199 : ℝ) / 100 * (1 / 10 ^ 11) ≤ 2 * ((1 - 5 * u)
      * (1 / 10 ^ 11)) by
        have : (199 : ℝ) / 100 ≤ 2 * (1 - 5 * u) := by linarith
        have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / 10 ^ 11 by norm_num)
        linarith) mu0
    have h13 := mul_le_mul_of_nonneg_right (show (19 : ℝ) / 10 ≤ 2 * (1 - 5 * u) by linarith) sg0
    linarith

/-- The end of the proof where the term is tiny (line 234): the two moduli are in the bound twice. -/
lemma amp_end_tiny {D XX Y Pn g Gx al sg mu b F a X1 : ℝ} (XX0 : 0 ≤ XX) (Y0 : 0 ≤ Y) (g0 : 0 ≤ g) (al0 : 0 ≤ al)
    (Pn0 : 0 ≤ Pn) (F0 : 0 < F) (a0 : 0 ≤ a) (aF : a ≤ F / 10 ^ 20) (h2 : X1 ≤ 4 * u * g * Y + 2 * a)
    (h4 : Pn ≤ Y + 10103 / 10000 * al) (h5 : g * Y ≤ XX + X1) (s1 : (1 - u) * (g * al) ≤ sg)
    (s2 : (1 - u) * F ≤ sg) (m1 : (1 - 6 * u) * XX ≤ mu) (m2 : (1 - u) * F ≤ mu) (hD : D ≤ XX + Gx * Pn)
    (Gx0 : 0 ≤ Gx) (Gxg : Gx ≤ 10001 / 10000 * g)
    (hb : (1 - 5 * u) * (sg + 1 / 10 ^ 11 * mu + 2 * (mu + sg)) ≤ b) : D ≤ 102 / 100 * b := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨sg0, mu0, F2, gas, XXmu⟩ := amp_end_facts XX0 g0 al0 F0 s1 s2 m1 m2
  have ga0 : 0 ≤ g * al := mul_nonneg g0 al0
  have gY0 : 0 ≤ g * Y := mul_nonneg g0 Y0
  have gY : g * Y ≤ (1 + 5 * u) * (XX + 2 * a) := amp_end_gY XX0 gY0 a0 h2 h5
  have h6 : Gx * Pn ≤ 10001 / 10000 * g * (Y + 10103 / 10000 * al) :=
    mul_le_mul Gxg h4 Pn0 (by positivity)
  have h7 : 10001 / 10000 * g * (Y + 10103 / 10000 * al)
      = 10001 / 10000 * (g * Y) + 10001 / 10000 * (10103 / 10000) * (g * al) := by ring
  have h8 := mul_le_mul_of_nonneg_left gY (show (0 : ℝ) ≤ 10001 / 10000 by norm_num)
  have h9 : 10001 / 10000 * ((1 + 5 * u) * (XX + 2 * a)) ≤ 10002 / 10000 * (XX + 2 * a) := by
    have h10 : 10001 / 10000 * (1 + 5 * u) ≤ 10002 / 10000 := by linarith
    have := mul_le_mul_of_nonneg_right h10 (show 0 ≤ XX + 2 * a by linarith)
    linarith
  have D2 : D ≤ 20002 / 10000 * XX + 10105 / 10000 * (g * al) + 3 * a := by
    have h11 : 10001 / 10000 * (10103 / 10000) * (g * al) ≤ 10105 / 10000 * (g * al) :=
      mul_le_mul_of_nonneg_right (by norm_num) ga0
    linarith
  have h12 := mul_le_mul_of_nonneg_left XXmu (show (0 : ℝ) ≤ 20002 / 10000 by norm_num)
  have h13 : 20002 / 10000 * ((1 + 7 * u) * mu) ≤ 201 / 100 * mu := by
    have h14 : 20002 / 10000 * (1 + 7 * u) ≤ 201 / 100 := by linarith
    have := mul_le_mul_of_nonneg_right h14 mu0
    linarith
  have h15 := mul_le_mul_of_nonneg_left gas (show (0 : ℝ) ≤ 10105 / 10000 by norm_num)
  have a3 : 3 * a ≤ sg / 10 ^ 10 := by linarith
  have h16 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 102 / 100 by norm_num)
  have e : (1 - 5 * u) * (sg + 1 / 10 ^ 11 * mu + 2 * (mu + sg))
      = (1 - 5 * u) * (3 * sg) + (1 - 5 * u) * (2 * mu) + (1 - 5 * u) * (1 / 10 ^ 11) * mu := by ring
  rw [e] at h16
  have h17 := mul_le_mul_of_nonneg_right (show (101 : ℝ) / 100 ≤ 102 / 100 * (1 - 5 * u) by linarith)
    (show 0 ≤ 3 * sg by linarith)
  have h18 := mul_le_mul_of_nonneg_right (show (101 : ℝ) / 100 ≤ 102 / 100 * (1 - 5 * u) by linarith)
    (show 0 ≤ 2 * mu by linarith)
  have h19 : 0 ≤ (1 - 5 * u) * (1 / 10 ^ 11) * mu :=
    mul_nonneg (mul_nonneg (by linarith) (by norm_num)) mu0
  linarith

/-- The two moduli and the bound of lines 236-241 for one entry. -/
lemma amp_bound (M : ArithModel) {X : ComplexF} {m pre al : Float64Val} {tiny : Prop} [Decidable tiny] {A0 : ℝ}
    (hm : m ∈ Assume.cuda.abs M X) (pf : pre.IsFin) (p0 : (2 : ℝ) ^ (-461 : ℤ) ≤ pre.val)
    (hal : AtLeast al A0) (A1 : 1 / 10 ^ 100 ≤ A0) :
    let F := lit M (1 / 10 ^ 140)
    let mu := clamp_min m F
    let sg := clamp_min (M.mul_rn pre al) F
    let b := M.add_rn (M.add_rn (M.mul_rn sg (one_plus M (1 / 10 ^ 11))) (M.mul_rn (lit M (1 / 10 ^ 11)) mu))
      (if tiny then M.mul_rn float64Two (M.add_rn mu sg) else float64Zero)
    NonNegOrInf b ∧ (b.IsFin → 1 / 10 ^ 140 ≤ b.val ∧
      (1 - u) * (pre.val * A0) ≤ sg.val ∧ (1 - u) * (1 / 10 ^ 140) ≤ sg.val ∧
      (1 - 6 * u) * ‖X.val‖ ≤ mu.val ∧ (1 - u) * (1 / 10 ^ 140) ≤ mu.val ∧
      (1 - 5 * u) * (sg.val + 1 / 10 ^ 11 * mu.val) ≤ b.val ∧
      (tiny → (1 - 5 * u) * (sg.val + 1 / 10 ^ 11 * mu.val + 2 * (mu.val + sg.val)) ≤ b.val)) := by
  intro F mu sg b
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have uu : u * u ≤ 1 / 10 ^ 15 * u := mul_le_mul_of_nonneg_right hu1 hu
  have F0 : (0 : ℝ) < 1 / 10 ^ 140 := by positivity
  have normal : ∀ {y : ℝ}, (1 : ℝ) / 10 ^ 300 ≤ y → (2 : ℝ) ^ (-1022 : ℤ) ≤ y := by
    intro y hy
    refine le_trans ?_ hy
    have h1 : (10 : ℝ) ^ 300 ≤ 2 ^ 1022 := by
      rw [show (10 : ℝ) ^ 300 = (10 ^ 3) ^ 100 by rw [← pow_mul]]
      refine le_trans (pow_le_pow_left₀ (by positivity) (show (10 : ℝ) ^ 3 ≤ 2 ^ 10 by norm_num) 100) ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by norm_num)
    have e : (2 : ℝ) ^ (-1022 : ℤ) = ((2 : ℝ) ^ (1022 : ℕ))⁻¹ := by rw [zpow_neg]; rfl
    rw [e, one_div]
    exact inv_anti₀ (by positivity) h1
  have weak : (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 200 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have lF := lit_dec M (x := 1 / 10 ^ 140) (ten_pow_ge (by norm_num)) (by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have le11 := lit_dec M (x := 1 / 10 ^ 11) (ten_pow_ge (by norm_num)) (by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have K : (one_plus M (1 / 10 ^ 11)).IsFin ∧ 1 + 1 / 10 ^ 11 - 2 * u ≤ (one_plus M (1 / 10 ^ 11)).val := by
    have size : |float64One.val + (lit M (1 / 10 ^ 11)).val| ≤ 2 ^ (1000 : ℤ) := by
      have h1 : u * (1 / 10 ^ 11) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (show (0 : ℝ) ≤ 1 / 10 ^ 11 by norm_num)
        linarith
      have h2 : 0 ≤ (lit M (1 / 10 ^ 11)).val :=
        le_trans (mul_nonneg one_sub_u_nonneg (by norm_num)) le11.2.1
      rw [val_float64One, abs_of_nonneg (by linarith)]
      refine le_trans ?_ (show (2 : ℝ) ^ (2 : ℤ) ≤ 2 ^ (1000 : ℤ) from
        zpow_le_zpow_right₀ one_le_two (by norm_num))
      have : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
      linarith [le11.2.2]
    have a := holds.fields.add_ok M isFin_float64One le11.1 size
    refine ⟨a.1, ?_⟩
    unfold one_plus
    rw [add_rn_val M a.1, val_float64One]
    have lo : (1 : ℝ) + (1 - u) * (1 / 10 ^ 11) ≤ 1 + (lit M (1 / 10 ^ 11)).val := by linarith [le11.2.1]
    have pos : 0 ≤ (1 - u) * (1 / 10 ^ 11) := mul_nonneg one_sub_u_nonneg (by norm_num)
    have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 + (lit M (1 / 10 ^ 11)).val :=
      (show (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 from zpow_le_one_of_nonpos₀ one_le_two (by norm_num)).trans (by linarith)
    refine le_trans ?_ (rn_ge_of_normal M n1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo one_sub_u_nonneg)
    have h3 : 0 ≤ u * u := mul_nonneg hu hu
    have e : (1 - u) * (1 + (1 - u) * (1 / 10 ^ 11))
        = 1 + 1 / 10 ^ 11 - u - 2 * (u * (1 / 10 ^ 11)) + u * u * (1 / 10 ^ 11) := by ring
    rw [e]
    linarith
  -- what `clamp_min` gives
  have clamp : ∀ y : Float64Val, NonNegOrInf y → NonNegOrInf (clamp_min y F) ∧
      ((clamp_min y F).IsFin → y.IsFin ∧ y.val ≤ (clamp_min y F).val ∧ (1 - u) * (1 / 10 ^ 140) ≤ (clamp_min y F).val) := by
    intro y yn
    unfold clamp_min
    split_ifs with h
    · have F00 : 0 ≤ F.val := le_trans (mul_nonneg one_sub_u_nonneg F0.le) lF.2.1
      exact ⟨nonNegOrInf_of_fin lF.1 F00, fun _ => ⟨h.1, h.2.le, lF.2.1⟩⟩
    · refine ⟨yn, fun f => ⟨f, le_rfl, ?_⟩⟩
      exact lF.2.1.trans (not_lt.1 fun c => h ⟨f, c⟩)
  have mn : NonNegOrInf m := hm.1
  have pn : NonNegOrInf pre := nonNegOrInf_of_fin pf (le_trans (zpow_nonneg zero_le_two _) p0)
  have prodn : NonNegOrInf (M.mul_rn pre al) := nonNegOrInf_mul_rn M pn hal.1
  have muc := clamp m mn
  have sgc := clamp _ prodn
  have Kn : NonNegOrInf (one_plus M (1 / 10 ^ 11)) := nonNegOrInf_of_fin K.1 (le_trans (by
    have : (0 : ℝ) ≤ 1 / 10 ^ 11 := by norm_num
    linarith) K.2)
  have en : NonNegOrInf (lit M (1 / 10 ^ 11)) :=
    nonNegOrInf_of_fin le11.1 (le_trans (mul_nonneg one_sub_u_nonneg (by norm_num)) le11.2.1)
  have two : NonNegOrInf float64Two := nonNegOrInf_of_fin isFin_float64Two (by rw [val_float64Two]; norm_num)
  have zero : NonNegOrInf float64Zero := nonNegOrInf_of_fin isFin_float64Zero (le_of_eq val_float64Zero.symm)
  have t1n := nonNegOrInf_mul_rn M sgc.1 Kn
  have t2n := nonNegOrInf_mul_rn M en muc.1
  have exn : NonNegOrInf (if tiny then M.mul_rn float64Two (M.add_rn mu sg) else float64Zero) := by
    split_ifs
    · exact nonNegOrInf_mul_rn M two (nonNegOrInf_add_rn M muc.1 sgc.1)
    · exact zero
  have bn : NonNegOrInf b := nonNegOrInf_add_rn M (nonNegOrInf_add_rn M t1n t2n) exn
  refine ⟨bn, fun bf => ?_⟩
  set t1 := M.mul_rn sg (one_plus M (1 / 10 ^ 11)) with ht1
  set t2 := M.mul_rn (lit M (1 / 10 ^ 11)) mu with ht2
  set ex := if tiny then M.mul_rn float64Two (M.add_rn mu sg) else float64Zero with hex
  have a1 := add_rn_isFin_args M bf
  have a2 := add_rn_isFin_args M a1.1
  have sgf : sg.IsFin := (mul_rn_isFin_args M a2.1).1
  have muf : mu.IsFin := (mul_rn_isFin_args M a2.2).2
  have S := sgc.2 sgf
  have U := muc.2 muf
  change m.IsFin ∧ m.val ≤ mu.val ∧ (1 - u) * (1 / 10 ^ 140) ≤ mu.val at U
  change (M.mul_rn pre al).IsFin ∧ (M.mul_rn pre al).val ≤ sg.val ∧ (1 - u) * (1 / 10 ^ 140) ≤ sg.val at S
  have alf := (mul_rn_isFin_args M S.1).2
  have alA : A0 ≤ al.val := hal.2 alf
  have al0 : 0 < al.val := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) A1) alA
  -- `pre al` is normal
  have p461 : (1 : ℝ) / 10 ^ 300 ≤ pre.val * al.val := by
    have h1 : (1 : ℝ) / 10 ^ 200 ≤ (2 : ℝ) ^ (-461 : ℤ) := by
      have e : (2 : ℝ) ^ (-461 : ℤ) = ((2 : ℝ) ^ (461 : ℕ))⁻¹ := by rw [zpow_neg]; rfl
      rw [e, one_div]
      refine inv_anti₀ (by positivity) ?_
      refine le_trans (pow_le_pow_right₀ one_le_two (show 461 ≤ 3 * 200 by norm_num)) ?_
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) 200
    have h2 : (1 : ℝ) / 10 ^ 300 = 1 / 10 ^ 200 * (1 / 10 ^ 100) := by
      rw [div_mul_div_comm, one_mul, ← pow_add]
    rw [h2]
    exact mul_le_mul (h1.trans p0) (A1.trans alA) (by positivity) (le_trans (zpow_nonneg zero_le_two _) p0)
  have sg1 : (1 - u) * (pre.val * al.val) ≤ sg.val := by
    refine le_trans ?_ S.2.1
    rw [mul_rn_val M S.1]
    exact rn_ge_of_normal M (normal p461)
  have sgA : (1 - u) * (pre.val * A0) ≤ sg.val :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left alA
      (le_trans (zpow_nonneg zero_le_two _) p0)) one_sub_u_nonneg) sg1
  have absm := hm.2 U.1
  have mu0 : 0 ≤ mu.val := le_trans (mul_nonneg one_sub_u_nonneg F0.le) U.2.2
  have sg0 : 0 ≤ sg.val := le_trans (mul_nonneg one_sub_u_nonneg F0.le) S.2.2
  have muX : (1 - 6 * u) * ‖X.val‖ ≤ mu.val := by
    set XX := ‖X.val‖ with hXX
    have XX0 : 0 ≤ XX := norm_nonneg _
    by_cases small : XX ≤ 1 / 10 ^ 140
    · refine le_trans ?_ U.2.2
      exact mul_le_mul (by linarith) small XX0 one_sub_u_nonneg
    · have big := (not_le.1 small).le
      have h1 := rn_ge M XX0
      have h2 := (abs_le.1 absm.2).1
      have r0 : 0 ≤ M.rn XX := rn_nonneg M XX0
      have a999 : (2 : ℝ) ^ (-1000 : ℤ) + etaMin ≤ u / 10 * (1 / 10 ^ 140) := by
        have h3 : etaMin ≤ (2 : ℝ) ^ (-1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
        have h4 : (2 : ℝ) ^ (-1000 : ℤ) * 2 ≤ u / 10 * (1 / 10 ^ 140) := by
          have h5 : (2 : ℝ) ^ (-1000 : ℤ) * 2 ≤ 2 ^ (-999 : ℤ) := by
            rw [show (-999 : ℤ) = -1000 + 1 by norm_num, zpow_add_one₀ two_ne_zero]
          refine h5.trans ?_
          have h6 : (2 : ℝ) ^ (-999 : ℤ) = 2 ^ (-53 : ℤ) * 2 ^ (-946 : ℤ) := by
            rw [← zpow_add₀ two_ne_zero]; norm_num
          have h7 : (2 : ℝ) ^ (-946 : ℤ) ≤ 1 / 10 ^ 141 := by
            have e : (2 : ℝ) ^ (-946 : ℤ) = ((2 : ℝ) ^ (946 : ℕ))⁻¹ := by rw [zpow_neg]; rfl
            rw [e, one_div]
            refine inv_anti₀ (by positivity) ?_
            have h8 : (10 : ℝ) ^ 141 ≤ (2 ^ 4) ^ 141 := pow_le_pow_left₀ (by norm_num) (by norm_num) 141
            rw [← pow_mul] at h8
            exact h8.trans (pow_le_pow_right₀ one_le_two (by norm_num))
          have h9 : (2 : ℝ) ^ (-53 : ℤ) = u := by unfold u; norm_num
          rw [h6, h9]
          have h10 := mul_le_mul_of_nonneg_left h7 hu
          have e2 : u * (1 / 10 ^ 141) = u / 10 * (1 / 10 ^ 140) := by
            rw [pow_succ]; ring
          exact h10.trans e2.le
        linarith
      have h11 := mul_le_mul_of_nonneg_left big (show 0 ≤ u / 10 by positivity)
      have h12 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - 4 * u by linarith)
      have h13 : 0 ≤ u * u * XX := mul_nonneg (mul_nonneg hu hu) XX0
      have h14 := mul_nonneg hu etaMin_nonneg
      have h15 : (1 - 4 * u) * ((1 - u) * XX - etaMin / 2) = (1 - 5 * u) * XX + 4 * (u * u * XX)
          - etaMin / 2 + 2 * (u * etaMin) := by ring
      have etap := etaMin_nonneg
      refine le_trans ?_ U.2.1
      linarith
  have T1 : (1 - u) * (sg.val * (one_plus M (1 / 10 ^ 11)).val) ≤ t1.val := by
    rw [ht1, mul_rn_val M a2.1]
    refine rn_ge_of_normal M (normal ?_)
    have h1 : (1 : ℝ) / 10 ^ 200 ≤ (1 - u) * (1 / 10 ^ 140) * 1 := by
      rw [mul_one]
      have h2 := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - u by linarith) F0.le
      have h3 : (1 : ℝ) / 10 ^ 200 ≤ 1 / 2 * (1 / 10 ^ 140) := by
        rw [div_mul_div_comm, one_mul]
        refine one_div_le_one_div_of_le (by positivity) ?_
        rw [show 200 = 1 + 199 by norm_num, pow_add]
        exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity) (by norm_num)
      exact h3.trans h2
    refine weak.trans (h1.trans (mul_le_mul S.2.2 (le_trans (by
      have : (2 : ℝ) * u ≤ 1 / 10 ^ 11 := by unfold u; norm_num
      linarith) K.2) zero_le_one sg0))
  have T2 : (1 - u) * ((lit M (1 / 10 ^ 11)).val * mu.val) ≤ t2.val := by
    rw [ht2, mul_rn_val M a2.2]
    refine rn_ge_of_normal M (normal ?_)
    have h1 : (1 : ℝ) / 10 ^ 200 ≤ (1 - u) * (1 / 10 ^ 11) * ((1 - u) * (1 / 10 ^ 140)) := by
      have h2 : (1 : ℝ) / 2 * (1 / 10 ^ 11) ≤ (1 - u) * (1 / 10 ^ 11) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : (1 : ℝ) / 2 * (1 / 10 ^ 140) ≤ (1 - u) * (1 / 10 ^ 140) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 : (1 : ℝ) / 10 ^ 200 ≤ 1 / 2 * (1 / 10 ^ 11) * (1 / 2 * (1 / 10 ^ 140)) := by
        have e : (1 : ℝ) / 2 * (1 / 10 ^ 11) * (1 / 2 * (1 / 10 ^ 140)) = 1 / (4 * 10 ^ 151) := by
          rw [show (151 : ℕ) = 11 + 140 by norm_num, pow_add]; ring
        rw [e]
        refine one_div_le_one_div_of_le (by positivity) ?_
        rw [show 200 = 1 + 199 by norm_num, pow_add]
        exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity) (by norm_num)
      exact h4.trans (mul_le_mul h2 h3 (by positivity) (mul_nonneg one_sub_u_nonneg (by positivity)))
    exact weak.trans (h1.trans (mul_le_mul le11.2.1 U.2.2 (mul_nonneg one_sub_u_nonneg F0.le)
      (le_trans (mul_nonneg one_sub_u_nonneg (by positivity)) le11.2.1)))
  -- the two additions
  have adds : ∀ y z : Float64Val, y.IsFin → z.IsFin → (M.add_rn y z).IsFin → 0 ≤ y.val → 0 ≤ z.val →
      (1 - u) * (y.val + z.val) ≤ (M.add_rn y z).val := by
    intro y z yf zf f y0 z0
    rw [add_rn_val M f]
    have e := rn_add_err M (isFloat64Unbounded_val yf) (isFloat64Unbounded_val zf)
    rw [abs_of_nonneg (add_nonneg y0 z0)] at e
    linarith [(abs_le.1 e).1]
  have t10 : 0 ≤ t1.val := t1n.2 a2.1
  have t20 : 0 ≤ t2.val := t2n.2 a2.2
  have ex0 : 0 ≤ ex.val := exn.2 a1.2
  have V := adds _ _ a2.1 a2.2 a1.1 t10 t20
  have V0 : 0 ≤ (M.add_rn t1 t2).val := (nonNegOrInf_add_rn M t1n t2n).2 a1.1
  have W := adds _ _ a1.1 a1.2 bf V0 ex0
  change (1 - u) * ((M.add_rn t1 t2).val + ex.val) ≤ b.val at W
  have T1' : (1 - 3 * u) * (sg.val * (1 + 1 / 10 ^ 11)) ≤ t1.val := by
    refine le_trans ?_ T1
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left K.2 sg0) one_sub_u_nonneg
    refine le_trans ?_ h1
    have h2 : (1 - 3 * u) * (1 + 1 / 10 ^ 11) ≤ (1 - u) * (1 + 1 / 10 ^ 11 - 2 * u) := by
      have h3 : 0 ≤ u * u := mul_nonneg hu hu
      have e : (1 - u) * (1 + 1 / 10 ^ 11 - 2 * u) - (1 - 3 * u) * (1 + 1 / 10 ^ 11)
          = 2 * (u * (1 / 10 ^ 11)) + 2 * (u * u) := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h2 sg0
    linarith
  have T2' : (1 - 2 * u) * (1 / 10 ^ 11 * mu.val) ≤ t2.val := by
    refine le_trans ?_ T2
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le11.2.1 mu0) one_sub_u_nonneg
    refine le_trans ?_ h1
    have h2 : (1 - 2 * u) ≤ (1 - u) * (1 - u) := by nlinarith only [sq_nonneg u]
    have := mul_le_mul_of_nonneg_right h2 (mul_nonneg (show (0 : ℝ) ≤ 1 / 10 ^ 11 by positivity) mu0)
    linarith
  have c34 : (1 - 5 * u) ≤ (1 - u) * (1 - u) * (1 - 3 * u) := by
    have h1 : 0 ≤ u * u := mul_nonneg hu hu
    have h2 : u * u * u ≤ u * u := by
      have := mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith) h1
      linarith
    have e : (1 - u) * (1 - u) * (1 - 3 * u) = 1 - 5 * u + 7 * (u * u) - 3 * (u * u * u) := by ring
    linarith
  have sum2 : (1 - 3 * u) * (sg.val * (1 + 1 / 10 ^ 11) + 1 / 10 ^ 11 * mu.val) ≤ t1.val + t2.val := by
    have h1 := mul_le_mul_of_nonneg_right (show (1 - 3 * u) ≤ 1 - 2 * u by linarith)
      (mul_nonneg (show (0 : ℝ) ≤ 1 / 10 ^ 11 by positivity) mu0)
    linarith
  set S1 := sg.val * (1 + 1 / 10 ^ 11) + 1 / 10 ^ 11 * mu.val with hS1
  have S10 : 0 ≤ S1 := add_nonneg (mul_nonneg sg0 (by positivity)) (mul_nonneg (by positivity) mu0)
  have V' : (1 - u) * ((1 - 3 * u) * S1) ≤ (M.add_rn t1 t2).val :=
    le_trans (mul_le_mul_of_nonneg_left sum2 one_sub_u_nonneg) V
  have sgS : sg.val + 1 / 10 ^ 11 * mu.val ≤ S1 := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + 1 / 10 ^ 11 by norm_num) sg0
    linarith
  have main : (1 - u) * ((1 - u) * ((1 - 3 * u) * S1) + ex.val) ≤ b.val :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add V' le_rfl) one_sub_u_nonneg) W
  have c5 : (1 - 5 * u) * S1 ≤ (1 - u) * ((1 - u) * ((1 - 3 * u) * S1)) := by
    have := mul_le_mul_of_nonneg_right c34 S10
    linarith
  have bb : (1 - 5 * u) * S1 + (1 - u) * ex.val ≤ b.val := by
    have e : (1 - u) * ((1 - u) * ((1 - 3 * u) * S1) + ex.val)
        = (1 - u) * ((1 - u) * ((1 - 3 * u) * S1)) + (1 - u) * ex.val := by ring
    linarith
  have u5 : 0 ≤ 1 - 5 * u := by linarith
  have exnn : 0 ≤ (1 - u) * ex.val := mul_nonneg one_sub_u_nonneg ex0
  refine ⟨?_, sgA, S.2.2, muX, U.2.2, ?_, fun ht => ?_⟩
  · have h1 : 1 / 10 ^ 140 ≤ (1 - 5 * u) * S1 := by
      have h2 : (1 - u) * (1 / 10 ^ 140) * (1 + 1 / 10 ^ 11) ≤ S1 := by
        have := mul_le_mul_of_nonneg_right S.2.2 (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 11 by positivity)
        have := mul_nonneg (show (0 : ℝ) ≤ 1 / 10 ^ 11 by positivity) mu0
        linarith
      have h3 : 1 ≤ (1 - 5 * u) * ((1 - u) * (1 + 1 / 10 ^ 11)) := by
        have h4 : (1 : ℝ) ≤ (1 - 6 * u) * (1 + 1 / 10 ^ 11) := by unfold u; norm_num
        have h5 : (1 - 6 * u) ≤ (1 - 5 * u) * (1 - u) := by nlinarith only [sq_nonneg u]
        have h6 := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 11 by positivity)
        linarith
      have h7 := mul_le_mul_of_nonneg_left h2 u5
      have h8 := mul_le_mul_of_nonneg_right h3 F0.le
      linarith
    linarith
  · have := mul_le_mul_of_nonneg_left sgS u5
    linarith
  · have exv : (1 - u) * (2 * ((1 - u) * (mu.val + sg.val))) ≤ (1 - u) * ex.val := by
      have e : ex = M.mul_rn float64Two (M.add_rn mu sg) := by rw [hex, if_pos ht]
      have exf : (M.mul_rn float64Two (M.add_rn mu sg)).IsFin := e ▸ a1.2
      have i := (mul_rn_isFin_args M exf).2
      have sm := adds _ _ muf sgf i mu0 sg0
      have dbl : (M.mul_rn float64Two (M.add_rn mu sg)).val = 2 * (M.add_rn mu sg).val := by
        rw [mul_rn_val M exf, val_float64Two]
        refine rn_of_unbounded M ?_
        obtain ⟨m', k, hm', hk, em⟩ := isFloat64Unbounded_val i
        have e2 : 2 * (M.add_rn mu sg).val = (m' : ℝ) * 2 ^ (k + 1) := by
          rw [em, zpow_add_one₀ two_ne_zero]; ring
        rw [e2]; exact isFloat64Unbounded_dyadic hm' (by omega)
      rw [e, dbl]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sm zero_le_two) one_sub_u_nonneg
    have h1 := mul_le_mul_of_nonneg_left sgS u5
    have h2 : (1 - 5 * u) * (2 * (mu.val + sg.val)) ≤ (1 - u) * (2 * ((1 - u) * (mu.val + sg.val))) := by
      have h3 : (1 - 5 * u) ≤ (1 - u) * (1 - u) := by nlinarith only [sq_nonneg u, hu]
      have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 2 * (mu.val + sg.val) by linarith)
      linarith
    have e : (1 - 5 * u) * (sg.val + 1 / 10 ^ 11 * mu.val + 2 * (mu.val + sg.val))
        = (1 - 5 * u) * (sg.val + 1 / 10 ^ 11 * mu.val) + (1 - 5 * u) * (2 * (mu.val + sg.val)) := by ring
    linarith

/-! #### `amplitudes`: the theorem -/

/-- `exp` of the exact exponent is the exact factor. -/
lemma amp_prefactor {t s d Q : ℝ} (t0 : 0 < t) (s0 : 0 < s) (d0 : 0 < d) (pt ps : ℤ) (pd nq : ℕ) (Q0 : nq ≠ 0 → 0 < Q) :
    Real.exp ((pt : ℝ) * Real.log t + (ps : ℝ) * Real.log s + (pd : ℝ) * -Real.log d
        + ((nq : ℝ) / 2) * (2 * Real.log Q))
      = t ^ pt * s ^ ps * (d ^ pd)⁻¹ * Q ^ nq := by
  have e4 : Real.exp (((nq : ℝ) / 2) * (2 * Real.log Q)) = Q ^ nq := by
    by_cases h : nq = 0
    · simp [h]
    · have e : ((nq : ℝ) / 2) * (2 * Real.log Q) = (nq : ℝ) * Real.log Q := by ring
      rw [e, Real.exp_nat_mul, Real.exp_log (Q0 h)]
  have ei : ∀ (n : ℤ) (x : ℝ), 0 < x → Real.exp ((n : ℝ) * Real.log x) = x ^ n := by
    intro n x x0
    rw [mul_comm, Real.exp_mul, Real.exp_log x0, Real.rpow_intCast]
  rw [Real.exp_add, Real.exp_add, Real.exp_add, e4, ei pt t t0, ei ps s s0, mul_neg, Real.exp_neg,
    Real.exp_nat_mul, Real.exp_log d0]

lemma amp_rho_t {G : Mesh} {i : Fin G.nt} {j : Fin G.nx} (F : G.CellFacts i j) : 0 ≤ G.rho_t i := by
  have H : 0 < G.Ht i := lt_of_lt_of_le (by positivity) F.Ht_lo
  unfold Mesh.rho_t
  refine div_nonneg ?_ H.le
  have w := F.t_width
  have t0 := F.t0_nonneg
  have t1 := F.t1_le
  split_ifs
  · have : (0 : ℝ) ≤ 1 / 10 ^ 12 := by positivity
    linarith
  · have : (0 : ℝ) ≤ 1 / 10 ^ 12 := by positivity
    linarith

lemma amp_rho_x {G : Mesh} {i : Fin G.nt} {j : Fin G.nx} (F : G.CellFacts i j) : 0 ≤ G.rho_x j := by
  have H : 0 < G.Hx j := lt_of_lt_of_le (by positivity) F.Hx_lo
  have w := F.x_width
  have x0 := F.x0_nonneg
  unfold Mesh.rho_x
  refine div_nonneg ?_ H.le
  have : (0 : ℝ) ≤ 1 / 10 ^ 12 := by positivity
  linarith

/-- The exponential of line 235 on a number in `[-230, 230]`. -/
lemma amp_exp (M : ArithModel) {y g : Float64Val} (yf : y.IsFin) (y0 : -230 ≤ y.val) (y1 : y.val ≤ 230)
    (hg : g ∈ Lib.rel y.IsFin (100 * u) (Real.exp y.val)) :
    g.IsFin ∧ |g.val - Real.exp y.val| ≤ 100 * u * Real.exp y.val ∧ (2 : ℝ) ^ (-461 : ℤ) ≤ g.val ∧
      g.val ≤ 2 ^ (461 : ℤ) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have e230 : Real.exp 230 ≤ 2 ^ (460 : ℕ) := by
    have h1 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h2 : Real.exp 230 = Real.exp 1 ^ (230 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2, show (460 : ℕ) = 2 * 230 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (h1.trans (by norm_num)) 230
  have z460 : (2 : ℝ) ^ (460 : ℕ) = 2 ^ (460 : ℤ) := by rw [← zpow_natCast]; rfl
  have up : Real.exp y.val ≤ 2 ^ (460 : ℤ) := (Real.exp_le_exp.2 y1).trans (z460 ▸ e230)
  have lo : (2 : ℝ) ^ (-460 : ℤ) ≤ Real.exp y.val := by
    refine le_trans ?_ (Real.exp_le_exp.2 y0)
    rw [Real.exp_neg, zpow_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    exact z460 ▸ e230
  have pos := Real.exp_pos y.val
  have big : (2 : ℝ) ^ (460 : ℤ) ≤ omegaMax / 2 := by
    have h1 : (2 : ℝ) ^ (461 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
    have h2 : (2 : ℝ) ^ (461 : ℤ) = 2 ^ (460 : ℤ) * 2 := by
      rw [show (461 : ℤ) = 460 + 1 by norm_num, zpow_add_one₀ two_ne_zero]
    rw [h2] at h1
    generalize (2 : ℝ) ^ (460 : ℤ) = Y at h1 ⊢
    linarith
  have c2 : Real.exp y.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |Real.exp y.val| := by
    right
    rw [abs_of_pos pos]
    exact (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -460)).trans lo
  have c3 : |Real.exp y.val| ≤ omegaMax / 2 := by rw [abs_of_pos pos]; exact up.trans big
  have h := hg yf c2 c3
  rw [abs_of_pos pos] at h
  have e := abs_le.1 h.2
  have small : 100 * u * Real.exp y.val ≤ Real.exp y.val / 10 ^ 10 := by
    have := mul_le_mul_of_nonneg_right (show 100 * u ≤ 1 / 10 ^ 10 by linarith) pos.le
    linarith
  refine ⟨h.1, h.2, ?_, ?_⟩
  · have e2 : (2 : ℝ) ^ (-460 : ℤ) = 2 ^ (-461 : ℤ) * 2 := by
      rw [show (-460 : ℤ) = -461 + 1 by norm_num, zpow_add_one₀ two_ne_zero]
    have z0 : (0 : ℝ) < 2 ^ (-461 : ℤ) := zpow_pos two_pos _
    rw [e2] at lo
    generalize (2 : ℝ) ^ (-461 : ℤ) = Z at lo z0 ⊢
    linarith
  · have e2 : (2 : ℝ) ^ (461 : ℤ) = 2 ^ (460 : ℤ) * 2 := by
      rw [show (461 : ℤ) = 460 + 1 by norm_num, zpow_add_one₀ two_ne_zero]
    have z0 : (0 : ℝ) < 2 ^ (460 : ℤ) := zpow_pos two_pos _
    rw [e2]
    generalize (2 : ℝ) ^ (460 : ℤ) = Y at up z0 ⊢
    linarith

/-- The two parts of line 235, `X0` times the prefactor. -/
lemma amp_scale (M : ArithModel) {X0 X : ComplexF} {g : Float64Val} (Xf : X0.IsFin) (gf : g.IsFin)
    (X420 : ‖X0.val‖ ≤ 2 ^ (420 : ℤ)) (g0 : 0 ≤ g.val) (g1 : g.val ≤ 2 ^ (461 : ℤ))
    (hre : X.1 ∈ Lib.approx (X0.1.IsFin ∧ g.IsFin) (4 * u) ((2 : ℝ) ^ (-1000 : ℤ)) (X0.1.val * g.val))
    (him : X.2 ∈ Lib.approx (X0.2.IsFin ∧ g.IsFin) (4 * u) ((2 : ℝ) ^ (-1000 : ℤ)) (X0.2.val * g.val)) :
    X.IsFin ∧ ‖X.val - (g.val : ℂ) * X0.val‖ ≤ 4 * u * g.val * ‖X0.val‖ + 2 * (2 : ℝ) ^ (-1000 : ℤ) := by
  have hu := u_nonneg
  have big : (2 : ℝ) ^ (420 : ℤ) * 2 ^ (461 : ℤ) ≤ omegaMax / 2 := by
    have h1 : (2 : ℝ) ^ (882 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
    have h2 : (2 : ℝ) ^ (882 : ℤ) = 2 ^ (420 : ℤ) * 2 ^ (461 : ℤ) * 2 := by
      rw [← zpow_add₀ two_ne_zero, show (882 : ℤ) = 420 + 461 + 1 by norm_num, zpow_add_one₀ two_ne_zero]
    rw [h2] at h1
    generalize (2 : ℝ) ^ (420 : ℤ) * 2 ^ (461 : ℤ) = Y at h1 ⊢
    linarith
  have size : ∀ y : ℝ, |y| ≤ ‖X0.val‖ → |y * g.val| ≤ omegaMax / 2 := by
    intro y hy
    rw [abs_mul, abs_of_nonneg g0]
    exact (mul_le_mul (hy.trans X420) g1 g0 (zpow_nonneg zero_le_two _)).trans big
  have r := hre ⟨Xf.1, gf⟩ (size _ (Complex.abs_re_le_norm X0.val))
  have q := him ⟨Xf.2, gf⟩ (size _ (Complex.abs_im_le_norm X0.val))
  refine ⟨⟨r.1, q.1⟩, ?_⟩
  have h := norm_parts (N := 1) (X.val - (g.val : ℂ) * X0.val) (fun _ => 1) (fun _ => X0.val)
    (g := 4 * u * g.val) (t := (2 : ℝ) ^ (-1000 : ℤ)) (fun _ => zero_le_one) (mul_nonneg (by positivity) g0)
    (zpow_nonneg zero_le_two _) (by
      have e : (X.val - (g.val : ℂ) * X0.val).re = X.1.val - X0.1.val * g.val := by
        rw [Complex.sub_re, Complex.re_ofReal_mul, mul_comm]; rfl
      have e2 : X0.val.re = X0.1.val := rfl
      rw [e, Fin.sum_univ_one, one_mul, e2]
      refine r.2.trans (le_of_eq ?_)
      rw [abs_mul, abs_of_nonneg g0]; ring) (by
      have e : (X.val - (g.val : ℂ) * X0.val).im = X.2.val - X0.2.val * g.val := by
        rw [Complex.sub_im, Complex.im_ofReal_mul, mul_comm]; rfl
      have e2 : X0.val.im = X0.2.val := rfl
      rw [e, Fin.sum_univ_one, one_mul, e2]
      refine q.2.trans (le_of_eq ?_)
      rw [abs_mul, abs_of_nonneg g0]; ring)
  rwa [Fin.sum_univ_one, one_mul] at h

/-- The four entries of line 232 against the exact logarithms. -/
lemma amp_logs (M : ArithModel) {G : Mesh} {i : Fin G.nt} {j : Fin G.nx} (F : G.CellFacts i j) {rc R s' Q lt ls ld lq :
    Float64Val} (cf : rc.IsFin) (c10 : 10 ≤ rc.val) (c200 : rc.val ≤ 200) (Rf : R.IsFin)
    (Rlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ R.val) (Rhi : R.val ≤ 2 ^ (1000 : ℤ)) {r : ℝ} (re : |R.val - r| ≤ 24 * u * r)
    (Qf : Q.IsFin) (Q2 : Q.val ≤ 2) (hs : s' ∈ torch_quotient M G.L0 (M.add_rn R G.L0))
    (hlt : lt ∈ card_log (M.div_rn R (M.add_rn R G.L0))) (hls : ls ∈ card_log s')
    (hld : ld ∈ card_log (M.add_rn
      (M.mul_rn (M.mul_rn G.L0 (M.div_rn R (M.add_rn R G.L0))) (M.mul_rn G.L0 (M.div_rn R (M.add_rn R G.L0))))
      (M.mul_rn (M.mul_rn rc s') (M.mul_rn rc s'))))
    (hlq : lq ∈ card_log (clamp_min Q (lit M (1 / 10 ^ 300)))) :
    let t := r / (r + G.L0.val)
    let s := G.L0.val / (r + G.L0.val)
    let d := (G.L0.val * t) ^ 2 + (rc.val * s) ^ 2
    let Q'' := (clamp_min Q (lit M (1 / 10 ^ 300))).val
    let L : Fin 4 → Float64Val := ![lt, ls, ld.neg, M.mul_rn float64Two lq]
    let l : Fin 4 → ℝ := ![Real.log t, Real.log s, -Real.log d, 2 * Real.log Q'']
    (0 < t ∧ 0 < s ∧ 0 < d) ∧ (∀ m, (L m).IsFin) ∧ (∀ m, |(L m).val| ≤ 1500) ∧
      ∀ m, |(L m).val - l m| ≤ 63 * u + 601 / 100 * u * |(L m).val| := by
  intro t s d Q'' L l
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have T := tsd M F.L0_fin F.L0_lo F.L0_hi cf c10 c200 Rf Rlo Rhi re hs
  obtain ⟨r0, ⟨t0, s0, d0⟩, ⟨tf, tp, te, tl⟩, ⟨sf, sp, se, sl⟩, ⟨df, dp, de, dl⟩⟩ := T
  have A := log_node M (k := 261 / 10) (B := 700) tf tp t0 (by norm_num) (by norm_num) te tl (by norm_num) hlt
  have B := log_node M (k := 273 / 10) (B := 700) sf sp s0 (by norm_num) (by norm_num) se sl (by norm_num) hls
  have C := log_node M (k := 62) (B := 700) df dp d0 (by norm_num) (by norm_num) de dl (by norm_num) hld
  -- the clamped `Q`
  have tiny : (0 : ℝ) < 1 / 10 ^ 300 := by positivity
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 300 := by
    have e : (2 : ℝ) ^ (-1022 : ℤ) = ((2 : ℝ) ^ (1022 : ℕ))⁻¹ := by rw [zpow_neg]; rfl
    rw [e, one_div]
    refine inv_anti₀ (by positivity) ?_
    rw [show (10 : ℝ) ^ 300 = (10 ^ 3) ^ 100 by rw [← pow_mul]]
    refine le_trans (pow_le_pow_left₀ (by positivity) (show (10 : ℝ) ^ 3 ≤ 2 ^ 10 by norm_num) 100) ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by norm_num)
  have lf : (lit M (1 / 10 ^ 300)).IsFin ∧ (1 - u) * (1 / 10 ^ 300) ≤ (lit M (1 / 10 ^ 300)).val ∧
      (lit M (1 / 10 ^ 300)).val ≤ (1 + u) * (1 / 10 ^ 300) := by
    have l := lit_val M (x := 1 / 10 ^ 300) (by
      rw [abs_of_nonneg tiny.le]
      refine le_trans ?_ (two_zpow_le_omegaMax (show (0 : ℤ) ≤ 1023 by norm_num))
      rw [zpow_zero, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
    refine ⟨l.1, ?_, ?_⟩
    · rw [l.2]; exact rn_ge_of_normal M normal
    · rw [l.2]; exact rn_le_of_normal M normal
  have low : (2 : ℝ) ^ (-1009 : ℤ) ≤ (1 - u) * (1 / 10 ^ 300) := by
    have h1 : (2 : ℝ) ^ (-1009 : ℤ) * 2 ≤ 1 / 10 ^ 300 := by
      have e : (2 : ℝ) ^ (-1009 : ℤ) * 2 = ((2 : ℝ) ^ (1008 : ℕ))⁻¹ := by
        rw [← zpow_add_one₀ two_ne_zero, show (-1009 : ℤ) + 1 = -((1008 : ℕ) : ℤ) by norm_num, zpow_neg,
          zpow_natCast]
      rw [e, one_div]
      refine inv_anti₀ (by positivity) ?_
      rw [show (10 : ℝ) ^ 300 = (10 ^ 3) ^ 100 by rw [← pow_mul]]
      refine le_trans (pow_le_pow_left₀ (by positivity) (show (10 : ℝ) ^ 3 ≤ 2 ^ 10 by norm_num) 100) ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - u by linarith) tiny.le
    have z0 : (0 : ℝ) ≤ 2 ^ (-1009 : ℤ) := zpow_nonneg zero_le_two _
    generalize (2 : ℝ) ^ (-1009 : ℤ) = Z at h1 z0 ⊢
    linarith
  have lf2 : (lit M (1 / 10 ^ 300)).val ≤ 2 := by
    refine lf.2.2.trans ?_
    have h1 : (1 : ℝ) / 10 ^ 300 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have := mul_le_mul (show 1 + u ≤ 2 by linarith) h1 tiny.le zero_le_two
    linarith
  have Qc : (clamp_min Q (lit M (1 / 10 ^ 300))).IsFin ∧ (2 : ℝ) ^ (-1009 : ℤ) ≤ Q'' ∧ Q'' ≤ 2 := by
    change (clamp_min Q (lit M (1 / 10 ^ 300))).IsFin ∧ (2 : ℝ) ^ (-1009 : ℤ) ≤ (clamp_min Q _).val ∧
      (clamp_min Q _).val ≤ 2
    unfold clamp_min
    split_ifs with h
    · exact ⟨lf.1, low.trans lf.2.1, lf2⟩
    · exact ⟨Qf, low.trans (lf.2.1.trans (not_lt.1 fun c => h ⟨Qf, c⟩)), Q2⟩
  have Qp : 0 < Q'' := lt_of_lt_of_le (zpow_pos two_pos _) Qc.2.1
  have D := log_node M (k := 0) (B := 700) (x := Q'') Qc.1 Qp Qp le_rfl (by norm_num) (by
    change |Q'' - Q''| ≤ _; rw [sub_self, abs_zero]; simp) (log_size Qc.2.1 Qc.2.2) (by norm_num) hlq
  -- twice the logarithm of `Q`, exact
  have two : (M.mul_rn float64Two lq).IsFin ∧ (M.mul_rn float64Two lq).val = 2 * lq.val := by
    have h1 := holds.fields.mul_ok M (a := float64Two) (b := lq) isFin_float64Two D.1 (by
      rw [val_float64Two, abs_mul, abs_two]
      refine le_trans (mul_le_mul_of_nonneg_left D.2.1 zero_le_two) (le_trans (by norm_num)
        (zpow_le_zpow_right₀ one_le_two (by norm_num : (11 : ℤ) ≤ 1000))))
    refine ⟨h1.1, ?_⟩
    rw [mul_rn_val M h1.1, val_float64Two]
    refine rn_of_unbounded M ?_
    obtain ⟨m', k, hm', hk, em⟩ := isFloat64Unbounded_val D.1
    have e2 : 2 * lq.val = (m' : ℝ) * 2 ^ (k + 1) := by rw [em, zpow_add_one₀ two_ne_zero]; ring
    rw [e2]; exact isFloat64Unbounded_dyadic hm' (by omega)
  have Df : ld.neg.IsFin := isFin_neg_iff.2 C.1
  refine ⟨⟨t0, s0, d0⟩, ?_, ?_, ?_⟩
  · intro m
    fin_cases m
    exacts [A.1, B.1, Df, two.1]
  · intro m
    fin_cases m
    · exact A.2.1.trans (by norm_num)
    · exact B.2.1.trans (by norm_num)
    · change |ld.neg.val| ≤ 1500
      rw [val_neg, abs_neg]; exact C.2.1.trans (by norm_num)
    · change |(M.mul_rn float64Two lq).val| ≤ 1500
      rw [two.2, abs_mul, abs_two]
      linarith [D.2.1]
  · intro m
    fin_cases m
    · exact A.2.2.1
    · exact B.2.2.1
    · change |ld.neg.val - -Real.log d| ≤ 63 * u + 601 / 100 * u * |ld.neg.val|
      rw [val_neg, abs_neg, show -ld.val - -Real.log d = -(ld.val - Real.log d) by ring, abs_neg]
      exact C.2.2.1
    · change |(M.mul_rn float64Two lq).val - 2 * Real.log Q''|
        ≤ 63 * u + 601 / 100 * u * |(M.mul_rn float64Two lq).val|
      rw [two.2, ← mul_sub, abs_mul, abs_mul, abs_two]
      have h1 := D.2.2.2
      change |lq.val - Real.log Q''| ≤ 6 * u * |Real.log Q''| + (2 : ℝ) ^ (-1000 : ℤ) at h1
      have z : (2 : ℝ) ^ (-1000 : ℤ) ≤ u := by
        unfold u
        have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
        refine this.trans (le_of_eq (by norm_num))
      have z0 : (0 : ℝ) ≤ 2 ^ (-1000 : ℤ) := zpow_nonneg zero_le_two _
      generalize (2 : ℝ) ^ (-1000 : ℤ) = Z at h1 z z0
      have h2 := abs_sub_abs_le_abs_sub (Real.log Q'') lq.val
      rw [abs_sub_comm] at h2
      have q0 := abs_nonneg (Real.log Q'')
      have l0 := abs_nonneg lq.val
      set X := |Real.log Q''|
      set Y := |lq.val|
      have uX : 6 * u * X ≤ X / 10 ^ 13 := by
        have := mul_le_mul_of_nonneg_right (show 6 * u ≤ 1 / 10 ^ 13 by linarith) q0
        linarith
      have X1 : X ≤ 10001 / 10000 * (Y + Z) := by linarith
      have h3 := mul_le_mul_of_nonneg_left X1 (show (0 : ℝ) ≤ 12 * u by positivity)
      have h4 : u * Z ≤ Z / 10 ^ 15 := by
        have := mul_le_mul_of_nonneg_right hu1 z0
        linarith
      have h5 := mul_nonneg hu l0
      linarith

/-- The two tests of line 234 and the clamp of line 235. -/
lemma amp_tests (M : ArithModel) {expo spread : Float64Val} (Ef : expo.IsFin) (Sf : spread.IsFin)
    (tst : (¬Float64Val.lt expo (lit M (-230)) → Float64Val.le spread (lit M 2000)) ∧ Float64Val.le expo (lit M 230)) :
    let y := clampLow (lit M (-230)) expo
    y.IsFin ∧ -230 ≤ y.val ∧ y.val ≤ 230 ∧ (Float64Val.lt expo (lit M (-230)) → y.val = -230 ∧ expo.val < -230) ∧
      (¬Float64Val.lt expo (lit M (-230)) → y.val = expo.val) ∧
      (¬Float64Val.lt expo (lit M (-230)) → spread.val ≤ 2000) := by
  intro y
  have l230 : (lit M (-230)).IsFin ∧ (lit M (-230)).val = -230 := by
    have f230 := holds.fields.lit_nat M (k := 230) (by norm_num)
    have f : IsFloat64 (-230 : ℝ) := by
      have h := isFloat64_val (isFin_neg_iff.2 f230.1)
      rw [val_neg, f230.2] at h
      simpa using h
    have h := lit_val M (x := -230) (by
      rw [abs_neg, abs_of_nonneg (by norm_num)]
      exact le_trans (by norm_num) (two_zpow_le_omegaMax (show (8 : ℤ) ≤ 1023 by norm_num)))
    exact ⟨h.1, h.2.trans (rn_of_isFloat64 M f)⟩
  have l2000 : (lit M (2000 : ℝ)).IsFin ∧ (lit M (2000 : ℝ)).val = 2000 := by
    simpa using holds.fields.lit_nat M (k := 2000) le_rfl
  have u230 : (lit M (230 : ℝ)).IsFin ∧ (lit M (230 : ℝ)).val = 230 := by
    simpa using holds.fields.lit_nat M (k := 230) (by norm_num)
  have le_fin : ∀ a b : Float64Val, a.IsFin → b.IsFin → a.le b → a.val ≤ b.val := by
    intro a b af bf h
    cases a with
    | finite x hx =>
      cases b with
      | finite y hy => exact h
      | posInf => exact bf.elim
      | negInf => exact bf.elim
      | nan => exact bf.elim
    | posInf => exact af.elim
    | negInf => exact af.elim
    | nan => exact af.elim
  have lt_fin : ∀ a b : Float64Val, a.IsFin → b.IsFin → (a.lt b ↔ a.val < b.val) := by
    intro a b af bf
    cases a with
    | finite x hx =>
      cases b with
      | finite y hy => exact Iff.rfl
      | posInf => exact bf.elim
      | negInf => exact bf.elim
      | nan => exact bf.elim
    | posInf => exact af.elim
    | negInf => exact af.elim
    | nan => exact af.elim
  have E230 : expo.val ≤ 230 := (le_fin _ _ Ef u230.1 tst.2).trans u230.2.le
  have tiny_iff : expo.lt (lit M (-230)) ↔ expo.val < -230 := by
    rw [lt_fin _ _ Ef l230.1, l230.2]
  have yv : y.IsFin ∧ -230 ≤ y.val ∧ y.val ≤ 230 := by
    change (clampLow (lit M (-230)) expo).IsFin ∧ -230 ≤ (clampLow (lit M (-230)) expo).val ∧
      (clampLow (lit M (-230)) expo).val ≤ 230
    unfold clampLow
    split_ifs with h
    · exact ⟨l230.1, l230.2.ge, l230.2.le.trans (by norm_num)⟩
    · exact ⟨Ef, not_lt.1 fun c => h (tiny_iff.2 c), E230⟩
  refine ⟨yv.1, yv.2.1, yv.2.2, fun tn => ⟨?_, tiny_iff.1 tn⟩, fun tn => ?_,
    fun tn => (le_fin _ _ Sf l2000.1 (tst.1 tn)).trans l2000.2.le⟩
  · change (clampLow (lit M (-230)) expo).val = -230
    unfold clampLow; rw [if_pos tn, l230.2]
  · change (clampLow (lit M (-230)) expo).val = expo.val
    unfold clampLow; rw [if_neg tn]

/-- The clamped `Q` of line 231 costs nothing where `p_q > 0`: the exponent is shifted by `lambda` of the page. -/
lemma amp_shift (M : ArithModel) {Q : Float64Val} (Qf : Q.IsFin) (pt ps : ℤ) (pd nq : ℕ) (a b d QR : ℝ)
    (Qpos : nq ≠ 0 → 0 < QR ∧ 1 / 10 ^ 300 ≤ Q.val) :
    |((pt : ℝ) * a + (ps : ℝ) * b + (pd : ℝ) * -d
        + ((nq : ℝ) / 2) * (2 * Real.log (clamp_min Q (lit M (1 / 10 ^ 300))).val))
      - ((pt : ℝ) * a + (ps : ℝ) * b + (pd : ℝ) * -d + ((nq : ℝ) / 2) * (2 * Real.log QR))|
      ≤ (nq : ℝ) * |Real.log (Q.val / QR)| := by
  by_cases h0 : nq = 0
  · subst h0; simp
  · have q := Qpos h0
    have Qp : 0 < Q.val := lt_of_lt_of_le (by positivity) q.2
    have eq : (clamp_min Q (lit M (1 / 10 ^ 300))).val = Q.val := by
      unfold clamp_min
      rw [if_neg]
      rintro ⟨_, lo⟩
      have mono : M.rn (1 / 10 ^ 300) ≤ M.rn Q.val := (NSOrbit.rnd_01 M).1.1 q.2
      have l := lit_val M (x := 1 / 10 ^ 300) (by
        rw [abs_of_nonneg (by positivity)]
        refine le_trans ?_ (two_zpow_le_omegaMax (show (0 : ℤ) ≤ 1023 by norm_num))
        rw [zpow_zero, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
      rw [rn_of_isFloat64 M (isFloat64_val Qf)] at mono
      rw [l.2] at lo
      exact absurd lo (not_lt.2 mono)
    have e : ((pt : ℝ) * a + (ps : ℝ) * b + (pd : ℝ) * -d
          + ((nq : ℝ) / 2) * (2 * Real.log (clamp_min Q (lit M (1 / 10 ^ 300))).val))
        - ((pt : ℝ) * a + (ps : ℝ) * b + (pd : ℝ) * -d + ((nq : ℝ) / 2) * (2 * Real.log QR))
        = (nq : ℝ) * Real.log (Q.val / QR) := by
      rw [Real.log_div Qp.ne' q.1.ne', eq]; ring
    rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg nq : (0 : ℝ) ≤ _)]

/-- The end of `amplitudes` in exact numbers: `g` the computed prefactor, `ev` the computed exponent, `yv` the clamped
one, `Ee` the exact one; `sg`, `mu`, `bv` the moduli and the bound of lines 236-241. -/
lemma amp_value {g ev yv bv sg mu Ee lam A0 : ℝ} {X X0 P : ℂ} {tiny : Prop} (g0 : 0 ≤ g)
    (gx : |g - Real.exp yv| ≤ 100 * u * Real.exp yv) (al0 : 0 ≤ A0) (ht : tiny → yv = -230)
    (tev : tiny → ev < -230) (hf : ¬tiny → yv = ev) (dany : |ev - Ee| ≤ lam + 1 / 10 ^ 9)
    (dsmall : ¬tiny → |ev - Ee| ≤ lam + 29500 * u) (small : lam ≤ 164 / 10 ^ 13)
    (h2 : ‖X - (g : ℂ) * X0‖ ≤ 4 * u * g * ‖X0‖ + 2 * (2 : ℝ) ^ (-1000 : ℤ))
    (h4 : ‖X0 - P‖ ≤ 10103 / 10000 * A0) (sgA : (1 - u) * (g * A0) ≤ sg) (sgF : (1 - u) * (1 / 10 ^ 140) ≤ sg)
    (muX : (1 - 6 * u) * ‖X‖ ≤ mu) (muF : (1 - u) * (1 / 10 ^ 140) ≤ mu) (bF : 1 / 10 ^ 140 ≤ bv)
    (bb : (1 - 5 * u) * (sg + 1 / 10 ^ 11 * mu) ≤ bv)
    (btiny : tiny → (1 - 5 * u) * (sg + 1 / 10 ^ 11 * mu + 2 * (mu + sg)) ≤ bv) :
    (lam ≤ 6763 * u → ‖X - (Real.exp Ee : ℂ) * P‖ ≤ 102 / 100 * bv) ∧ ‖X - (Real.exp Ee : ℂ) * P‖ ≤ 2 * bv := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  set XX := ‖X‖ with hXX
  set Y := ‖X0‖ with hY
  set Pn := ‖P‖ with hPn
  set X1 := ‖X - (g : ℂ) * X0‖ with hX1
  have XX0 : 0 ≤ XX := norm_nonneg _
  have Y0 : 0 ≤ Y := norm_nonneg _
  have Pn0 : 0 ≤ Pn := norm_nonneg _
  have F0 : (0 : ℝ) < 1 / 10 ^ 140 := by positivity
  have a0 : (0 : ℝ) ≤ 2 ^ (-1000 : ℤ) := zpow_nonneg zero_le_two _
  have aF : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 10 ^ 140 / 10 ^ 20 := by
    have e : (2 : ℝ) ^ (-1000 : ℤ) = ((2 : ℝ) ^ (1000 : ℕ))⁻¹ := by rw [zpow_neg]; rfl
    rw [e, div_div, ← pow_add, one_div]
    refine inv_anti₀ (by positivity) ?_
    refine le_trans (pow_le_pow_left₀ (by norm_num) (show (10 : ℝ) ≤ 2 ^ 4 by norm_num) (140 + 20)) ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by norm_num)
  have h4' : Pn ≤ Y + 10103 / 10000 * A0 := by
    have h := norm_sub_norm_le P X0
    rw [norm_sub_rev] at h
    linarith
  have h5 : g * Y ≤ XX + X1 := by
    have h := norm_sub_norm_le ((g : ℂ) * X0) X
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg g0, norm_sub_rev] at h
    linarith
  have ey := Real.exp_pos yv
  have eg : Real.exp yv * (1 - 100 * u) ≤ g := by linarith [(abs_le.1 gx).1]
  have eg2 : Real.exp yv ≤ (1 + 101 * u) * g := by
    have h1 : 1 ≤ (1 + 101 * u) * (1 - 100 * u) := by
      have := mul_le_mul_of_nonneg_right (show 10100 * u ≤ 1 / 2 by linarith) hu
      nlinarith only [this, hu]
    have h3 := mul_le_mul_of_nonneg_left h1 ey.le
    have h6 := mul_le_mul_of_nonneg_left eg (show (0 : ℝ) ≤ 1 + 101 * u by linarith)
    linarith
  have small9 : lam + 1 / 10 ^ 9 ≤ 2 / 10 ^ 9 := by
    have : (164 : ℝ) / 10 ^ 13 ≤ 1 / 10 ^ 9 := by norm_num
    linarith
  by_cases tn : tiny
  · have En := tev tn
    have yy : yv = -230 := ht tn
    have Ee1 : Ee ≤ yv + 2 / 10 ^ 9 := by
      rw [yy]
      have h1 := (abs_le.1 dany).1
      linarith
    have Gxg : Real.exp Ee ≤ 10001 / 10000 * g := by
      refine (Real.exp_le_exp.2 Ee1).trans ?_
      rw [Real.exp_add]
      have h1 : Real.exp (2 / 10 ^ 9) ≤ 100001 / 100000 := by
        have h3 := Real.abs_exp_sub_one_le (x := 2 / 10 ^ 9) (by rw [abs_of_nonneg (by positivity)]; norm_num)
        rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 / 10 ^ 9 by positivity)] at h3
        have h6 := (abs_le.1 h3).2
        have h7 : 2 * (2 / 10 ^ 9) ≤ (1 : ℝ) / 100000 := by norm_num
        linarith
      have h8 := mul_le_mul eg2 h1 (Real.exp_pos _).le (mul_nonneg (by linarith) g0)
      refine h8.trans ?_
      have h9 : (1 + 101 * u) * (100001 / 100000) ≤ 10001 / 10000 := by linarith
      have := mul_le_mul_of_nonneg_right h9 g0
      linarith
    have hD : ‖X - (Real.exp Ee : ℂ) * P‖ ≤ XX + Real.exp Ee * Pn := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have R := amp_end_tiny (b := bv) XX0 Y0 g0 al0 Pn0 F0 a0 aF h2 h4' h5 sgA sgF muX muF hD (Real.exp_pos _).le Gxg
      (btiny tn)
    have b0 : 0 ≤ bv := le_trans F0.le bF
    exact ⟨fun _ => R, R.trans (mul_le_mul_of_nonneg_right (by norm_num) b0)⟩
  · have yy : yv = ev := hf tn
    set δ := |ev - Ee| with hδ
    have δ0 : 0 ≤ δ := abs_nonneg _
    have δ1 : δ ≤ lam + 29500 * u := dsmall tn
    have δ2 : δ ≤ 2 / 10 ^ 11 := by
      have h1 : 29500 * u ≤ 34 / 10 ^ 13 := by unfold u; norm_num
      have h3 : (164 : ℝ) / 10 ^ 13 + 34 / 10 ^ 13 ≤ 2 / 10 ^ 11 := by norm_num
      linarith
    set rho := δ * (1 + 2 / 10 ^ 10) + 101 * u with hrho
    have rho0 : 0 ≤ rho := add_nonneg (mul_nonneg δ0 (by positivity)) (by positivity)
    have rho10 : rho ≤ 1 / 10 ^ 10 := by
      have h1 := mul_le_mul_of_nonneg_right δ2 (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 10 by positivity)
      have h3 : 2 / 10 ^ 11 * (1 + 2 / 10 ^ 10) + 1 / 10 ^ 13 ≤ (1 : ℝ) / 10 ^ 10 := by norm_num
      have h6 : 101 * u ≤ 1 / 10 ^ 13 := by unfold u; norm_num
      linarith
    have gG : |g - Real.exp Ee| ≤ rho * g := by
      have h1 : |Real.exp (Ee - yv) - 1| ≤ δ * (1 + δ) := by
        have ab : |Ee - yv| = δ := by rw [yy, abs_sub_comm]
        have h3 := Real.abs_exp_sub_one_sub_id_le (x := Ee - yv) (by
          rw [ab]; exact δ2.trans (by norm_num))
        have h6 := abs_sub_abs_le_abs_sub (Real.exp (Ee - yv) - 1) (Ee - yv)
        have h7 : (Ee - yv) ^ 2 = δ ^ 2 := by rw [← sq_abs, ab]
        rw [h7] at h3
        rw [ab] at h6
        linarith
      have h8 : |Real.exp yv - Real.exp Ee| ≤ Real.exp yv * (δ * (1 + δ)) := by
        have e : Real.exp Ee = Real.exp yv * Real.exp (Ee - yv) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e, abs_sub_comm, ← mul_sub_one, abs_mul, abs_of_pos ey]
        exact mul_le_mul_of_nonneg_left h1 ey.le
      have h9 := abs_sub_le g (Real.exp yv) (Real.exp Ee)
      have h10 : |g - Real.exp Ee| ≤ Real.exp yv * (100 * u + δ * (1 + δ)) := by linarith
      refine h10.trans ?_
      have h11 := mul_le_mul_of_nonneg_right eg2
        (show 0 ≤ 100 * u + δ * (1 + δ) by
          have := mul_nonneg δ0 (show 0 ≤ 1 + δ by linarith)
          linarith)
      refine h11.trans ?_
      have h12 : (1 + 101 * u) * (100 * u + δ * (1 + δ)) ≤ rho := by
        have h13 : (1 + 101 * u) * (1 + δ) ≤ 1 + 2 / 10 ^ 10 := by
          have h14 : (1 + 101 * u) * (1 + δ) ≤ (1 + 2 / 10 ^ 11) * (1 + 2 / 10 ^ 11) :=
            mul_le_mul (by
              have : 101 * u ≤ 2 / 10 ^ 11 := by unfold u; norm_num
              linarith) (by linarith) (by linarith) (by positivity)
          exact h14.trans (by norm_num)
        have h15 := mul_le_mul_of_nonneg_left h13 δ0
        have h16 : (1 + 101 * u) * (100 * u) ≤ 101 * u := by
          have := mul_le_mul_of_nonneg_right (show 10100 * u ≤ 1 by linarith) hu
          nlinarith only [this, hu]
        rw [hrho]
        linarith
      have := mul_le_mul_of_nonneg_right h12 g0
      linarith
    have hD : ‖X - (Real.exp Ee : ℂ) * P‖ ≤ X1 + g * (10103 / 10000 * A0) + rho * g * Pn := by
      have e : X - (Real.exp Ee : ℂ) * P = (X - (g : ℂ) * X0)
          + (g : ℂ) * (X0 - P) + ((g - Real.exp Ee : ℝ) : ℂ) * P := by
        push_cast; ring
      rw [e]
      refine (norm_add₃_le).trans (add_le_add (add_le_add le_rfl ?_) ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg g0]
        exact mul_le_mul_of_nonneg_left h4 g0
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right gG Pn0
    have R := amp_end_plain (b := bv) XX0 Y0 g0 al0 F0 a0 aF h2 h4' h5 sgA sgF muX muF rho10 rho0 hD bb
    have rhob : ∀ (lm bnd : ℝ), lam ≤ lm → (lm + 29500 * u) * (1 + 2 / 10 ^ 10) + 101 * u ≤ bnd → rho ≤ bnd := by
      intro lm bnd h1 h3
      have h6 := mul_le_mul_of_nonneg_right (show δ ≤ lm + 29500 * u by linarith)
        (show (0 : ℝ) ≤ 1 + 2 / 10 ^ 10 by positivity)
      linarith
    refine ⟨fun la => R.1 (rhob (6763 * u) _ la (by unfold u; norm_num)),
      R.2 (rhob (164 / 10 ^ 13) _ small (by unfold u; norm_num))⟩

/-- **`amplitudes`, lines 209-242.** For every node `p`, every label and every entry: `X'` is finite, `b` is `≥ 0`
or `+∞`, a finite `b` is at least `10^-140`, and `|X' - A(r,x,Q)| ≤ 1.02 b` resp. `2 b` as on the page. The
hypotheses on `C` and `al` are what `_prepare` gives (`amplitudes.al_of_prepare` below); those on `ex` are the tests
of lines 139-150, where the fourth number is `p_q = nq / 2` with `nq = 2 p_q` a whole number, odd or even; those on
`r`, `x`, `Q` are the page's assumptions, with `|x'| ≤ 2`, `Q' ≤ 2`, and `Q' ≥ 10^-300` where `p_q > 0`. -/
theorem amplitudes.contract (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (F : G.CellFacts i j)
    (rt_le : G.rho_t i ≤ 201 * 10 ^ 4) (rx_le : G.rho_x j ≤ 72 * 10 ^ 6) {ι : Type} {h nc nt nx : ℕ}
    (nt_le : nt ≤ 100) (nx_le : nx ≤ 100) (size : nt * nx ≤ 2500) {rc : Float64Val} (cf : rc.IsFin)
    (c10 : 10 ≤ rc.val) (c200 : rc.val ≤ 200) (ex : Fin h → Fin nc → Fin 4 → Float64Val)
    (al : Fin h → Fin nc → Float64Val) (C : Fin h → Fin nc → Fin nt → Fin nx → ComplexF)
    (pt ps : Fin h → Fin nc → ℤ) (pd nq : Fin h → Fin nc → ℕ)
    (coef : Fin h → Fin nc → Fin nt → Fin nx → ℂ)
    (ex_ok : ∀ a c, (∀ m, (ex a c m).IsFin) ∧ (ex a c 0).val = pt a c ∧ (ex a c 1).val = ps a c ∧
      (ex a c 2).val = pd a c ∧ (ex a c 3).val = (nq a c : ℝ) / 2 ∧
      |(pt a c : ℝ)| + |(ps a c : ℝ)| + pd a c + nq a c ≤ 147)
    (C_ok : ∀ a c k l, (C a c k l).IsFin ∧ ‖(C a c k l).val‖ ≤ 2 ^ (403 : ℤ))
    (al_ok : ∀ a c, ∃ e : ℝ, 0 ≤ e ∧ AtLeast (al a c) (max (1 / 10 ^ 100)
        (e + ∑ k : Fin nt, ∑ l : Fin nx, ‖(C a c k l).val‖ * gamma (G.rho_t i) (G.rho_x j) k.val l.val)) ∧
      ∑ k : Fin nt, ∑ l : Fin nx, ‖(C a c k l).val - coef a c k l‖ ≤ e)
    (r x Q : ι → Float64Val) {out : (ι → Fin h → Fin nc → ComplexF) × (ι → Fin h → Fin nc → Float64Val)}
    (call : out ∈ amplitudes M G i j rc ex al C r x Q) (p : ι) (rR xR QR : ℝ)
    (rf : (r p).IsFin) (rlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ (r p).val) (rhi : (r p).val ≤ 2 ^ (1000 : ℤ))
    (xf : (x p).IsFin) (x2 : |(x p).val| ≤ 2) (Qf : (Q p).IsFin) (Q2 : (Q p).val ≤ 2)
    (re : |(r p).val - rR| ≤ 24 * u * rR) (xe : |(x p).val - xR| ≤ 46 * u * |xR|) (a : Fin h) (c : Fin nc)
    (Qpos : nq a c ≠ 0 → 0 < QR ∧ 1 / 10 ^ 300 ≤ (Q p).val) :
    let A := amp_exact G i j rc.val (pt a c) (ps a c) (pd a c) (nq a c) (coef a c) rR xR QR
    let lam := (nq a c : ℝ) * |Real.log ((Q p).val / QR)|
    (out.1 p a c).IsFin ∧ NonNegOrInf (out.2 p a c) ∧ ((out.2 p a c).IsFin → 1 / 10 ^ 140 ≤ (out.2 p a c).val) ∧
      (lam ≤ 46 * u * (nq a c : ℝ) → (out.2 p a c).IsFin → ‖(out.1 p a c).val - A‖ ≤ 102 / 100 * (out.2 p a c).val) ∧
      (lam ≤ 164 / 10 ^ 13 → (out.2 p a c).IsFin → ‖(out.1 p a c).val - A‖ ≤ 2 * (out.2 p a c).val) := by
  intro A lam
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  classical
  rw [amplitudes_def] at call
  obtain ⟨cd, hcd, call⟩ := Prog.mem_bind.1 call
  obtain ⟨_, test, call⟩ := Prog.mem_bind.1 call
  obtain ⟨X0, hX0, call⟩ := Prog.mem_bind.1 call
  obtain ⟨s, hs, call⟩ := Prog.mem_bind.1 call
  obtain ⟨lt, hlt, call⟩ := Prog.mem_bind.1 call
  obtain ⟨ls, hls, call⟩ := Prog.mem_bind.1 call
  obtain ⟨ld, hld, call⟩ := Prog.mem_bind.1 call
  obtain ⟨lq, hlq, call⟩ := Prog.mem_bind.1 call
  obtain ⟨expo, hexpo, call⟩ := Prog.mem_bind.1 call
  obtain ⟨spread, hspread, call⟩ := Prog.mem_bind.1 call
  obtain ⟨_, test2, call⟩ := Prog.mem_bind.1 call
  obtain ⟨pre, hpre, call⟩ := Prog.mem_bind.1 call
  obtain ⟨X, hX, call⟩ := Prog.mem_bind.1 call
  obtain ⟨modX, hmod, call⟩ := Prog.mem_bind.1 call
  rw [Prog.mem_require] at test test2
  rw [Prog.mem_pure] at call
  subst call
  -- the coordinates and the basis
  have coords := local_coordinates.contract M G i j F r x hcd p rf rlo rhi xf x2
  have t7 := test p
  have s1 := below_test M coords.1 t7.2.1
  have s2 := below_test M coords.2.1 t7.2.2.2
  have d1 := coords.2.2.1 rR re s1
  have d2 := coords.2.2.2 xR xe s2
  have rt0 := amp_rho_t F
  have rx0 := amp_rho_x F
  have basis := fun (k : Fin nt) (l : Fin nx) => amp_basis M (fun q => (cd q).1) (fun q => (cd q).2) p nt_le nx_le
    rt0 rt_le rx0 rx_le coords.1 coords.2.1 s1 s2 d1 d2 k l
  -- the sum
  set t := rR / (rR + G.L0.val) with ht
  set E : Fin nt → Fin nx → ℝ := fun k l => (Chebyshev.T ℝ (k.val : ℤ)).eval (G.xi i t)
    * (Chebyshev.T ℝ (l.val : ℤ)).eval (G.eta j xR) with hE
  obtain ⟨e, e0, al1, near_c⟩ := al_ok a c
  set A0 := max (1 / 10 ^ 100) (e + ∑ k : Fin nt, ∑ l : Fin nx,
    ‖(C a c k l).val‖ * gamma (G.rho_t i) (G.rho_x j) k.val l.val) with hA0
  have A1 : 1 / 10 ^ 100 ≤ A0 := le_max_left _ _
  set P : ℂ := ∑ k : Fin nt, ∑ l : Fin nx, (E k l : ℂ) * coef a c k l with hP
  have SB := sum_bound M (N := nt * nx) size
    (fun n => M.mul_rn (chebyshev_values M (fun q => (cd q).1) nt p (finProdFinEquiv.symm n).1)
      (chebyshev_values M (fun q => (cd q).2) nx p (finProdFinEquiv.symm n).2))
    (fun n => E (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2)
    (fun n => gamma (G.rho_t i) (G.rho_x j) (finProdFinEquiv.symm n).1.val (finProdFinEquiv.symm n).2.val)
    (fun n => C a c (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2)
    (fun n => coef a c (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2) (X0 p a c) e A0
    (fun n => (basis _ _).1) (fun n => (basis _ _).2.1)
    (fun n => (basis _ _).2.2.1.trans (by norm_num)) (fun n => (basis _ _).2.2.1)
    (fun n => (C_ok a c _ _).1) (fun n => (C_ok a c _ _).2) (fun n => (basis _ _).2.2.2) e0
    (by rw [sum_fin_prod (fun k l => ‖(C a c k l).val - coef a c k l‖)]; exact near_c) A1
    (by
      rw [sum_fin_prod (fun k l => ‖(C a c k l).val‖ * gamma (G.rho_t i) (G.rho_x j) k.val l.val)]
      exact le_max_right _ _)
    (hX0 p a c).1 (hX0 p a c).2
  rw [sum_fin_prod (fun k l => (E k l : ℂ) * coef a c k l), ← hP] at SB
  -- the exponent
  have Lg := amp_logs M F (rc := rc) (R := r p) (Q := Q p) cf c10 c200 rf rlo rhi re Qf Q2
    (Prog.mem_each.1 hs p) (Prog.mem_each.1 hlt p) (Prog.mem_each.1 hls p) (Prog.mem_each.1 hld p)
    (Prog.mem_each.1 hlq p)
  set Q'' := (clamp_min (Q p) (lit M (1 / 10 ^ 300))).val with hQ''
  set sr := G.L0.val / (rR + G.L0.val) with hsr
  set dr := (G.L0.val * t) ^ 2 + (rc.val * sr) ^ 2 with hdr
  obtain ⟨⟨t0, s0, d0⟩, Lf, Lb, Le⟩ := Lg
  have ex1 := ex_ok a c
  have P147 : ∑ m, |(ex a c m).val| ≤ 147 := by
    rw [Fin.sum_univ_four, ex1.2.1, ex1.2.2.1, ex1.2.2.2.1, ex1.2.2.2.2.1,
      abs_of_nonneg (Nat.cast_nonneg (pd a c) : (0 : ℝ) ≤ _),
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg (nq a c)) zero_le_two : (0 : ℝ) ≤ (nq a c : ℝ) / 2)]
    have := (Nat.cast_nonneg (nq a c) : (0 : ℝ) ≤ _)
    linarith [ex1.2.2.2.2.2]
  have Ex := amp_expo M _ (ex a c) (expo p a c) (spread p a c) _ Lf Lb Le ex1.1 P147 (hexpo p a c) (hspread p a c)
  obtain ⟨Ef, Sf, Eb, Esmall, Eany⟩ := Ex
  set Ee : ℝ := (pt a c : ℝ) * Real.log t + (ps a c : ℝ) * Real.log sr + (pd a c : ℝ) * -Real.log dr
    + ((nq a c : ℝ) / 2) * (2 * Real.log QR) with hEe
  have lam0 : 0 ≤ lam := mul_nonneg (by positivity) (abs_nonneg _)
  have shift : |∑ m, (ex a c m).val * (![Real.log t, Real.log sr, -Real.log dr, 2 * Real.log Q''] m : ℝ) - Ee|
      ≤ lam := by
    rw [Fin.sum_univ_four, ex1.2.1, ex1.2.2.1, ex1.2.2.2.1, ex1.2.2.2.2.1]
    exact amp_shift M Qf (pt a c) (ps a c) (pd a c) (nq a c) (Real.log t) (Real.log sr) (Real.log dr) QR Qpos
  have dist := abs_sub_le (expo p a c).val
    (∑ m, (ex a c m).val * (![Real.log t, Real.log sr, -Real.log dr, 2 * Real.log Q''] m : ℝ)) Ee
  -- the prefactor
  obtain ⟨yf, ylo, yhi, ytiny, yplain, S2000⟩ := amp_tests M Ef Sf (test2 p a c)
  set y := clampLow (lit M (-230)) (expo p a c) with hy
  have gm := Prog.mem_each.1 (Prog.mem_each.1 (Prog.mem_each.1 hpre p) a) c
  have gg := amp_exp M yf ylo yhi gm
  set g := pre p a c with hg
  have g0 : 0 ≤ g.val := le_trans (zpow_nonneg zero_le_two _) gg.2.2.1
  -- the scaled values
  have hXp := Prog.mem_each.1 (Prog.mem_each.1 (Prog.mem_each.1 hX p) a) c
  obtain ⟨vre, hre, hXp⟩ := Prog.mem_bind.1 hXp
  obtain ⟨vim, him, hXp⟩ := Prog.mem_bind.1 hXp
  rw [Prog.mem_pure] at hXp
  have Xs := amp_scale M (X0 := X0 p a c) (X := X p a c) (g := g) SB.1 gg.1 SB.2.1 g0 gg.2.2.2
    (by rw [hXp]; exact hre) (by rw [hXp]; exact him)
  have hm := Prog.mem_each.1 (Prog.mem_each.1 (Prog.mem_each.1 hmod p) a) c
  have B := amp_bound M (tiny := (expo p a c).lt (lit M (-230))) hm gg.1 gg.2.2.1 al1 A1
  dsimp only at B ⊢
  -- the exact value
  have Aval : A = (Real.exp Ee : ℂ) * P := by
    have e1 := amp_prefactor t0 s0 d0 (pt a c) (ps a c) (pd a c) (nq a c) (Q := QR) (fun h => (Qpos h).1)
    rw [← hEe] at e1
    change amp_exact G i j rc.val (pt a c) (ps a c) (pd a c) (nq a c) (coef a c) rR xR QR = _
    unfold amp_exact
    rw [← ht, ← hsr, ← hdr, e1, hP]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _)
  have pq73 : (nq a c : ℝ) ≤ 147 := by
    linarith [ex1.2.2.2.2.2, abs_nonneg (pt a c : ℝ), abs_nonneg (ps a c : ℝ),
      (Nat.cast_nonneg (pd a c) : (0 : ℝ) ≤ _)]
  have al0 : 0 ≤ A0 := le_trans (by positivity) A1
  have dany : |(expo p a c).val - Ee| ≤ lam + 1 / 10 ^ 9 := by
    have := dist.trans (add_le_add Eany shift)
    linarith
  have dsmall : ¬(expo p a c).lt (lit M (-230)) → |(expo p a c).val - Ee| ≤ lam + 29500 * u := fun tn => by
    have := dist.trans (add_le_add (Esmall (S2000 tn)) shift)
    linarith
  have main : ∀ bf, lam ≤ 164 / 10 ^ 13 → _ := fun bf small =>
    have b := B.2 bf
    amp_value (tiny := (expo p a c).lt (lit M (-230))) (ev := (expo p a c).val) (yv := y.val) (Ee := Ee)
      (lam := lam) (A0 := A0) (P := P) (X := ComplexF.val (X p a c)) (X0 := ComplexF.val (X0 p a c)) g0 gg.2.1 al0
      (fun tn => (ytiny tn).1) (fun tn => (ytiny tn).2) yplain dany dsmall small Xs.2 SB.2.2 b.2.1 b.2.2.1
      b.2.2.2.1 b.2.2.2.2.1 b.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2
  refine ⟨Xs.1, B.1, fun bf => (B.2 bf).1, fun la bf => ?_, fun lb bf => by rw [Aval]; exact (main bf lb).2⟩
  have la2 : lam ≤ 6763 * u := by
    have h1 := mul_le_mul_of_nonneg_left pq73 (show (0 : ℝ) ≤ 46 * u by positivity)
    linarith
  have h3 : 6763 * u ≤ 164 / 10 ^ 13 := by unfold u; norm_num
  rw [Aval]
  exact (main bf (la2.trans h3)).1 la2

/-- The join with `_prepare`: its two conclusions on a cell are the hypothesis `al_ok` of `amplitudes.contract`, with
`al` the returned allowances, `C` the stored numbers and `coef` the exact ones. -/
lemma amplitudes.al_of_prepare (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (F : G.CellFacts i j)
    {h nc nt nx : ℕ} (rec : CellRecord h nc nt nx) (c : Fin h → Fin nc → Fin nt → Fin nx → ℂ) (ok : RecordOk rec c)
    {out : (Fin h → Fin nc → Float64Val) × (Fin h → Fin nc → Fin nt → Fin nx → Float64Val)}
    (call : out ∈ StatePolynomials._prepare M G i j rec) (a : Fin h) (b : Fin nc) :
    ∃ e : ℝ, 0 ≤ e ∧ AtLeast (out.1 a b) (max (1 / 10 ^ 100)
        (e + ∑ k : Fin nt, ∑ l : Fin nx, ‖(rec.C a b k l).val‖ * gamma (G.rho_t i) (G.rho_x j) k.val l.val)) ∧
      ∑ k : Fin nt, ∑ l : Fin nx, ‖(rec.C a b k l).val - c a b k l‖ ≤ e := by
  have P := StatePolynomials._prepare.contract M G i j F rec c ok call a b
  exact ⟨_, le_trans (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) P.2.2, P.1, P.2.2⟩

lemma bind_of {α β : Type} {p : Prog α} {f : α → Prog β} {a : α} (ha : a ∈ p) (h : ∃ b, b ∈ f a) :
    ∃ b, b ∈ p >>= f := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, Prog.mem_bind.2 ⟨a, ha, hb⟩⟩

/-- `amplitudes` has a result, unless one of the tests of lines 212 and 234 fails: with coordinates that pass line 212,
there are values of the logarithms and of the two products such that line 234 is the only thing left. -/
theorem amplitudes.exists_result (M : ArithModel) (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) {ι : Type}
    {h nc nt nx : ℕ} (rc : Float64Val) (ex : Fin h → Fin nc → Fin 4 → Float64Val) (al : Fin h → Fin nc → Float64Val)
    (C : Fin h → Fin nc → Fin nt → Fin nx → ComplexF) (r x Q : ι → Float64Val) (pos : 0 < nt * nx)
    {xe : ι → Float64Val × Float64Val} (hxe : xe ∈ local_coordinates M G i j r x)
    (test : ∀ p, (xe p).1.IsFin ∧ |(xe p).1.val| < (one_plus M (1 / 10 ^ 7)).val ∧
      (xe p).2.IsFin ∧ |(xe p).2.val| < (one_plus M (1 / 10 ^ 7)).val) :
    ∃ (s lt ls ld lq : ι → Float64Val) (expo spread : ι → Fin h → Fin nc → Float64Val),
      (∀ p, s p ∈ torch_quotient M G.L0 (M.add_rn (r p) G.L0)) ∧
      (∀ p, lt p ∈ card_log (M.div_rn (r p) (M.add_rn (r p) G.L0))) ∧ (∀ p, ls p ∈ card_log (s p)) ∧
      (∀ p, ld p ∈ card_log (M.add_rn
        (M.mul_rn (M.mul_rn G.L0 (M.div_rn (r p) (M.add_rn (r p) G.L0)))
          (M.mul_rn G.L0 (M.div_rn (r p) (M.add_rn (r p) G.L0))))
        (M.mul_rn (M.mul_rn rc (s p)) (M.mul_rn rc (s p))))) ∧
      (∀ p, lq p ∈ card_log (clamp_min (Q p) (lit M (1 / 10 ^ 300)))) ∧
      (∀ p a c, Checked true ![lt p, ls p, (ld p).neg, M.mul_rn float64Two (lq p)] (ex a c) (expo p a c)) ∧
      (∀ p a c, Checked true (fun m => absF (![lt p, ls p, (ld p).neg, M.mul_rn float64Two (lq p)] m))
        (fun m => absF (ex a c m)) (spread p a c)) ∧
      ((∀ p a c, (¬Float64Val.lt (expo p a c) (lit M (-230)) → Float64Val.le (spread p a c) (lit M 2000)) ∧
          Float64Val.le (expo p a c) (lit M 230)) → ∃ out, out ∈ amplitudes M G i j rc ex al C r x Q) := by
  classical
  have mm : ∀ {N : ℕ}, 0 < N → ∀ a b : Fin N → Float64Val, ∃ z, Checked true a b z := fun _ a b =>
    exists_checked M a b
  choose s hs using fun p => exists_torch_quotient M G.L0 (M.add_rn (r p) G.L0)
  choose lt hlt using fun p => exists_card_log (M.div_rn (r p) (M.add_rn (r p) G.L0))
  choose ls hls using fun p => exists_card_log (s p)
  choose ld hld using fun p => exists_card_log (M.add_rn
        (M.mul_rn (M.mul_rn G.L0 (M.div_rn (r p) (M.add_rn (r p) G.L0)))
          (M.mul_rn G.L0 (M.div_rn (r p) (M.add_rn (r p) G.L0))))
        (M.mul_rn (M.mul_rn rc (s p)) (M.mul_rn rc (s p))))
  choose lq hlq using fun p => exists_card_log (clamp_min (Q p) (lit M (1 / 10 ^ 300)))
  choose expo hexpo using fun p a c =>
    mm (N := 4) (by norm_num) ![lt p, ls p, (ld p).neg, M.mul_rn float64Two (lq p)] (ex a c)
  choose spread hspread using fun p a c =>
    mm (N := 4) (by norm_num) (fun m => absF (![lt p, ls p, (ld p).neg, M.mul_rn float64Two (lq p)] m))
      (fun m => absF (ex a c m))
  refine ⟨s, lt, ls, ld, lq, expo, spread, hs, hlt, hls, hld, hlq, hexpo, hspread, fun t2 => ?_⟩
  rw [amplitudes_def]
  refine bind_of hxe ?_
  refine bind_of (a := ()) (Prog.mem_require.2 test) ?_
  set basis : ι → Fin (nt * nx) → Float64Val := fun p n =>
    M.mul_rn (chebyshev_values M (fun q => (xe q).1) nt p (finProdFinEquiv.symm n).1)
      (chebyshev_values M (fun q => (xe q).2) nx p (finProdFinEquiv.symm n).2) with hbasis
  choose X1 hX1 using fun p a c =>
    mm pos (basis p) (fun n => (C a c (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2).1)
  choose X2 hX2 using fun p a c =>
    mm pos (basis p) (fun n => (C a c (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2).2)
  refine bind_of (a := fun p a c => ((X1 p a c, X2 p a c) : ComplexF))
    (fun p a c => ⟨hX1 p a c, hX2 p a c⟩) ?_
  refine bind_of (a := s) (Prog.mem_each.2 hs) ?_
  refine bind_of (a := lt) (Prog.mem_each.2 hlt) ?_
  refine bind_of (a := ls) (Prog.mem_each.2 hls) ?_
  refine bind_of (a := ld) (Prog.mem_each.2 hld) ?_
  refine bind_of (a := lq) (Prog.mem_each.2 hlq) ?_
  refine bind_of (a := expo) hexpo ?_
  refine bind_of (a := spread) hspread ?_
  refine bind_of (a := ()) (Prog.mem_require.2 t2) ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
    Lib.exists_rel (by linarith [u_nonneg])) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
    Prog.exists_bind (Lib.exists_approx (by linarith [u_nonneg]) (zpow_le_zpow_right₀ one_le_two (by norm_num)))
      fun _ _ => Prog.exists_bind (Lib.exists_approx (by linarith [u_nonneg])
        (zpow_le_zpow_right₀ one_le_two (by norm_num))) fun _ _ => Prog.exists_pure _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
    Assume.cuda.exists_abs M _) fun _ _ => Prog.exists_pure _

/-- A mesh of one cell with small `rho_t`, `rho_x`: `L0 = 10`, knots 0 and 1. -/
lemma mesh_one (M : ArithModel) : ∃ (G : Mesh) (i : Fin G.nt) (j : Fin G.nx), G.CellFacts i j ∧ G.L0.val = 10 ∧
    (G.t_knots i.castSucc).val = 0 ∧ (G.t_knots i.succ).val = 1 ∧ (G.s_knots i.succ).val = 0 ∧
    (G.x_knots j.castSucc).val = 0 ∧ (G.x_knots j.succ).val = 1 ∧
    G.half_t i = G.half_x j ∧ (G.half_t i).IsFin ∧ (G.half_t i).val = 1 / 2 ∧ (G.s_knots i.succ).IsFin ∧
    (G.x_knots j.castSucc).IsFin ∧ G.L0.IsFin := by
  have ten : (lit M 10).IsFin ∧ (lit M 10).val = 10 := by
    simpa using holds.fields.lit_nat M (k := 10) (by norm_num)
  have h2 : IsFloat64 (1 / 2 : ℝ) := by
    have e : (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) := by norm_num
    rw [e]
    exact ⟨isFloat64Unbounded_zpow (by norm_num), by
      rw [abs_of_pos (zpow_pos two_pos _)]; exact two_zpow_le_omegaMax (by norm_num)⟩
  have half : (Float64Val.finite (1 / 2) h2).val = 1 / 2 := rfl
  have z : float64Zero.val = 0 := rfl
  have o : float64One.val = 1 := rfl
  have e0 : |(1 : ℝ) / 2 - (1 - 0) / 2| ≤ u * ((1 - 0) / 2) := by
    norm_num
    exact u_nonneg
  refine ⟨⟨1, 1, lit M 10, ![float64Zero, float64One], ![float64Zero, float64One],
    ![float64One, float64Zero], ![.finite (1 / 2) h2], ![.finite (1 / 2) h2]⟩, 0, 0, ?_, ten.2, rfl, rfl, rfl, rfl,
    rfl, rfl, trivial, half, isFin_float64Zero, isFin_float64Zero, ten.1⟩
  refine ⟨ten.1, ?_, ?_, isFin_float64Zero, isFin_float64One, ?_, ?_, ?_, isFin_float64One, ?_, ?_, ?_,
    isFin_float64Zero, ?_, ?_, ?_, trivial, ?_, isFin_float64Zero, isFin_float64One, ?_, ?_, ?_, trivial, ?_⟩
  all_goals try simp [ten.2, half, z, o, e0]
  all_goals try norm_num [u_nonneg]
  all_goals try (rw [half, sub_self, abs_zero]; exact mul_nonneg u_nonneg (by norm_num))

/-- The assumptions of `amplitudes.contract` can all hold, and both tests pass: one cell, one node at `r = L0`,
`x = 1/2`, one entry that is zero. -/
example (M : ArithModel) : ∃ (G : Mesh) (i : Fin G.nt) (j : Fin G.nx) (rc : Float64Val) (r x Q : Fin 1 → Float64Val)
    (out : (Fin 1 → Fin 1 → Fin 1 → ComplexF) × (Fin 1 → Fin 1 → Fin 1 → Float64Val)),
    G.CellFacts i j ∧ G.rho_t i ≤ 201 * 10 ^ 4 ∧ G.rho_x j ≤ 72 * 10 ^ 6 ∧ rc.IsFin ∧ 10 ≤ rc.val ∧ rc.val ≤ 200 ∧
    out ∈ amplitudes M G i j rc (nt := 1) (nx := 1) (fun _ _ _ => float64Zero) (fun _ _ => Float64Val.posInf)
      (fun _ _ _ _ => (float64Zero, float64Zero)) r x Q := by
  obtain ⟨G, i, j, F, L10, t0, t1, s1, x0, x1, hh, hf, hv, sf, xf, Lf⟩ := mesh_one M
  have z : float64Zero.val = 0 := rfl
  have o : float64One.val = 1 := rfl
  have nat : ∀ k : ℕ, k ≤ 2000 → (lit M (k : ℝ)).IsFin ∧ (lit M (k : ℝ)).val = k := fun k hk =>
    holds.fields.lit_nat M hk
  -- the node `r = L0`, `x = 1/2`
  set R := G.L0 with hR
  have twenty : (M.add_rn R R).IsFin ∧ (M.add_rn R R).val = 20 := by
    have h : R.val + R.val = ((20 : ℕ) : ℝ) := by rw [L10]; norm_num
    have f : IsFloat64 (R.val + R.val) := by
      rw [h]; exact isFloat64_natCast (by norm_num)
    rw [add_rn_of_exact M Lf Lf f]
    exact ⟨trivial, h.trans (by norm_num)⟩
  have rn_half : M.rn (1 / 2) = 1 / 2 := by
    refine rn_of_isFloat64 M ?_
    rw [← hv]; exact isFloat64_val hf
  have half_fin : ∀ y : Float64Val, y.IsFin → y.val = 1 / 2 → |y.val| ≤ 2 := by
    intro y _ h; rw [h, abs_of_nonneg (by norm_num)]; norm_num
  set T := M.div_rn R (M.add_rn R R) with hT
  have size_half : |(1 : ℝ) / 2| ≤ omegaMax := by
    rw [abs_of_nonneg (by norm_num)]
    refine le_trans ?_ (two_zpow_le_omegaMax (show (0 : ℤ) ≤ 1023 by norm_num))
    norm_num
  have divf : ∀ a b : Float64Val, a.IsFin → b.IsFin → b.val ≠ 0 → |a.val / b.val| ≤ omegaMax →
      (M.div_rn a b).IsFin ∧ (M.div_rn a b).val = M.rn (a.val / b.val) := by
    intro a b af bf b0 size
    have f : (M.div_rn a b).IsFin := by
      rw [div_rn_finite M af bf b0]; exact (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M size)
    exact ⟨f, div_rn_val M af bf f⟩
  have Th : T.IsFin ∧ T.val = 1 / 2 := by
    have e : R.val / (M.add_rn R R).val = 1 / 2 := by rw [L10, twenty.2]; norm_num
    have h := divf R (M.add_rn R R) Lf twenty.1 (by rw [twenty.2]; norm_num) (by rw [e]; exact size_half)
    exact ⟨h.1, by rw [hT, h.2, e, rn_half]⟩
  have subf : ∀ (a b : Float64Val) (v : ℝ), a.IsFin → b.IsFin → a.val - b.val = v → |v| ≤ 2 → M.rn v = v →
      (M.sub_rn a b).IsFin ∧ (M.sub_rn a b).val = v := by
    intro a b v af bf e size ex
    have h := holds.fields.sub_ok M af bf (by
      rw [e]
      exact size.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (1 : ℤ) ≤ 1000))))
    refine ⟨h.1, ?_⟩
    rw [sub_rn_val M h.1, e, ex]
  have rn_zero' : M.rn 0 = 0 := rn_zero M
  have rn_one : M.rn 1 = 1 := by rw [← o]; exact rn_of_isFloat64 M (isFloat64_val isFin_float64One)
  -- `1 - (T - 0) / (1/2) = 0` and `(T - 0) / (1/2) - 1 = 0`
  set d1 := M.sub_rn T (G.s_knots i.succ) with hd1
  have D1 : d1.IsFin ∧ d1.val = 1 / 2 :=
    subf _ _ _ Th.1 sf (by rw [Th.2, s1, sub_zero]) (by rw [abs_of_nonneg (by norm_num)]; norm_num) rn_half
  have one_size : |(1 : ℝ)| ≤ omegaMax := by
    rw [abs_one]
    refine le_trans ?_ (two_zpow_le_omegaMax (show (0 : ℤ) ≤ 1023 by norm_num))
    norm_num
  set q1 := M.div_rn d1 (G.half_t i) with hq1
  have Q1 : q1.IsFin ∧ q1.val = 1 := by
    have e : d1.val / (G.half_t i).val = 1 := by rw [D1.2, hv]; norm_num
    have h := divf d1 (G.half_t i) D1.1 hf (by rw [hv]; norm_num) (by rw [e]; exact one_size)
    exact ⟨h.1, by rw [hq1, h.2, e, rn_one]⟩
  set xi := M.sub_rn float64One q1 with hxi
  have XI : xi.IsFin ∧ xi.val = 0 :=
    subf _ _ _ isFin_float64One Q1.1 (by rw [o, Q1.2, sub_self]) (by rw [abs_zero]; norm_num) rn_zero'
  set H := G.half_t i with hH
  set d2 := M.sub_rn H (G.x_knots j.castSucc) with hd2
  have D2 : d2.IsFin ∧ d2.val = 1 / 2 :=
    subf _ _ _ hf xf (by rw [hv, x0, sub_zero]) (by rw [abs_of_nonneg (by norm_num)]; norm_num) rn_half
  set q2 := M.div_rn d2 (G.half_x j) with hq2
  have Q2 : q2.IsFin ∧ q2.val = 1 := by
    have hfx : (G.half_x j).IsFin := hh ▸ hf
    have hvx : (G.half_x j).val = 1 / 2 := hh ▸ hv
    have e : d2.val / (G.half_x j).val = 1 := by rw [D2.2, hvx]; norm_num
    have h := divf d2 (G.half_x j) D2.1 hfx (by rw [hvx]; norm_num) (by rw [e]; exact one_size)
    exact ⟨h.1, by rw [hq2, h.2, e, rn_one]⟩
  set eta := M.sub_rn q2 float64One with heta
  have ETA : eta.IsFin ∧ eta.val = 0 :=
    subf _ _ _ Q2.1 isFin_float64One (by rw [o, Q2.2, sub_self]) (by rw [abs_zero]; norm_num) rn_zero'
  have hxe : (fun _ : Fin 1 => (xi, eta)) ∈ local_coordinates M G i j (fun _ => R) (fun _ => H) := by
    rw [local_coordinates_def]
    refine Prog.mem_each.2 fun p => ?_
    dsimp only
    rw [if_neg (by rw [t1]; norm_num)]
    refine Prog.mem_bind.2 ⟨xi, Prog.mem_bind.2 ⟨T, Or.inr rfl, Prog.mem_bind.2 ⟨q1, Or.inr rfl, ?_⟩⟩,
      Prog.mem_bind.2 ⟨q2, Or.inr rfl, ?_⟩⟩
    · rw [Prog.mem_pure]
    · rw [Prog.mem_pure]
  -- `one_plus` is at least 1/2
  have op : 1 / 2 < (one_plus M (1 / 10 ^ 7)).val := by
    have l := lit_dec M (x := 1 / 10 ^ 7) (ten_pow_ge (by norm_num)) (by norm_num)
    have hu1 : u ≤ 1 / 10 ^ 15 := u_le
    have l0 : 0 ≤ (lit M (1 / 10 ^ 7)).val :=
      le_trans (mul_nonneg one_sub_u_nonneg (by norm_num)) l.2.1
    have l1 : (lit M (1 / 10 ^ 7)).val ≤ 1 := by
      refine l.2.2.trans ?_
      have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 2 by linarith) (show (0 : ℝ) ≤ 1 / 10 ^ 7 by norm_num)
      linarith
    have a := holds.fields.add_ok M isFin_float64One l.1 (by
      rw [o, abs_of_nonneg (by linarith)]
      refine le_trans (show 1 + (lit M (1 / 10 ^ 7)).val ≤ (2 : ℝ) ^ (1 : ℤ) by norm_num; linarith)
        (zpow_le_zpow_right₀ one_le_two (by norm_num)))
    unfold one_plus
    rw [add_rn_val M a.1, o]
    have mono : M.rn 1 ≤ M.rn (1 + (lit M (1 / 10 ^ 7)).val) := (NSOrbit.rnd_01 M).1.1 (by linarith)
    rw [rn_one] at mono
    linarith
  have test : ∀ p : Fin 1, xi.IsFin ∧ |xi.val| < (one_plus M (1 / 10 ^ 7)).val ∧
      eta.IsFin ∧ |eta.val| < (one_plus M (1 / 10 ^ 7)).val := fun _ =>
    ⟨XI.1, by rw [XI.2, abs_zero]; linarith, ETA.1, by rw [ETA.2, abs_zero]; linarith⟩
  have rc20 := nat 10 (by norm_num)
  obtain ⟨s, lt, ls, ld, lq, expo, spread, hs, hlt, hls, hld, hlq, hexpo, hspread, fin⟩ :=
    amplitudes.exists_result M G i j (nt := 1) (nx := 1) (lit M ((10 : ℕ) : ℝ)) (fun _ _ _ => float64Zero)
      (fun (_ : Fin 1) (_ : Fin 1) => Float64Val.posInf) (fun _ _ _ _ => (float64Zero, float64Zero))
      (fun _ : Fin 1 => R) (fun _ => H) (fun _ => float64One) (by norm_num) hxe test
  have rc10 : (lit M ((10 : ℕ) : ℝ)).val = 10 := by simpa using rc20.2
  have pass : ∀ (p a c : Fin 1),
      (¬Float64Val.lt (expo p a c) (lit M (-230)) → Float64Val.le (spread p a c) (lit M 2000)) ∧
        Float64Val.le (expo p a c) (lit M 230) := by
    intro p a c
    have Rlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ R.val := by
      rw [L10]; exact (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)).trans (by norm_num)
    have Rhi : R.val ≤ 2 ^ (1000 : ℤ) := by
      rw [L10]
      exact le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (4 : ℤ) ≤ 1000))
    have Lg := amp_logs M F (rc := lit M ((10 : ℕ) : ℝ)) (R := R) (Q := float64One) (r := 10) rc20.1 rc10.ge
      (rc10.le.trans (by norm_num)) Lf Rlo Rhi (by
        rw [L10, sub_self, abs_zero]; exact mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (by norm_num))
      isFin_float64One (by rw [o]; norm_num) (hs p) (hlt p) (hls p) (hld p) (hlq p)
    obtain ⟨_, Lfin, _, _⟩ := Lg
    have zero : ∀ (a b : Fin 4 → Float64Val) (z' : Float64Val), Checked true a b z' →
        (∀ m, (a m).IsFin) → (∀ m, (b m).IsFin ∧ (b m).val = 0) → z'.IsFin ∧ |z'.val| ≤ 1 := by
      intro a b z' h af bz
      have r := matmul_small M (by norm_num : 4 ≤ 2500) h (B := 0) le_rfl (zpow_nonneg zero_le_two _)
        (fun m => ⟨af m, (bz m).1, by rw [(bz m).2, mul_zero, abs_zero]⟩)
      refine ⟨r.1, r.2.trans ?_⟩
      have h1 : etaMin ≤ u / 10 ^ 40 := eta_le_u
      have h2 : u ≤ 1 := u_lt_one.le
      linarith
    have E := zero _ _ _ (hexpo p a c) Lfin (fun _ => ⟨isFin_float64Zero, z⟩)
    have absf : ∀ y : Float64Val, y.IsFin → (absF y).IsFin := by
      intro y yf
      unfold absF
      split_ifs
      · exact isFin_neg_iff.2 yf
      · exact yf
    have az : (absF float64Zero).IsFin ∧ (absF float64Zero).val = 0 := by
      unfold absF
      split_ifs with h
      · exact ⟨isFin_neg_iff.2 isFin_float64Zero, by rw [val_neg, z, neg_zero]⟩
      · exact ⟨isFin_float64Zero, z⟩
    have S := zero _ _ _ (hspread p a c) (fun m => absf _ (Lfin m)) (fun _ => az)
    have k2000 := nat 2000 le_rfl
    have k230 := nat 230 (by norm_num)
    have le_of : ∀ (y : Float64Val) (k : ℕ), y.IsFin → |y.val| ≤ 1 → (lit M (k : ℝ)).IsFin →
        (lit M (k : ℝ)).val = k → 1 ≤ k → Float64Val.le y (lit M (k : ℝ)) := by
      intro y k yf yb kf kv k1
      have h : y.val ≤ (lit M (k : ℝ)).val := by
        rw [kv]; exact (abs_le.1 yb).2.trans (by exact_mod_cast k1)
      cases y with
      | finite a ha =>
        cases hk : lit M (k : ℝ) with
        | finite b hb => rw [hk] at h; exact h
        | posInf => trivial
        | negInf => rw [hk] at kf; exact kf.elim
        | nan => rw [hk] at kf; exact kf.elim
      | posInf => exact yf.elim
      | negInf => exact yf.elim
      | nan => exact yf.elim
    refine ⟨fun _ => ?_, ?_⟩
    · have h := le_of _ 2000 S.1 S.2 k2000.1 k2000.2 (by norm_num)
      simpa using h
    · have h := le_of _ 230 E.1 E.2 k230.1 k230.2 (by norm_num)
      simpa using h
  obtain ⟨out, hout⟩ := fin pass
  have rt : G.rho_t i ≤ 201 * 10 ^ 4 := by
    unfold Mesh.rho_t Mesh.Ht
    rw [t0, t1, if_neg (by norm_num)]; norm_num
  have rx : G.rho_x j ≤ 72 * 10 ^ 6 := by
    unfold Mesh.rho_x Mesh.Hx
    rw [x0, x1]; norm_num
  exact ⟨G, i, j, _, _, _, _, out, F, rt, rx, rc20.1, rc10.ge, rc10.le.trans (by norm_num), hout⟩

/-! #### The assumptions of the other contracts can all hold -/

/-- `StatePolynomials.__init__` has a result where the test of lines 87-89 and the four end values pass. -/
theorem StatePolynomials.__init__.exists_result (M : ArithModel) (L0 : Float64Val) {nt nx : ℕ}
    (tk : Fin (nt + 1) → Float64Val) (xk : Fin (nx + 1) → Float64Val)
    (test : (tk 0).IsFin ∧ (tk 0).val = 0 ∧ (tk (Fin.last nt)).IsFin ∧ (tk (Fin.last nt)).val = 1 ∧
      (xk 0).IsFin ∧ (xk 0).val = 0 ∧ (xk (Fin.last nx)).IsFin ∧ (xk (Fin.last nx)).val = 1 ∧
      (∀ i, float64Zero.lt (half_t_of M tk i)) ∧
      ∀ j : Fin nx, float64Zero.lt (half_diff M (xk j.succ) (xk j.castSucc))) :
    ∃ out, out ∈ StatePolynomials.__init__ M L0 tk xk := by
  rw [StatePolynomials.__init___def]
  exact bind_of (a := ()) (Prog.mem_require.2 test) (Prog.exists_pure _)

/-- One cell in `t` and in `x`, `L0 = 10`. -/
example (M : ArithModel) : ∃ (L0 : Float64Val) (tk xk : Fin (1 + 1) → Float64Val)
    (out : Mesh × (Fin (1 + 1) → Float64Val)), L0.IsFin ∧ 10 ≤ L0.val ∧ L0.val ≤ 100 ∧
      (∀ i : Fin 1, 1 / 10 ^ 12 ≤ (tk i.succ).val - (tk i.castSucc).val) ∧
      (∀ j : Fin 1, 1 / 10 ^ 12 ≤ (xk j.succ).val - (xk j.castSucc).val) ∧
      out ∈ StatePolynomials.__init__ M L0 tk xk := by
  have ten : (lit M 10).IsFin ∧ (lit M 10).val = 10 := by
    simpa using holds.fields.lit_nat M (k := 10) (by norm_num)
  have z : float64Zero.val = 0 := rfl
  have o : float64One.val = 1 := rfl
  have rn1 : M.rn 1 = 1 := by rw [← o]; exact rn_of_isFloat64 M (isFloat64_val isFin_float64One)
  have small : ∀ v : ℝ, |v| ≤ 2 → |v| ≤ 2 ^ (1000 : ℤ) := fun v h =>
    h.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num : (1 : ℤ) ≤ 1000)))
  have d : (M.sub_rn float64One float64Zero).IsFin ∧ (M.sub_rn float64One float64Zero).val = 1 := by
    have h := holds.fields.sub_ok M isFin_float64One isFin_float64Zero (by
      rw [o, z, sub_zero]; exact small 1 (by norm_num))
    exact ⟨h.1, by rw [sub_rn_val M h.1, o, z, sub_zero, rn1]⟩
  have half : float64Zero.lt (half_diff M float64One float64Zero) := by
    have h2 : float64Two.val = 2 := val_float64Two
    have size : |(M.sub_rn float64One float64Zero).val / float64Two.val| ≤ omegaMax := by
      rw [d.2, h2, abs_of_nonneg (by norm_num)]
      refine le_trans ?_ (two_zpow_le_omegaMax (show (0 : ℤ) ≤ 1023 by norm_num))
      norm_num
    have b0 : float64Two.val ≠ 0 := by rw [h2]; norm_num
    have f : (half_diff M float64One float64Zero).IsFin := by
      unfold half_diff
      rw [div_rn_finite M d.1 isFin_float64Two b0]
      exact (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M size)
    have v : (half_diff M float64One float64Zero).val = M.rn (1 / 2) := by
      unfold half_diff at f ⊢
      rw [div_rn_val M d.1 isFin_float64Two f, d.2, h2]
    have pos : 0 < (half_diff M float64One float64Zero).val := by
      rw [v]
      have h := rn_ge_of_normal M (x := 1 / 2) (show (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 by
        have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
        exact this.trans (by norm_num))
      have : (0 : ℝ) < (1 - u) * (1 / 2) := by
        have : u ≤ 1 / 10 ^ 15 := u_le
        have : 0 < 1 - u := by linarith
        positivity
      linarith
    revert f pos
    generalize half_diff M float64One float64Zero = w
    intro f pos
    cases w with
    | finite a ha => exact pos
    | posInf => exact f.elim
    | negInf => exact f.elim
    | nan => exact f.elim
  set k : Fin (1 + 1) → Float64Val := ![float64Zero, float64One] with hk
  have k0 : k 0 = float64Zero := rfl
  have k1 : k (Fin.last 1) = float64One := rfl
  have kc : ∀ i : Fin 1, k i.castSucc = float64Zero := fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  have ks : ∀ i : Fin 1, k i.succ = float64One := fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  have notup : ∀ i : Fin 1, ¬Float64Val.le (lit M (1 / 2)) (k i.castSucc) := by
    intro i h
    rw [kc] at h
    have l := lit_dec M (x := 1 / 2) (by
      have : (2 : ℝ) ^ (900 : ℕ) = 2 * 2 ^ 899 := by rw [← pow_succ']
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
      have : (1 : ℝ) ≤ 2 ^ 899 := one_le_pow₀ one_le_two
      generalize (2 : ℝ) ^ 899 = Y at this ⊢
      linarith) (by norm_num)
    have pos : 0 < (lit M (1 / 2)).val := by
      have : u ≤ 1 / 10 ^ 15 := u_le
      have : 0 < 1 - u := by linarith
      exact lt_of_lt_of_le (by positivity) l.2.1
    revert h pos
    have lf := l.1
    revert lf
    generalize lit M (1 / 2) = w
    intro lf h pos
    cases w with
    | finite a ha => exact absurd pos (not_lt.2 h)
    | posInf => exact lf.elim
    | negInf => exact lf.elim
    | nan => exact lf.elim
  have htof : ∀ i : Fin 1, half_t_of M k i = half_diff M float64One float64Zero := by
    intro i
    unfold half_t_of
    rw [if_neg (notup i), kc, ks]
  obtain ⟨out, h⟩ := StatePolynomials.__init__.exists_result M (lit M 10) (nt := 1) (nx := 1) k k
    ⟨by rw [k0]; exact isFin_float64Zero, by rw [k0]; exact z, by rw [k1]; exact isFin_float64One,
      by rw [k1]; exact o, by rw [k0]; exact isFin_float64Zero, by rw [k0]; exact z,
      by rw [k1]; exact isFin_float64One, by rw [k1]; exact o, fun i => by rw [htof]; exact half,
      fun j => by rw [kc, ks]; exact half⟩
  have w : ∀ i : Fin 1, 1 / 10 ^ 12 ≤ (k i.succ).val - (k i.castSucc).val := fun i => by
    rw [kc, ks, o, z, sub_zero]
    norm_num
  exact ⟨lit M 10, k, k, out, ten.1, ten.2.ge, ten.2.le.trans (by norm_num), w, w, h⟩

/-- `chebyshev_values` at 0. -/
example : ∃ (x : Fin 1 → Float64Val) (n : ℕ), n ≤ 101 ∧ (x 0).IsFin ∧ |(x 0).val| ≤ 1 + 11 / 10 ^ 8 ∧
    Nonempty (Fin n) :=
  ⟨fun _ => float64Zero, 1, by norm_num, isFin_float64Zero, by
    rw [show float64Zero.val = 0 from rfl, abs_zero]; positivity, ⟨0⟩⟩

/-- `radial_phase` with `beta = 1`, `rc = 10` at `r = 0`. -/
example (M : ArithModel) : ∃ (beta rc : Float64Val) (r' out : Fin 1 → Float64Val) (r : ℝ), beta.IsFin ∧
    0 < beta.val ∧ beta.val ≤ 40 ∧ rc.IsFin ∧ 10 ≤ rc.val ∧ rc.val ≤ 200 ∧ out ∈ radial_phase M beta rc r' ∧
    (r' 0).IsFin ∧ 0 ≤ r ∧ r ≤ 10 ^ 7 ∧ |(r' 0).val - r| ≤ 24 * u * r := by
  have ten : (lit M 10).IsFin ∧ (lit M 10).val = 10 := by
    simpa using holds.fields.lit_nat M (k := 10) (by norm_num)
  obtain ⟨out, h⟩ := radial_phase.exists_result M float64One (lit M 10) (fun _ : Fin 1 => float64Zero)
  have o : float64One.val = 1 := rfl
  have z : float64Zero.val = 0 := rfl
  exact ⟨float64One, lit M 10, _, out, 0, isFin_float64One, by rw [o]; norm_num, by rw [o]; norm_num, ten.1,
    ten.2.ge, ten.2.le.trans (by norm_num), h, isFin_float64Zero, le_rfl, by positivity, by
    rw [z, sub_zero, abs_zero, mul_zero]⟩

/-- `_frobenius_along` on one entry 1. -/
example (M : ArithModel) : ∃ (v : Fin 1 → Float64Val) (f : Float64Val), (1 : ℕ) ≤ 9 ∧
    (∀ i, v i ≠ .negInf ∧ ((v i).IsFin → 1 / 10 ^ 150 ≤ (v i).val)) ∧ f ∈ _frobenius_along M v := by
  obtain ⟨f, h⟩ := _frobenius_along.exists_result M (fun _ : Fin 1 => float64One)
  refine ⟨_, f, by norm_num, fun _ => ⟨?_, fun _ => ?_⟩, h⟩
  · intro c
    have := isFin_float64One
    rw [c] at this
    exact this
  · rw [show float64One.val = 1 from rfl, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)

/-- `_truncation`: all majorants 0, `tol = +∞`, `rho_e = 2`. -/
example (M : ArithModel) : ∃ (maj : Fin 2 → Fin 6 → Unit → Fin 1 → Fin 4 → Float64Val)
    (w : Fin 2 → Fin 1 → Float64Val) (tol : Fin 2 → Fin 4 → Float64Val) (rho_e log_rho : Fin 6 → Float64Val)
    (out : Fin 2 → Unit → Float64Val × (Fin 1 → Fin 4 → Float64Val)),
    (∀ g h, (w g h).IsFin ∧ 0 ≤ (w g h).val) ∧ (∀ v k p h q, NonNegOrInf (maj v k p h q)) ∧
    (∀ k, (rho_e k).IsFin ∧ 3 / 2 ≤ (rho_e k).val ∧ (rho_e k).val ≤ 15) ∧
    (∀ k, (log_rho k).IsFin ∧ |(log_rho k).val - Real.log (rho_e k).val| ≤ 4 * u * Real.log (rho_e k).val) ∧
    (∀ g q, tol g q ≠ .negInf ∧ ((tol g q).IsFin → 1 / 10 ^ 10 ≤ (tol g q).val)) ∧
    out ∈ _truncation M maj w tol rho_e log_rho := by
  have two : (lit M 2).IsFin ∧ (lit M 2).val = 2 := by
    simpa using holds.fields.lit_nat M (k := 2) (by norm_num)
  have z : float64Zero.val = 0 := rfl
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have l21 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have l2h : 1 / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have L : (lit M (Real.log 2)).IsFin ∧ |(lit M (Real.log 2)).val - Real.log 2| ≤ 4 * u * Real.log 2 := by
    have h := lit_val M (x := Real.log 2) (by
      rw [abs_of_pos l2]
      refine l21.trans (le_trans ?_ (two_zpow_le_omegaMax (show (0 : ℤ) ≤ 1023 by norm_num)))
      norm_num)
    have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.log 2 := by
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact this.trans (le_trans (by norm_num) l2h)
    have lo := rn_ge_of_normal M n
    have hi := rn_le_of_normal M n
    refine ⟨h.1, ?_⟩
    rw [h.2, abs_le]
    have : 0 ≤ u * Real.log 2 := mul_nonneg u_nonneg l2.le
    constructor <;> linarith
  have zz : NonNegOrInf float64Zero := nonNegOrInf_of_fin isFin_float64Zero z.ge
  obtain ⟨out, h⟩ := _truncation.exists_result M (π := Unit) (H := 1) (fun _ _ _ _ _ => float64Zero)
    (fun _ _ => float64Zero) (fun _ _ => Float64Val.posInf) (fun _ => lit M 2) (fun _ => lit M (Real.log 2))
  refine ⟨_, _, _, _, _, out, fun _ _ => ⟨isFin_float64Zero, z.ge⟩, fun _ _ _ _ _ => zz,
    fun _ => ⟨two.1, by rw [two.2]; norm_num, by rw [two.2]; norm_num⟩, fun _ => ⟨L.1, by rw [two.2]; exact L.2⟩,
    fun _ _ => ⟨by simp, fun h => (h : False).elim⟩, h⟩

end models.cell_models

#print axioms models.cell_models.local_coordinates.contract
#print axioms models.cell_models.orthonormal_legendre.contract
#print axioms models.cell_models.StatePolynomials._prepare.contract
#print axioms models.cell_models._model_values.contract
#print axioms models.cell_models._model_rounding.contract
#print axioms models.cell_models._model_rounding.contract_any
#print axioms models.cell_models._model_rounding.contract_sum
#print axioms models.cell_models.chebyshev_values.contract
#print axioms models.cell_models.StatePolynomials.__init__.contract
#print axioms models.cell_models.radial_phase.contract
#print axioms models.cell_models._frobenius_along.contract
#print axioms models.cell_models.quantities.contract
#print axioms models.cell_models._truncation.contract
#print axioms models.cell_models.amplitudes.contract
