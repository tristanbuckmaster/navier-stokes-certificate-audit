import Audit.Common.Lengths.PartCInverse
import Audit.Common.Lengths.TorusData

/-!
# Part C: a cell and a key that satisfy all hypotheses

Theorem `Common.Lengths.PartC.witness : WitnessStatement`.

The cell is `[0, 1/4]` in `t` and `[0, 1]` in `x` with the one-point rule of Gauss, so the node is `(1/8, 1/2)`.
`L₀ = 14` gives `R = 2`; `r_c = 10`, `β = 1`. The key is `m = 3`, `j₁ = j₂ = 0`, with one scalar and zero
coefficients. The balls of the node are `v` rounded, with radius `v/1000` rounded.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables orbit.cell_grid
open Polynomial Set

namespace Common.Lengths.PartC

/-! ### A grid with a cell `[0, 1/4]` -/

private noncomputable def meshes : Meshes where
  common_t := {0, 1 / 4, 1}
  common_x := {0, 1}
  fields_t := {0, 1 / 4, 1}
  fields_x := {0, 1}
  knots := {0, 1 / 4, 1}
  grid_t := {0, 1 / 4, 1}
  cls := fun _ b => if b = 1 then 1 else 0

private lemma meshes_tested : Tested meshes := by
  have union : meshes.fields_t ∪ meshes.knots = {0, 1 / 4, 1} := Finset.union_self _
  refine ⟨?_, ?_, ?_, ?_, ?_, Finset.Subset.refl _, Finset.Subset.refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun a b _ e => if_pos e⟩
  all_goals try rw [union]
  all_goals simp only [meshes, Finset.mem_insert, Finset.mem_singleton]
  · rintro t (rfl | rfl | rfl) <;> norm_num
  · rintro t (rfl | rfl | rfl) <;> norm_num
  · rintro t (rfl | rfl) <;> norm_num
  · rintro t (rfl | rfl | rfl) <;> norm_num
  · rintro t (rfl | rfl) <;> norm_num
  · simp
  · simp
  · rintro t (rfl | rfl | rfl) <;> norm_num
  · refine ⟨1 / 4, by simp, by norm_num, ?_⟩
    rintro t (rfl | rfl | rfl) <;> norm_num
  · rintro t (rfl | rfl | rfl) h
    · exact ⟨0, by simp, by norm_num, le_rfl⟩
    · exact ⟨1 / 4, by simp, by norm_num, le_rfl⟩
    · exact absurd rfl h
  · intro t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl) <;> simp
  · rintro t (rfl | rfl | rfl) <;> norm_num
  · rintro t (rfl | rfl | rfl) h
    · exact ⟨0, by simp, by norm_num, le_rfl⟩
    · exact ⟨1 / 4, by simp, by norm_num, le_rfl⟩
    · exact absurd rfl h
  · rintro t (rfl | rfl | rfl) h
    · exact absurd rfl h
    · exact Or.inl ⟨1 / 4, by simp, by norm_num, le_rfl⟩
    · exact Or.inl ⟨1, by simp, by norm_num, le_rfl⟩
  · rintro l r ⟨lm, rm, lr, none⟩ r1
    simp only [Finset.mem_insert, Finset.mem_singleton] at lm rm
    have h0 : l = 0 ∧ r = 1 / 4 := by
      rcases rm with rfl | rfl | rfl
      · rcases lm with rfl | rfl | rfl <;> norm_num at lr
      · rcases lm with rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · norm_num at lr
        · norm_num at lr
      · exact absurd rfl r1
    obtain ⟨rfl, rfl⟩ := h0
    refine ⟨1, le_rfl, fun i => if i = 0 then 0 else 1 / 4, rfl, rfl, ?_, ?_, ?_⟩
    · intro i hi
      interval_cases i <;> simp
    · have e : ((1 : ℝ) - 0) / (1 - 1 / 4) = 4 / 3 := by norm_num
      rw [e]
      have : Real.log (4 / 3) ≤ Real.log 1.5 := Real.log_le_log (by norm_num) (by norm_num)
      have l0 : 0 ≤ Real.log 1.5 := Real.log_nonneg (by norm_num)
      push_cast
      linarith
    · intro i i0 i1
      omega

private lemma meshes_cell_t : IsCell meshes.grid_t 0 (1 / 4) := by
  refine ⟨by simp [meshes], by simp [meshes], by norm_num, fun t ht => ?_⟩
  simp only [meshes, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> norm_num

private lemma meshes_cell_x : IsCell meshes.fields_x 0 1 := by
  refine ⟨by simp [meshes], by simp [meshes], by norm_num, fun t ht => ?_⟩
  simp only [meshes, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;> norm_num

private noncomputable def theCell : Cell where
  m := meshes
  tested := meshes_tested
  a := 0
  b := 1 / 4
  c := 0
  d := 1
  cell_t := meshes_cell_t
  inner := by
    change (if (1 / 4 : ℝ) = 1 then 1 else 0) = 0
    rw [if_neg (by norm_num)]
  cell_x := meshes_cell_x
  Nt := 1
  Nx := 1
  yt := fun _ => 1 / 2
  ct := fun _ => 1
  yx := fun _ => 1 / 2
  cx := fun _ => 1
  gauss_t := gaussRule01_one
  gauss_x := gaussRule01_one
  Nt_le := by norm_num
  Nx_le := by norm_num
  L0 := 14
  rc := 10
  β := 1
  L0_lo := by norm_num
  L0_hi := by norm_num
  rc_lo := by norm_num
  rc_hi := by norm_num
  β_lo := by norm_num
  β_hi := by norm_num

/-! ### The tables -/

private lemma float_of_int {x : ℝ} (n : ℤ) (hn : |n| ≤ 2 ^ 21) (h : x = (n : ℝ) * (2 : ℝ) ^ (-20 : ℤ)) :
    IsFloat64 x := by
  refine ⟨h ▸ isFloat64Unbounded_dyadic (le_trans hn (by norm_num)) (by norm_num), ?_⟩
  rw [h, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (-20 : ℤ) by positivity)]
  have h1 : |(n : ℝ)| ≤ 2 ^ 21 := by exact_mod_cast hn
  refine le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) ?_
  exact le_trans (by norm_num) ten_pow_100_le_omegaMax

private lemma rows_float {e1 : ℕ} (lo : 1 ≤ e1) (hi : e1 ≤ 3) (o : Fin 7) :
    IsFloat64 ((tRows ((1 - X : ℝ[X]) ^ e1) o).eval (1 / 8)) := by
  have key : ∃ n : ℤ, |n| ≤ 2 ^ 21 ∧ (tRows ((1 - X : ℝ[X]) ^ e1) o).eval (1 / 8) = (n : ℝ) * (2 : ℝ) ^ (-20 : ℤ) := by
    have m : e1 = 1 ∨ e1 = 2 ∨ e1 = 3 := by omega
    rcases m with rfl | rfl | rfl
    · refine ⟨![917504, -114688, -86016, -39424, 401408, -100352, 860160] o, ?_, ?_⟩
      · fin_cases o <;> norm_num
      · fin_cases o <;> simp [tRows, Dt, derivative_mul, derivative_sub] <;> norm_num
    · refine ⟨![802816, -200704, -125440, -12544, 301056, -163072, 702464] o, ?_, ?_⟩
      · fin_cases o <;> norm_num
      · fin_cases o <;> simp [tRows, Dt, derivative_mul, derivative_pow, derivative_sub] <;> norm_num
    · refine ⟨![702464, -263424, -131712, 49392, 219520, -197568, 570752] o, ?_, ?_⟩
      · fin_cases o <;> norm_num
      · fin_cases o <;> simp [tRows, Dt, derivative_mul, derivative_pow, derivative_sub] <;> norm_num
  obtain ⟨n, hn, e⟩ := key
  exact float_of_int n hn e

private lemma onCell_one' : onCell 0 1 (1 : ℝ[X]) = 1 := by rw [onCell, one_comp]

private lemma ttable_exists (M : ArithModel) {e1 : ℕ} (lo : 1 ≤ e1) (hi : e1 ≤ 3) :
    ∃ B : BandTable 7 1 1, TTable M 0 (1 / 4) e1 (fun _ : Fin 1 => (1 / 8 : ℝ)) B := by
  have dbl : ∀ e : Fin 7 × Fin 1 × Fin 1,
      IsFloat64 (tTable 0 1 (fun _ => 1) 0 e1 (fun _ : Fin 1 => (1 / 8 : ℝ)) e) := by
    rintro ⟨o, j, i⟩
    change IsFloat64 ((tRows (X ^ 0 * (1 - X) ^ e1 * onCell 0 1 (1 : ℝ[X])) o).eval (1 / 8))
    rw [onCell_one', pow_zero, one_mul, mul_one]
    exact rows_float lo hi o
  obtain ⟨q, st, fin⟩ := exact_stored M _ dbl
  obtain ⟨B, hB⟩ := CellGrid.table.exists_result M (n_orders := 7) (F := 1) (n := 1) (by norm_num) (by norm_num)
    (by norm_num) (fun o j i => (q (o, j, i)).hi) (fun o j i => (q (o, j, i)).lo) (fun o j i => (q (o, j, i)).rad)
  have etaf : B.eta.IsFin := by
    have h := hB
    rw [CellGrid.table_def] at h
    obtain ⟨eta, heta, he⟩ := Prog.mem_bind.1 h
    rw [Prog.mem_pure] at he
    rw [he]
    exact eta_fin M _ _ (fun e => (fin _).1) (fun e => (fin _).2.1) (fun e => (fin _).2.2.1)
      (fun e => (fin _).2.2.2) heta
  exact ⟨B, 0, 1, fun _ => 1, 0, q, Or.inl ⟨rfl, rfl⟩, le_rfl, by norm_num, le_rfl, by norm_num, le_rfl,
    by norm_num, by norm_num, st, hB, etaf⟩

private lemma xtable_exists (M : ArithModel) : ∃ B : BandTable 4 1 1, XTable M B := by
  have dbl : ∀ e : Fin 4 × Fin 1 × Fin 1,
      IsFloat64 (xTable 0 1 (fun _ => 1) 0 0 (fun _ : Fin 1 => (1 / 2 : ℝ)) e) := by
    rintro ⟨o, j, i⟩
    change IsFloat64 ((derivative^[o.val] (X ^ 0 * (1 - X ^ 2) ^ 0 * onCell 0 1 (1 : ℝ[X]))).eval (1 / 2))
    rw [onCell_one', pow_zero, pow_zero, one_mul, one_mul]
    rcases Nat.eq_zero_or_pos o.val with h | h
    · rw [h, Function.iterate_zero_apply, eval_one]
      exact float_of_int (2 ^ 20) (by norm_num) (by norm_num)
    · rw [iterate_derivative_eq_zero (p := (1 : ℝ[X])) (by rw [natDegree_one]; exact h), eval_zero]
      exact float_of_int 0 (by norm_num) (by norm_num)
  obtain ⟨q, st, fin⟩ := exact_stored M _ dbl
  obtain ⟨B, hB⟩ := CellGrid.table.exists_result M (n_orders := 4) (F := 1) (n := 1) (by norm_num) (by norm_num)
    (by norm_num) (fun o j i => (q (o, j, i)).hi) (fun o j i => (q (o, j, i)).lo) (fun o j i => (q (o, j, i)).rad)
  have etaf : B.eta.IsFin := by
    have h := hB
    rw [CellGrid.table_def] at h
    obtain ⟨eta, heta, he⟩ := Prog.mem_bind.1 h
    rw [Prog.mem_pure] at he
    rw [he]
    exact eta_fin M _ _ (fun e => (fin _).1) (fun e => (fin _).2.1) (fun e => (fin _).2.2.1)
      (fun e => (fin _).2.2.2) heta
  exact ⟨B, 0, 1, fun _ => 1, 0, 0, fun _ => 1 / 2, q, Or.inl ⟨rfl, rfl⟩, le_rfl, by norm_num, le_rfl,
    by norm_num, by norm_num, by norm_num, fun _ => by constructor <;> norm_num, st, hB, etaf⟩

/-! ### The statement -/

theorem witness : WitnessStatement := by
  intro M
  refine ⟨theCell, (0 : Fin 1), (0 : Fin 1), fun e he => ?_⟩
  have et : theCell.t = fun _ => 1 / 8 := by
    funext i
    change (0 : ℝ) + (1 / 4 - 0) * (1 / 2) = 1 / 8
    norm_num
  have ex : theCell.x (0 : Fin 1) = 1 / 2 := by
    change (0 : ℝ) + (1 - 0) * (1 / 2) = 1 / 2
    norm_num
  have eR : theCell.R (0 : Fin 1) = 2 := by
    unfold Cell.R
    rw [et]
    change (14 : ℝ) * (1 / 8) / (1 - 1 / 8) = 2
    norm_num
  have ecc : theCell.cc (0 : Fin 1) = 1 / 26 := by
    unfold Cell.cc
    rw [eR]
    change (2 : ℝ) ^ 2 / (2 ^ 2 + 10 ^ 2) = 1 / 26
    norm_num
  have eee : theCell.ee (0 : Fin 1) = 25 / 26 := by
    unfold Cell.ee
    rw [eR]
    change (10 : ℝ) ^ 2 / (2 ^ 2 + 10 ^ 2) = 25 / 26
    norm_num
  have eβ : theCell.β = 1 := rfl
  set n : NodeBalls :=
    { q := nodeBall M (3 / 4), x := nodeBall M (1 / 2), r := nodeBall M 2, K := nodeBall M (1 / 26), K1 := nodeBall M (2 * 1 * (1 / 26) * (25 / 26)),
      K2 := nodeBall M (4 * 1 * (25 / 26 - 1 / 26) * (1 / 26) * (25 / 26)), Z0 := nodeBall M (25 / 26), ki := nodeBall M 1 } with hn
  have node : NodeData M theCell (0 : Fin 1) (0 : Fin 1) 0 0 3 n := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ex, show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 by norm_num]
      exact narrow_nodeBall M (by norm_num) (by norm_num)
    · rw [ex]; exact narrow_nodeBall M (by norm_num) (by norm_num)
    · rw [eR]; exact narrow_nodeBall M (by norm_num) (by norm_num)
    · rw [eβ, ecc, one_mul]; exact narrow_nodeBall M (by norm_num) (by norm_num)
    · rw [eβ, ecc, eee]; exact narrow_nodeBall M (by norm_num) (by norm_num)
    · rw [eβ, ecc, eee]; exact narrow_nodeBall M (by norm_num) (by norm_num)
    · rw [eβ, eee, one_mul]; exact narrow_nodeBall M (by norm_num) (by norm_num)
    · intro h; exact absurd (add_zero (0 : ℤ)) h
    · exact inv_fin M (by norm_num) (by norm_num)
    · exact inv_fin M (by norm_num) (by norm_num)
  obtain ⟨Bt, tt⟩ := ttable_exists M (e1 := 1 + e) (by omega) (by omega)
  obtain ⟨Bx, xt⟩ := xtable_exists M
  set s : Scalar 1 1 := ⟨.swirl, 1, 1, 1 + e, Bt, Bx, fun _ _ => 0, fun _ _ => 0⟩ with hs
  have sd : ScalarData M theCell e s := by
    refine ⟨Nat.one_pos, Nat.one_pos, ?_, xt, Or.inr ⟨le_rfl, fun h => Name.noConfusion h⟩, ?_, fun _ _ => ?_⟩
    · rw [et]; exact tt
    · change 1 + e ≤ 4
      omega
    · change |(0 : ℝ)| ≤ 500000 ∧ |(0 : ℝ)| ≤ 500000
      norm_num
  refine ⟨⟨3, 0, 0, e, n, [s]⟩, ⟨le_rfl, by norm_num, by norm_num, by norm_num, he, node,
    by change 48 * 1 ≤ 32764; norm_num, ?_⟩, rfl, List.cons_ne_nil _ _⟩
  intro s' hs'
  have h : s' = s := List.mem_singleton.1 hs'
  rw [h]
  exact sd

end Common.Lengths.PartC
