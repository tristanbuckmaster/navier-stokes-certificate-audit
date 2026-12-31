import Audit.adjoint.AdjointSharp
import Audit.adjoint.AdjointSharpDiagSum
import Audit.adjoint.AdjointCellRemainderLemmas

/-!
Lemmas for `AdjointSharpProof.lean`: a signed sum on the card, the sequential sum, `analysis_diagonal`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.OutsideFactsV3 Common
open NSOrbit.OutsideFactsV2 (SumTree)

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra arith.fma_products arith.kernels.fma_product

namespace cell_bounds

private lemma tree_signed (M : ArithModel) (T : SumTree) : (T.evalRN M).IsFin →
    (∀ v ∈ T.leafVals, v.IsFin) ∧ 1 ≤ T.leafVals.length ∧
    |(T.evalRN M).val - (T.leafVals.map Float64Val.val).sum| ≤
      ((1 + u) ^ (T.leafVals.length - 1) - 1) * (T.leafVals.map fun v => |v.val|).sum := by
  induction T with
  | leaf v =>
    intro f
    refine ⟨by simpa [SumTree.leafVals, SumTree.evalRN] using f, by simp [SumTree.leafVals], ?_⟩
    simp [SumTree.leafVals, SumTree.evalRN]
  | add t1 t2 ih1 ih2 =>
    intro f
    have hab := add_rn_isFin_args M f
    obtain ⟨f1, l1, e1⟩ := ih1 hab.1
    obtain ⟨f2, l2, e2⟩ := ih2 hab.2
    refine ⟨fun v hv => ?_, by simp [SumTree.leafVals]; omega, ?_⟩
    · rcases List.mem_append.1 (by simpa [SumTree.leafVals] using hv) with h | h
      exacts [f1 v h, f2 v h]
    have u0 := u_nonneg
    simp only [SumTree.leafVals, SumTree.evalRN, List.map_append, List.sum_append, List.length_append]
    set a := (t1.evalRN M) with ha
    set b := (t2.evalRN M) with hb
    set s1 := (t1.leafVals.map Float64Val.val).sum with hs1
    set s2 := (t2.leafVals.map Float64Val.val).sum with hs2
    set A1 := (t1.leafVals.map fun v => |v.val|).sum with hA1
    set A2 := (t2.leafVals.map fun v => |v.val|).sum with hA2
    have sle : ∀ l : List Float64Val, |(l.map Float64Val.val).sum| ≤ (l.map fun v => |v.val|).sum := by
      intro l
      induction l with
      | nil => simp
      | cons y l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
    have A10 : 0 ≤ A1 := (abs_nonneg _).trans (sle _)
    have A20 : 0 ≤ A2 := (abs_nonneg _).trans (sle _)
    set n1 := t1.leafVals.length
    set n2 := t2.leafVals.length
    set P := (1 + u) ^ (n1 + n2 - 2) with hP
    have p1 : (1 + u) ^ (n1 - 1) ≤ P := pow_le_pow_right₀ (by linarith) (by omega)
    have p2 : (1 + u) ^ (n2 - 1) ≤ P := pow_le_pow_right₀ (by linarith) (by omega)
    have e1' : |a.val - s1| ≤ (P - 1) * A1 := e1.trans (mul_le_mul_of_nonneg_right (by linarith) A10)
    have e2' : |b.val - s2| ≤ (P - 1) * A2 := e2.trans (mul_le_mul_of_nonneg_right (by linarith) A20)
    have a1 : |a.val| ≤ P * A1 := by
      have := abs_sub_abs_le_abs_sub a.val s1
      have := sle t1.leafVals
      linarith
    have a2 : |b.val| ≤ P * A2 := by
      have := abs_sub_abs_le_abs_sub b.val s2
      have := sle t2.leafVals
      linarith
    have r := add_rn_rel_err M f
    have r' : |(M.add_rn a b).val - (a.val + b.val)| ≤ u * (P * A1 + P * A2) :=
      r.trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add a1 a2)) u0)
    have e : (1 + u) ^ (n1 + n2 - 1) = (1 + u) * P := by
      rw [hP, ← pow_succ']; congr 1; omega
    rw [e]
    have t : |(M.add_rn a b).val - (s1 + s2)| ≤ |(M.add_rn a b).val - (a.val + b.val)| + |a.val - s1| + |b.val - s2| := by
      have h : (M.add_rn a b).val - (s1 + s2) =
          ((M.add_rn a b).val - (a.val + b.val)) + (a.val - s1) + (b.val - s2) := by ring
      rw [h]; exact abs_add_three _ _ _
    nlinarith

/-- A signed sum on the card. -/
lemma sum_signed (M : ArithModel) {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val} (h : r ∈ Assume.torch.sum M x)
    (f : r.IsFin) : (∀ i, (x i).IsFin) ∧
      |r.val - ∑ i, (x i).val| ≤ ((1 + u) ^ (n - 1) - 1) * ∑ i, |(x i).val| := by
  rcases h with h | ⟨rfl, rfl⟩
  swap
  · exact ⟨fun i => i.elim0, by simp [val_float64Zero]⟩
  obtain ⟨T, hp, rfl⟩ := h
  obtain ⟨hf, -, he⟩ := tree_signed M T f
  have len : T.leafVals.length = n := by rw [hp.length_eq, List.length_ofFn]
  have s : ∀ g : Float64Val → ℝ, (T.leafVals.map g).sum = ∑ i, g (x i) := fun g => by
    rw [(hp.map g).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
  rw [len, s, s] at he
  exact ⟨fun i => hf _ (hp.mem_iff.2 (List.mem_ofFn.2 ⟨i, rfl⟩)), he⟩

/-- The sequential sum from 0 of numbers `>= 0` (or infinite). -/
lemma fold_low (M : ArithModel) (l : List Float64Val) (hl : ∀ y ∈ l, NonNegOrInf y) :
    NonNegOrInf (l.foldl (fun S y => M.add_rn S y) float64Zero) ∧
    ((l.foldl (fun S y => M.add_rn S y) float64Zero).IsFin → (∀ y ∈ l, y.IsFin) ∧
      (1 - u) ^ l.length * (l.map Float64Val.val).sum ≤ (l.foldl (fun S y => M.add_rn S y) float64Zero).val) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨nonNegOrInf_zero, fun _ => ⟨by simp, by simp [val_float64Zero]⟩⟩
  | append_singleton l y ih =>
    obtain ⟨nn, h⟩ := ih fun z hz => hl z (List.mem_append_left _ hz)
    have yn : NonNegOrInf y := hl y (by simp)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set S := l.foldl (fun S y => M.add_rn S y) float64Zero with hS
    refine ⟨nonNegOrInf_add_rn M nn yn, fun f => ?_⟩
    obtain ⟨Sf, yf⟩ := add_rn_isFin_args M f
    obtain ⟨lf, low⟩ := h Sf
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases List.mem_append.1 hz with hz | hz
      exacts [lf z hz, (List.mem_singleton.1 hz) ▸ yf]
    have c0 := one_sub_u_nonneg
    have c1 := one_sub_u_le_one
    have S0 : 0 ≤ S.val := nn.2 Sf
    have y0 : 0 ≤ y.val := yn.2 yf
    have st := one_sub_mul_le_add_rn M f (add_nonneg S0 y0)
    simp only [List.length_append, List.length_singleton, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine le_trans ?_ st
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c0
    rw [mul_add]
    exact add_le_add low (mul_le_of_le_one_left y0 (pow_le_one₀ c0 c1))

/-- The column: `rho_i s_i` added up. -/
lemma tangent_sum_low (M : ArithModel) {T : ℕ} (rho s : Fin T → Float64Val) (hr : ∀ t, NonNegOrInf (rho t))
    (hs : ∀ t, NonNegOrInf (s t)) (f : (cell_bounds.tangent_sum M rho s).IsFin) :
    0 ≤ (cell_bounds.tangent_sum M rho s).val ∧
    (∀ t, (rho t).IsFin ∧ (s t).IsFin ∧ (1 - u) * ((rho t).val * (s t).val) - etaMin ≤ (M.mul_rn (rho t) (s t)).val) ∧
    (1 - u) ^ T * (∑ t, (M.mul_rn (rho t) (s t)).val) - T * etaMin ≤ (cell_bounds.tangent_sum M rho s).val := by
  unfold cell_bounds.tangent_sum at f ⊢
  have h := fold_low M (List.ofFn fun t => M.mul_rn (rho t) (s t)) (fun y hy => by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hy
    exact nonNegOrInf_mul_rn M (hr t) (hs t))
  obtain ⟨lf, low⟩ := h.2 f
  refine ⟨h.1.2 f, fun t => ?_, ?_⟩
  · have pf : (M.mul_rn (rho t) (s t)).IsFin := lf _ (List.mem_ofFn.2 ⟨t, rfl⟩)
    obtain ⟨rf, sf⟩ := mul_rn_isFin_args M pf
    have r0 := (hr t).2 rf
    have s0 := (hs t).2 sf
    refine ⟨rf, sf, ?_⟩
    have v : (M.mul_rn (rho t) (s t)).val = M.rn ((rho t).val * (s t).val) := mul_rn_val M pf
    have l := rn_ge M (mul_nonneg r0 s0)
    rw [← v] at l
    linarith [etaMin_nonneg]
  · rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at low
    have : (0 : ℝ) ≤ T * etaMin := mul_nonneg (Nat.cast_nonneg _) etaMin_nonneg
    simp only [Function.comp_apply] at low
    linarith

lemma gA_bounds {N1 N2 : ℕ} (N14 : N1 ≤ 403) (N24 : N2 ≤ 403) :
    66 * u ≤ cell_bounds.gA N1 N2 ∧ cell_bounds.gA N1 N2 ≤ 1 / 10 ^ 10 := by
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have s1 : Real.sqrt N1 ≤ 21 := (Real.sqrt_le_left (by norm_num)).2 (by
    have : (N1 : ℝ) ≤ 403 := by exact_mod_cast N14
    linarith)
  have s2 : Real.sqrt N2 ≤ 21 := (Real.sqrt_le_left (by norm_num)).2 (by
    have : (N2 : ℝ) ≤ 403 := by exact_mod_cast N24
    linarith)
  have n14 : (N1 : ℝ) ≤ 403 := by exact_mod_cast N14
  have n24 : (N2 : ℝ) ≤ 403 := by exact_mod_cast N24
  have a : ((N2 : ℝ) + 8) * Real.sqrt N2 ≤ 411 * 21 :=
    mul_le_mul (by linarith) s2 (Real.sqrt_nonneg _) (by norm_num)
  have b : (2 * (N1 : ℝ) + 8) * (2 * Real.sqrt N1) ≤ 814 * 42 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  unfold cell_bounds.gA
  constructor
  · have p : 0 ≤ ((N2 : ℝ) + 8) * Real.sqrt N2 + (2 * (N1 : ℝ) + 8) * (2 * Real.sqrt N1) := by positivity
    have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left p (a := (60 : ℝ))) (show 0 ≤ 11 / 10 * u by positivity)
    linarith
  · have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add a b) (le_refl (60 : ℝ)))
      (show 0 ≤ 11 / 10 * u by positivity)
    linarith

/-- The loss of very small numbers in `analysis_diagonal`. -/
noncomputable def diagTiny : ℝ := 10 ^ 7 * etaMin + 10 ^ 5 * (2 : ℝ) ^ (-1000 : ℤ)

/-- `analysis_diagonal`: the held modes of the keys `(d, -d)` against the exact coefficients of the held samples. -/
theorem analysis_diagonal_bound (M : ArithModel) (lastError : List Bool → Prog ℤ) {N1 nn N2 J : ℕ}
    (y : Fin N1 → Fin nn → Fin N2 → Float64Val) (diag2 : Fin N2 → Fin (J + 1) → Fin 2 → Float64Val)
    (diag1 : Fin N1 → Fin (J + 1) → ComplexF) (N14 : N1 ≤ 403) (N24 : N2 ≤ 403) (hJ1 : 2 * J + 1 ≤ N1)
    (hJ2 : 2 * J + 1 ≤ N2)
    (h2 : ∀ n d, (diag2 n d 0).IsFin ∧ (diag2 n d 1).IsFin ∧
      ‖(⟨(diag2 n d 0).val, (diag2 n d 1).val⟩ : ℂ) -
          TwoStep.rt N2 (((d : ℕ) : ℤ) * ((n : ℕ) : ℤ)) / (N2 : ℂ)‖ ≤ 40001 / 10000 * u / N2)
    (h1 : ∀ n d, (diag1 n d).IsFin ∧
      ‖(diag1 n d).val - TwoStep.rt N1 (-(((d : ℕ) : ℤ) * ((n : ℕ) : ℤ))) / (N1 : ℂ)‖ ≤ 40001 / 10000 * u / N1)
    (rep : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    (G : Fin nn → Fin (J + 1) → ComplexF) (hG : G ∈ cell_bounds.analysis_diagonal M lastError y diag2 diag1)
    (nd : Fin nn) (fin : ∀ d, (G nd d).IsFin) :
    (∀ n1 n2, (y n1 nd n2).IsFin) ∧
    ∀ Y : ℝ, 0 ≤ Y → (∀ n1 n2, |(y n1 nd n2).val| ≤ Y) →
      Real.sqrt (∑ d : Fin (J + 1), (if cell_bounds.diagKey d = 0 then (1 : ℝ) else 2) *
          ‖(G nd d).val - TwoStep.coeff (fun n1 n2 => (y n1 nd n2).val) (cell_bounds.diagKey d).1
            (cell_bounds.diagKey d).2‖ ^ 2) ≤ (cell_bounds.gA N1 N2 - 66 * u) * Y + diagTiny := by
  have u0 := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  have N1p : 1 ≤ N1 := by omega
  have N2p : 1 ≤ N2 := by omega
  unfold cell_bounds.analysis_diagonal at hG
  obtain ⟨P, hP, hG⟩ := Prog.mem_bind.1 hG
  obtain ⟨V, hV, hG⟩ := Prog.mem_bind.1 hG
  obtain ⟨re, hre, hG⟩ := Prog.mem_bind.1 hG
  obtain ⟨im, him, hG⟩ := Prog.mem_bind.1 hG
  have hG := Prog.mem_pure.1 hG
  have c1 := product.contract M lastError hP (show N2 < 2 ^ 50 from lt_of_le_of_lt N24 (by norm_num)) rep kept
  have sre := fun d => sum_signed M (Prog.mem_each.1 (Prog.mem_each.1 hre nd) d)
    (by have := (fin d).1; rw [hG] at this; exact this)
  have sim := fun d => sum_signed M (Prog.mem_each.1 (Prog.mem_each.1 him nd) d)
    (by have := (fin d).2; rw [hG] at this; exact this)
  set A : Fin N1 → Fin (J + 1) → ComplexF := fun n1 d =>
    ((P (finProdFinEquiv (n1, nd)) (finProdFinEquiv (d, 0)) : Float64Val),
      (P (finProdFinEquiv (n1, nd)) (finProdFinEquiv (d, 1)) : Float64Val)) with hA
  have prod : ∀ n1 d, (A n1 d).IsFin ∧ ‖(V n1 nd d).val - (A n1 d).val * (diag1 n1 d).val‖ ≤
      16 * u * (‖(A n1 d).val‖ * ‖(diag1 n1 d).val‖) + (2 : ℝ) ^ (-1000 : ℤ) := by
    intro n1 d
    have m := Prog.mem_each.1 (Prog.mem_each.1 (Prog.mem_each.1 hV n1) nd) d
    have h := m ⟨(sre d).1 n1, (sim d).1 n1⟩
    exact ⟨h.1, h.2.2⟩
  have P1 : ∀ (n1 : Fin N1) (d : Fin (J + 1)) (p : Fin 2), _ := fun n1 d p =>
    c1 (finProdFinEquiv (n1, nd)) (finProdFinEquiv (d, p)) 0 (by simp [width, is_complex_of])
  have Pfin : ∀ (n1 : Fin N1) (d : Fin (J + 1)) (p : Fin 2),
      (P (finProdFinEquiv (n1, nd)) (finProdFinEquiv (d, p)) : Float64Val).IsFin := by
    intro n1 d p
    have h := (prod n1 d).1
    fin_cases p
    · exact h.1
    · exact h.2
  have yfin : ∀ n1 n2, (y n1 nd n2).IsFin := by
    intro n1 n2
    have f := ((P1 n1 0 0).finite (by exact Pfin n1 0 0) n2).1
    simp only [as_complex, Equiv.symm_apply_apply] at f
    exact f.1
  refine ⟨yfin, fun Y Y0 hY => ?_⟩
  set yr : Fin N1 → Fin N2 → ℝ := fun n1 n2 => (y n1 nd n2).val with hyr
  set b := (1002 / 1000 * (N2 : ℝ) + 41 / 10) * u * Y + 4 * N2 * etaMin with hb
  have b0 : 0 ≤ b := by positivity
  set A' : Fin N1 → ℕ → ℂ := fun n1 k => if h : k < J + 1 then (A n1 ⟨k, h⟩).val else 0 with hA'
  set G' : ℕ → ℂ := fun k => if h : k < J + 1 then (G nd ⟨k, h⟩).val else 0 with hG'
  have hAb : ∀ n1 d, d ≤ J → ‖A' n1 d - DiagStep.part1 yr n1 (-(d : ℤ))‖ ≤ b := by
    intro n1 k hk
    have hk' : k < J + 1 := by omega
    simp only [hA', dif_pos hk']
    set d : Fin (J + 1) := ⟨k, hk'⟩ with hd
    set T : Fin N2 → ℂ := fun n => ⟨(diag2 n d 0).val, (diag2 n d 1).val⟩ with hT
    have part : ∀ p : Fin 2,
        |Float64Val.val (P (finProdFinEquiv (n1, nd)) (finProdFinEquiv (d, p))) -
            ∑ n, yr n1 n * (diag2 n d p).val| ≤
          gamma N2 * (∑ n, |yr n1 n| * |(diag2 n d p).val|) + 2 * N2 * etaMin := by
      intro p
      have e := (P1 n1 d p).error (by exact Pfin n1 d p)
      simp only [width, is_complex_of, Bool.false_eq_true, if_false, one_mul] at e
      have es : exact_sum false 0 (fun q => as_complex (k := .real) (y n1 nd q))
          (fun q => as_complex (k := .real) (diag2 q d p)) = ∑ n, yr n1 n * (diag2 n d p).val := by
        rw [exact_sum_real]; rfl
      have ss : size_sum false 0 (fun q => as_complex (k := .real) (y n1 nd q))
          (fun q => as_complex (k := .real) (diag2 q d p)) = ∑ n, |yr n1 n| * |(diag2 n d p).val| := by
        unfold size_sum
        refine Finset.sum_congr rfl fun q _ => ?_
        simp [width, term, factors, as_complex, abs_mul, hyr]
      simp only [Equiv.symm_apply_apply] at e
      rw [es, ss] at e
      exact e
    have F1 := first_step N2p N24 (fun n => yr n1 n) T (fun n => TwoStep.rt N2 ((k : ℤ) * ((n : ℕ) : ℤ)))
      (A n1 d).val Y Y0 (fun n => hY n1 n) (fun n => rt_norm _ _) (fun n => (h2 n d).2.2) (part 0) (part 1)
    have e : DiagStep.part1 yr n1 (-(k : ℤ)) =
        (N2 : ℂ)⁻¹ * ∑ n : Fin N2, (yr n1 n : ℂ) * TwoStep.rt N2 ((k : ℤ) * ((n : ℕ) : ℤ)) := by
      unfold DiagStep.part1
      refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
      have : -(-(k : ℤ) * ((n : ℕ) : ℤ)) = (k : ℤ) * ((n : ℕ) : ℤ) := by ring
      rw [this]
      rfl
    rw [e]
    exact F1
  set α := (3 / 2 * (N1 : ℝ) + 20) * u with hα
  set τ := 2 * (N1 : ℝ) * (2 : ℝ) ^ (-1000 : ℤ) with hτ
  have α0 : 0 ≤ α := by positivity
  have tt : (0 : ℝ) ≤ (2 : ℝ) ^ (-1000 : ℤ) := by positivity
  have τ0 : 0 ≤ τ := by positivity
  have hGb : ∀ d, d ≤ J → ‖G' d - (N1 : ℂ)⁻¹ * ∑ n1 : Fin N1,
      DiagStep.rt N1 (-((d : ℤ) * ((n1 : ℕ) : ℤ))) * A' n1 d‖ ≤
      α * Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n1 : Fin N1, ‖A' n1 d‖ ^ 2) + τ := by
    intro k hk
    have hk' : k < J + 1 := by omega
    simp only [hA', hG', dif_pos hk']
    set d : Fin (J + 1) := ⟨k, hk'⟩ with hd
    have gr : (G nd d).val.re = (re nd d).val := by rw [hG]; rfl
    have gi : (G nd d).val.im = (im nd d).val := by rw [hG]; rfl
    exact DiagStep.product_sum_error N1 N1p N14 (fun n => (diag1 n d).val)
      (fun n => DiagStep.rt N1 (-((k : ℤ) * ((n : ℕ) : ℤ)))) (fun n => (A n d).val) (fun n => (V n nd d).val)
      (G nd d).val u ((2 : ℝ) ^ (-1000 : ℤ)) u0 uu tt (fun n => rt_norm _ _) (fun n => (h1 n d).2)
      (fun n => by rw [mul_comm (diag1 n d).val, mul_comm ‖(diag1 n d).val‖]; exact (prod n d).2) (by rw [gr]; exact (sre d).2) (by rw [gi]; exact (sim d).2)
  have D := DiagStep.diagonal_error N1 N2 J hJ1 hJ2 yr Y b α τ (fun n1 n2 => hY n1 n2) Y0 b0 α0 τ0
    (fun f => TwoStep.bessel_icc N2 J hJ2 f) A' hAb G' hGb
  have C := DiagStep.numbers N1 N2 J N1p N2p N14 N24 hJ1 hJ2 u etaMin ((2 : ℝ) ^ (-1000 : ℤ)) Y u0 uu eta tt Y0
  have e : ∑ d : Fin (J + 1), (if cell_bounds.diagKey d = 0 then (1 : ℝ) else 2) *
      ‖(G nd d).val - TwoStep.coeff yr (cell_bounds.diagKey d).1 (cell_bounds.diagKey d).2‖ ^ 2 =
      ∑ d ∈ Finset.range (J + 1), (if d = 0 then (1 : ℝ) else 2) * ‖G' d - DiagStep.coeff yr (d : ℤ) (-(d : ℤ))‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    have k0 : (cell_bounds.diagKey d = 0) = ((d : ℕ) = 0) := by
      simp [cell_bounds.diagKey, Prod.ext_iff]
    have g : G' (d : ℕ) = (G nd d).val := by simp only [hG', dif_pos d.isLt, Fin.eta]
    rw [g]
    simp only [k0]
    rfl
  rw [e]
  refine D.trans (C.trans (le_of_eq ?_))
  unfold diagTiny cell_bounds.gA
  ring

end cell_bounds

end adjoint.adjoint_defect
