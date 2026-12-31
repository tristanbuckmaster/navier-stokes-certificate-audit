import Audit.adjoint.NormsCellMode
import Audit.adjoint.NormsCellSup

/-!
# `cell_norms`, the test fields (lines 219-235): the contract

Page `norms.md`, `cell_norms`, lines 1 to 3 of the table. The definition is `cell_tests` in `NormsCellNorms.lean`.

`S_k` is taken as the sum over the nodes, `Σ_n W(n) Σ_c factor_c(n) |z_c(n, k)|^2`, for any exact weights `W` in the
balls. The integral over the cell is at most this sum (`CellGrid.weights`, `signed = 0`; not here). The second line of
the table is stated with the two kinds of `k₁ + k₂` of the code; with `k₁ + k₂ ≥ 0` it is the expression of the page.

Parts of the proof: one mode of one field (`NormsCellMode.lean`), the second line of the table (`NormsCellSup.lean`).

**Hypotheses and who supplies them.** At most `10^4` nodes and 2000 keys, `|k_i| ≤ 100`, `10^-8 ≤ q ≤ 1` (`1/q ≤ 10^8`),
the balls of the weights (`Ball.Data`): data check `defect/ranges.py:230-244`. Keys distinct, never `k` and `-k`:
`data/read.md`, `_half_families`. `tw`: `orbit/torus.py:28-35`. `q̂` within `1.01 u`: `node_symbols`, L4. `rad ≥ 0` and
the enclosure with loss `2^-1072`: `amplitudes.contract`. `last_reported`, `kept'`: `product` of
`arith/fma_products.lean`. The test of line 206 is not needed: it follows from `Ball.Data`.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus root norm_root)
open adjoint.norms_stage (UP)
open adjoint.norms.NC

namespace adjoint.norms

/-- **`cell_norms`, the test fields.** For a finite entry: the numbers of the fields that enter are finite, and the
entry bounds the exact number up to the stated loss. -/
theorem cell_tests.contract (M : ArithModel) {lastError : List Bool → Prog ℤ} {tw : ℤ → ℤ → ComplexF}
    {n J na K : ℕ} (le : na ≤ J) {keys : Fin K → ℤ × ℤ} {qh : Fin n → Float64Val} {w_sq w_fourth : Ball n}
    {mid : Fin J → Fin 3 → Fin n → Fin K → ComplexF} {rad : Fin J → Fin 3 → Fin n → Fin K → Float64Val}
    {q : Fin n → ℝ} (nodes : n ≤ 10000) (K2000 : K ≤ 2000)
    (near : ∀ k, |(keys k).1| ≤ 100 ∧ |(keys k).2| ≤ 100)
    (inj : Function.Injective keys) (noneg : ∀ i j, keys i = -keys j → keys i = 0)
    (roots : ∀ s j : ℤ, (tw s j).IsFin ∧ ‖(tw s j).val - root (2 * gwidth keys - 1) (s * j)‖ ≤ 2 * u)
    (q1 : ∀ nd, 1 / 10 ^ 8 ≤ q nd ∧ q nd ≤ 1) (hq : ∀ nd, |(qh nd).val - q nd| ≤ 101 / 100 * u * q nd)
    (data_sq : w_sq.Data M) (data_fourth : w_fourth.Data M) (rad_nn : ∀ j c nd k, NonNegOrInf (rad j c nd k))
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept' : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    {out : TestsOut J na} (run : out ∈ cell_tests keys M lastError tw le qh w_sq w_fourth mid rad)
    {W W4 : Fin n → ℝ} (enc : w_sq.Encl W) (enc4 : w_fourth.Encl W4)
    {z : Fin J → Fin 3 → Fin n → Fin K → ℂ}
    (encl : ∀ j c nd k, (mid j c nd k).IsFin → (rad j c nd k).IsFin →
      ‖z j c nd k - (mid j c nd k).val‖ ≤ (rad j c nd k).val + 2 ^ (-1072 : ℤ))
    {S : Fin J → Fin K → ℝ} (S_def : ∀ j k, S j k = ∑ nd, W nd * ∑ c, c3 q c nd * ‖z j c nd k‖ ^ 2) :
    (∀ j, (out.zeta_sq j).IsFin → (∀ c nd k, (mid j c nd k).IsFin ∧ (rad j c nd k).IsFin) ∧
      ∑ k, (pairOf keys k : ℝ) * S j k ≤ (out.zeta_sq j).val + 1 / 10 ^ 240) ∧
    (∀ j, (out.zeta_sup_sq j).IsFin → (∀ c nd k, (mid j c nd k).IsFin ∧ (rad j c nd k).IsFin) ∧
      Real.sqrt (∑ m ∈ kinds keys, (groupMult m : ℝ) *
        (∑ k ∈ Finset.univ.filter (fun k => wave keys k = m),
          (if m = 0 ∧ keys k ≠ 0 then (2 : ℝ) else 1) * Real.sqrt (S j k)) ^ 2) ≤
        Real.sqrt (out.zeta_sup_sq j).val + 1 / 10 ^ 123) ∧
    (∀ j : Fin na, (out.zeta_cube j).IsFin → 0 ≤ (out.zeta_cube j).val ∧
      v_exact keys (z (Fin.castLE le j)) (c3 q) W W4 ≤
        (out.zeta_cube j).val ^ (1 / 3 : ℝ) * (1 + 2 * u) + 5 / 10 ^ 30) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have es : etaMin ≤ 1 / 10 ^ 250 / 10 ^ 73 := eta_le
  unfold cell_tests at run
  obtain ⟨μ, hμ, run⟩ := Prog.mem_bind.1 run
  obtain ⟨t, ht, run⟩ := Prog.mem_bind.1 run
  obtain ⟨sq, hsq, run⟩ := Prog.mem_bind.1 run
  obtain ⟨zs, hzs, run⟩ := Prog.mem_bind.1 run
  obtain ⟨rg, hrg, run⟩ := Prog.mem_bind.1 run
  obtain ⟨zp, hzp, run⟩ := Prog.mem_bind.1 run
  obtain ⟨zc, hzc, run⟩ := Prog.mem_bind.1 run
  replace run := Prog.mem_pure.1 run
  subst run
  dsimp only
  have F := fun c nd => cw3_ok M q1 hq c nd
  have Fnn : ∀ c nd, NonNegOrInf (cw3 M qh c nd) := fun c nd =>
    nonNegOrInf_of_fin (F c nd).1 (le_trans (mul_nonneg (by norm_num) (F c nd).2.1) (F c nd).2.2.1)
  have WO := fun nd => weight_ok M data_sq nd
  have WO4 := fun nd => weight_ok M data_fourth nd
  have wnn : ∀ nd, NonNegOrInf (weight M w_sq nd) := fun nd =>
    nonNegOrInf_of_fin (WO nd).1 (le_trans (by norm_num) (WO nd).2.1)
  have w4nn : ∀ nd, NonNegOrInf (weight M w_fourth nd) := fun nd =>
    nonNegOrInf_of_fin (WO4 nd).1 (le_trans (by norm_num) (WO4 nd).2.1)
  have tnn : ∀ j nd k, NonNegOrInf (t (j, nd, k)) := fun j nd k =>
    (Assume.torch.sum_lower M (ht (j, nd, k)) fun c =>
      nonNegOrInf_mul_rn M (sq_nni M _) (Fnn c nd)).1
  have vnn : ∀ j k nd, NonNegOrInf (M.mul_rn (t (j, nd, k)) (weight M w_sq nd)) := fun j k nd =>
    nonNegOrInf_mul_rn M (tnn j nd k) (wnn nd)
  have sqnn : ∀ j k, NonNegOrInf (sq (j, k)) := fun j k =>
    (Assume.torch.sum_lower M (hsq (j, k)) fun nd => vnn j k nd).1
  have W30 : ∀ nd, 1 / 10 ^ 32 ≤ W nd ∧ (1 + 8 / 10 ^ 10) * W nd ≤ (weight M w_sq nd).val ∧ W nd ≤ 10 ^ 60 :=
    fun nd => (WO nd).2.2.2 W enc
  have W0 : ∀ nd, 0 ≤ W nd := fun nd => le_trans (by norm_num) (W30 nd).1
  have c30 : ∀ c nd, 0 ≤ c3 q c nd := fun c nd => (F c nd).2.1
  -- one mode of one field
  have SQ : ∀ j k, (sq (j, k)).IsFin → (∀ c nd, (mid j c nd k).IsFin ∧ (rad j c nd k).IsFin) ∧
      0 ≤ (sq (j, k)).val ∧ S j k ≤ (1 - 3 / 10 ^ 10) * (sq (j, k)).val + 1 / 10 ^ 250 / 10 ^ 7 := by
    intro j k f
    rw [S_def]
    exact NC.mode_sq M nodes q1 hq data_sq enc (mid := fun c nd => mid j c nd k) (rad := fun c nd => rad j c nd k)
      (fun c nd => rad_nn j c nd k) (z := fun c nd => z j c nd k) (fun c nd => encl j c nd k)
      (μ := fun c nd => μ (j, c, nd, k)) (fun c nd => hμ (j, c, nd, k)) (t := fun nd => t (j, nd, k))
      (fun nd => ht (j, nd, k)) (hsq (j, k)) f
  have S0 : ∀ j k, 0 ≤ S j k := fun j k => by
    rw [S_def]
    exact Finset.sum_nonneg fun nd _ => mul_nonneg (W0 nd)
      (Finset.sum_nonneg fun c _ => mul_nonneg (c30 c nd) (sq_nonneg _))
  refine ⟨fun j f => ?_, fun j f => ?_, fun j f => ?_⟩
  · -- `zeta_sq`
    have pl : ∀ k, (lit M (pairOf keys k)).IsFin ∧ (lit M (pairOf keys k)).val = pairOf keys k := fun k =>
      lit_nat M (by unfold pairOf; split_ifs <;> norm_num)
    have p2 : ∀ k, (pairOf keys k : ℝ) ≤ 2 := fun k => by unfold pairOf; split_ifs <;> norm_num
    have vn : ∀ k, NonNegOrInf (M.mul_rn (sq (j, k)) (lit M (pairOf keys k))) := fun k =>
      nonNegOrInf_mul_rn M (sqnn j k) (nonNegOrInf_of_fin (pl k).1 (by rw [(pl k).2]; exact Nat.cast_nonneg _))
    obtain ⟨fv, z0, up⟩ := sum_up M (show K ≤ 10000 by omega) (hzs j) vn f
    have fs : ∀ k, (sq (j, k)).IsFin := fun k => (mul_rn_isFin_args M (fv k)).1
    refine ⟨fun c nd k => (SQ j k (fs k)).1 c nd, ?_⟩
    have one : ∀ k, (pairOf keys k : ℝ) * S j k ≤
        (1 - 2 / 10 ^ 10) * (M.mul_rn (sq (j, k)) (lit M (pairOf keys k))).val + 3 / 10 ^ 250 / 10 ^ 7 := by
      intro k
      obtain ⟨-, s0, le'⟩ := SQ j k (fs k)
      have vl : (1 - u) * ((sq (j, k)).val * pairOf keys k) - etaMin / 2 ≤
          (M.mul_rn (sq (j, k)) (lit M (pairOf keys k))).val :=
        mul_low M (fv k) s0 (Nat.cast_nonneg _) le_rfl (pl k).2.ge
      set v := (M.mul_rn (sq (j, k)) (lit M (pairOf keys k))).val with hv
      set s := (sq (j, k)).val with hs
      set p : ℝ := (pairOf keys k : ℝ) with hp
      have p0 : 0 ≤ p := Nat.cast_nonneg _
      have v0 : 0 ≤ v := (vn k).2 (fv k)
      have a := mul_le_mul_of_nonneg_left le' p0
      have inv : (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by rw [hu]; norm_num
      have d : s * p ≤ (1 + 2 * u) * (v + etaMin / 2) := by
        have g := mul_le_mul_of_nonneg_right inv (mul_nonneg s0 p0)
        have i := mul_le_mul_of_nonneg_left (show (1 - u) * (s * p) ≤ v + etaMin / 2 by linarith)
          (show 0 ≤ 1 + 2 * u by linarith)
        linarith
      have g := mul_le_mul_of_nonneg_left d (show (0 : ℝ) ≤ 1 - 3 / 10 ^ 10 by norm_num)
      have k1 : (1 - 3 / 10 ^ 10) * (1 + 2 * u) ≤ (1 - 2 / 10 ^ 10 : ℝ) := by rw [hu]; norm_num
      have i := mul_le_mul_of_nonneg_right k1 (show 0 ≤ v + etaMin / 2 by linarith)
      have l : (1 - 2 / 10 ^ 10) * (etaMin / 2) ≤ etaMin := by
        have := mul_le_of_le_one_left (show 0 ≤ etaMin / 2 by linarith) (show (1 - 2 / 10 ^ 10 : ℝ) ≤ 1 by norm_num)
        linarith
      have m : p * (1 / 10 ^ 250 / 10 ^ 7) ≤ 2 * (1 / 10 ^ 250 / 10 ^ 7) :=
        mul_le_mul_of_nonneg_right (p2 k) (by positivity)
      have o : etaMin ≤ 1 / 10 ^ 250 / 10 ^ 7 := es.trans (by norm_num)
      have t : p * ((1 - 3 / 10 ^ 10) * s + 1 / 10 ^ 250 / 10 ^ 7) =
          (1 - 3 / 10 ^ 10) * (s * p) + p * (1 / 10 ^ 250 / 10 ^ 7) := by ring
      have w : (3 : ℝ) / 10 ^ 250 / 10 ^ 7 = 2 * (1 / 10 ^ 250 / 10 ^ 7) + 1 / 10 ^ 250 / 10 ^ 7 := by ring
      linarith
    refine (Finset.sum_le_sum fun k _ => one k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have a := mul_le_mul_of_nonneg_left up (show (0 : ℝ) ≤ 1 - 2 / 10 ^ 10 by norm_num)
    have b : (1 - 2 / 10 ^ 10) * ((1 + 2 / 10 ^ 12) * (zs j).val) ≤ (zs j).val := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left z0 (by norm_num)
    have c : (K : ℝ) * (3 / 10 ^ 250 / 10 ^ 7) ≤ 1 / 10 ^ 240 := by
      have d : (K : ℝ) * (3 / 10 ^ 250 / 10 ^ 7) ≤ 2000 * (3 / 10 ^ 250 / 10 ^ 7) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast K2000) (by positivity)
      refine d.trans ?_
      norm_num
    linarith
  · -- `zeta_sup_sq`
    obtain ⟨fsq, bound⟩ := NC.sup_bound M K2000 (keys := keys) (sq := fun k => sq (j, k)) (S := S j)
      (fun k => sqnn j k) (fun k h => (SQ j k h).2) (rg := fun g => rg j g)
      (fun g => arith.fma_products.product.contract M lastError hrg
        (lt_of_le_of_lt K2000 (by norm_num)) last_reported kept' j g 0 (show 0 < 1 by norm_num))
      (hzp j) f
    exact ⟨fun c nd k => (SQ j k (fsq k)).1 c nd, bound⟩
  · -- `zeta_cube`
    have h := hzc j
    obtain ⟨some_case, none_case⟩ := h
    by_cases c : ∃ k, ¬ ((sq (Fin.castLE le j, k)).IsFin ∧ (sq (Fin.castLE le j, k)).val = 0)
    · obtain ⟨v, hv, ev⟩ := some_case c
      rw [ev] at f ⊢
      have K0 : 0 < K := by
        obtain ⟨k, -⟩ := c
        exact lt_of_le_of_lt (Nat.zero_le _) k.isLt
      have fv : v.IsFin := (mul_rn_isFin_args M f).2
      have L := l3_bound.contract M (C := 3) (keys := keys) (mid := mid (Fin.castLE le j)) (rad := rad (Fin.castLE le j))
        (cw := cw3 M qh) (w2 := weight M w_sq) (w4 := weight M w_fourth) (by norm_num) nodes K0 K2000 near inj noneg roots
        (rad_nn _) Fnn wnn w4nn (fun c nd _ => (F c nd).2.2.2.trans (by norm_num))
        (fun nd _ => ⟨(WO nd).2.1, (WO nd).2.2.1⟩) (fun nd _ => ⟨(WO4 nd).2.1, (WO4 nd).2.2.1⟩)
        last_reported kept' hv fv
      obtain ⟨-, -, -, v0, bound⟩ := L
      obtain ⟨-, -, q0, low⟩ := cube_low M (nonNegOrInf_of_fin fv v0) f
      refine ⟨q0, ?_⟩
      have b := bound (z (Fin.castLE le j)) (c3 q) W W4
        (fun c nd k mf rf => (encl _ c nd k mf rf).trans
          (add_le_add le_rfl (zpow_le_zpow_right₀ one_le_two (by norm_num))))
        (fun c nd => ⟨(F c nd).2.1, le_trans (le_mul_of_one_le_left (F c nd).2.1 (by norm_num)) (F c nd).2.2.1⟩)
        (fun nd => ⟨W0 nd, le_trans (le_mul_of_one_le_left (W0 nd) (by norm_num)) (W30 nd).2.1⟩)
        (fun nd => by
          have a := (WO4 nd).2.2.2 W4 enc4
          have a0 : 0 ≤ W4 nd := le_trans (by norm_num) a.1
          exact ⟨a0, le_trans (le_mul_of_one_le_left a0 (by norm_num)) a.2.1⟩)
      have l : (45 / 10 ^ 31 : ℝ) + 1 / 10 ^ 100 ≤ 5 / 10 ^ 30 := by norm_num
      change _ ≤ (cube M v).val ^ (1 / 3 : ℝ) * (1 + 2 * u) + 5 / 10 ^ 30
      linarith
    · have z0 := none_case c
      have c' : ∀ k, (sq (Fin.castLE le j, k)).IsFin ∧ (sq (Fin.castLE le j, k)).val = 0 := fun k =>
        not_not.1 fun h => c ⟨k, h⟩
      rw [z0]
      have zz : (float64Zero : Float64Val).val = 0 := val_float64Zero
      refine ⟨zz.ge, ?_⟩
      have small : ∀ c' nd k, Real.sqrt (c3 q c' nd) * ‖z (Fin.castLE le j) c' nd k‖ ≤ 1 / 10 ^ 112 := by
        intro c0 nd k
        set j' := Fin.castLE le j with hj
        obtain ⟨-, -, Sle⟩ := SQ j' k (c' k).1
        rw [(c' k).2, mul_zero, zero_add] at Sle
        have t0 : ∀ c nd, 0 ≤ c3 q c nd * ‖z j' c nd k‖ ^ 2 := fun c nd => mul_nonneg (c30 c nd) (sq_nonneg _)
        have a : W nd * (c3 q c0 nd * ‖z j' c0 nd k‖ ^ 2) ≤ S j' k := by
          rw [S_def]
          refine le_trans (mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun c => c3 q c nd * ‖z j' c nd k‖ ^ 2) (fun c _ => t0 c nd)
              (Finset.mem_univ c0)) (W0 nd)) ?_
          exact Finset.single_le_sum (f := fun nd => W nd * ∑ c, c3 q c nd * ‖z j' c nd k‖ ^ 2)
            (fun nd _ => mul_nonneg (W0 nd) (Finset.sum_nonneg fun c _ => t0 c nd)) (Finset.mem_univ nd)
        have b := mul_le_mul_of_nonneg_right (W30 nd).1 (t0 c0 nd)
        have X : c3 q c0 nd * ‖z j' c0 nd k‖ ^ 2 ≤ 1 / 10 ^ 225 := by
          have d : (1 / 10 ^ 32 : ℝ) * (c3 q c0 nd * ‖z j' c0 nd k‖ ^ 2) ≤ 1 / 10 ^ 250 / 10 ^ 7 :=
            (b.trans a).trans Sle
          have g := mul_le_mul_of_nonneg_left d (show (0 : ℝ) ≤ 10 ^ 32 by positivity)
          rw [← mul_assoc, show (10 : ℝ) ^ 32 * (1 / 10 ^ 32) = 1 by norm_num, one_mul] at g
          refine g.trans ?_
          norm_num
        have e : Real.sqrt (c3 q c0 nd) * ‖z j' c0 nd k‖ = Real.sqrt (c3 q c0 nd * ‖z j' c0 nd k‖ ^ 2) := by
          rw [Real.sqrt_mul (c30 c0 nd), Real.sqrt_sq (norm_nonneg _)]
        rw [e, Real.sqrt_le_left (by positivity)]
        refine X.trans ?_
        norm_num
      have h2 : ∀ nd, 0 ≤ W nd ∧ W nd ≤ 10 ^ 60 := fun nd => ⟨W0 nd, (W30 nd).2.2⟩
      have h4 : ∀ nd, 0 ≤ W4 nd ∧ W4 nd ≤ 10 ^ 60 := fun nd =>
        have a := (WO4 nd).2.2.2 W4 enc4
        ⟨le_trans (by norm_num) a.1, a.2.2⟩
      have b := v_small near K2000 (show 3 ≤ 9 by norm_num) nodes c30 small h2 h4
      have t : (0 : ℝ) ≤ (float64Zero : Float64Val).val ^ (1 / 3 : ℝ) * (1 + 2 * u) :=
        mul_nonneg (Real.rpow_nonneg zz.ge _) (by linarith)
      have l : (1 / 10 ^ 80 : ℝ) ≤ 5 / 10 ^ 30 := by norm_num
      linarith

end adjoint.norms
