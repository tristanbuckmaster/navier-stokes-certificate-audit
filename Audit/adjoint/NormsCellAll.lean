import Audit.adjoint.NormsCellTests
import Audit.adjoint.NormsCellGrad

/-!
# `cell_norms` (lines 194-257): the contract of the whole function

Page `norms.md`, `cell_norms`. The definition is `cell_norms` in `NormsCellNorms.lean`, the three parts and their proofs
are in `NormsCellTests.lean` and `NormsCellGrad.lean`. This file puts them together and shows that there is a result.

`adjoint/norms.lean` imports this file.

**Hypotheses and who supplies them**: as in the files of the parts. `FrameContract` is `gradient_frame.contract`
(`NormsCellFrame.lean`). `roots`: `twiddle(N, ...)` for every number of samples `N` (`orbit/torus.py:28-35`, L3, L4);
the test keys and the tangent keys give different `N`, so the table depends on `N`. At most `10^4` test fields: data
check `defect/ranges.py:244` (`fields <= 1000`).
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus root norm_root)
open adjoint.norms_stage (UP)
open arith.fma_products
open arith.kernels.fma_product (lastError_exact)
open adjoint.norms.NC

namespace adjoint.norms

/-! ## There is a result -/

theorem l3_bound.exists_result (M : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true]) (tw : ℤ → ℤ → ComplexF)
    {C n K : ℕ} (keys : Fin K → ℤ × ℤ) (C0 : 0 < C) (C9 : C ≤ 9) (nodes : n ≤ 10000)
    (near : ∀ k, |(keys k).1| ≤ 100 ∧ |(keys k).2| ≤ 100)
    (mid : Fin C → Fin n → Fin K → ComplexF) (rad : Fin C → Fin n → Fin K → Float64Val)
    (cw : Fin C → Fin n → Float64Val) (w2 w4 : Fin n → Float64Val) :
    ∃ v, v ∈ l3_bound keys M lastError tw mid rad cw w2 w4 := by
  have W201 := gwidth_le keys near
  have G102 := card_labels_le keys near
  have CD : ∀ a b : ℕ, a ≤ b → ceil_div a 64 ≤ (b + 63) / 64 := fun a b h => by
    unfold ceil_div
    exact Nat.div_le_div_right (by omega)
  have room : ∀ a b : ℕ, a ≤ 90000 → b ≤ 9180000 → ceil_div a 64 * ceil_div b 64 < 2 ^ 31 := fun a b ha hb => by
    refine lt_of_le_of_lt (Nat.mul_le_mul (CD a _ ha) (CD b _ hb)) (by norm_num)
  have Cn : C * n ≤ 90000 := Nat.mul_le_mul C9 nodes
  unfold l3_bound
  refine Prog.exists_bind (exists_product M one two _ _ (room _ _ (by omega)
    ((Nat.mul_le_mul Cn G102).trans (by norm_num)))) fun f _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => adjoint.adjoint_defect.torch_modulus.exists_result _)
    fun absm _ => ?_
  refine Prog.exists_bind (exists_product M one two _ _ (room _ _ Cn (by omega))) fun lift _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun slift _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_max C0 _) fun cmax _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun S _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => torch_mean.exists_result M _) fun m2 _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => torch_mean.exists_result M _) fun m4 _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun I2 _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun I4 _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => torch_power.exists_result _ _) fun r _ => ?_
  exact Prog.exists_bind (Assume.torch.exists_sum M _) fun _ _ => Prog.exists_pure _

theorem cell_norms.exists_result (M : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true]) (tw : ℕ → ℤ → ℤ → ComplexF)
    {gf : Frame} (gf_ex : ∀ mid rad x q, ∃ r, r ∈ gf mid rad x q)
    {n J na I K Kt K0 : ℕ} (le : na ≤ J) (keys : Fin K → ℤ × ℤ) (tkeys : Fin Kt → ℤ × ℤ) (nodes : n ≤ 10000)
    (fields : J ≤ 10000) (K2000 : K ≤ 2000) (near : ∀ k, |(keys k).1| ≤ 100 ∧ |(keys k).2| ≤ 100)
    (tnear : ∀ k, |(tkeys k).1| ≤ 100 ∧ |(tkeys k).2| ≤ 100) (x q R : Fin n → Float64Val)
    (w_val w_val4 w_grad w_grad4 w_centre : Ball n) (r : Fin I → ℚ)
    (mid : Fin J → Fin 3 → Fin n → Fin K → ComplexF) (rad : Fin J → Fin 3 → Fin n → Fin K → Float64Val)
    (tmid : Fin I → Fin 16 → Fin n → Fin Kt → ComplexF) (trad : Fin I → Fin 16 → Fin n → Fin Kt → Float64Val)
    (cmid : Fin 16 → Fin n → Fin K0 → ComplexF) (crad : Fin 16 → Fin n → Fin K0 → Float64Val) :
    ∃ o, o ∈ cell_norms M lastError tw gf le keys tkeys x q R w_val w_val4 w_grad w_grad4 w_centre r mid rad
      tmid trad cmid crad := by
  unfold cell_norms
  refine Prog.exists_bind ?_ fun a _ => Prog.exists_bind ?_ fun b _ => Prog.exists_bind ?_ fun c _ =>
    Prog.exists_pure _
  · unfold cell_tests
    refine Prog.exists_bind (Prog.exists_each fun _ => adjoint.adjoint_defect.torch_modulus.exists_result _)
      fun μ _ => ?_
    refine Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun t _ => ?_
    refine Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun sq _ => ?_
    refine Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun zs _ => ?_
    have kc : (kinds keys).card ≤ 2000 := by
      refine le_trans Finset.card_image_le ?_
      rwa [Finset.card_univ, Fintype.card_fin]
    have CD : ∀ a b : ℕ, a ≤ b → ceil_div a 64 ≤ (b + 63) / 64 := fun a b h => by
      unfold ceil_div
      exact Nat.div_le_div_right (by omega)
    refine Prog.exists_bind (exists_product M one two _ _
      (lt_of_le_of_lt (Nat.mul_le_mul (CD J _ fields) (CD _ _ kc)) (by norm_num))) fun rg _ => ?_
    refine Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun zp _ => ?_
    refine Prog.exists_bind (Prog.exists_each fun j => ?_) fun zc _ => Prog.exists_pure _
    by_cases c : ∃ k, ¬ ((sq (Fin.castLE le j, k)).IsFin ∧ (sq (Fin.castLE le j, k)).val = 0)
    · obtain ⟨v, hv⟩ := l3_bound.exists_result M one two (tw (2 * gwidth keys - 1)) keys (C := 3) (by norm_num) (by norm_num) nodes near
        (mid (Fin.castLE le j)) (rad (Fin.castLE le j)) (cw3 M q) (weight M w_val) (weight M w_val4)
      exact ⟨M.mul_rn (M.mul_rn v v) v, fun _ => ⟨v, hv, rfl⟩, fun n => (n c).elim⟩
    · exact ⟨float64Zero, fun h => (c h).elim, fun _ => rfl⟩
  · unfold cell_tangents
    refine Prog.exists_bind (Prog.exists_each fun i => ?_) fun v _ => Prog.exists_pure _
    refine Prog.exists_bind (Prog.exists_each fun _ => gf_ex _ _ _ _) fun fr _ => ?_
    exact l3_bound.exists_result M one two (tw (2 * gwidth tkeys - 1)) tkeys (by norm_num) le_rfl nodes tnear _ _ _ _ _
  · unfold cell_centre
    refine Prog.exists_bind (Prog.exists_each fun _ => gf_ex _ _ _ _) fun fr _ => ?_
    refine Prog.exists_bind (Prog.exists_each fun _ => adjoint.adjoint_defect.torch_modulus.exists_result _)
      fun μ _ => ?_
    refine Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun f _ => ?_
    exact Prog.exists_each fun _ => Assume.torch.exists_sum M _

/-! ## The contract -/

/-- **`cell_norms`.** For a finite entry, the numbers that enter it are finite, and it bounds the exact number of the
page's table up to the stated loss. -/
theorem cell_norms.contract (M : ArithModel) {lastError : List Bool → Prog ℤ} {tw : ℕ → ℤ → ℤ → ComplexF}
    {gf : Frame}
    {fx : (Fin 16 → ℂ) → ℝ → ℝ → Fin 9 → ℂ} {ent : Fin 9 → List (Fin 16)} (frame_ok : FrameContract M gf fx ent)
    {n J na I K Kt K0 : ℕ} (le : na ≤ J) {keys : Fin K → ℤ × ℤ} {tkeys : Fin Kt → ℤ × ℤ}
    {xh qh Rh : Fin n → Float64Val} {w_val w_val4 w_grad w_grad4 w_centre : Ball n} {r : Fin I → ℚ}
    {mid : Fin J → Fin 3 → Fin n → Fin K → ComplexF} {rad : Fin J → Fin 3 → Fin n → Fin K → Float64Val}
    {tmid : Fin I → Fin 16 → Fin n → Fin Kt → ComplexF} {trad : Fin I → Fin 16 → Fin n → Fin Kt → Float64Val}
    {cmid : Fin 16 → Fin n → Fin K0 → ComplexF} {crad : Fin 16 → Fin n → Fin K0 → Float64Val}
    {x q R : Fin n → ℝ}
    (nodes : n ≤ 10000) (dirs : I ≤ 10000) (K2000 : K ≤ 2000) (Kt0 : 0 < Kt) (Kt2000 : Kt ≤ 2000)
    (near : ∀ k, |(keys k).1| ≤ 100 ∧ |(keys k).2| ≤ 100)
    (inj : Function.Injective keys) (noneg : ∀ i j, keys i = -keys j → keys i = 0)
    (tnear : ∀ k, |(tkeys k).1| ≤ 100 ∧ |(tkeys k).2| ≤ 100)
    (tinj : Function.Injective tkeys) (tnoneg : ∀ i j, tkeys i = -tkeys j → tkeys i = 0)
    (roots : ∀ (N : ℕ) (s j : ℤ), (tw N s j).IsFin ∧ ‖(tw N s j).val - root N (s * j)‖ ≤ 2 * u)
    (x0 : ∀ nd, 0 ≤ x nd ∧ x nd ≤ 1) (q_def : ∀ nd, q nd = 1 - x nd ^ 2) (q8 : ∀ nd, 1 / 10 ^ 8 ≤ q nd)
    (R1 : ∀ nd, 1 / 10 ^ 4 ≤ R nd ∧ R nd ≤ 10 ^ 14)
    (hx : ∀ nd, |(xh nd).val - x nd| ≤ 101 / 100 * u * x nd)
    (hq : ∀ nd, |(qh nd).val - q nd| ≤ 101 / 100 * u * q nd)
    (hR : ∀ nd, |(Rh nd).val - R nd| ≤ 101 / 100 * u * R nd)
    (d_val : w_val.Data M) (d_val4 : w_val4.Data M) (d_grad : w_grad.Data M) (d_grad4 : w_grad4.Data M)
    (d_centre : w_centre.Data M)
    (rad_nn : ∀ j c nd k, NonNegOrInf (rad j c nd k)) (trad_nn : ∀ i s nd k, NonNegOrInf (trad i s nd k))
    (crad_nn : ∀ s nd k, NonNegOrInf (crad s nd k))
    (r0 : ∀ i, r i = 0 ∨ 1 / 10 ^ 250 ≤ (r i : ℝ)) (rsum : ∑ i, (r i : ℝ) ≤ 1000)
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept' : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    {out : TestsOut J na × TangentsOut I × (Fin K0 → Float64Val)}
    (run : out ∈ cell_norms M lastError tw gf le keys tkeys xh qh Rh w_val w_val4 w_grad w_grad4 w_centre r mid rad
      tmid trad cmid crad)
    {Wv Wv4 Wg Wg4 Wc : Fin n → ℝ} (ev : w_val.Encl Wv) (ev4 : w_val4.Encl Wv4) (eg : w_grad.Encl Wg)
    (eg4 : w_grad4.Encl Wg4) (ec : w_centre.Encl Wc)
    {z : Fin J → Fin 3 → Fin n → Fin K → ℂ} {tz : Fin I → Fin 16 → Fin n → Fin Kt → ℂ}
    {cz : Fin 16 → Fin n → Fin K0 → ℂ}
    (encl : ∀ j c nd k, (mid j c nd k).IsFin → (rad j c nd k).IsFin →
      ‖z j c nd k - (mid j c nd k).val‖ ≤ (rad j c nd k).val + 2 ^ (-1072 : ℤ))
    (tencl : ∀ i s nd k, (tmid i s nd k).IsFin → (trad i s nd k).IsFin →
      ‖tz i s nd k - (tmid i s nd k).val‖ ≤ (trad i s nd k).val + 2 ^ (-1072 : ℤ))
    (cencl : ∀ s nd k, (cmid s nd k).IsFin → (crad s nd k).IsFin →
      ‖cz s nd k - (cmid s nd k).val‖ ≤ (crad s nd k).val + 2 ^ (-1072 : ℤ))
    {S : Fin J → Fin K → ℝ} (S_def : ∀ j k, S j k = ∑ nd, Wv nd * ∑ c, c3 q c nd * ‖z j c nd k‖ ^ 2)
    {v : Fin I → ℝ}
    (v_def : ∀ i, v i = v_exact tkeys (fun c nd k => fx (fun s => tz i s nd k) (x nd) (q nd) c) (c9 q R) Wg Wg4) :
    (∀ j, (out.1.zeta_sq j).IsFin → (∀ c nd k, (mid j c nd k).IsFin ∧ (rad j c nd k).IsFin) ∧
      ∑ k, (pairOf keys k : ℝ) * S j k ≤ (out.1.zeta_sq j).val + 1 / 10 ^ 240) ∧
    (∀ j, (out.1.zeta_sup_sq j).IsFin → (∀ c nd k, (mid j c nd k).IsFin ∧ (rad j c nd k).IsFin) ∧
      Real.sqrt (∑ m ∈ kinds keys, (groupMult m : ℝ) *
        (∑ k ∈ Finset.univ.filter (fun k => wave keys k = m),
          (if m = 0 ∧ keys k ≠ 0 then (2 : ℝ) else 1) * Real.sqrt (S j k)) ^ 2) ≤
        Real.sqrt (out.1.zeta_sup_sq j).val + 1 / 10 ^ 123) ∧
    (∀ j : Fin na, (out.1.zeta_cube j).IsFin → 0 ≤ (out.1.zeta_cube j).val ∧
      v_exact keys (z (Fin.castLE le j)) (c3 q) Wv Wv4 ≤
        (out.1.zeta_cube j).val ^ (1 / 3 : ℝ) * (1 + 2 * u) + 5 / 10 ^ 30) ∧
    (∀ i, (out.2.1.row i).IsFin → 0 ≤ (out.2.1.row i).val ∧ v i ≤ (out.2.1.row i).val + 45 / 10 ^ 31 ∧
      ∀ c s, s ∈ ent c → ∀ nd k, (tmid i s nd k).IsFin ∧ (trad i s nd k).IsFin) ∧
    (∀ i, (out.2.1.grad_cube i).IsFin → 0 ≤ (out.2.1.grad_cube i).val ∧
      v i ≤ (out.2.1.grad_cube i).val ^ (1 / 3 : ℝ) * (1 + 2 * u) + 5 / 10 ^ 30) ∧
    (out.2.1.box_cube.IsFin → 0 ≤ out.2.1.box_cube.val ∧
      ∑ i, (r i : ℝ) * v i ≤ out.2.1.box_cube.val ^ (1 / 3 : ℝ) + 5 / 10 ^ 27) ∧
    (∀ k, (out.2.2 k).IsFin → (∀ c s, s ∈ ent c → ∀ nd, (cmid s nd k).IsFin ∧ (crad s nd k).IsFin) ∧
      ∑ nd, Wc nd * R nd ^ 2 *
        (∑ c, c9 q R c nd * ‖fx (fun s => cz s nd k) (x nd) (q nd) c‖ ^ 2) ^ 2 ≤ (out.2.2 k).val + 1 / 10 ^ 230) := by
  unfold cell_norms at run
  obtain ⟨a, ha, run⟩ := Prog.mem_bind.1 run
  obtain ⟨b, hb, run⟩ := Prog.mem_bind.1 run
  obtain ⟨c, hc, run⟩ := Prog.mem_bind.1 run
  replace run := Prog.mem_pure.1 run
  subst run
  have q1 : ∀ nd, 1 / 10 ^ 8 ≤ q nd ∧ q nd ≤ 1 := fun nd =>
    ⟨q8 nd, by rw [q_def]; have := sq_nonneg (x nd); linarith⟩
  have T := cell_tests.contract M le (q := q) nodes K2000 near inj noneg (roots _) q1 hq d_val d_val4 rad_nn
    last_reported kept' ha ev ev4 encl S_def
  have G := cell_tangents.contract M frame_ok nodes dirs Kt0 Kt2000 tnear tinj tnoneg (roots _) x0 q_def q8 R1 hx hq hR
    d_grad d_grad4 trad_nn r0 rsum last_reported kept' hb eg eg4 tencl v_def
  have H := cell_centre.contract M frame_ok nodes x0 q_def q8 R1 hx hq hR d_centre crad_nn hc ec cencl
  exact ⟨T.1, T.2.1, T.2.2, G.1, G.2.1, G.2.2, H⟩

/-! ## The hypotheses can be met -/

/-- The stored roots, rounded part by part. -/
lemma rounded_roots (M : ArithModel) (N : ℕ) : ∀ s j : ℤ, ∃ w : ComplexF, w.IsFin ∧ ‖w.val - root N (s * j)‖ ≤ 2 * u := by
  intro s j
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have es : etaMin ≤ 1 / 10 ^ 250 / 10 ^ 73 := eta_le
  set z := root N (s * j) with hz
  have n1 : ‖z‖ = 1 := norm_root _ _
  have re : |z.re| ≤ 1 := n1 ▸ Complex.abs_re_le_norm z
  have im : |z.im| ≤ 1 := n1 ▸ Complex.abs_im_le_norm z
  have fit : ∀ y : ℝ, |y| ≤ 1 → |M.rn y| ≤ omegaMax := by
    intro y hy
    have one : (1 : ℝ) ≤ 2 ^ (400 : ℤ) := small400 (by norm_num)
    have h1 := rn_mono M (abs_le.1 hy).1
    have h2 := rn_mono M (abs_le.1 hy).2
    rw [rn_neg, rn_one] at h1
    rw [rn_one] at h2
    refine (abs_le.2 ⟨h1, h2⟩).trans (one.trans (two_zpow_le_omegaMax (by norm_num)))
  refine ⟨(.finite (M.rn z.re) ⟨M.rn_mem _, fit _ re⟩, .finite (M.rn z.im) ⟨M.rn_mem _, fit _ im⟩),
    ⟨trivial, trivial⟩, ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  change |M.rn z.re - z.re| + |M.rn z.im - z.im| ≤ 2 * u
  have a := abs_rn_sub_le M z.re
  have b := abs_rn_sub_le M z.im
  have sum : |z.re| + |z.im| ≤ 3 / 2 := by
    have q : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [n1, Complex.normSq_apply] at this
      linarith
    have r2 := sq_abs z.re
    have i2 := sq_abs z.im
    nlinarith [sq_nonneg (|z.re| - |z.im|), abs_nonneg z.re, abs_nonneg z.im]
  have c := mul_le_mul_of_nonneg_left sum u0
  have d : etaMin ≤ u / 2 := es.trans (by rw [hu]; norm_num)
  linarith

/-- `l3_bound.contract`: three components, one node, one key `0`, all numbers 0, factor and weights 1. -/
example (M : ArithModel) : ∃ tw : ℤ → ℤ → ComplexF,
    let keys : Fin 1 → ℤ × ℤ := fun _ => 0
    (∀ k, |(keys k).1| ≤ 100 ∧ |(keys k).2| ≤ 100) ∧ Function.Injective keys ∧
    (∀ i j, keys i = -keys j → keys i = 0) ∧
    (∀ s j : ℤ, (tw s j).IsFin ∧ ‖(tw s j).val - root (2 * gwidth keys - 1) (s * j)‖ ≤ 2 * u) ∧
    NonNegOrInf float64Zero ∧ ((lit M (1 : ℕ)).IsFin ∧ (lit M (1 : ℕ)).val ≤ 10 ^ 20 ∧
      1 / 10 ^ 30 ≤ (lit M (1 : ℕ)).val ∧ (lit M (1 : ℕ)).val ≤ 11 * 10 ^ 59) ∧
    (∀ l s, s ∈ lastError_exact (l ++ [false]) → s ≠ 0) ∧ (∀ s, s ∈ lastError_exact [false, true] → s ≠ 0) ∧
    ∃ v, v ∈ l3_bound keys M lastError_exact tw (C := 3) (n := 1) (fun _ _ _ => (float64Zero, float64Zero))
      (fun _ _ _ => float64Zero) (fun _ _ => lit M (1 : ℕ)) (fun _ => lit M (1 : ℕ)) (fun _ => lit M (1 : ℕ)) := by
  have H := rounded_roots M (2 * gwidth (fun _ : Fin 1 => (0 : ℤ × ℤ)) - 1)
  choose tw htw using H
  refine ⟨tw, ?_⟩
  intro keys
  have near : ∀ k, |(keys k).1| ≤ 100 ∧ |(keys k).2| ≤ 100 := fun _ => by norm_num [keys]
  have one := lit_nat M (n := 1) (by norm_num)
  have o1 : (0 : ℤ) ∈ lastError_exact [true] := show _ ↔ _ by simp
  have o2 : (0 : ℤ) ∈ lastError_exact [true, true] := show _ ↔ _ by simp
  refine ⟨near, fun a b _ => Subsingleton.elim a b, fun _ _ _ => rfl, htw, nonNegOrInf_zero, ⟨one.1, ?_⟩,
    fun l s h e => ?_, fun s h e => ?_,
    l3_bound.exists_result M o1 o2 tw keys (by norm_num) (by norm_num) (by norm_num) near _ _ _ _ _⟩
  · rw [one.2]; norm_num
  · exact Bool.false_ne_true ((show _ ↔ _ from h).1 e false (by simp))
  · exact Bool.false_ne_true ((show _ ↔ _ from h).1 e false (by simp))

/-- The balls of the weights and the values at a node: weight 1 without radius, `x = 0`, `q = 1`, `R = 1`. -/
lemma unit_data (M : ArithModel) : ∃ b : Ball 1, b.Data M ∧ b.Encl (fun _ => 1) ∧
    (∀ _nd : Fin 1, |(float64Zero : Float64Val).val - 0| ≤ 101 / 100 * u * 0) ∧
    (∀ _nd : Fin 1, |(lit M (1 : ℕ)).val - 1| ≤ 101 / 100 * u * 1) := by
  have one := lit_nat M (n := 1) (by norm_num)
  have v1 : (lit M (1 : ℕ)).val = 1 := one.2.trans (by norm_num)
  have zz : (float64Zero : Float64Val).val = 0 := val_float64Zero
  refine ⟨⟨fun _ => lit M (1 : ℕ), fun _ => float64Zero, fun _ => float64Zero⟩,
    ⟨fun _ => ⟨one.1, isFin_float64Zero, isFin_float64Zero⟩, fun _ => ?_, fun _ => zz.ge, fun _ => ?_, fun _ => ?_⟩,
    fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · rw [v1]; norm_num
  · have z0 : fabs float64Zero = float64Zero := by
      show (if float64Zero.val < 0 then float64Zero.neg else float64Zero) = float64Zero
      exact if_neg (by rw [zz]; exact lt_irrefl 0)
    obtain ⟨f1, e1⟩ := add_fits M one.1 (isFin_float64Zero) (by rw [v1]; norm_num) zz.ge (by rw [v1, zz]; norm_num)
    rw [v1, zz, add_zero, rn_one] at e1
    obtain ⟨f2, e2⟩ := add_fits M f1 (isFin_float64Zero) (by rw [e1]; norm_num) zz.ge (by rw [e1, zz]; norm_num)
    rw [e1, zz, add_zero, rn_one] at e2
    obtain ⟨fu, ulow, uup⟩ := UP_fin M
    have U1 : (1 : ℝ) ≤ (UP M).val := le_trans (by norm_num) ulow
    obtain ⟨f3, e3⟩ := mul_fits M f2 fu (by rw [e2]; norm_num) (le_trans zero_le_one U1) (by
      rw [e2, one_mul]; exact uup.trans (by norm_num))
    rw [e2, one_mul] at e3
    change _ ≤ (M.mul_rn (M.add_rn (M.add_rn (lit M (1 : ℕ)) (fabs float64Zero)) float64Zero) (UP M)).val
    have a := rn_mono M U1
    rw [rn_one] at a
    rw [z0, e3]
    exact le_trans (by norm_num) a
  · change (lit M (1 : ℕ)).val + |(float64Zero : Float64Val).val| + (float64Zero : Float64Val).val ≤ _
    rw [v1, zz]; norm_num
  · change (lit M (1 : ℕ)).val + (float64Zero : Float64Val).val - (float64Zero : Float64Val).val ≤ 1 ∧
      (1 : ℝ) ≤ (lit M (1 : ℕ)).val + (float64Zero : Float64Val).val + (float64Zero : Float64Val).val ∧
      (1 : ℝ) / 10 ^ 32 ≤ 1
    rw [v1, zz]; norm_num
  · rw [zz]; simp
  · rw [v1]
    simp only [sub_self, abs_zero, mul_one]
    exact mul_nonneg (by norm_num) u_nonneg

#print axioms l3_bound.contract
#print axioms l3_bound.exists_result
#print axioms cell_norms.contract
#print axioms cell_norms.exists_result

end adjoint.norms
