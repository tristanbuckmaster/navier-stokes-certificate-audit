import Audit.adjoint.NormsCellSmall

/-!
# `cell_norms`, lines 224-225: one mode of one test field

The stored `sq[j, k]`, if finite, bounds `Σ_n W(n) Σ_c factor_c(n) |z_c(n, k)|^2`, and all numbers that enter are finite.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus root norm_root)
open adjoint.norms_stage (UP)
open adjoint.norms.NC

namespace adjoint.norms

namespace NC

lemma mode_sq (M : ArithModel) {n : ℕ} (nodes : n ≤ 10000) {qh : Fin n → Float64Val} {w_sq : Ball n} {q : Fin n → ℝ}
    (q1 : ∀ nd, 1 / 10 ^ 8 ≤ q nd ∧ q nd ≤ 1) (hq : ∀ nd, |(qh nd).val - q nd| ≤ 101 / 100 * u * q nd)
    (data_sq : w_sq.Data M) {W : Fin n → ℝ} (enc : w_sq.Encl W)
    {mid : Fin 3 → Fin n → ComplexF} {rad : Fin 3 → Fin n → Float64Val} (rad_nn : ∀ c nd, NonNegOrInf (rad c nd))
    {z : Fin 3 → Fin n → ℂ}
    (encl : ∀ c nd, (mid c nd).IsFin → (rad c nd).IsFin →
      ‖z c nd - (mid c nd).val‖ ≤ (rad c nd).val + 2 ^ (-1072 : ℤ))
    {μ : Fin 3 → Fin n → Float64Val} (hμ : ∀ c nd, μ c nd ∈ torch_modulus (mid c nd))
    {t : Fin n → Float64Val}
    (ht : ∀ nd, t nd ∈ Assume.torch.sum M fun c : Fin 3 => sqterm M (amp M (μ c nd) (rad c nd)) (cw3 M qh c nd))
    {s : Float64Val} (hs : s ∈ Assume.torch.sum M fun nd : Fin n => M.mul_rn (t nd) (weight M w_sq nd))
    (f : s.IsFin) :
    (∀ c nd, (mid c nd).IsFin ∧ (rad c nd).IsFin) ∧ 0 ≤ s.val ∧
      ∑ nd, W nd * ∑ c, c3 q c nd * ‖z c nd‖ ^ 2 ≤ (1 - 3 / 10 ^ 10) * s.val + 1 / 10 ^ 250 / 10 ^ 7 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have es : etaMin ≤ 1 / 10 ^ 250 / 10 ^ 73 := eta_le
  have F := fun c nd => cw3_ok M q1 hq c nd
  have Fnn : ∀ c nd, NonNegOrInf (cw3 M qh c nd) := fun c nd =>
    nonNegOrInf_of_fin (F c nd).1 (le_trans (mul_nonneg (by norm_num) (F c nd).2.1) (F c nd).2.2.1)
  have WO := fun nd => weight_ok M data_sq nd
  have wnn : ∀ nd, NonNegOrInf (weight M w_sq nd) := fun nd =>
    nonNegOrInf_of_fin (WO nd).1 (le_trans (by norm_num) (WO nd).2.1)
  have W30 : ∀ nd, 1 / 10 ^ 32 ≤ W nd ∧ (1 + 8 / 10 ^ 10) * W nd ≤ (weight M w_sq nd).val ∧ W nd ≤ 10 ^ 60 :=
    fun nd => (WO nd).2.2.2 W enc
  have W0 : ∀ nd, 0 ≤ W nd := fun nd => le_trans (by norm_num) (W30 nd).1
  have AL := fun c nd => amp_low M (hμ c nd) (rad_nn c nd)
  let A : Fin 3 → Fin n → Float64Val := fun c nd => amp M (μ c nd) (rad c nd)
  have Tnn : ∀ nd c, NonNegOrInf (sqterm M (A c nd) (cw3 M qh c nd)) := fun nd c =>
    nonNegOrInf_mul_rn M (sq_nni M _) (Fnn c nd)
  have tnn : ∀ nd, NonNegOrInf (t nd) := fun nd => (Assume.torch.sum_lower M (ht nd) fun c => Tnn nd c).1
  have vnn : ∀ nd, NonNegOrInf (M.mul_rn (t nd) (weight M w_sq nd)) := fun nd =>
    nonNegOrInf_mul_rn M (tnn nd) (wnn nd)
  obtain ⟨fv, sq0, up⟩ := sum_up M nodes (hs) vnn f
  have ft : ∀ nd, (t nd).IsFin := fun nd => (mul_rn_isFin_args M (fv nd)).1
  have node : ∀ nd, (∀ c, (mid c nd).IsFin ∧ (rad c nd).IsFin) ∧
      W nd * ∑ c, c3 q c nd * ‖z c nd‖ ^ 2 ≤
        (1 - 1 / 10 ^ 9) * (M.mul_rn (t nd) (weight M w_sq nd)).val + (36 * 10 ^ 60 + 1) * etaMin := by
    intro nd
    have term : ∀ c, (sqterm M (A c nd) (cw3 M qh c nd)).IsFin →
        ((mid c nd).IsFin ∧ (rad c nd).IsFin) ∧
        c3 q c nd * ‖z c nd‖ ^ 2 ≤
          (1 - 6 / 10 ^ 10) * (sqterm M (A c nd) (cw3 M qh c nd)).val + 4 * etaMin := by
      intro c fT
      have al := AL c nd
      have fA : (A c nd).IsFin := (mul_rn_isFin_args M (mul_rn_isFin_args M fT).1).1
      obtain ⟨fr, fm, hz⟩ := al.2 fA
      have loss : (2 : ℝ) ^ (-1072 : ℤ) ≤ 2 ^ (-1070 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      have b := (term_low M al.1 (F c nd) (by norm_num) (norm_nonneg _)
        (fun _ => hz (z c nd) ((encl c nd fm fr).trans (add_le_add le_rfl loss))) fT).2
      refine ⟨⟨fm, fr⟩, b.trans (le_of_eq ?_)⟩
      ring
    obtain ⟨fT, -⟩ := (Assume.torch.sum_lower M (ht nd) (Tnn nd)).2 (ft nd)
    have cl := comp_low M (show 3 ≤ 9 by norm_num) (X := fun c => c3 q c nd * ‖z c nd‖ ^ 2)
      (τ := 4 * etaMin) (by linarith) (Tnn nd) (fun c f => (term c f).2) (ht nd) (ft nd)
    refine ⟨fun c => (term c (fT c)).1, ?_⟩
    obtain ⟨-, G⟩ := cl
    have t0 : 0 ≤ (t nd).val := (tnn nd).2 (ft nd)
    have w0 : 0 ≤ (weight M w_sq nd).val := le_trans (by norm_num) (WO nd).2.1
    have vlow : (1 - u) * ((t nd).val * (weight M w_sq nd).val) - etaMin / 2 ≤
        (M.mul_rn (t nd) (weight M w_sq nd)).val := mul_low M (fv nd) t0 w0 le_rfl le_rfl
    set v := (M.mul_rn (t nd) (weight M w_sq nd)).val with hv
    set tv := (t nd).val with htv
    set wv := (weight M w_sq nd).val with hwv
    have Ww := (W30 nd).2.1
    have a := mul_le_mul_of_nonneg_left G (W0 nd)
    have WW : W nd ≤ (1 - 7 / 10 ^ 10) * wv := by
      have k1 : (1 : ℝ) ≤ (1 - 7 / 10 ^ 10) * (1 + 8 / 10 ^ 10) := by norm_num
      have b := mul_le_mul_of_nonneg_right k1 (W0 nd)
      have c := mul_le_mul_of_nonneg_left Ww (show (0 : ℝ) ≤ 1 - 7 / 10 ^ 10 by norm_num)
      linarith
    have b : W nd * ((1 - 4 / 10 ^ 10) * tv) ≤ (1 - 1 / 10 ^ 9) * v + etaMin := by
      have c := mul_le_mul_of_nonneg_right WW (show 0 ≤ (1 - 4 / 10 ^ 10) * tv from mul_nonneg (by norm_num) t0)
      have inv : (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by rw [hu]; norm_num
      have d : tv * wv ≤ (1 + 2 * u) * (v + etaMin / 2) := by
        have g := mul_le_mul_of_nonneg_right inv (mul_nonneg t0 w0)
        have i := mul_le_mul_of_nonneg_left (show (1 - u) * (tv * wv) ≤ v + etaMin / 2 by linarith)
          (show 0 ≤ 1 + 2 * u by linarith)
        linarith
      have v0 : 0 ≤ v := (vnn nd).2 (fv nd)
      have e : (1 - 7 / 10 ^ 10) * wv * ((1 - 4 / 10 ^ 10) * tv) =
          (1 - 7 / 10 ^ 10) * (1 - 4 / 10 ^ 10) * (tv * wv) := by ring
      have g := mul_le_mul_of_nonneg_left d
        (show (0 : ℝ) ≤ (1 - 7 / 10 ^ 10) * (1 - 4 / 10 ^ 10) by norm_num)
      have k1 : (1 - 7 / 10 ^ 10) * (1 - 4 / 10 ^ 10) * (1 + 2 * u) ≤ (1 - 1 / 10 ^ 9 : ℝ) := by
        rw [hu]; norm_num
      have i := mul_le_mul_of_nonneg_right k1 (show 0 ≤ v + etaMin / 2 by linarith)
      have l : (1 - 1 / 10 ^ 9) * (etaMin / 2) ≤ etaMin := by
        have := mul_le_of_le_one_left (show 0 ≤ etaMin / 2 by linarith) (show (1 - 1 / 10 ^ 9 : ℝ) ≤ 1 by norm_num)
        linarith
      linarith
    have c : W nd * (9 * (4 * etaMin)) ≤ 10 ^ 60 * (36 * etaMin) := by
      have := mul_le_mul_of_nonneg_right (W30 nd).2.2 (show 0 ≤ 36 * etaMin by linarith)
      linarith
    have d : W nd * ((1 - 4 / 10 ^ 10) * tv + 9 * (4 * etaMin)) =
        W nd * ((1 - 4 / 10 ^ 10) * tv) + W nd * (9 * (4 * etaMin)) := by ring
    have e : (36 * 10 ^ 60 + 1) * etaMin = 10 ^ 60 * (36 * etaMin) + etaMin := by ring
    linarith
  refine ⟨fun c nd => (node nd).1 c, sq0, ?_⟩
  refine (Finset.sum_le_sum fun nd _ => (node nd).2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have a := mul_le_mul_of_nonneg_left up (show (0 : ℝ) ≤ 1 - 1 / 10 ^ 9 by norm_num)
  have b : (1 - 1 / 10 ^ 9) * ((1 + 2 / 10 ^ 12) * s.val) ≤ (1 - 3 / 10 ^ 10) * s.val := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) sq0
  have c : (n : ℝ) * ((36 * 10 ^ 60 + 1) * etaMin) ≤ 1 / 10 ^ 250 / 10 ^ 7 := by
    have d : (n : ℝ) * ((36 * 10 ^ 60 + 1) * etaMin) ≤ 10000 * ((36 * 10 ^ 60 + 1) * etaMin) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast nodes) (mul_nonneg (by norm_num) e0)
    have g := mul_le_mul_of_nonneg_left es (show (0 : ℝ) ≤ 10000 * (36 * 10 ^ 60 + 1) by norm_num)
    refine d.trans (le_trans (le_of_eq (by ring)) (g.trans ?_))
    norm_num
  linarith

end NC

end adjoint.norms
