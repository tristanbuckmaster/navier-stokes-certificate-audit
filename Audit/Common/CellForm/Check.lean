import Audit.Common.CellForm.CheckData

/-!
# Tests of the definitions, part 3 of 3

1. `rows_single` (in `CheckLemmas.lean`): the single inequality of step 3 follows from the definitions.
2. `hypotheses_hold_together`: all hypotheses of the theorem of section 5 (`CellHyps`), and what the step theorems
   add to them (`Standing`, so a bounded true profile), hold together on one example that is not zero.

The example: the cell `[1,2] × [0,1]`, `m = 19`, `lmax = 1`, `J = 0`. The field `v = e_z`, `∇v = 0`. The model has the
four harmonics `±(1,0)`, `±(0,1)`, each `S_a = G_a = diag(1,−1,0)/100` and `W_a = O_a = e_r/100`, so there are band
labels, shifts between blocks and couplings of rows with other blocks. One hold. **Not tested:** an axis cell, a long
part, nonzero differences between the profile and the model, a field with a gradient, and nothing of the outside.

Test 2 is no evidence about the theorems themselves. It shows only that the hypotheses are not contradictory.
-/

namespace Common.CellForm.Check

open MeasureTheory Set Matrix Polynomial UnitAddTorus
open scoped ComplexConjugate InnerProductSpace ComplexOrder

noncomputable section

lemma part_opNorm (F : Finset Label) (hF : F ⊆ harm) (θ : Ang) :
    opNorm (∑ a ∈ F, wave a θ • (if a ∈ harm then ((1 / 100 : ℝ) : ℂ) • ofRealMat Dm else 0)) ≤ 1 / 10 := by
  rw [part_sum F hF, smul_smul, opNorm_smul', norm_mul, Complex.norm_real]
  have h1 := norm_sum_wave F hF θ
  have h2 : ‖(1 / 100 : ℝ)‖ = 1 / 100 := by rw [Real.norm_eq_abs]; norm_num
  rw [h2]
  have h3 : ‖∑ a ∈ F, wave a θ‖ * (1 / 100) * opNorm (ofRealMat Dm) ≤ 4 * (1 / 100) * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 (by norm_num)) opNorm_Dm (opNorm_nonneg _) (by norm_num)
  linarith

lemma part_norm (F : Finset Label) (hF : F ⊆ harm) (θ : Ang) :
    ‖∑ a ∈ F, wave a θ • (if a ∈ harm then ((1 / 100 : ℝ) : ℂ) • toVec er else 0)‖ ≤ 1 / 10 := by
  rw [part_sum F hF, smul_smul, norm_smul, norm_mul, Complex.norm_real, norm_er, mul_one]
  have h1 := norm_sum_wave F hF θ
  have h2 : ‖(1 / 100 : ℝ)‖ = 1 / 100 := by rw [Real.norm_eq_abs]; norm_num
  rw [h2]
  linarith

lemma h3s0 : H3shift N0 M0 := by
  intro d _
  have hF : ∀ (p : Label → Prop) [DecidablePred p], M0.harm.filter p ⊆ harm := fun p _ => Finset.filter_subset _ _
  refine ⟨by norm_num [N0], ae_of_all _ fun x θ => ?_, Or.inl (by norm_num [N0])⟩
  exact ⟨part_opNorm _ (hF _) θ, part_opNorm _ (hF _) θ, part_opNorm _ (hF _) θ, part_opNorm _ (hF _) θ,
    part_norm _ (hF _) θ, part_norm _ (hF _) θ⟩

lemma h4_0 : H4 N0 P0 M0 := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    ⟨aestronglyMeasurable_const, aestronglyMeasurable_const, aestronglyMeasurable_const,
      aestronglyMeasurable_const, aestronglyMeasurable_const, aestronglyMeasurable_const,
      aestronglyMeasurable_const, aestronglyMeasurable_const⟩, ae_of_all _ fun p => ?_,
    ae_of_all _ fun p => ?_, fun a _ => ae_of_all _ fun x => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dS, cS_eq, sub_self, add_zero]
    · rw [dG, cG_eq, sub_self, add_zero]
    · rw [dW, cW_eq, sub_self, add_zero]
    · rw [dO, cO_eq, sub_self, add_zero]
  · rw [opNorm_zero', norm_zero]
    norm_num [N0]
  · exact ⟨fun i j => hat_zero' a x, fun i j => hat_zero' a x, hat_zero' a x, hat_zero' a x⟩

lemma h5_0 : H5 N0 := by
  have hb : ∀ (c : Fin G0.nh) (ι : Label) (x : Pos), hat (G0.b c) ι x = if ι = 0 then ez else 0 :=
    fun _ ι x => hat_const (fun _ => ez) ι x
  have hg : ∀ (c : Fin G0.nh) (ι : Label) (x : Pos), hat (G0.g c) ι x = if ι = 0 then Eg else 0 :=
    fun _ ι x => hat_const (fun _ => Eg) ι x
  have e1 : (fun ι : Label => ∑ c, ∫ x, ‖hat (G0.b c) ι x - N0.bst c ι x‖ ^ 2 ∂C0.K.mu) = fun _ => 0 := by
    funext ι
    refine Finset.sum_eq_zero fun c _ => ?_
    have h : ∀ x, hat (G0.b c) ι x - N0.bst c ι x = 0 := fun x => by
      rw [hb]
      exact sub_self _
    simp only [h, norm_zero]
    simp
  have e2 : (fun ι : Label => ∑ c, ∫ x, ‖hat (G0.g c) ι x - N0.Xst c ι x‖ ^ 2 ∂C0.K.mu) = fun _ => 0 := by
    funext ι
    refine Finset.sum_eq_zero fun c _ => ?_
    have h : ∀ x, hat (G0.g c) ι x - N0.Xst c ι x = 0 := fun x => by
      rw [hg]
      exact sub_self _
    simp only [h, norm_zero]
    simp
  have hne : ∀ ι : Label, (0 : ℤ) < |ι.2| → ι ≠ 0 := by
    rintro ι h rfl
    simp at h
  refine
    { b_sq := fun _ => memLp_const ez
      g_sq := fun _ => memLp_const Eg
      cont := fun _ _ => ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩
      b_err := ?_
      g_err := ?_
      g_err_far := ?_
      Jh_le := le_rfl
      lb_le := Nat.zero_le _
      support := ?_
      stored := ?_
      γ_nonneg := fun _ _ => zero_le_one
      γ_pos := fun _ _ _ => one_pos }
  · rw [e1]
    exact ⟨summable_zero, by rw [tsum_zero]; exact le_rfl⟩
  · rw [e2]
    exact ⟨summable_zero, by rw [tsum_zero]; exact le_rfl⟩
  · have e : (fun ι : Label => if (N0.Jh : ℤ) < |ι.1|
        then ∑ c, ∫ x, ‖hat (G0.g c) ι x - N0.Xst c ι x‖ ^ 2 ∂C0.K.mu else 0) = fun _ => 0 := by
      funext ι
      rw [congrFun e2 ι, ite_self]
    rw [e, tsum_zero]
    exact le_rfl
  · intro c ι h
    have h0 : ι ≠ 0 := hne ι h
    refine ae_of_all _ fun x => ?_
    refine ⟨?_, ?_, ?_⟩
    · rw [hb, if_neg h0]
    · exact if_neg h0
    · rw [hg, if_neg h0]
  · intro c ι h
    have h0 : ι ≠ 0 := by
      rintro rfl
      exact h ⟨zero_mem_res, by simp⟩
    exact ae_of_all _ fun x => ⟨if_neg h0, if_neg h0⟩

lemma h2_0 : H2 N0 M0 := by
  intro ι _
  refine ae_of_all _ fun x => ?_
  exact ⟨⟨one_pos, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, le_rfl, fun s => le_rfl⟩

lemma h6_0 : H6 N0 M0 := by
  have hlow : ∀ ι, 0 ≤ low N0 ι ∧ low N0 ι ≤ 1 := by
    intro ι
    unfold low
    split_ifs <;> norm_num
  have hH0 : ∀ ι, H0 N0 ι = 0 := fun ι => by simp [H0, N0]
  have hH1 : ∀ ι, H1 N0 ι = 0 := fun ι => by simp [H1, gg', N0]
  have hH2 : ∀ ι, H2n N0 ι = 0 := fun ι => by simp [H2n, N0]
  have hH3 : ∀ ι, H3n N0 ι = 0 := fun ι => by simp [H3n, N0]
  have hH4 : ∀ ι, H4n N0 ι = 0 := fun ι => by simp [H4n, N0]
  have hgg : gg N0 = κ9 * (1 / 100) := rfl
  have k1 := kappa9_le
  have k2 := kappa9_nonneg
  refine ⟨fun ι _ => ?_, fun ι _ => ?_, fun ι hι => ?_⟩
  · have := hlow ι
    rw [hH2, hH3]
    simp only [N0] at this ⊢
    refine ⟨by norm_num, by linarith, by norm_num⟩
  · have hc := card_Dl ι.2
    have hc0 : (0 : ℝ) ≤ ((Dl G0 M0 ι.2).card : ℝ) := Nat.cast_nonneg _
    have hl := hlow ι
    have s1 : ∑ d ∈ Dl G0 M0 ι.2, N0.β0 * N0.Sd d = (Dl G0 M0 ι.2).card * (1 / 10) := by
      simp [N0, Finset.sum_const]
    have s2 : ∑ d ∈ Dl G0 M0 ι.2, N0.β0 * N0.κd d * N0.Gd d * N0.ℓ / 2 = (Dl G0 M0 ι.2).card * (3 / 20) := by
      have e : ∀ d, N0.β0 * N0.κd d * N0.Gd d * N0.ℓ / 2 = 3 / 20 := fun d => by norm_num [N0]
      simp [e, Finset.sum_const]
    have s3 : ∑ d ∈ Dl G0 M0 ι.2, N0.β0 * N0.κd d * N0.Gd d / (2 * N0.ℓ) = (Dl G0 M0 ι.2).card * (3 / 20) := by
      have e : ∀ d, N0.β0 * N0.κd d * N0.Gd d / (2 * N0.ℓ) = 3 / 20 := fun d => by norm_num [N0]
      simp [e, Finset.sum_const]
    rw [s1, s2, s3, hH0, hH1, hH4, hgg]
    have a1 : N0.eS = 1 / 100 := rfl
    have a2 : N0.L = 1 := rfl
    have a3 : N0.ℓ = 1 := rfl
    have a4 : N0.xω ι = 1 := rfl
    have a5 : N0.xs ι = 1 := rfl
    have a6 : N0.xv ι = 1 := rfl
    have a7 : N0.υ = 1 := rfl
    have a8 : N0.υf ι = 1 := rfl
    have a9 : N0.υb = 1 := rfl
    have a10 : N0.Υ = 1 := rfl
    have a11 : N0.ups ι = 5 := rfl
    rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [div_one, div_one, div_one]
    linarith [hl.2]
  · have h := (mem_res ι).mp hι
    refine ⟨⟨zero_le_one, fun _ => one_pos⟩, ?_, ?_⟩
    · show |(201 / 100 : ℝ) - 2 / 19 * ((19 : ℕ) : ℝ)| ≤ 1 / 100
      rw [abs_le]
      norm_num
    · show (1 / 100 : ℝ) * |2 * (ι.2 : ℝ) - ι.1| ≤ 1 / 50
      have a : |2 * (ι.2 : ℝ) - ι.1| ≤ 2 := by
        have b1 : (-1 : ℝ) ≤ ι.2 := by exact_mod_cast h.2.1
        have b2 : (ι.2 : ℝ) ≤ 1 := by exact_mod_cast h.2.2
        rw [h.1, Int.cast_zero, sub_zero, abs_le]
        constructor <;> linarith
      linarith

lemma h7_0 : H7 N0 := by
  intro ι _
  have hH0 : H0 N0 ι = 0 := by simp [H0, N0]
  have hH1 : H1 N0 ι = 0 := by simp [H1, gg', N0]
  have hgg : gg N0 = κ9 * (1 / 100) := rfl
  have k1 := kappa9_le
  have k2 := kappa9_nonneg
  have hMr : ∀ c : ℝ, c ≤ 0 → Mr C0 c ≤ 0 := by
    intro c hc
    have e1 : C0.K.rlow = 1 := by norm_num [Rect.rlow, C0]
    have e2 : C0.K.rup = 2 := by norm_num [Rect.rup, C0]
    unfold Mr
    rw [e1, e2]
    exact max_le (by linarith) (by linarith)
  have hW : N0.lam - aω2 N0 ι ≤ 0 := by
    unfold aω2
    rw [hH0]
    norm_num [N0]
  have hS : N0.κ7 * (N0.g0 + N0.g1) * N0.ℓ / 2 - aS2 N0 ι ≤ 0 := by
    unfold aS2
    rw [hH1, hgg]
    have a : N0.aS ι = 9 := rfl
    have b : N0.L = 1 := rfl
    have c : N0.κ7 * (N0.g0 + N0.g1) * N0.ℓ / 2 = 2 := by norm_num [N0]
    rw [a, b, c]
    linarith
  have hV : N0.κ7 * (N0.g0 + N0.g1) / N0.ℓ / 2 - aV2 N0 ι ≤ 0 := by
    unfold aV2
    rw [hH1, hgg]
    have a : N0.aV ι = 9 := rfl
    have b : N0.ℓ = 1 := rfl
    have c : N0.κ7 * (N0.g0 + N0.g1) / N0.ℓ / 2 = 2 := by norm_num [N0]
    rw [c, a, b, div_one]
    linarith
  have hr : ∀ j : ℕ, lamr C0 j = 4 * j * (j + 1) := by
    intro j
    unfold lamr
    rw [if_neg (by norm_num [C0])]
    norm_num [C0]
  have hz : ∀ j : ℕ, lamz C0 j = 4 * j * (j + 1) := by
    intro j
    unfold lamz
    norm_num [C0]
  have hmin : min (lamr C0 (N0.Q + 1)) (lamz C0 (N0.Q + 1)) = 120 := by
    have e : N0.Q + 1 = 5 := rfl
    rw [e, hr, hz, min_self]
    norm_num
  have hV80 : LamV N0 = 80 := by
    unfold LamV
    have e : N0.Q = 4 := rfl
    rw [e, hr, hz, min_self]
    norm_num
  have e1 : C0.K.rlow = 1 := by norm_num [Rect.rlow, C0]
  have e2 : C0.K.r₂ = 2 := rfl
  have hLam : 120 ≤ Lam N0 ι := by
    unfold Lam
    rw [hmin, e1, e2, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hLamW : 0 ≤ LamW N0 ι := by
    unfold LamW
    rw [hmin, e1, e2, one_mul]
    positivity
  refine ⟨hMr _ hW, hMr _ hS, hMr _ hV, ?_, ?_, one_pos, one_pos, one_pos, one_pos⟩
  · show max 0 ((0 : ℝ) + 1 + 1) ≤ 2
    norm_num
  · have m : max 0 (Mr C0 (N0.lam - aω2 N0 ι) - N0.eω ι * LamW N0 ι) = 0 := by
      have a : N0.eω ι = 1 := rfl
      rw [a, one_mul]
      exact max_eq_left (by linarith [hMr _ hW])
    rw [m, hV80]
    show (0 : ℝ) + 2 * 0 + 1 + 1 + 1 + 2 / 80 ≤ 1 * Lam N0 ι
    linarith

lemma card_blocks : (Blocks G0).card = 3 := by decide

lemma h8_0 : H8 N0 M0 := by
  refine ⟨fun _ _ => rfl, fun _ _ => 1, fun _ _ => ⟨rfl, one_pos⟩, fun ι _ => ?_⟩
  intro near far
  have hfar : far = ∅ := Finset.filter_eq_empty_iff.mpr fun h _ hh => by
    exact Bool.noConfusion hh.2
  have hn : (near.card : ℝ) ≤ 3 := by
    have : near.card ≤ 3 := (Finset.card_filter_le _ _).trans card_blocks.le
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ near.card := Nat.cast_nonneg _
  have s : ∑ _h ∈ near, (1 / 10 : ℝ) = near.card * (1 / 10) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have k1 := kappa9_le
  have k2 := kappa9_nonneg
  have hk : κ9 * (near.card * (1 / 10)) ≤ 1 := by
    have : κ9 * (near.card * (1 / 10)) ≤ 3 / 2 * (3 * (1 / 10)) :=
      mul_le_mul k1 (by linarith) (by positivity) (by norm_num)
    linarith
  rw [hfar]
  simp only [Finset.sum_empty, mul_zero]
  have a1 : ∀ d, N0.σd d = 1 / 10 := fun _ => rfl
  have a2 : ∀ d, N0.γd d = 1 / 10 := fun _ => rfl
  simp only [a1, a2, mul_one, div_one, s]
  have b1 : N0.yn0 ι = 1 := rfl
  have b2 : N0.yn1 ι = 1 := rfl
  have b3 : N0.yn2 ι = 1 := rfl
  have b4 : N0.y0 ι = 1 := rfl
  have b5 : N0.y1 ι = 1 := rfl
  have b6 : N0.y2 ι = 1 := rfl
  rw [b1, b2, b3, b4, b5, b6, sub_self]
  exact ⟨by linarith, hk, hk, le_rfl, le_rfl, le_rfl⟩

lemma h9_0 : H9 N0 M0 := by
  have hw : ∑ _a ∈ M0.harm, (1 / 5 : ℝ) ≤ 19 / 20 := by
    have e : M0.harm = harm := rfl
    rw [e, Finset.sum_const, harm_card]
    norm_num
  refine
    { α_nonneg := fun _ _ _ _ => by norm_num [N0]
      α_sum := fun _ _ => ?_
      α_pos := fun _ _ _ _ _ => by norm_num [N0]
      w_pos := fun _ _ _ _ => by norm_num [N0]
      wS_sum := fun _ _ => hw
      wV_sum := fun _ _ => hw
      θ_pos := by norm_num [N0]
      θ_lt := by norm_num [N0] }
  show ∑ _l ∈ Blocks G0, (1 / 3 : ℝ) ≤ 1
  rw [Finset.sum_const, card_blocks]
  norm_num

lemma band_shape (b : Label) (hb : b ∈ band G0 C0 M0) : b.1 = 1 ∨ b.1 = -1 := by
  unfold band at hb
  rw [Finset.mem_filter, Finset.mem_image] at hb
  obtain ⟨⟨⟨j, a⟩, hp, rfl⟩, hnr, hl⟩ := hb
  rw [Finset.mem_product] at hp
  obtain ⟨hj, ha⟩ := hp
  have hj' := (mem_res j).mp hj
  have ha' : a ∈ harm := ha
  simp only [harm, Finset.mem_insert, Finset.mem_singleton] at ha'
  have hl' : -1 ≤ (j + a).2 ∧ (j + a).2 ≤ 1 := abs_le.mp hl
  rcases ha' with rfl | rfl | rfl | rfl
  · left
    show j.1 + 1 = 1
    omega
  · right
    show j.1 + -1 = -1
    omega
  · exact absurd ((mem_res _).mpr ⟨show j.1 + 0 = 0 by omega, hl'⟩) hnr
  · exact absurd ((mem_res _).mpr ⟨show j.1 + -0 = 0 by omega, hl'⟩) hnr

lemma band_nonempty : ((1, 0) : Label) ∈ band G0 C0 M0 := by
  unfold band
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨((0, 0), (1, 0)), Finset.mem_product.mpr ⟨zero_mem_res, ?_⟩, rfl⟩, ?_, by decide⟩
  · show ((1, 0) : Label) ∈ harm
    decide
  · rw [mem_res]
    decide

lemma h10_0 : H10 N0 M0 := by
  intro b hb
  have hk : |(kOf G0.m b : ℝ)| = 19 := by
    rcases band_shape b hb with h | h <;> simp [kOf, h, G0]
  have hk' : |kOf G0.m b| = 19 := by exact_mod_cast hk
  refine ⟨by rw [hk']; norm_num, one_pos, ?_⟩
  have hH0 : H0 N0 b = 0 := by simp [H0, N0]
  have hH1 : H1 N0 b = 0 := by simp [H1, gg', N0]
  have hH2 : H2n N0 b = 0 := by simp [H2n, N0]
  have hH3 : H3n N0 b = 0 := by simp [H3n, N0]
  have hgg : gg N0 = κ9 * (1 / 100) := rfl
  have k1 := kappa9_le
  have k2 := kappa9_nonneg
  have hlow : 0 ≤ low N0 b ∧ low N0 b ≤ 1 := by
    unfold low
    split_ifs <;> norm_num
  have hs : aS1 N0 b = 10 - κ9 * (1 / 100) - low N0 b := by
    unfold aS1
    rw [hH1, hgg]
    show 10 - (κ9 * (1 / 100) + 0) * 1 - 1 * low N0 b = _
    ring
  have hw : aω1 N0 b = 10 - 1 / 100 - 2 * (1 / 100) ^ 2 := by
    unfold aω1
    rw [hH0, hH2]
    show 10 - 1 / 100 - 2 * 1 * (1 / 100) ^ 2 - 0 - 0 = _
    ring
  have hv : aV1 N0 b = 10 - κ9 * (1 / 100) - 2 * (1 / 100) ^ 2 := by
    unfold aV1
    rw [hH1, hH3, hgg]
    show 10 - (κ9 * (1 / 100) + 0) / 1 - 2 * 1 * (1 / 100) ^ 2 - 0 = _
    ring
  show (1 : ℝ) ≤ Wband N0 b
  unfold Wband
  simp only [hk, hs, hw, hv]
  have a1 : N0.e b = 1 := rfl
  have a2 : N0.eω b = 1 := rfl
  have a3 : N0.κ7 = 2 := rfl
  have a4 : N0.g1 = 1 := rfl
  have a5 : N0.g0 = 1 := rfl
  have a6 : N0.ℓ = 1 := rfl
  have a7 : N0.lam = 1 := rfl
  have a8 : C0.K.r₂ = 2 := rfl
  rw [a1, a2, a3, a4, a5, a6, a7, a8]
  have m1 : max 0 (1 - (10 - 1 / 100 - 2 * (1 / 100) ^ 2) - 1 * (19 - 1) ^ 2 / (2 : ℝ) ^ 2) = 0 :=
    max_eq_left (by norm_num)
  have m2 : max 0 ((2 : ℝ) * 1 / 1 / 2 - (10 - κ9 * (1 / 100) - 2 * (1 / 100) ^ 2)) = 0 :=
    max_eq_left (by norm_num; linarith)
  rw [m1, m2]
  norm_num
  linarith [hlow.2]

lemma h11_0 : H11 N0 where
  ℓ_pos := one_pos
  β0_pos := one_pos
  Υ_pos := one_pos
  bounds := by norm_num [N0]
  υ := ⟨zero_le_one, fun _ => one_pos⟩
  L := ⟨zero_le_one, fun _ => one_pos⟩
  β' := ⟨le_rfl, fun h => by simp [N0] at h⟩
  υL := ⟨le_rfl, fun h => by simp [N0] at h⟩
  υH := ⟨le_rfl, fun h => by simp [N0] at h⟩
  υb := ⟨zero_le_one, fun _ => one_pos⟩
  γo := ⟨zero_le_one, fun _ => one_pos⟩
  γD := ⟨zero_le_one, fun _ => one_pos⟩

lemma h12_0 : H12 N0 M0 := fun _ _ _ _ _ _ => PosDef.one

lemma cellHyps0 : CellHyps N0 U0 P0 M0 t0 where
  field := field0
  gradp := fun _ _ => memLp_const 0
  meas := meas0
  model := model0
  tau := fun _ _ => one_pos
  box := box0
  tests := tests0
  rep := rep0
  h2 := h2_0
  weights := weights0
  h3 := h3t0
  h3p := h3p0
  h3s := h3s0
  h4 := h4_0
  h5 := h5_0
  h6 := h6_0
  h7 := h7_0
  h8 := h8_0
  h9 := h9_0
  h10 := h10_0
  h11 := h11_0
  h12 := h12_0

/-- **Test 2.** The hypotheses of the theorem of section 5 and of its steps hold together, on an example that is not
zero: a nonzero field and unknowns, a nonzero hold, a model with four harmonics, and band labels. -/
theorem hypotheses_hold_together :
    ∃ (G : Globals) (C : CellSpec) (N : Num G C) (U : Fld) (P : Profile) (Mo : Model)
      (t : (j : Label) → Unk N j),
      CellHyps N U P Mo t ∧ Standing N U P Mo ∧ XiOk G C ∧ (∀ p, U.v p ≠ 0) ∧ t 0 ≠ 0 ∧ Mo.harm.card = 4 ∧
        (∀ x, Mo.W (1, 0) x ≠ 0) ∧ (band G C Mo).Nonempty ∧ 0 < G.nh := by
  refine ⟨G0, C0, N0, U0, P0, M0, t0, cellHyps0, ⟨box0, field0, meas0, bdd0, model0, weights0⟩, ?_, ?_, ?_,
    harm_card, ?_, ⟨_, band_nonempty⟩, Nat.one_pos⟩
  · intro c ι
    refine ⟨memLp_const _, fun h => ae_of_all _ fun x => ?_⟩
    have h0 : ι ≠ 0 := fun e => h (e ▸ zero_mem_res)
    exact if_neg h0
  · exact fun _ => ez_ne
  · intro h
    have := congrFun h (Sum.inr ⟨0, Nat.one_pos⟩)
    exact one_ne_zero this
  · intro x h
    have h1 : ((1, 0) : Label) ∈ harm := by decide
    have h4 : M0.W (1, 0) x = ((1 / 100 : ℝ) : ℂ) • toVec er := by
      simp only [M0]
      rw [if_pos h1]
    have h2 : ((1 / 100 : ℝ) : ℂ) • toVec er = 0 := h4.symm.trans h
    have h3 := congrArg norm h2
    rw [norm_smul, norm_er, mul_one, norm_zero, Complex.norm_real, Real.norm_eq_abs] at h3
    norm_num at h3

end

end Common.CellForm.Check
