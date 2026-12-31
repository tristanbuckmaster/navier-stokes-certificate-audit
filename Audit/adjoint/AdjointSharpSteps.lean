import Audit.adjoint.AdjointSharpLemmas
import Audit.adjoint.AdjointSharpSums
import Audit.adjoint.AdjointCellRemainderProof

/-!
The estimates of one block that the proof of `cell_bounds.sharp.contract` (`AdjointSharpProof.lean`) uses.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra arith.fma_products arith.kernels.fma_product

namespace cell_bounds

/-- The exact `gradient_transpose` is at most the sum of the sizes of `z` times the sum of the sizes of the twelve
slots. -/
lemma exact_size {w AW : Fin 16 → ℝ} {z AZ : Fin 3 → ℝ} {x q : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (q0 : 0 ≤ q)
    (q1 : q ≤ 1) (wA : ∀ i, |w i| ≤ AW i) (zA : ∀ i, |z i| ≤ AZ i) (c : Fin 3) :
    |gradient_transpose_exact w z x q c| ≤ (AZ 0 + AZ 1 + AZ 2) * twelve AW := by
  have AW0 : ∀ i, 0 ≤ AW i := fun i => (abs_nonneg _).trans (wA i)
  have AZ0 : ∀ i, 0 ≤ AZ i := fun i => (abs_nonneg _).trans (zA i)
  have xx : |x| ≤ 1 := by rw [abs_of_nonneg x0]; exact x1
  have qq : |q| ≤ 1 := by rw [abs_of_nonneg q0]; exact q1
  have tm : ∀ a b A B : ℝ, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun a b A B ha hb => by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have one : ∀ a b A : ℝ, |a| ≤ 1 → |b| ≤ A → |a * b| ≤ A := fun a b A ha hb => by
    have := tm a b 1 A ha hb
    rwa [one_mul] at this
  have add : ∀ a b A B : ℝ, |a| ≤ A → |b| ≤ B → |a + b| ≤ A + B := fun a b A B ha hb =>
    (abs_add_le a b).trans (add_le_add ha hb)
  have sub : ∀ a b A B : ℝ, |a| ≤ A → |b| ≤ B → |a - b| ≤ A + B := fun a b A B ha hb =>
    (abs_sub a b).trans (add_le_add ha hb)
  have P : ∀ i j, 0 ≤ AZ i * AW j := fun i j => mul_nonneg (AZ0 i) (AW0 j)
  unfold twelve
  match c with
  | 0 =>
    change |w 1 * z 0 + q * (w 4 * z 1 + w 7 * z 2)| ≤ _
    have h := add _ _ _ _ (tm _ _ _ _ (wA 1) (zA 0))
      (one q _ _ qq (add _ _ _ _ (tm _ _ _ _ (wA 4) (zA 1)) (tm _ _ _ _ (wA 7) (zA 2))))
    refine h.trans ?_
    simp only [mul_add, add_mul]
    linarith only [P 0 0, P 0 1, P 0 2, P 0 3, P 0 4, P 0 5, P 0 6, P 0 7, P 0 8, P 0 10, P 0 11, P 0 15,
      P 1 0, P 1 1, P 1 2, P 1 3, P 1 4, P 1 5, P 1 6, P 1 7, P 1 8, P 1 10, P 1 11, P 1 15,
      P 2 0, P 2 1, P 2 2, P 2 3, P 2 4, P 2 5, P 2 6, P 2 7, P 2 8, P 2 10, P 2 11, P 2 15]
  | 1 =>
    change |(x * w 3 + w 0 - q * w 5) * z 1 + (x * w 6 - q * w 8) * z 2 - (w 2 + w 3) * z 0| ≤ _
    have h := sub _ _ _ _ (add _ _ _ _
      (tm _ _ _ _ (sub _ _ _ _ (add _ _ _ _ (one x _ _ xx (wA 3)) (wA 0)) (one q _ _ qq (wA 5))) (zA 1))
      (tm _ _ _ _ (sub _ _ _ _ (one x _ _ xx (wA 6)) (one q _ _ qq (wA 8))) (zA 2)))
      (tm _ _ _ _ (add _ _ _ _ (wA 2) (wA 3)) (zA 0))
    refine h.trans ?_
    simp only [mul_add, add_mul]
    linarith only [P 0 0, P 0 1, P 0 2, P 0 3, P 0 4, P 0 5, P 0 6, P 0 7, P 0 8, P 0 10, P 0 11, P 0 15,
      P 1 0, P 1 1, P 1 2, P 1 3, P 1 4, P 1 5, P 1 6, P 1 7, P 1 8, P 1 10, P 1 11, P 1 15,
      P 2 0, P 2 1, P 2 2, P 2 3, P 2 4, P 2 5, P 2 6, P 2 7, P 2 8, P 2 10, P 2 11, P 2 15]
  | 2 =>
    change |(w 15 - w 6) * z 0 + (w 10 - x * w 6) * z 1 + (w 11 + w 0 + x * w 3) * z 2| ≤ _
    have h := add _ _ _ _ (add _ _ _ _
      (tm _ _ _ _ (sub _ _ _ _ (wA 15) (wA 6)) (zA 0))
      (tm _ _ _ _ (sub _ _ _ _ (wA 10) (one x _ _ xx (wA 6))) (zA 1)))
      (tm _ _ _ _ (add _ _ _ _ (add _ _ _ _ (wA 11) (wA 0)) (one x _ _ xx (wA 3))) (zA 2))
    refine h.trans ?_
    simp only [mul_add, add_mul]
    linarith only [P 0 0, P 0 1, P 0 2, P 0 3, P 0 4, P 0 5, P 0 6, P 0 7, P 0 8, P 0 10, P 0 11, P 0 15,
      P 1 0, P 1 1, P 1 2, P 1 3, P 1 4, P 1 5, P 1 6, P 1 7, P 1 8, P 1 10, P 1 11, P 1 15,
      P 2 0, P 2 1, P 2 2, P 2 3, P 2 4, P 2 5, P 2 6, P 2 7, P 2 8, P 2 10, P 2 11, P 2 15]

/-- `c / 10^m <= 1 / 10^n` without evaluating the powers. -/
lemma tiny_le (c : ℝ) (k m n : ℕ) (h : c ≤ 10 ^ k) (e : k + n ≤ m) : c * (1 / 10 ^ m) ≤ 1 / 10 ^ n := by
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc c * 10 ^ n ≤ 10 ^ k * 10 ^ n := mul_le_mul_of_nonneg_right h (by positivity)
    _ = (10 : ℝ) ^ (k + n) := (pow_add _ _ _).symm
    _ ≤ 10 ^ m := pow_le_pow_right₀ (by norm_num) e

/-- A held sum of terms `>= 0` against the exact sum. -/
lemma sum_low15 (M : ArithModel) {m : ℕ} (hm : m ≤ 16) {f : Fin m → Float64Val} {r : Float64Val}
    (hr : r ∈ Assume.torch.sum M f) (hf : ∀ i, NonNegOrInf (f i)) :
    NonNegOrInf r ∧ (r.IsFin → (∀ i, (f i).IsFin) ∧ 0 ≤ ∑ i, (f i).val ∧ (1 - u) ^ 15 * ∑ i, (f i).val ≤ r.val) := by
  have s := Assume.torch.sum_lower M hr hf
  refine ⟨s.1, fun fin => ?_⟩
  obtain ⟨ff, low⟩ := s.2 fin
  have E0 : 0 ≤ ∑ i, (f i).val := Finset.sum_nonneg fun i _ => (hf i).2 (ff i)
  refine ⟨ff, E0, le_trans (mul_le_mul_of_nonneg_right ?_ E0) low⟩
  exact pow_le_pow_of_le_one one_sub_u_nonneg one_sub_u_le_one (by omega)

lemma sharp_mul_low (M : ArithModel) {a b : Float64Val} {Ea Eb : ℝ} {k l : ℕ} (kl : k + l + 1 ≤ 29) (Ea0 : 0 ≤ Ea)
    (Eb0 : 0 ≤ Eb) (a0 : 0 ≤ a.val) (b0 : 0 ≤ b.val) (al : (1 - u) ^ k * Ea ≤ a.val)
    (bl : (1 - u) ^ l * Eb ≤ b.val) (f : (M.mul_rn a b).IsFin) :
    0 ≤ (M.mul_rn a b).val ∧ (1 - u) ^ 29 * (Ea * Eb) - etaMin / 2 ≤ (M.mul_rn a b).val := by
  have c0 := one_sub_u_nonneg
  have v : (M.mul_rn a b).val = M.rn (a.val * b.val) := mul_rn_val M f
  have low := rn_ge M (mul_nonneg a0 b0)
  rw [← v] at low
  refine ⟨v ▸ rn_nonneg M (mul_nonneg a0 b0), ?_⟩
  have h1 := mul_le_mul al bl (mul_nonneg (pow_nonneg c0 l) Eb0) a0
  have h2 := mul_le_mul_of_nonneg_left h1 c0
  have e : (1 - u) * ((1 - u) ^ k * Ea * ((1 - u) ^ l * Eb)) = (1 - u) ^ (k + l + 1) * (Ea * Eb) := by ring
  have h3 : (1 - u) ^ 29 * (Ea * Eb) ≤ (1 - u) ^ (k + l + 1) * (Ea * Eb) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one c0 one_sub_u_le_one kl) (mul_nonneg Ea0 Eb0)
  linarith only [h2, e, h3, low]

/-- One node of lines 447-448. -/
lemma sharp_node (M : ArithModel) {Aza eza Aa er g w : Float64Val} {AV EV AA EA W : ℝ}
    (hAza : NonNegOrInf Aza ∧ (Aza.IsFin → 0 ≤ AV ∧ (1 - u) ^ 2 * AV ≤ Aza.val))
    (heza : NonNegOrInf eza ∧ (eza.IsFin → 0 ≤ EV ∧ (1 - u) ^ 2 * EV ≤ eza.val))
    (hAa : NonNegOrInf Aa ∧ (Aa.IsFin → 0 ≤ AA ∧ (1 - u) ^ 15 * AA ≤ Aa.val))
    (her : NonNegOrInf er ∧ (er.IsFin → 0 ≤ EA ∧ (1 - u) ^ 15 * EA ≤ er.val))
    (gn : NonNegOrInf g) (g1 : g.IsFin → g.val ≤ 1)
    (W0 : 0 ≤ W) (W1 : W ≤ 10 ^ 88) (wn : NonNegOrInf w) (wl : w.IsFin → W ≤ w.val) :
    let H := M.add_rn (M.add_rn (M.mul_rn Aza er) (M.mul_rn eza Aa)) (M.mul_rn (M.mul_rn g Aza) Aa)
    let t := M.mul_rn (M.mul_rn (lit M 12) (M.mul_rn H H)) w
    NonNegOrInf t ∧ (t.IsFin → Aza.IsFin ∧ eza.IsFin ∧ Aa.IsFin ∧ er.IsFin ∧ g.IsFin ∧
      W * (12 * (AV * EA + EV * AA + max 0 (g.val * AV - etaMin) * AA) ^ 2) ≤
        (1 + 200 * u) * t.val + 10 ^ 92 * etaMin) := by
  intro H t
  have un := u_nonneg
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have eta := etaMin_nonneg
  have h12 : (lit M 12).IsFin ∧ (lit M 12).val = 12 := by
    have h := int_lit M (m := 12) (by norm_num)
    simpa using h
  have n12 : NonNegOrInf (lit M 12) := nonNegOrInf_of_fin h12.1 (by rw [h12.2]; norm_num)
  have nn : ∀ {a b}, NonNegOrInf a → NonNegOrInf b → NonNegOrInf (M.mul_rn a b) := fun ha hb =>
    nonNegOrInf_mul_rn M ha hb
  have Hn : NonNegOrInf H := nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nn hAza.1 her.1) (nn heza.1 hAa.1))
    (nn (nn gn hAza.1) hAa.1)
  have tn : NonNegOrInf t := nn (nn n12 (nn Hn Hn)) wn
  refine ⟨tn, fun f => ?_⟩
  obtain ⟨mf, wf⟩ := mul_rn_isFin_args M f
  obtain ⟨-, sf⟩ := mul_rn_isFin_args M mf
  obtain ⟨Hf, -⟩ := mul_rn_isFin_args M sf
  obtain ⟨f2, f3⟩ := add_rn_isFin_args M Hf
  obtain ⟨p1, p2⟩ := add_rn_isFin_args M f2
  obtain ⟨xf, Aaf⟩ := mul_rn_isFin_args M f3
  obtain ⟨gf, Azaf⟩ := mul_rn_isFin_args M xf
  obtain ⟨-, erf⟩ := mul_rn_isFin_args M p1
  obtain ⟨ezaf, -⟩ := mul_rn_isFin_args M p2
  obtain ⟨AV0, AVl⟩ := hAza.2 Azaf
  obtain ⟨EV0, EVl⟩ := heza.2 ezaf
  obtain ⟨AA0, AAl⟩ := hAa.2 Aaf
  obtain ⟨EA0, EAl⟩ := her.2 erf
  have Azap := hAza.1.2 Azaf
  have ezap := heza.1.2 ezaf
  have Aap := hAa.1.2 Aaf
  have erp := her.1.2 erf
  have g0 : 0 ≤ g.val := gn.2 gf
  refine ⟨Azaf, ezaf, Aaf, erf, gf, ?_⟩
  have a1 := sharp_mul_low M (k := 2) (l := 15) (by norm_num) AV0 EA0 Azap erp AVl EAl p1
  have a2 := sharp_mul_low M (k := 2) (l := 15) (by norm_num) EV0 AA0 ezap Aap EVl AAl p2
  -- the third term: `g Aza`, then times `Aa`
  set Z := max 0 (g.val * AV - etaMin) with hZ
  have Z0 : 0 ≤ Z := le_max_left _ _
  have Zle : Z ≤ g.val * AV := max_le (mul_nonneg g0 AV0) (by linarith)
  have xv : (M.mul_rn g Aza).val = M.rn (g.val * Aza.val) := mul_rn_val M xf
  have x0 : 0 ≤ (M.mul_rn g Aza).val := xv ▸ rn_nonneg M (mul_nonneg g0 Azap)
  have xl : (1 - u) ^ 3 * Z ≤ (M.mul_rn g Aza).val := by
    rcases le_or_gt (g.val * AV - etaMin) 0 with h | h
    · have : Z = 0 := max_eq_left h
      rw [this, mul_zero]; exact x0
    have eZ : Z = g.val * AV - etaMin := max_eq_right h.le
    have low := rn_ge M (mul_nonneg g0 Azap)
    rw [← xv] at low
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left AVl g0) c0
    have e : (1 - u) * (g.val * ((1 - u) ^ 2 * AV)) = (1 - u) ^ 3 * Z + (1 - u) ^ 3 * etaMin := by
      rw [eZ]; ring
    have half : 1 / 2 ≤ (1 - u) ^ 3 := by
      have b := bernoulli_one_sub_u 3
      have uu : u ≤ 1 / 10 ^ 15 := u_le
      push_cast at b
      linarith
    have := mul_le_mul_of_nonneg_right half eta
    linarith only [low, h1, e, this]
  have a3 := sharp_mul_low M (k := 3) (l := 15) (by norm_num) Z0 AA0 x0 Aap xl AAl f3
  set γ := Z / AV with hγ
  have γAV : γ * AV = Z := by
    rcases eq_or_lt_of_le AV0 with h | h
    · have : Z = 0 := max_eq_left (by rw [← h, mul_zero]; linarith)
      rw [hγ, this, zero_div, zero_mul]
    · rw [hγ, div_mul_cancel₀ _ h.ne']
  have γ0 : 0 ≤ γ := div_nonneg Z0 AV0
  have γ1 : γ ≤ 1 := by
    refine div_le_one_of_le₀ (Zle.trans ?_) AV0
    exact mul_le_of_le_one_left AV0 (g1 gf)
  have S1 := one_sub_mul_le_add_rn M f2 (add_nonneg a1.1 a2.1)
  have S10 : 0 ≤ (M.add_rn (M.mul_rn Aza er) (M.mul_rn eza Aa)).val :=
    le_trans (mul_nonneg c0 (add_nonneg a1.1 a2.1)) S1
  have Hl := one_sub_mul_le_add_rn M Hf (add_nonneg S10 a3.1)
  have H0 : 0 ≤ H.val := Hn.2 Hf
  have Sl : (1 - u) * ((1 - u) * ((M.mul_rn Aza er).val + (M.mul_rn eza Aa).val) +
      (M.mul_rn (M.mul_rn g Aza) Aa).val) ≤ H.val :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add S1 le_rfl) c0) Hl
  have sv : (M.mul_rn H H).val = M.rn (H.val * H.val) := mul_rn_val M sf
  have slow := rn_ge M (mul_self_nonneg H.val)
  rw [← sv, ← pow_two] at slow
  have s0 : 0 ≤ (M.mul_rn H H).val := sv ▸ rn_nonneg M (mul_self_nonneg _)
  have mv : (M.mul_rn (lit M 12) (M.mul_rn H H)).val = M.rn (12 * (M.mul_rn H H).val) := by
    rw [mul_rn_val M mf, h12.2]
  have mlow := rn_ge M (show 0 ≤ 12 * (M.mul_rn H H).val by linarith only [s0])
  rw [← mv] at mlow
  have m0 : 0 ≤ (M.mul_rn (lit M 12) (M.mul_rn H H)).val := mv ▸ rn_nonneg M (by linarith only [s0])
  have w0 : 0 ≤ w.val := wn.2 wf
  have tv : t.val = M.rn ((M.mul_rn (lit M 12) (M.mul_rn H H)).val * w.val) := mul_rn_val M f
  have tlow := rn_ge M (mul_nonneg m0 w0)
  rw [← tv] at tlow
  have A3l : (1 - u) ^ 29 * (γ * AV * AA) - 2 * etaMin ≤ (M.mul_rn (M.mul_rn g Aza) Aa).val := by
    rw [γAV]
    have := a3.2
    linarith only [this, eta]
  have key := BlockSums.node_le u etaMin γ W w.val AV EA EV AA (M.mul_rn Aza er).val (M.mul_rn eza Aa).val
    (M.mul_rn (M.mul_rn g Aza) Aa).val H.val (M.mul_rn H H).val (M.mul_rn (lit M 12) (M.mul_rn H H)).val t.val
    un u_le (by unfold u; norm_num) eta (eta_321.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))) γ0 γ1 W0 W1 (wl wf) AV0 EA0 EV0 AA0 a1.2 a2.2 A3l a1.1 a2.1
    a3.1 Sl H0 slow s0 mlow m0 tlow (tn.2 f)
  rwa [γAV] at key

/-- The finite SHARP_ROUNDING of one block: finite data, and the nodes added up. -/
lemma sharp_rounding_facts (M : ArithModel) {N : ℕ} {A e : Fin 16 → Fin N → Float64Val}
    {Az ez : Fin 3 → Fin N → Float64Val} {g : Float64Val} {wt : Fin N → Float64Val} {W : Fin N → ℝ}
    (hN : N ≤ 10 ^ 4) (hA : ∀ s n, NonNegOrInf (A s n)) (he : ∀ s n, NonNegOrInf (e s n))
    (hAz : ∀ j n, NonNegOrInf (Az j n)) (hez : ∀ j n, NonNegOrInf (ez j n)) (gn : NonNegOrInf g)
    (g1 : g.IsFin → g.val ≤ 1)
    (hW : ∀ n, 0 ≤ W n ∧ W n ≤ 10 ^ 88 ∧ NonNegOrInf (wt n) ∧ ((wt n).IsFin → W n ≤ (wt n).val))
    {S : Float64Val} (hS : S ∈ cell_bounds.sharp_rounding_term M A e Az ez g wt) :
    NonNegOrInf S ∧ (S.IsFin →
      (∀ n, (∀ s, (A s n).IsFin ∧ (e s n).IsFin) ∧ (∀ j, (Az j n).IsFin ∧ (ez j n).IsFin) ∧ g.IsFin) ∧
      ∑ n, W n * (12 * ((∑ j, (Az j n).val) * (∑ s, (e s n).val) + (∑ j, (ez j n).val) * (∑ s, (A s n).val) +
          max 0 (g.val * (∑ j, (Az j n).val) - etaMin) * (∑ s, (A s n).val)) ^ 2) ≤
        (1 + (200 + 200000) * u) * S.val + 80401 * (10 ^ 92 * etaMin)) := by
  unfold cell_bounds.sharp_rounding_term at hS
  obtain ⟨Aza, h1, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨eza, h2, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨Aa, h3, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨er, h4, hS⟩ := Prog.mem_bind.1 hS
  have low3 : ∀ {f : Fin 3 → Float64Val} {r : Float64Val}, r ∈ Assume.torch.sum M f → (∀ i, NonNegOrInf (f i)) →
      NonNegOrInf r ∧ (r.IsFin → (∀ i, (f i).IsFin) ∧ 0 ≤ ∑ i, (f i).val ∧ (1 - u) ^ 2 * ∑ i, (f i).val ≤ r.val) := by
    intro f r hr hf
    have s := Assume.torch.sum_lower M hr hf
    refine ⟨s.1, fun fin => ?_⟩
    obtain ⟨ff, low⟩ := s.2 fin
    exact ⟨ff, Finset.sum_nonneg fun i _ => (hf i).2 (ff i), low⟩
  have s1 := fun n => low3 (Prog.mem_each.1 h1 n) fun j => hAz j n
  have s2 := fun n => low3 (Prog.mem_each.1 h2 n) fun j => hez j n
  have s3 := fun n => sum_low15 M le_rfl (Prog.mem_each.1 h3 n) fun j => hA j n
  have s4 := fun n => sum_low15 M le_rfl (Prog.mem_each.1 h4 n) fun j => he j n
  have nd := fun n => sharp_node M (g := g) (w := wt n) (W := W n)
    ⟨(s1 n).1, fun f => ((s1 n).2 f).2⟩ ⟨(s2 n).1, fun f => ((s2 n).2 f).2⟩ ⟨(s3 n).1, fun f => ((s3 n).2 f).2⟩
    ⟨(s4 n).1, fun f => ((s4 n).2 f).2⟩ gn g1 (hW n).1 (hW n).2.1 (hW n).2.2.1 (hW n).2.2.2
  have s := Assume.torch.sum_lower M hS fun n => (nd n).1
  refine ⟨s.1, fun f => ?_⟩
  obtain ⟨tf, -⟩ := s.2 f
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨f1, f2, f3, f4, gf, -⟩ := (nd n).2 (tf n)
    exact ⟨fun j => ⟨((s3 n).2 f3).1 j, ((s4 n).2 f4).1 j⟩, fun j => ⟨((s1 n).2 f1).1 j, ((s2 n).2 f2).1 j⟩, gf⟩
  have total := cell_bounds.sum_up M (hN.trans (by norm_num)) (a := 200) (d := 10 ^ 92 * etaMin)
    (by norm_num) (by norm_num) (mul_nonneg (by norm_num) etaMin_nonneg) hS (fun n => (nd n).1)
    (fun n f => ((nd n).2 f).2.2.2.2.2)
  exact total.2 f

/-- The form bound `9 (X' + 2 tau)^2` of one node, as `12 X^2` and a rest. -/
lemma sharp_node_bound (X : ℝ) :
    9 * ((1 + 1 / 10 ^ 10) * X + 2 * (1 / 10 ^ 200)) ^ 2 ≤ 12 * X ^ 2 + 1 / 10 ^ 390 := by
  have two : ∀ a b : ℝ, 9 * (a + b) ^ 2 ≤ 9 * (11 / 10 * a ^ 2) + 99 * b ^ 2 := fun a b => by
    nlinarith only [sq_nonneg (a - 10 * b)]
  have k : 9 * (11 / 10 * ((1 + 1 / 10 ^ 10) * X) ^ 2) ≤ 12 * X ^ 2 := by
    have c : 9 * (11 / 10) * (1 + 1 / 10 ^ 10) ^ 2 ≤ (12 : ℝ) := by norm_num
    have e : 9 * (11 / 10 * ((1 + 1 / 10 ^ 10) * X) ^ 2) = 9 * (11 / 10) * (1 + 1 / 10 ^ 10) ^ 2 * X ^ 2 := by
      rw [mul_pow]; ring
    exact e.le.trans (mul_le_mul_of_nonneg_right c (sq_nonneg X))
  have tt : 99 * (2 * (1 / 10 ^ 200 : ℝ)) ^ 2 ≤ 1 / 10 ^ 390 := by
    have e : 99 * (2 * (1 / 10 ^ 200 : ℝ)) ^ 2 = 396 * (1 / 10 ^ 400) := by
      have p : (1 / 10 ^ 200 : ℝ) ^ 2 = 1 / 10 ^ 400 := by rw [div_pow, one_pow, ← pow_mul]
      rw [mul_pow, p, ← mul_assoc]
      congr 1
      norm_num
    exact e.le.trans (tiny_le _ 3 400 390 (by norm_num) (by omega))
  exact (two _ _).trans (add_le_add k tt)

/-- The sum over the nodes of one block, from the bound of each node and the bound of the rounding column. -/
lemma sharp_rest_sum {nn : ℕ} (hnn : nn ≤ 10 ^ 4) (W : Fin nn → ℝ) (hW : ∀ n, 0 ≤ W n ∧ W n ≤ 10 ^ 88)
    (Q X : Fin nn → ℝ) (S : ℝ) (node : ∀ n, Q n ≤ 12 * X n ^ 2 + 1 / 10 ^ 390)
    (rb : ∑ n, W n * (12 * X n ^ 2) ≤ (1 + (200 + 200000) * u) * S + 80401 * (10 ^ 92 * etaMin)) (S0 : 0 ≤ S) :
    ∑ n, W n * Q n ≤ (1 + 300000 * u) * S + 10 ^ 98 * etaMin := by
  have un := u_nonneg
  have eta := etaMin_nonneg
  have sum : ∑ n, W n * Q n ≤ (∑ n, W n * (12 * X n ^ 2)) + 10 ^ 4 * (10 ^ 88 * (1 / 10 ^ 390)) := by
    have h1 : ∑ n, W n * Q n ≤ ∑ n, (W n * (12 * X n ^ 2) + 10 ^ 88 * (1 / 10 ^ 390)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      refine (mul_le_mul_of_nonneg_left (node n) (hW n).1).trans ?_
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hW n).2 (by positivity))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    exact_mod_cast hnn
  have tiny : (10 : ℝ) ^ 4 * (10 ^ 88 * (1 / 10 ^ 390)) + 80401 * (10 ^ 92 * etaMin) ≤ 10 ^ 98 * etaMin := by
    have low : (1 : ℝ) / 10 ^ 325 ≤ etaMin := by
      have t : (2 : ℝ) ^ 1074 ≤ 10 ^ 325 := by
        have a : ((2 : ℝ) ^ 93) ^ 11 ≤ (10 ^ 28) ^ 11 := pow_le_pow_left₀ (by positivity) (by norm_num) 11
        rw [← pow_mul, ← pow_mul] at a
        have b := mul_le_mul a (show (2 : ℝ) ^ 51 ≤ 10 ^ 17 by norm_num) (by positivity) (by positivity)
        rwa [← pow_add, ← pow_add] at b
      rw [etaMin_eq, zpow_neg, show (1074 : ℤ) = ((1074 : ℕ) : ℤ) by norm_num, zpow_natCast, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) t
    have h1 := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ 10 ^ 97 by positivity)
    have h2 : (10 : ℝ) ^ 4 * (10 ^ 88 * (1 / 10 ^ 390)) ≤ 10 ^ 97 * (1 / 10 ^ 325) := by
      have a : (10 : ℝ) ^ 92 * (1 / 10 ^ 390) ≤ 1 / 10 ^ 228 := tiny_le _ 92 390 228 le_rfl (by omega)
      have b : (10 : ℝ) ^ 97 * (1 / 10 ^ 325) = 1 / 10 ^ 228 := by
        rw [show (325 : ℕ) = 97 + 228 from rfl, pow_add, mul_one_div, div_mul_eq_div_div,
          div_self (pow_ne_zero _ (by norm_num))]
      rw [← mul_assoc, ← pow_add, b]
      exact a
    have h3 : (80401 : ℝ) * (10 ^ 92 * etaMin) + 10 ^ 97 * etaMin ≤ 10 ^ 98 * etaMin := by
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) eta
    linarith only [h1, h2, h3]
  have coef : (1 + (200 + 200000) * u) * S ≤ (1 + 300000 * u) * S :=
    mul_le_mul_of_nonneg_right (by linarith) S0
  linarith only [sum, tiny, coef, rb]

end cell_bounds

end adjoint.adjoint_defect
