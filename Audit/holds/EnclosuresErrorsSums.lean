import Audit.holds.EnclosuresErrorsHelp
import Audit.holds.EnclosuresErrorsCore

/-!
# `holds/enclosures.py`: `HoldErrors._quadrature`, the sums over nodes and pieces (lines 744-753)

Page: `enclosures.md`. The definitions and the statements are in `EnclosuresErrorsDefs.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.covers (pyMax)

namespace holds.enclosures

namespace err

variable (M : ArithModel)

lemma nni_round {x : ℝ} (h0 : 0 ≤ x) : NonNegOrInf (roundRNVal M.rn M.rn_mem x) := by
  unfold roundRNVal
  split_ifs with h1 h2
  · exact ⟨by simp, fun _ => rn_nonneg M h0⟩
  · exact ⟨by simp, fun h => False.elim h⟩
  · have z : x = 0 := le_antisymm (le_of_not_gt h2) h0
    rw [z, rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

lemma nni_sq (x : Float64Val) : NonNegOrInf (M.mul_rn x x) := by
  rw [M.mul_rn_eq]
  cases x with
  | finite v hv => exact nni_round M (mul_self_nonneg v)
  | posInf => exact ⟨by simp [ieeeMul], fun h => by simp [ieeeMul, Float64Val.IsFin] at h⟩
  | negInf => exact ⟨by simp [ieeeMul], fun h => by simp [ieeeMul, Float64Val.IsFin] at h⟩
  | nan => exact ⟨by simp [ieeeMul], fun h => by simp [ieeeMul, Float64Val.IsFin] at h⟩

lemma nni_sqrt {x : Float64Val} (h : NonNegOrInf x) : NonNegOrInf (M.sqrt_rn x) := by
  rw [M.sqrt_rn_eq]
  cases x with
  | finite v hv =>
    have h0 : 0 ≤ v := h.2 trivial
    simp only [if_pos h0]
    exact nni_round M (Real.sqrt_nonneg _)
  | posInf => exact ⟨by simp, fun c => False.elim c⟩
  | negInf => exact absurd rfl h.1
  | nan => exact ⟨by simp, fun c => False.elim c⟩

lemma etaMin_le_pow : etaMin / 2 ≤ 1 / 10 ^ 250 := by
  have h : etaMin ≤ 1 / 10 ^ 250 := by
    unfold etaMin
    rw [zpow_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : (10 : ℝ) ^ 250 ≤ (2 ^ 10) ^ 84 := by
      have a : (10 : ℝ) ^ 250 ≤ (10 ^ 3) ^ 84 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact a.trans (pow_le_pow_left₀ (by positivity) (by norm_num) _)
    refine h1.trans ?_
    rw [← pow_mul]
    exact_mod_cast pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 10 * 84 ≤ 1074 by norm_num)
  exact le_trans (half_le_self etaMin_pos.le) h

end err

namespace HoldErrors._quadrature

open err
open HoldErrors.cell_errors (Piece Good)

/-! ## The sums over the nodes and the pieces, lines 744-753 -/

/-- The weighted sum of the squares of the samples of one piece. -/
private noncomputable def Qsum {nv mc H : ℕ} (Dh : Fin nv → Fin mc → Fin H → ComplexF) (J : Fin nv → Float64Val) :
    ℝ := ∑ v, (J v).val * ‖vec (Dh v)‖ ^ 2

private lemma vec_norm {mc H : ℕ} (D : Fin mc → Fin H → ComplexF) :
    ‖vec D‖ ^ 2 = ∑ c, ∑ k, ((D c k).1.val ^ 2 + (D c k).2.val ^ 2) := by
  rw [vec, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  congr 1 <;> simp [ComplexF.val]

/-- `1 - u` under one name. `linarith` multiplies out a power `(1 - u) ^ 5000` in every hypothesis; a power of a
name it leaves alone. -/
private noncomputable def om : ℝ := 1 - u

open Classical in
private lemma piece_bound (M : ArithModel) {nv mc H : ℕ} (hnv : nv ≤ 1600) (hmc : mc ≤ 9) (hH : H ≤ 1000)
    (Dh : Fin nv → Fin mc → Fin H → ComplexF) (J : Fin nv → Float64Val) (rem : Float64Val)
    (res : Float64Val × Float64Val × Float64Val) (h : res ∈ piece_sum M Dh J rem)
    (hJ : ∀ v, NonNegOrInf (J v)) (remf : rem.IsFin) (rem0 : 0 ≤ rem.val) :
    NonNegOrInf res.2.2 ∧ (res.2.2.IsFin → (∀ v, (J v).IsFin) ∧
      (0 < rem.val → (∀ v, (J v).val ≤ 10 ^ 12) →
        om ^ 5000 * (Real.sqrt (Qsum Dh J) + rem.val * Real.sqrt (∑ v, (J v).val)) ^ 2 ≤ res.2.2.val ∧
        1 / 10 ^ 203 ≤ res.2.2.val)) := by
  have u0 := u_nonneg
  have hu0 : 0 ≤ om := one_sub_u_nonneg
  have hu1 : om ≤ 1 := one_sub_u_le_one
  have half : (1 : ℝ) / 2 ≤ om := by unfold om u; norm_num
  unfold piece_sum at h
  rw [Prog.mem_bind] at h
  obtain ⟨hh, hhm, h⟩ := h
  rw [Prog.mem_bind] at h
  obtain ⟨f, hfm, h⟩ := h
  rw [Prog.mem_bind] at h
  obtain ⟨g, hgm, h⟩ := h
  rw [Prog.mem_bind] at h
  obtain ⟨F2, hF2, h⟩ := h
  rw [Prog.mem_bind] at h
  obtain ⟨_, hreq, h⟩ := h
  rw [Prog.mem_bind] at h
  obtain ⟨W, hWm, h⟩ := h
  rw [Prog.mem_pure] at h
  subst h
  rw [Prog.mem_each] at hhm hfm
  simp only
  set sq := fun v c k => M.add_rn (M.mul_rn (Dh v c k).1 (Dh v c k).1) (M.mul_rn (Dh v c k).2 (Dh v c k).2) with hsq
  have sqn : ∀ v c k, NonNegOrInf (sq v c k) := fun v c k =>
    nonNegOrInf_add_rn M (nni_sq M _) (nni_sq M _)
  have hsum : ∀ v c, hh v c ∈ torch.sum M (sq v c) := fun v c => by
    have := hhm v
    rw [Prog.mem_each] at this
    exact this c
  have hl := fun v c => torch.sum_lower M (hsum v c) (sqn v c)
  have fl := fun v => torch.sum_lower M (hfm v) fun c => (hl v c).1
  set term := fun v => M.mul_rn (f v) (J v) with hterm
  have tn : ∀ v, NonNegOrInf (term v) := fun v => nonNegOrInf_mul_rn M (fl v).1 (hJ v)
  have gl := torch.sum_lower M hgm tn
  have Wl := torch.sum_lower M hWm hJ
  -- the floor
  set y := (lit M (1 / 10 ^ 100)).val ^ 2 with hy
  have l100 := lit_spec M (x := 1 / 10 ^ 100) (by positivity)
    (le_trans (show (1 : ℝ) / 10 ^ 100 ≤ 1 by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
  have l100n : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 100 :=
    tiny_le (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have l100ge : om * (1 / 10 ^ 100) ≤ (lit M (1 / 10 ^ 100)).val := by
    rw [l100.2]; exact rn_ge_of_normal M l100n
  have l100le : (lit M (1 / 10 ^ 100)).val ≤ (1 + u) * (1 / 10 ^ 100) := by
    rw [l100.2]; exact rn_le_of_normal M l100n
  have yge : 99 / 100 / 10 ^ 200 ≤ y := by
    have h1 : 0 ≤ om * (1 / 10 ^ 100) := mul_nonneg hu0 (by positivity)
    refine le_trans ?_ (pow_le_pow_left₀ h1 l100ge 2)
    rw [mul_pow, div_pow, one_pow, ← pow_mul]
    have c : (99 : ℝ) / 100 ≤ om ^ 2 := by unfold om u; norm_num
    have := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ 1 / 10 ^ (100 * 2) by positivity)
    rwa [show (99 : ℝ) / 100 / 10 ^ 200 = 99 / 100 * (1 / 10 ^ (100 * 2)) by ring]
  have yle : y ≤ 1 := by
    have h1 : (lit M (1 / 10 ^ 100)).val ≤ 1 := by
      rw [l100.2]
      exact (rn_mono M (show (1 : ℝ) / 10 ^ 100 ≤ 1 by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))).trans (le_of_eq (rn_one M))
    exact pow_le_one₀ (le_trans (mul_nonneg hu0 (by positivity)) l100ge) h1
  have ypos : 0 < y := lt_of_lt_of_le (by positivity) yge
  have F2s : F2.IsFin ∧ 98 / 100 / 10 ^ 200 ≤ F2.val := by
    have big : (1 : ℝ) / 10 ^ 250 ≤ y := by
      refine le_trans ?_ yge
      rw [show (250 : ℕ) = 50 + 200 from rfl, pow_add, ← div_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (show (1 : ℝ) ≤ 10 by norm_num) (show 1 ≤ 50 by norm_num))) ?_
      norm_num
    have small : |y| ≤ omegaMax / 2 := by
      rw [abs_of_pos ypos, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (e := 1) (by norm_num)
      rw [zpow_one] at h2
      linarith
    have := hF2 trivial (Or.inr (by rw [abs_of_pos ypos]; exact tiny_le big)) small
    refine ⟨this.1, ?_⟩
    have h1 := (abs_le.1 this.2).1
    rw [abs_of_pos ypos] at h1
    have h2 : (98 : ℝ) / 100 / 10 ^ 200 ≤ (1 - 3 * u) * y := by
      have c : (98 : ℝ) / 100 ≤ (1 - 3 * u) * (99 / 100) := by unfold u; norm_num
      have c0 : (0 : ℝ) ≤ 1 - 3 * u := by unfold u; norm_num
      have h3 := mul_le_mul_of_nonneg_left yge c0
      have h4 := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ 1 / 10 ^ 200 by positivity)
      rw [show (98 : ℝ) / 100 / 10 ^ 200 = 98 / 100 * (1 / 10 ^ 200) by ring]
      refine h4.trans (le_trans (le_of_eq (by ring)) h3)
    linarith
  set G := if Float64Val.lt float64Zero rem then pyMax g F2 else g with hG
  have F2n : NonNegOrInf F2 := nonNegOrInf_of_fin F2s.1 (le_trans (by positivity) F2s.2)
  have Gn : NonNegOrInf G := by
    rw [hG]
    split
    · unfold pyMax; split
      · exact F2n
      · exact gl.1
    · exact gl.1
  set t := M.add_rn (M.sqrt_rn G) (M.mul_rn rem (M.sqrt_rn W)) with ht
  have remn := nonNegOrInf_of_fin remf rem0
  have tn' : NonNegOrInf t :=
    nonNegOrInf_add_rn M (nni_sqrt M Gn) (nonNegOrInf_mul_rn M remn (nni_sqrt M Wl.1))
  refine ⟨nonNegOrInf_mul_rn M tn' tn', fun hf => ?_⟩
  have tf : t.IsFin := (mul_rn_isFin_args M hf).1
  have ta := add_rn_isFin_args M tf
  have Gs := sqrt_rn_isFin_args M ta.1
  have mr := mul_rn_isFin_args M ta.2
  have Ws := sqrt_rn_isFin_args M mr.2
  have Jf := fun v => ((Wl.2 Ws.1).1 v)
  refine ⟨Jf, fun rempos hJle => ?_⟩
  have lt0 : Float64Val.lt float64Zero rem := by
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin remf
    rw [e] at rempos ⊢
    exact rempos
  have Gm : G = pyMax g F2 := by rw [hG, if_pos lt0]
  have gf : g.IsFin := by
    have h1 := Gs.1
    rw [Gm] at h1
    unfold pyMax at h1
    split at h1
    · rename_i hlt
      have hgn := gl.1
      revert hlt hgn
      cases g with
      | finite _ _ => intro _ _; trivial
      | posInf =>
        intro c _
        obtain ⟨v, hv, e⟩ := exists_finite_of_isFin F2s.1
        rw [e] at c; exact False.elim c
      | negInf => intro _ c; exact absurd rfl c.1
      | nan => intro c _; exact False.elim c
    · exact h1
  have G2 : g.val ≤ G.val ∧ F2.val ≤ G.val := by
    obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin gf
    obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin F2s.1
    rw [Gm, ea, eb]
    unfold pyMax
    split
    · rename_i c; exact ⟨le_of_lt (show a < b from c), le_rfl⟩
    · rename_i c; exact ⟨le_rfl, le_of_not_gt c⟩
  have gs := gl.2 gf
  have tf' : ∀ v, (term v).IsFin := gs.1
  have ff : ∀ v, (f v).IsFin := fun v => (mul_rn_isFin_args M (tf' v)).1
  have hhf : ∀ v c, (hh v c).IsFin := fun v c => ((fl v).2 (ff v)).1 c
  have sqf : ∀ v c k, (sq v c k).IsFin := fun v c k => ((hl v c).2 (hhf v c)).1 k
  have e0 : 0 ≤ etaMin := etaMin_pos.le
  have sqge : ∀ v c k, om ^ 2 * ((Dh v c k).1.val ^ 2 + (Dh v c k).2.val ^ 2) - etaMin ≤ (sq v c k).val := by
    intro v c k
    have a := add_rn_isFin_args M (sqf v c k)
    have m1 := mul_rn_val M a.1
    have m2 := mul_rn_val M a.2
    have g1 := show om * _ - etaMin / 2 ≤ _ from rn_ge M (mul_self_nonneg (Dh v c k).1.val)
    have g2 := show om * _ - etaMin / 2 ≤ _ from rn_ge M (mul_self_nonneg (Dh v c k).2.val)
    have n1 : 0 ≤ M.rn ((Dh v c k).1.val * (Dh v c k).1.val) := rn_nonneg M (mul_self_nonneg _)
    have n2 : 0 ≤ M.rn ((Dh v c k).2.val * (Dh v c k).2.val) := rn_nonneg M (mul_self_nonneg _)
    have s := show om * _ ≤ _ from rn_add_ge M (M.rn_mem ((Dh v c k).1.val * (Dh v c k).1.val))
      (M.rn_mem ((Dh v c k).2.val * (Dh v c k).2.val)) (add_nonneg n1 n2)
    have sv : (sq v c k).val = M.rn (M.rn ((Dh v c k).1.val * (Dh v c k).1.val)
        + M.rn ((Dh v c k).2.val * (Dh v c k).2.val)) := by
      rw [hsq]; simp only; rw [add_rn_val M (sqf v c k), m1, m2]
    rw [sv]
    refine le_trans ?_ s
    have h1 := mul_le_mul_of_nonneg_left (add_le_add g1 g2) hu0
    have h2 : om * etaMin ≤ etaMin := mul_le_of_le_one_left e0 hu1
    refine le_trans ?_ h1
    have e : om * (om * ((Dh v c k).1.val * (Dh v c k).1.val) - etaMin / 2
          + (om * ((Dh v c k).2.val * (Dh v c k).2.val) - etaMin / 2))
        = om ^ 2 * ((Dh v c k).1.val ^ 2 + (Dh v c k).2.val ^ 2) - om * etaMin := by ring
    rw [e]; linarith
  have hhge : ∀ v c, om ^ 1002 * (∑ k, ((Dh v c k).1.val ^ 2 + (Dh v c k).2.val ^ 2)) - 1000 * etaMin
      ≤ (hh v c).val := by
    intro v c
    have s := ((hl v c).2 (hhf v c)).2
    have h1 : om ^ 999 * (∑ k, (om ^ 2 * ((Dh v c k).1.val ^ 2 + (Dh v c k).2.val ^ 2) - etaMin))
        ≤ (hh v c).val := by
      have a := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => sqge v c k
      refine le_trans (mul_le_mul_of_nonneg_left a (pow_nonneg hu0 _)) (le_trans ?_ s)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 hu1 (show H - 1 ≤ 999 by omega))
        (Finset.sum_nonneg fun k _ => (sqn v c k).2 (sqf v c k))
    refine le_trans ?_ h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, ← pow_add]
    refine sub_le_sub (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 hu1 (by norm_num))
      (Finset.sum_nonneg fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _))) ?_
    have h2 : (H : ℝ) * etaMin ≤ 1000 * etaMin := mul_le_mul_of_nonneg_right (by exact_mod_cast hH) e0
    exact le_trans (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) e0) (pow_le_one₀ hu0 hu1)) h2
  have fge : ∀ v, om ^ 1010 * ‖vec (Dh v)‖ ^ 2 - 9000 * etaMin ≤ (f v).val := by
    intro v
    have s := ((fl v).2 (ff v)).2
    have h1 : om ^ 8 * (∑ c, (om ^ 1002 * (∑ k, ((Dh v c k).1.val ^ 2 + (Dh v c k).2.val ^ 2))
        - 1000 * etaMin)) ≤ (f v).val := by
      have a : ∑ c, (om ^ 1002 * (∑ k, ((Dh v c k).1.val ^ 2 + (Dh v c k).2.val ^ 2)) - 1000 * etaMin)
          ≤ ∑ c, (hh v c).val := Finset.sum_le_sum fun c _ => hhge v c
      refine le_trans (mul_le_mul_of_nonneg_left a (pow_nonneg hu0 _)) (le_trans ?_ s)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 hu1 (show mc - 1 ≤ 8 by omega))
        (Finset.sum_nonneg fun c _ => (hl v c).1.2 (hhf v c))
    refine le_trans ?_ h1
    rw [vec_norm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, ← pow_add]
    refine sub_le_sub (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 hu1 (by norm_num))
      (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _))) ?_
    have h2 : (mc : ℝ) * (1000 * etaMin) ≤ 9000 * etaMin := by
      have : (mc : ℝ) ≤ 9 := by exact_mod_cast hmc
      have := mul_le_mul_of_nonneg_right this (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000) e0)
      linarith
    exact le_trans (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) e0))
      (pow_le_one₀ hu0 hu1)) h2
  set Q := Qsum Dh J with hQ
  have J0 : ∀ v, 0 ≤ (J v).val := fun v => (hJ v).2 (Jf v)
  have Q0 : 0 ≤ Q := by
    rw [hQ]; exact Finset.sum_nonneg fun v _ => mul_nonneg (J0 v) (sq_nonneg _)
  have termge : ∀ v, om ^ 1011 * ((J v).val * ‖vec (Dh v)‖ ^ 2) - 10 ^ 17 * etaMin ≤ (term v).val := by
    intro v
    have f0 : 0 ≤ (f v).val := (fl v).1.2 (ff v)
    have m := show om * _ - etaMin / 2 ≤ _ from rn_ge M (mul_nonneg f0 (J0 v))
    rw [hterm]; simp only
    rw [mul_rn_val M (tf' v)]
    refine le_trans ?_ m
    have a := mul_le_mul_of_nonneg_right (fge v) (J0 v)
    have b := mul_le_mul_of_nonneg_left a hu0
    have c : (J v).val * etaMin ≤ 10 ^ 12 * etaMin := mul_le_mul_of_nonneg_right (hJle v) e0
    have d : om * ((J v).val * etaMin) ≤ (J v).val * etaMin :=
      mul_le_of_le_one_left (mul_nonneg (J0 v) e0) hu1
    have e : om * ((om ^ 1010 * ‖vec (Dh v)‖ ^ 2 - 9000 * etaMin) * (J v).val)
        = om ^ 1011 * ((J v).val * ‖vec (Dh v)‖ ^ 2) - 9000 * (om * ((J v).val * etaMin)) := by
      rw [show (1011 : ℕ) = 1010 + 1 from rfl, pow_succ om 1010]
      generalize om ^ 1010 = P
      ring
    rw [e] at b
    linarith
  have gge : om ^ 2610 * Q - 1 / 10 ^ 225 ≤ g.val := by
    have a : ∑ v, (om ^ 1011 * ((J v).val * ‖vec (Dh v)‖ ^ 2) - 10 ^ 17 * etaMin) ≤ ∑ v, (term v).val :=
      Finset.sum_le_sum fun v _ => termge v
    have b := le_trans (mul_le_mul_of_nonneg_left a (pow_nonneg hu0 (nv - 1))) gs.2
    refine le_trans ?_ b
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, ← pow_add]
    have hQ' : ∑ v, (J v).val * ‖vec (Dh v)‖ ^ 2 = Q := rfl
    rw [hQ']
    refine sub_le_sub (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 hu1 (by omega)) Q0) ?_
    have c : (nv : ℝ) * (10 ^ 17 * etaMin) ≤ 1600 * (10 ^ 17 * etaMin) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hnv) (mul_nonneg (by positivity) e0)
    have d : 1600 * (10 ^ 17 * etaMin) ≤ 1 / 10 ^ 225 := by
      have h1 : etaMin ≤ 2 * (1 / 10 ^ 250) := by linarith only [etaMin_le_pow]
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)) ?_
      norm_num
    exact le_trans (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) e0))
      (pow_le_one₀ hu0 hu1)) (c.trans d)
  have Gbig : 98 / 100 / 10 ^ 200 ≤ G.val := F2s.2.trans G2.2
  have Gge : om ^ 2611 * Q ≤ G.val := by
    have h1 : om ^ 2610 * Q ≤ G.val + 1 / 10 ^ 225 := by linarith only [gge, G2.1]
    have h2 : (1 / 10 ^ 225 : ℝ) ≤ u * G.val := by
      have h3 : (1 / 10 ^ 225 : ℝ) ≤ u * (98 / 100 / 10 ^ 200) := by
        have c : (1 : ℝ) / 10 ^ 25 ≤ u * (98 / 100) := by unfold u; norm_num
        have := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ 1 / 10 ^ 200 by positivity)
        have e1 : (1 : ℝ) / 10 ^ 225 = 1 / 10 ^ 25 * (1 / 10 ^ 200) := by
          rw [show (225 : ℕ) = 25 + 200 from rfl, pow_add, one_div_mul_one_div]
        rw [e1]
        exact this.trans (le_of_eq (by ring))
      exact h3.trans (mul_le_mul_of_nonneg_left Gbig u0)
    have G0 : 0 ≤ G.val := le_trans (by positivity) Gbig
    have h4 : om * (G.val + u * G.val) ≤ G.val := by
      have : om * (G.val + u * G.val) = G.val - u ^ 2 * G.val := by unfold om; ring
      rw [this]; exact sub_le_self _ (mul_nonneg (sq_nonneg _) G0)
    rw [show (2611 : ℕ) = 2610 + 1 from rfl, pow_succ', mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h2)) hu0) h4
  set S := ∑ v, (J v).val with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun v _ => J0 v
  have Wge : om ^ 1599 * S ≤ W.val :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 hu1 (show nv - 1 ≤ 1599 by omega)) S0)
      (Wl.2 Ws.1).2
  have sqrtG : om ^ 1307 * Real.sqrt Q ≤ (M.sqrt_rn G).val ∧ 1 / 10 ^ 101 ≤ (M.sqrt_rn G).val := by
    have G0 : 0 ≤ G.val := le_trans (by positivity) Gbig
    have big : 9 / 10 / 10 ^ 100 ≤ Real.sqrt G.val := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ Gbig)
      rw [div_pow, ← pow_mul]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have low : (1 : ℝ) / 10 ^ 250 ≤ 9 / 10 / 10 ^ 100 := by
      refine le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (show (1 : ℝ) ≤ 10 by norm_num) (show 101 ≤ 250 by norm_num))) ?_
      rw [show (101 : ℕ) = 1 + 100 from rfl, pow_add, pow_one, ← div_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt G.val := tiny_le (low.trans big)
    have v : (M.sqrt_rn G).val = M.rn (Real.sqrt G.val) := sqrt_rn_val M ta.1
    have ge : om * Real.sqrt G.val ≤ (M.sqrt_rn G).val := by rw [v]; exact rn_ge_of_normal M normal
    refine ⟨le_trans ?_ ge, le_trans ?_ ge⟩
    · have h1 : om ^ 1306 * Real.sqrt Q ≤ Real.sqrt G.val := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt Q0, ← pow_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 hu1 (by norm_num)) Q0) Gge
      rw [show (1307 : ℕ) = 1306 + 1 from rfl, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hu0
    · have h1 := mul_le_mul half big (by positivity) hu0
      refine le_trans ?_ h1
      rw [show (101 : ℕ) = 100 + 1 from rfl, pow_succ' (10 : ℝ) 100]
      refine le_of_eq_of_le (show (1 : ℝ) / (10 * 10 ^ 100) = (1 / 10) / 10 ^ 100 by rw [div_div]) ?_
      rw [show (1 : ℝ) / 2 * (9 / 10 / 10 ^ 100) = (9 / 20) / 10 ^ 100 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have sqrtW : om ^ 801 * Real.sqrt S ≤ (M.sqrt_rn W).val := by
    have W0 : 0 ≤ W.val := Ws.2
    have h1 : om ^ 800 * Real.sqrt S ≤ Real.sqrt W.val := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt S0, ← pow_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 hu1 (by norm_num)) S0) Wge
    have v : (M.sqrt_rn W).val = M.rn (Real.sqrt W.val) := sqrt_rn_val M mr.2
    have ge : om * Real.sqrt W.val ≤ (M.sqrt_rn W).val := by
      rcases eq_or_ne W.val 0 with hz | hz
      · rw [v, hz, Real.sqrt_zero, mul_zero, rn_zero]
      obtain ⟨n, hn⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val Ws.1)
      have npos : 0 < n := by
        have : (0 : ℝ) < (n : ℝ) * etaMin := hn ▸ lt_of_le_of_ne W0 (Ne.symm hz)
        exact_mod_cast pos_of_mul_pos_left this e0
      have Wη : etaMin ≤ W.val := by
        rw [hn]
        exact le_mul_of_one_le_left e0 (by exact_mod_cast npos)
      rw [v]
      refine rn_ge_of_normal M (le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ -537 by norm_num))
        (Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) Wη)))
      · unfold etaMin
        rw [← zpow_natCast, ← zpow_mul]
        norm_num
    refine le_trans ?_ ge
    rw [show (801 : ℕ) = 800 + 1 from rfl, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hu0
  have m0 : 0 ≤ (M.sqrt_rn W).val := le_trans (mul_nonneg (pow_nonneg hu0 _) (Real.sqrt_nonneg _)) sqrtW
  have mge : om ^ 802 * (rem.val * Real.sqrt S) - etaMin / 2 ≤ (M.mul_rn rem (M.sqrt_rn W)).val := by
    rw [mul_rn_val M ta.2]
    refine le_trans (sub_le_sub_right ?_ _) (rn_ge M (mul_nonneg rem0 m0))
    have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sqrtW rem0) hu0
    refine le_trans (le_of_eq ?_) a
    rw [show (802 : ℕ) = 801 + 1 from rfl, pow_succ om 801]
    generalize om ^ 801 = P
    ring
  have mn : 0 ≤ (M.mul_rn rem (M.sqrt_rn W)).val := by
    rw [mul_rn_val M ta.2]; exact rn_nonneg M (mul_nonneg rem0 m0)
  have sg0 : 0 ≤ (M.sqrt_rn G).val := le_trans (by positivity) sqrtG.2
  have tv : t.val = M.rn ((M.sqrt_rn G).val + (M.mul_rn rem (M.sqrt_rn W)).val) := add_rn_val M tf
  have tge0 : om * ((M.sqrt_rn G).val + (M.mul_rn rem (M.sqrt_rn W)).val) ≤ t.val := by
    rw [tv]
    exact rn_add_ge M (isFloat64Unbounded_val ta.1) (isFloat64Unbounded_val ta.2) (add_nonneg sg0 mn)
  set Z := Real.sqrt Q + rem.val * Real.sqrt S with hZ
  have Z0 : 0 ≤ Z := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg rem0 (Real.sqrt_nonneg _))
  have etau : etaMin / 2 ≤ u * (M.sqrt_rn G).val := by
    have h1 := etaMin_le_pow
    have h2 : (1 / 10 ^ 250 : ℝ) ≤ u * (1 / 10 ^ 101) := by
      have c : (1 : ℝ) / 10 ^ 149 ≤ u := by
        refine le_trans (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (show (1 : ℝ) ≤ 10 by norm_num) (show 16 ≤ 149 by norm_num))) ?_
        unfold u; norm_num
      have := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ 1 / 10 ^ 101 by positivity)
      rw [show (250 : ℕ) = 149 + 101 from rfl, pow_add, ← one_div_mul_one_div]
      exact this
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left sqrtG.2 u0)
  have tge : om ^ 1310 * Z ≤ t.val := by
    refine le_trans ?_ tge0
    have h1 : om ^ 1309 * Z ≤ (M.sqrt_rn G).val + (M.mul_rn rem (M.sqrt_rn W)).val := by
      have a : om ^ 1308 * Real.sqrt Q ≤ om * (M.sqrt_rn G).val := by
        rw [show (1308 : ℕ) = 1307 + 1 from rfl, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left sqrtG.1 hu0
      have b : om ^ 1309 * (rem.val * Real.sqrt S) ≤ om ^ 802 * (rem.val * Real.sqrt S) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 hu1 (by norm_num))
          (mul_nonneg rem0 (Real.sqrt_nonneg _))
      have c : om ^ 1309 * Real.sqrt Q ≤ om ^ 1308 * Real.sqrt Q :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 hu1 (by norm_num)) (Real.sqrt_nonneg _)
      have d : om * (M.sqrt_rn G).val = (M.sqrt_rn G).val - u * (M.sqrt_rn G).val := by unfold om; ring
      rw [hZ, mul_add]
      linarith
    rw [show (1310 : ℕ) = 1309 + 1 from rfl, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hu0
  have tsmall : 1 / 10 ^ 101 / 2 ≤ t.val := by
    refine le_trans ?_ tge0
    have h1 := mul_le_mul half (le_trans sqrtG.2 (le_add_of_nonneg_right mn)) (by positivity) hu0
    exact le_trans (le_of_eq (by ring)) h1
  have t0 : 0 ≤ t.val := le_trans (by positivity) tsmall
  have tt : (1 / 10 ^ 101 / 2) * (1 / 10 ^ 101 / 2) ≤ t.val * t.val := mul_le_mul tsmall tsmall (by positivity) t0
  have ttbig : 1 / 10 ^ 202 / 4 ≤ t.val * t.val := by
    refine le_trans (le_of_eq ?_) tt
    rw [show (202 : ℕ) = 101 + 101 from rfl, pow_add]
    generalize (10 : ℝ) ^ 101 = B
    ring
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ t.val * t.val :=
    tiny_le (le_trans (by
      rw [div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [show (250 : ℕ) = 202 + 48 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_left (le_trans (show (4 : ℝ) ≤ 10 ^ 1 by norm_num)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))) (by positivity)) ttbig)
  have outv : (M.mul_rn t t).val = M.rn (t.val * t.val) := mul_rn_val M hf
  have outge : om * (t.val * t.val) ≤ (M.mul_rn t t).val := by rw [outv]; exact rn_ge_of_normal M normal
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ outge
    have a := mul_le_mul tge tge (mul_nonneg (pow_nonneg hu0 _) Z0) t0
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a hu0)
    have e : om * ((om ^ 1310 * Z) * (om ^ 1310 * Z)) = om ^ 2621 * Z ^ 2 := by
      rw [show (2621 : ℕ) = 1310 + 1310 + 1 from rfl, pow_succ om (1310 + 1310), pow_add om 1310 1310]
      generalize om ^ 1310 = P
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 hu1 (by norm_num)) (sq_nonneg _)
  · refine le_trans ?_ outge
    have h1 := mul_le_mul half ttbig (by positivity) hu0
    refine le_trans ?_ h1
    rw [show (203 : ℕ) = 202 + 1 from rfl, pow_succ (10 : ℝ) 202]
    refine le_of_eq_of_le (show (1 : ℝ) / (10 ^ 202 * 10) = (1 / 10 ^ 202) / 10 by rw [div_div]) ?_
    rw [show (1 : ℝ) / 2 * (1 / 10 ^ 202 / 4) = (1 / 10 ^ 202) / 8 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)

theorem e2.contract : e2.Contract := by
  intro M n mc H K x w c D cf Dh J rem eps sig res hn hmc hH hK hR hq hD heps hsig hcut hsam hrem hzero hJn hJ hres
    out hout hf
  have u0 := u_nonneg
  have hu0 : 0 ≤ om := one_sub_u_nonneg
  have hu1 : om ≤ 1 := one_sub_u_le_one
  unfold e2 at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨sm, hsm, hout⟩ := hout
  rw [Prog.mem_pure] at hout
  subst hout
  have KK : K * K ≤ 1600 := le_trans (Nat.mul_le_mul hK hK) (by norm_num)
  have pb := fun p => piece_bound M KK hmc hH (Dh p) (J p) (rem p) (res p) (hres p) (hJn p) (hrem p).1 (hrem p).2.1
  have sl := torch.sum_lower M hsm fun p => (pb p).1
  have op := onePlus_spec M (x := 5 / 10 ^ 4) (by
      refine le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (show (1 : ℝ) ≤ 10 by norm_num) (show 4 ≤ 30 by norm_num))) ?_
      norm_num) (by norm_num)
  have one_ge : 1 + 499 / 10 ^ 6 ≤ (onePlus M (5 / 10 ^ 4)).val := le_trans (by unfold u; norm_num) op.2.1
  have one0 : 0 ≤ (onePlus M (5 / 10 ^ 4)).val := le_trans (by positivity) one_ge
  have sf : sm.IsFin := (mul_rn_isFin_args M hf).1
  have s0 : 0 ≤ sm.val := sl.1.2 sf
  have tf := (sl.2 sf).1
  have ssum : om ^ (n - 1) * ∑ p, (res p).2.2.val ≤ sm.val := (sl.2 sf).2
  set I : Fin n → ℝ := fun p => ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, quadratic (c p) s * ‖D p s t‖ ^ 2 with hI
  have outv : (M.mul_rn sm (onePlus M (5 / 10 ^ 4))).val = M.rn (sm.val * (onePlus M (5 / 10 ^ 4)).val) :=
    mul_rn_val M hf
  -- one piece
  have per : ∀ p, om ^ 5000 * I p ≤ (res p).2.2.val ∧ (0 < (rem p).val → 1 / 10 ^ 203 ≤ (res p).2.2.val)
      ∧ ((rem p).val = 0 → I p = 0) := by
    intro p
    have t0 : 0 ≤ (res p).2.2.val := (pb p).1.2 (tf p)
    have zero : (rem p).val = 0 → I p = 0 := by
      intro h0
      have z : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, (∫ t in (-1 : ℝ)..1, quadratic (c p) s * ‖D p s t‖ ^ 2) = 0 := by
        intro s hs
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
        have z' : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, quadratic (c p) s * ‖D p s t‖ ^ 2 = 0 := by
          intro t ht
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
          rw [hzero p h0 s t hs.1 hs.2 ht.1 ht.2]; simp
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) z']; simp
      rw [hI]; simp only
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) z]; simp
    rcases eq_or_lt_of_le (hrem p).2.1 with h0 | hpos
    · rw [zero h0.symm, mul_zero]
      exact ⟨t0, fun h => absurd h (by rw [← h0]; exact lt_irrefl 0), fun _ => rfl⟩
    have Jf := ((pb p).2 (tf p)).1
    have Jle : ∀ v, (J p v).val ≤ 10 ^ 12 := fun v => (hJ p v (Jf v)).2
    have bnd := ((pb p).2 (tf p)).2 hpos Jle
    refine ⟨?_, fun _ => bnd.2, zero⟩
    have core := core.contract (EuclideanSpace ℂ (Fin mc × Fin H)) K x w (c p) (D p) (cf p)
      (fun a b => vec (Dh p (finProdFinEquiv (a, b)))) (fun a b => (J p (finProdFinEquiv (a, b))).val) (eps p) (sig p)
      hR (hq p) (hD p) (heps p) (hsig p) (hcut p)
      (fun a b => by simpa only [Equiv.symm_apply_apply] using hsam p (finProdFinEquiv (a, b)))
      (fun a b => ⟨(hJn p _).2 (Jf _), by
        simpa only [Equiv.symm_apply_apply] using (hJ p (finProdFinEquiv (a, b)) (Jf _)).1⟩)
    have sum2 : ∀ f : Fin (K * K) → ℝ, ∑ a, ∑ b, f (finProdFinEquiv (a, b)) = ∑ v, f v := fun f => by
      rw [← finProdFinEquiv.sum_comp f, Fintype.sum_prod_type]
    rw [sum2 (fun v => (J p v).val * ‖vec (Dh p v)‖ ^ 2), sum2 (fun v => (J p v).val)] at core
    have S0 : 0 ≤ Real.sqrt (∑ v, (J p v).val) := Real.sqrt_nonneg _
    have le1 : I p ≤ (Real.sqrt (Qsum (Dh p) (J p)) + (rem p).val * Real.sqrt (∑ v, (J p v).val)) ^ 2 := by
      refine core.trans (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by linarith [heps p, hsig p]) S0)) (add_le_add le_rfl ?_) 2)
      exact mul_le_mul_of_nonneg_right (hrem p).2.2 S0
    exact le_trans (mul_le_mul_of_nonneg_left le1 (pow_nonneg hu0 _)) bnd.1
  change ∑ p, I p ≤ _
  by_cases hall : ∀ p, (rem p).val = 0
  · rw [Finset.sum_eq_zero fun p _ => (per p).2.2 (hall p), outv]
    exact rn_nonneg M (mul_nonneg s0 one0)
  obtain ⟨p0, hp0⟩ := not_forall.1 hall
  have pos0 : 0 < (rem p0).val := lt_of_le_of_ne (hrem p0).2.1 (Ne.symm hp0)
  have n1 : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) p0.2
  have tnn : ∀ p, 0 ≤ (res p).2.2.val := fun p => (pb p).1.2 (tf p)
  have big : 1 / 10 ^ 203 ≤ ∑ p, (res p).2.2.val :=
    le_trans ((per p0).2.1 pos0) (Finset.single_le_sum (fun p _ => tnn p) (Finset.mem_univ p0))
  have sbig : (1 : ℝ) / 10 ^ 204 ≤ sm.val := by
    have b := bernoulli_one_sub_u (n - 1)
    have c1 : (1 : ℝ) / 2 ≤ om ^ (n - 1) := by
      refine le_trans ?_ b
      have h1 : ((n - 1 : ℕ) : ℝ) ≤ 10 ^ 10 := by exact_mod_cast le_trans (Nat.sub_le _ _) hn
      have := mul_le_mul_of_nonneg_right h1 u0
      have c : (10 : ℝ) ^ 10 * u ≤ 1 / 2 := by unfold u; norm_num
      linarith
    have := mul_le_mul c1 big (by positivity) (pow_nonneg hu0 _)
    refine le_trans ?_ (this.trans ssum)
    rw [show (204 : ℕ) = 203 + 1 from rfl, pow_succ (10 : ℝ) 203]
    refine le_of_eq_of_le (show (1 : ℝ) / (10 ^ 203 * 10) = (1 / 10 ^ 203) / 10 by rw [div_div]) ?_
    rw [show (1 : ℝ) / 2 * (1 / 10 ^ 203) = (1 / 10 ^ 203) / 2 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ sm.val * (onePlus M (5 / 10 ^ 4)).val := by
    refine tiny_le (le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (show (1 : ℝ) ≤ 10 by norm_num) (show 204 ≤ 250 by norm_num))) (sbig.trans ?_))
    exact le_mul_of_one_le_right s0 (le_trans (le_add_of_nonneg_right (by positivity)) one_ge)
  have outge : om * (sm.val * (onePlus M (5 / 10 ^ 4)).val) ≤ (M.mul_rn sm (onePlus M (5 / 10 ^ 4))).val := by
    rw [outv]; exact rn_ge_of_normal M normal
  refine le_trans ?_ outge
  have all : om ^ 5000 * ∑ p, I p ≤ ∑ p, (res p).2.2.val := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p _ => (per p).1
  have I0 : 0 ≤ ∑ p, I p := by
    refine Finset.sum_nonneg fun p _ => ?_
    rw [hI]
    refine intervalIntegral.integral_nonneg (by norm_num) fun s hs => ?_
    exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => mul_nonneg (hq p s hs.1 hs.2) (sq_nonneg _)
  have s2 : om ^ (n - 1) * (om ^ 5000 * ∑ p, I p) ≤ sm.val :=
    le_trans (mul_le_mul_of_nonneg_left all (pow_nonneg hu0 _)) ssum
  have s3 := mul_le_mul_of_nonneg_left (mul_le_mul s2 one_ge (by positivity) s0) hu0
  refine le_trans ?_ s3
  have e : om * (om ^ (n - 1) * (om ^ 5000 * ∑ p, I p) * (1 + 499 / 10 ^ 6))
      = (om ^ (n + 5000) * (1 + 499 / 10 ^ 6)) * ∑ p, I p := by
    have en : n + 5000 = (n - 1) + 5000 + 1 := by omega
    rw [en, pow_succ om (n - 1 + 5000), pow_add om (n - 1) 5000]
    generalize om ^ (n - 1) = P
    generalize om ^ 5000 = R
    ring
  rw [e]
  refine le_mul_of_one_le_left I0 ?_
  have b := bernoulli_one_sub_u (n + 5000)
  have h1 : ((n + 5000 : ℕ) : ℝ) ≤ 10 ^ 10 + 5000 := by
    push_cast
    have : (n : ℝ) ≤ 10 ^ 10 := by exact_mod_cast hn
    linarith
  have h2 : 1 - (10 ^ 10 + 5000) * u ≤ om ^ (n + 5000) := by
    refine le_trans ?_ b
    have := mul_le_mul_of_nonneg_right h1 u0
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
  unfold u; norm_num

end HoldErrors._quadrature

end holds.enclosures

#print axioms holds.enclosures.HoldErrors._quadrature.e2.contract
