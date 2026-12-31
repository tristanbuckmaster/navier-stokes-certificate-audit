import Audit.models.CellModelsEncloseMajEntry

/-!
# `models/cell_models.py`, `majorants` (lines 475-514): the norm over the components, the model part, the area
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

/-! ### The norm over the components (lines 475-497) -/

lemma qsize_le (q : Fin 4) : qsize q ≤ 9 := by fin_cases q <;> simp [qsize]

lemma qsize_pos (q : Fin 4) : 0 < qsize q := by fin_cases q <;> simp [qsize]

/-- The exact amplitude part of one label and quantity. -/
noncomputable def maj_amp_exact (n : Fin 11 → ℝ) {H : ℕ} (c : MajCell H) (k : Fin c.h) (q : Fin 4)
    (pt ps : Fin 24 → ℤ) (pd nq : Fin 24 → ℕ) : ℝ :=
  Real.sqrt (∑ i : Fin (qsize q), maj_comp n (fun k' l => (c.A k (qcomp q i) k' l).val) (pt (qcomp q i))
    (ps (qcomp q i)) (pd (qcomp q i)) (nq (qcomp q i)) ^ 2)

lemma maj_comp_nonneg {n : Fin 11 → ℝ} (hn : ∀ i : Fin 11, i.val < 10 → 0 ≤ n i) {nt nx : ℕ}
    {A : Fin nt → Fin nx → ℝ} (hA : ∀ k l, 0 ≤ A k l) (pt ps : ℤ) (pd nq : ℕ) : 0 ≤ maj_comp n A pt ps pd nq := by
  have tp : ∀ (x y : ℝ) (p : ℤ), 0 ≤ x → 0 ≤ y → 0 ≤ tpow x y p := by
    intro x y p x0 y0; unfold tpow; split_ifs
    · exact pow_nonneg x0 _
    · exact pow_nonneg y0 _
  unfold maj_comp
  refine mul_nonneg ?_ (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_)
  · exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (pow_nonneg (hn 0 (by norm_num)) _) (pow_nonneg (hn 1 (by norm_num)) _)) (hA k l)
  · exact tp _ _ _ (hn 4 (by decide)) (hn 7 (by decide))
  · exact tp _ _ _ (hn 5 (by decide)) (hn 8 (by decide))
  · exact pow_nonneg (hn 9 (by decide)) _
  · exact pow_nonneg (hn 6 (by decide)) _

lemma maj_amp_spec (M : ArithModel) {H : ℕ} {flat : Fin 11 → Float64Val} {L : Fin 6 → Float64Val} {b : Fin 6 → ℝ}
    {cell : Option (MajCell H)} {h : Fin H} {q : Fin 4} {pt ps : Fin 24 → ℤ} {pd nq : Fin 24 → ℕ}
    {n : Fin 11 → ℝ} (nv : ∀ i, n i = (flat i).val) (nn : ∀ i : Fin 11, i.val < 10 → 0 ≤ n i)
    (f0 : (flat 0).IsFin) (f1 : (flat 1).IsFin) (h0 : 1 ≤ (flat 0).val) (h1 : 1 ≤ (flat 1).val)
    (hcell : ∀ c, cell = some c → Function.Injective c.idx ∧ c.nt ≤ 100 ∧ c.nx ≤ 100 ∧ 1 ≤ c.nt ∧ 1 ≤ c.nx ∧
      c.nt * c.nx ≤ 2500 ∧ ∀ k n k' l, NonNegOrInf (c.A k n k' l))
    (hex : ∀ c k, cell = some c → c.idx k = h → ∀ m, ExOk (c.ex k m) (pt m) (ps m) (pd m) (nq m))
    (hL : LogsOk L b)
    (n4 : n 4 ≤ b 0) (n5 : n 5 ≤ b 1) (n6 : n 6 ≤ b 2) (n8 : n 8 ≤ b 3) (n9 : n 9 ≤ b 4) (n7 : n 7 ≤ b 5)
    {M0 : Float64Val} (hm : M0 ∈ maj_amp M flat L cell h q) :
    NonNegOrInf M0 ∧ (M0.IsFin → 0 ≤ M0.val ∧
      (∀ c k, cell = some c → c.idx k = h → 1 / 10 ^ 151 ≤ M0.val ∧
        (1 - 8 * u) * maj_amp_exact n c k q pt ps pd nq ≤ M0.val) ∧
      ((∀ c, cell = some c → ¬∃ k, c.idx k = h) → M0.val = 0)) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have zero : M0 = float64Zero → (∀ c k, cell = some c → c.idx k = h → False) →
      NonNegOrInf M0 ∧ (M0.IsFin → 0 ≤ M0.val ∧
        (∀ c k, cell = some c → c.idx k = h → 1 / 10 ^ 151 ≤ M0.val ∧
          (1 - 8 * u) * maj_amp_exact n c k q pt ps pd nq ≤ M0.val) ∧
        ((∀ c, cell = some c → ¬∃ k, c.idx k = h) → M0.val = 0)) := by
    rintro rfl no
    exact ⟨nonNegOrInf_zero, fun _ => ⟨le_rfl, fun c k e1 e2 => (no c k e1 e2).elim, fun _ => rfl⟩⟩
  cases cell with
  | none =>
    simp only [maj_amp, Prog.mem_pure] at hm
    exact zero hm (fun c k e _ => by cases e)
  | some c =>
    simp only [maj_amp] at hm
    by_cases stored : ∃ k, c.idx k = h
    swap
    · rw [dif_neg stored, Prog.mem_pure] at hm
      exact zero hm (fun c' k e e2 => by cases e; exact stored ⟨k, e2⟩)
    rw [dif_pos stored, Prog.mem_bind] at hm
    obtain ⟨v, hv, hf⟩ := hm
    rw [Prog.mem_each] at hv
    obtain ⟨inj, -, -, nt1, nx1, size, Ann⟩ := hcell c rfl
    set k := stored.choose with hk
    have kh : c.idx k = h := stored.choose_spec
    have one : ∀ i : Fin (qsize q), v i ≠ .negInf ∧ ((v i).IsFin → 1 / 10 ^ 150 ≤ (v i).val ∧
        (∀ k' l, (c.A k (qcomp q i) k' l).IsFin) ∧
        maj_comp n (fun k' l => (c.A k (qcomp q i) k' l).val) (pt (qcomp q i)) (ps (qcomp q i)) (pd (qcomp q i))
          (nq (qcomp q i)) ≤ (v i).val) := by
      intro i
      exact maj_entry_spec M f0 f1 (nv 0) (nv 1) h0 h1 nt1 nx1 size (fun k' l => Ann _ _ _ _)
        (hex c k rfl kh _) hL ⟨nn 4 (by decide), n4⟩ ⟨nn 5 (by decide), n5⟩ ⟨nn 6 (by decide), n6⟩
        ⟨nn 8 (by decide), n8⟩ ⟨nn 9 (by decide), n9⟩ ⟨nn 7 (by decide), n7⟩ (hv i)
    have fr := _frobenius_along.contract M (qsize_le q) v
      (fun i => ⟨(one i).1, fun f => ((one i).2 f).1⟩) hf
    refine ⟨fr.1, fun f => ?_⟩
    obtain ⟨vf, close⟩ := fr.2.1 f
    set R := Real.sqrt (∑ i, (v i).val ^ 2) with hR
    have vlow : ∀ i, 1 / 10 ^ 150 ≤ (v i).val := fun i => ((one i).2 (vf i)).1
    have R150 : 1 / 10 ^ 150 ≤ R := by
      have i0 : Fin (qsize q) := ⟨0, qsize_pos q⟩
      have h1' : (v i0).val ^ 2 ≤ ∑ i, (v i).val ^ 2 :=
        Finset.single_le_sum (f := fun i => (v i).val ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i0)
      have h2' := Real.le_sqrt_of_sq_le h1'
      exact (vlow i0).trans h2'
    have low : (1 - 8 * u) * R ≤ M0.val := by
      have h1' := (abs_le.1 close).1
      rw [show (1 - 8 * u) * R = R - 8 * u * R by ring]
      linarith
    have M151 : 1 / 10 ^ 151 ≤ M0.val := by
      refine le_trans ?_ low
      have h1' := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - 8 * u by linarith) R150 (by positivity) (by linarith)
      exact le_trans (by norm_num) h1'
    refine ⟨le_trans (by positivity) M151, fun c' k' e e2 => ?_, fun no => (no c rfl stored).elim⟩
    cases e
    have : k' = k := inj (e2.trans kh.symm)
    subst this
    refine ⟨M151, le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) low⟩
    unfold maj_amp_exact
    rw [hR]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    have k1 := (one i).2 (vf i)
    refine pow_le_pow_left₀ (maj_comp_nonneg nn (fun a b => ?_) _ _ _ _) k1.2.2 2
    exact (Ann _ _ _ _).2 (k1.2.1 a b)

/-! ### The model part (lines 506-514) -/

/-- The modulus on the card, from below. -/
lemma mod_abs_low (M : ArithModel) {z0 : ComplexF} {v : Float64Val} (k : v ∈ Assume.cuda.abs M z0) :
    AtLeast v ((1 - 6 * u) * kept z0) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  refine ⟨k.1, fun f => ?_⟩
  have e := (abs_le.1 (k.2 f).2).1
  unfold kept
  split_ifs with h
  swap
  · rw [mul_zero]; exact k.1.2 f
  set z := ‖z0.val‖ with hz
  have z900 : (2 : ℝ) ^ (-900 : ℤ) ≤ z := h
  have z0 : 0 ≤ z := norm_nonneg _
  have rz := rn_ge_of_normal M (le_trans (show (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-900 : ℤ) from
    zpow_le_zpow_right₀ one_le_two (by norm_num)) h)
  have small : (2 : ℝ) ^ (-1000 : ℤ) ≤ u * z := by
    have h1' : (2 : ℝ) ^ (-1000 : ℤ) ≤ u * 2 ^ (-900 : ℤ) := by
      unfold u
      rw [← zpow_add₀ (two_ne_zero)]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact h1'.trans (mul_le_mul_of_nonneg_left z900 hu)
  have h4' := mul_le_mul_of_nonneg_left rz (show (0 : ℝ) ≤ 1 - 4 * u by linarith)
  have h5' : 1 - 5 * u ≤ (1 - 4 * u) * (1 - u) := by
    rw [show (1 - 4 * u) * (1 - u) = 1 - 5 * u + 4 * (u * u) by ring]
    linarith [mul_nonneg hu hu]
  have h6' := mul_le_mul_of_nonneg_right h5' z0
  have e1 : (1 - 4 * u) * M.rn z = M.rn z - 4 * u * M.rn z := by ring
  have e2 : (1 - 4 * u) * ((1 - u) * z) = (1 - 4 * u) * (1 - u) * z := by ring
  have e3 : (1 - 6 * u) * z = (1 - 5 * u) * z - u * z := by ring
  linarith

/-- The sum over at most nine components, from below. -/
lemma sum9_low (M : ArithModel) {m : ℕ} (m9 : m ≤ 9) {f : Fin m → Float64Val} {kp : Fin m → ℝ} (kp0 : ∀ c, 0 ≤ kp c)
    (hf : ∀ c, AtLeast (f c) ((1 - 6 * u) * kp c)) {s : Float64Val} (hs : s ∈ Assume.torch.sum M f) :
    AtLeast s ((1 - 14 * u) * ∑ c, kp c) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have q1 : 1 - u ≤ 1 := by linarith
  set S := ∑ c, kp c with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun c _ => kp0 c
  have low := Assume.torch.sum_lower M hs fun c => (hf c).1
  refine ⟨low.1, fun f' => ?_⟩
  have all := low.2 f'
  have h1' : (1 - 6 * u) * S ≤ ∑ c, (f c).val := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => (hf c).2 (all.1 c)
  have h2' : 1 - 8 * u ≤ (1 - u) ^ (m - 1) := by
    refine le_trans ?_ (pow_le_pow_of_le_one q0 q1 (show m - 1 ≤ 8 by omega))
    have := one_sub_pow 8
    push_cast at this
    exact this
  have t0 : 0 ≤ ∑ c, (f c).val := Finset.sum_nonneg fun c _ => (hf c).1.2 (all.1 c)
  have h3' := mul_le_mul_of_nonneg_right h2' t0
  have h4' := mul_le_mul_of_nonneg_left h1' (show (0 : ℝ) ≤ 1 - 8 * u by linarith)
  have h5' : 1 - 14 * u ≤ (1 - 8 * u) * (1 - 6 * u) := by
    rw [show (1 - 8 * u) * (1 - 6 * u) = 1 - 14 * u + 48 * (u * u) by ring]
    linarith [mul_nonneg hu hu]
  have h6' := mul_le_mul_of_nonneg_right h5' S0
  have e : (1 - 8 * u) * ((1 - 6 * u) * S) = (1 - 8 * u) * (1 - 6 * u) * S := by ring
  linarith [all.2]

/-- One term of the model part, from below (lines 506-514). -/
lemma model_term (M : ArithModel) {pa pb s sqA sqB root : Float64Val} {X Y S sa sb A : ℝ}
    (pal : AtLeast pa ((1 - 26 / 5 * u) * X)) (pbl : AtLeast pb ((1 - 26 / 5 * u) * Y)) (N2a : 1 ≤ X) (N3b : 1 ≤ Y)
    (sqa : AtLeast sqA ((1 - u) * sa)) (sqb : AtLeast sqB ((1 - u) * sb)) (sa1 : 1 ≤ sa) (sb1 : 1 ≤ sb)
    (sl : AtLeast s ((1 - 14 * u) * S)) (Sbig : (1 : ℝ) / 10 ^ 272 ≤ S)
    (rf : root.IsFin) (r0 : 0 < root.val) (rup : root.val ≤ (1 + 5 * u) * A) (Ap : 0 < A) (sA : A ≤ 10 ^ 13)
    (af : (M.mul_rn pa pb).IsFin) (bf : (M.div_rn (M.mul_rn s (M.mul_rn sqA sqB)) root).IsFin) :
    (1 - 40 * u) * (X * Y * (S * (sa * sb) / A))
        ≤ (M.mul_rn pa pb).val * (M.div_rn (M.mul_rn s (M.mul_rn sqA sqB)) root).val ∧
      (1 : ℝ) / 10 ^ 290 ≤ X * Y * (S * (sa * sb) / A) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have Spos : 0 < S := lt_of_lt_of_le (by positivity) Sbig
  have S0 : 0 ≤ S := Spos.le
  have sab1 : 1 ≤ sa * sb := by
    have := mul_le_mul sa1 sb1 zero_le_one (le_trans zero_le_one sa1)
    rwa [one_mul] at this
  have pp1 : 1 ≤ X * Y := by
    have := mul_le_mul N2a N3b zero_le_one (le_trans zero_le_one N2a)
    rwa [one_mul] at this
  have qlow : (1 : ℝ) / 10 ^ 286 ≤ S * (sa * sb) / A := by
    rw [le_div_iff₀ Ap]
    have h1' := mul_le_mul_of_nonneg_left sA (show (0 : ℝ) ≤ 1 / 10 ^ 286 by positivity)
    have h2' := mul_le_mul Sbig sab1 zero_le_one Spos.le
    rw [mul_one] at h2'
    refine h1'.trans (le_trans ?_ h2')
    rw [mul_comm]
    exact ten_mul (d := 14) rfl (by norm_num)
  have big : (1 : ℝ) / 10 ^ 290 ≤ X * Y * (S * (sa * sb) / A) := by
    have h1' := mul_le_mul pp1 qlow (by positivity) (le_trans zero_le_one pp1)
    rw [one_mul] at h1'
    exact (ten_inv (show 286 ≤ 290 by norm_num)).trans h1'
  refine ⟨?_, big⟩
  have args : (M.mul_rn pa pb).IsFin ∧ (M.div_rn (M.mul_rn s (M.mul_rn sqA sqB)) root).IsFin := ⟨af, bf⟩
  have h5 : (0 : ℝ) ≤ 1 - 26 / 5 * u := by linarith
  have h5h : (1 : ℝ) / 2 ≤ 1 - 26 / 5 * u := by linarith
  have N2p : (0 : ℝ) ≤ X := le_trans zero_le_one N2a
  have N3p : (0 : ℝ) ≤ Y := le_trans zero_le_one N3b
  have pab := atLeast_mul M pal pbl (mul_nonneg h5 N2p) (mul_nonneg h5 N3p) (Or.inr (by
    refine normal_of_ge (le_trans quarter ?_)
    have a1' := mul_le_mul h5h N2a zero_le_one h5
    have a2' := mul_le_mul h5h N3b zero_le_one h5
    rw [mul_one] at a1' a2'
    exact mul_le_mul a1' a2' (by norm_num) (mul_nonneg h5 N2p)))
  have sa0 : 0 ≤ sa := le_trans zero_le_one sa1
  have sb0 : 0 ≤ sb := le_trans zero_le_one sb1
  have qh : (1 : ℝ) / 2 ≤ 1 - u := by linarith
  have sqab := atLeast_mul M sqa sqb (mul_nonneg q0 sa0) (mul_nonneg q0 sb0) (Or.inr (by
    refine normal_of_ge (le_trans quarter ?_)
    have a1' := mul_le_mul qh sa1 zero_le_one q0
    have a2' := mul_le_mul qh sb1 zero_le_one q0
    rw [mul_one] at a1'
    rw [mul_one] at a2'
    exact mul_le_mul a1' a2' (by norm_num) (mul_nonneg q0 sa0)))
  have sq3 : AtLeast (M.mul_rn sqA sqB) ((1 - 3 * u) * (sa * sb)) := by
    refine sqab.mono ?_
    have h1' : 1 - 3 * u ≤ (1 - u) * ((1 - u) * (1 - u)) := by
      rw [show (1 - u) * ((1 - u) * (1 - u)) = 1 - 3 * u + u * u * (3 - u) by ring]
      linarith [mul_nonneg (mul_nonneg hu hu) (show (0 : ℝ) ≤ 3 - u by linarith)]
    have h2' := mul_le_mul_of_nonneg_right h1' (mul_nonneg sa0 sb0)
    have e : (1 - u) * ((1 - u) * (1 - u)) * (sa * sb) = (1 - u) * ((1 - u) * sa * ((1 - u) * sb)) := by ring
    linarith
  have h3h : (1 : ℝ) / 2 ≤ 1 - 14 * u := by linarith
  have h3h' : (1 : ℝ) / 2 ≤ 1 - 3 * u := by linarith
  have xl := atLeast_mul M sl sq3 (mul_nonneg (by linarith) (S0))
    (mul_nonneg (by linarith) (mul_nonneg sa0 sb0)) (Or.inr (by
      refine normal_of_ge ?_
      have a1' := mul_le_mul h3h Sbig (by positivity) (by linarith)
      have a2' := mul_le_mul h3h' sab1 zero_le_one (by linarith)
      rw [mul_one] at a2'
      have a3' := mul_le_mul a1' a2' (by norm_num) (mul_nonneg (by linarith) (S0))
      refine le_trans ?_ a3'
      have k1 := ten_mul (c := 8) (a := 300) (b := 272) (d := 28) rfl (by norm_num)
      have k0 : (0 : ℝ) ≤ 1 / 10 ^ 300 := by positivity
      linarith))
  set rs := (1 + 5 * u) * A with hrs
  set px := (1 - u) * ((1 - 14 * u) * S * ((1 - 3 * u) * (sa * sb))) with hpx
  set Q := S * (sa * sb) / A with hQ
  have Q0 : 0 ≤ Q := le_trans (by positivity) qlow
  have px0 : 0 ≤ px := mul_nonneg q0 (mul_nonneg (mul_nonneg (by linarith) (S0))
    (mul_nonneg (by linarith) (mul_nonneg sa0 sb0)))
  have rs0 : 0 < rs := mul_pos (by linarith) Ap
  have ratio : (1 - 23 * u) * Q ≤ px / rs := by
    rw [le_div_iff₀ rs0]
    have e : (1 - 23 * u) * Q * rs = (1 - 23 * u) * (1 + 5 * u) * (S * (sa * sb)) := by
      rw [hQ, hrs]; field_simp <;> ring
    have e2 : px = (1 - u) * (1 - 14 * u) * (1 - 3 * u) * (S * (sa * sb)) := by rw [hpx]; ring
    rw [e, e2]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (S0) (mul_nonneg sa0 sb0))
    unfold u; norm_num
  have ratio_n : (1 : ℝ) / 10 ^ 300 ≤ px / rs := by
    refine le_trans ?_ ratio
    have a1' := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - 23 * u by linarith) qlow (by positivity) (by linarith)
    refine le_trans ?_ a1'
    have k1 := ten_mul (c := 2) (a := 300) (b := 286) (d := 14) rfl (by norm_num)
    linarith
  have dl := div_low M xl rf r0 rup px0 (Or.inr (normal_of_ge ratio_n)) args.2
  have m1 := pab.2 args.1
  have m0' : 0 ≤ (1 - u) * ((1 - 26 / 5 * u) * X * ((1 - 26 / 5 * u) * Y)) :=
    mul_nonneg q0 (mul_nonneg (mul_nonneg h5 N2p) (mul_nonneg h5 N3p))
  have qn : NonNegOrInf (M.div_rn (M.mul_rn s (M.mul_rn sqA sqB)) root) :=
    nonNegOrInf_of_fin args.2 dl.2.1
  have qlow2 : (1 - 24 * u) * Q ≤ (M.div_rn (M.mul_rn s (M.mul_rn sqA sqB)) root).val := by
    refine le_trans ?_ dl.2.2
    have h1' := mul_le_mul_of_nonneg_left ratio q0
    have h2' : 1 - 24 * u ≤ (1 - u) * (1 - 23 * u) := by
      rw [show (1 - u) * (1 - 23 * u) = 1 - 24 * u + 23 * (u * u) by ring]
      linarith [mul_nonneg hu hu]
    have h3' := mul_le_mul_of_nonneg_right h2' Q0
    rw [mul_assoc] at h3'
    exact h3'.trans h1'
  set PP := X * Y with hPP
  have PP0 : 0 ≤ PP := le_trans zero_le_one pp1
  have plow : (1 - 12 * u) * PP ≤ (M.mul_rn pa pb).val := by
    refine le_trans ?_ m1
    have h1' : 1 - 12 * u ≤ (1 - u) * ((1 - 26 / 5 * u) * (1 - 26 / 5 * u)) := by
      rw [show (1 - u) * ((1 - 26 / 5 * u) * (1 - 26 / 5 * u)) = 1 - 57 / 5 * u + u * u * (936 / 25 - 676 / 25 * u) by ring]
      linarith [mul_nonneg (mul_nonneg hu hu) (show (0 : ℝ) ≤ 936 / 25 - 676 / 25 * u by linarith)]
    have h2' := mul_le_mul_of_nonneg_right h1' PP0
    have e : (1 - u) * ((1 - 26 / 5 * u) * (1 - 26 / 5 * u)) * PP
        = (1 - u) * ((1 - 26 / 5 * u) * X * ((1 - 26 / 5 * u) * Y)) := by rw [hPP]; ring
    linarith
  have h1' := mul_le_mul plow qlow2 (mul_nonneg (by linarith) Q0) (le_trans (mul_nonneg (by linarith) PP0) plow)
  refine le_trans ?_ h1'
  have h5' : 1 - 40 * u ≤ (1 - 12 * u) * (1 - 24 * u) := by unfold u; norm_num
  have h6' := mul_le_mul_of_nonneg_right h5' (mul_nonneg PP0 Q0)
  have e : (1 - 12 * u) * PP * ((1 - 24 * u) * Q) = (1 - 12 * u) * (1 - 24 * u) * (PP * Q) := by ring
  linarith

end models.cell_models
