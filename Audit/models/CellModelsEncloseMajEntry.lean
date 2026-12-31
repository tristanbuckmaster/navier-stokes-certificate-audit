import Audit.models.CellModelsEncloseMaj

/-!
# `models/cell_models.py`, `majorants` (lines 455-516): the entry of one label

The last steps of lines 492-516 and `maj_entry_spec`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

/-- The last steps (lines 492-516): the two floors, the product and the raise. -/
lemma maj_assemble {base g mbgv cl1 f10v out P G E : ℝ} (base151 : (1 : ℝ) / 10 ^ 151 ≤ base)
    (g463 : (2 : ℝ) ^ (-463 : ℤ) ≤ g) (mbg : (1 - u) * (base * g) - eta ≤ mbgv) (ple : mbgv ≤ cl1)
    (f10low : 1 + 1 / 10 ^ 10 - 3 * u ≤ f10v) (outge : (1 - u) * (cl1 * f10v) ≤ out)
    (baseP : (1 - 2600 * u) * P ≤ base) (gv : (1 - 95 / 10 ^ 12) * Real.exp E ≤ g) (P0 : 0 ≤ P)
    (GE : G ≤ Real.exp E) : P * G ≤ out := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have base0 : 0 ≤ base := le_trans (by positivity) base151
  have g0 : 0 ≤ g := le_trans (by positivity) g463
  have bg : (1 : ℝ) / 10 ^ 151 * 2 ^ (-463 : ℤ) ≤ base * g :=
    mul_le_mul base151 g463 (by positivity) base0
  have prod : (1 - 2 * u) * (base * g) ≤ mbgv := by
    refine le_trans ?_ mbg
    have h1' : eta ≤ u * (base * g) := by
      have h2' : eta ≤ u * (1 / 10 ^ 151 * 2 ^ (-463 : ℤ)) := by
        have h3' : (1 : ℝ) / 10 ^ 320 ≤ u * (1 / 10 ^ 151 * 2 ^ (-463 : ℤ)) := by
          have e : u * (1 / 10 ^ 151 * 2 ^ (-463 : ℤ)) = 1 / 10 ^ 151 * 2 ^ (-516 : ℤ) := by
            unfold u
            rw [mul_left_comm, ← zpow_add₀ (two_ne_zero)]
            all_goals rfl
          have k1 : (1 : ℝ) / 10 ^ 156 ≤ 2 ^ (-516 : ℤ) := by
            rw [show (-516 : ℤ) = -((516 : ℕ) : ℤ) by norm_num, two_neg]
            exact one_div_le_one_div_of_le (by positivity)
              (two_le_ten 5 51 16 (by norm_num) (by norm_num) (by norm_num))
          have k2 := mul_le_mul_of_nonneg_left k1 (show (0 : ℝ) ≤ 1 / 10 ^ 151 by positivity)
          have k3 : (1 : ℝ) / 10 ^ 151 * (1 / 10 ^ 156) = 1 / 10 ^ 307 := by
            rw [one_div_mul_one_div, ← pow_add]
          rw [e]
          exact (ten_inv (show 307 ≤ 320 by norm_num)).trans (k3.symm.le.trans k2)
        exact eta_small.trans h3'
      exact h2'.trans (mul_le_mul_of_nonneg_left bg hu)
    have e : (1 - 2 * u) * (base * g) = (1 - u) * (base * g) - u * (base * g) := by ring
    linarith
  have bg0 : 0 ≤ base * g := mul_nonneg base0 g0
  have cl10 : 0 ≤ cl1 := by
    refine le_trans ?_ (prod.trans ple)
    exact mul_nonneg (by linarith) bg0
  have out7 : (1 + 1 / 10 ^ 10 - 7 * u) * (base * g) ≤ out := by
    refine le_trans ?_ outge
    have h1' : (1 - 2 * u) * (base * g) ≤ cl1 := prod.trans ple
    have h2' : (1 + 1 / 10 ^ 10 - 3 * u) ≤ f10v := f10low
    have k0 : (0 : ℝ) ≤ 1 + 1 / 10 ^ 10 - 3 * u := by
      have : 3 * u ≤ 1 := by linarith
      have : (0 : ℝ) ≤ 1 / 10 ^ 10 := by norm_num
      linarith
    have h3' := mul_le_mul h1' h2' k0 cl10
    have h4' := mul_le_mul_of_nonneg_left h3' q0
    refine le_trans ?_ h4'
    have h5' : 1 + 1 / 10 ^ 10 - 7 * u ≤ (1 - u) * ((1 - 2 * u) * (1 + 1 / 10 ^ 10 - 3 * u)) := by
      unfold u; norm_num
    have h6' := mul_le_mul_of_nonneg_right h5' bg0
    have e : (1 - u) * ((1 - 2 * u) * (1 + 1 / 10 ^ 10 - 3 * u)) * (base * g)
        = (1 - u) * ((1 - 2 * u) * (base * g) * (1 + 1 / 10 ^ 10 - 3 * u)) := by ring
    linarith
  refine le_trans ?_ out7
  have E0 : 0 ≤ Real.exp E := (Real.exp_pos E).le
  have h1' : (1 - 2600 * u) * P * ((1 - 95 / 10 ^ 12) * Real.exp E) ≤ base * g :=
    mul_le_mul baseP gv (mul_nonneg (by norm_num) E0) base0
  have k0 : (0 : ℝ) ≤ 1 + 1 / 10 ^ 10 - 7 * u := by
    have : 7 * u ≤ 1 := by linarith
    have : (0 : ℝ) ≤ 1 / 10 ^ 10 := by norm_num
    linarith
  have h2' := mul_le_mul_of_nonneg_left h1' k0
  refine le_trans (mul_le_mul_of_nonneg_left GE P0) (le_trans ?_ h2')
  have h3' : (1 : ℝ) ≤ (1 + 1 / 10 ^ 10 - 7 * u) * ((1 - 2600 * u) * (1 - 95 / 10 ^ 12)) := by
    unfold u; norm_num
  have h4' := le_mul_of_one_le_left (mul_nonneg P0 E0) h3'
  have e : (1 + 1 / 10 ^ 10 - 7 * u) * ((1 - 2600 * u) * P * ((1 - 95 / 10 ^ 12) * Real.exp E))
      = (1 + 1 / 10 ^ 10 - 7 * u) * ((1 - 2600 * u) * (1 - 95 / 10 ^ 12)) * (P * Real.exp E) := by ring
  linarith

lemma maj_entry_spec (M : ArithModel) {N0 N1 : Float64Val} {L : Fin 6 → Float64Val} {b : Fin 6 → ℝ} {nt nx : ℕ}
    {ex : Fin 4 → Float64Val} {A : Fin nt → Fin nx → Float64Val} {n : Fin 11 → ℝ} {pt ps : ℤ} {pd nq : ℕ}
    (f0 : N0.IsFin) (f1 : N1.IsFin) (n0 : n 0 = N0.val) (n1 : n 1 = N1.val) (h0 : 1 ≤ N0.val) (h1 : 1 ≤ N1.val)
    (hnt : 1 ≤ nt) (hnx : 1 ≤ nx) (size : nt * nx ≤ 2500) (hA : ∀ k l, NonNegOrInf (A k l))
    (hex : ExOk ex pt ps pd nq) (hL : LogsOk L b)
    (n4 : 0 ≤ n 4 ∧ n 4 ≤ b 0) (n5 : 0 ≤ n 5 ∧ n 5 ≤ b 1) (n6 : 0 ≤ n 6 ∧ n 6 ≤ b 2)
    (n8 : 0 ≤ n 8 ∧ n 8 ≤ b 3) (n9 : 0 ≤ n 9 ∧ n 9 ≤ b 4) (n7 : 0 ≤ n 7 ∧ n 7 ≤ b 5)
    {out : Float64Val} (hm : out ∈ maj_entry M N0 N1 L ex A) :
    out ≠ .negInf ∧ (out.IsFin → 1 / 10 ^ 150 ≤ out.val ∧ (∀ k l, (A k l).IsFin) ∧
      maj_comp n (fun k l => (A k l).val) pt ps pd nq ≤ out.val) := by
  simp only [maj_entry, Prog.mem_bind, Prog.mem_each, Prog.mem_pure] at hm
  obtain ⟨pk, hpk, pl, hpl, supR, hsup, ck, hck, cl, hcl, g, hg, rfl⟩ := hm
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have q1 : 1 - u ≤ 1 := by linarith
  -- the powers
  have pkl : ∀ k : Fin nt, AtLeast (pk k) ((1 - 26 / 5 * u) * N0.val ^ k.val) := fun k => torch_pow_low (hpk k) f0 h0
  have pll : ∀ l : Fin nx, AtLeast (pl l) ((1 - 26 / 5 * u) * N1.val ^ l.val) := fun l => torch_pow_low (hpl l) f1 h1
  have ckl := torch_pow_low hck f0 h0
  have cll := torch_pow_low hcl f1 h1
  -- the sum of the terms
  have fnn : ∀ m : Fin (nt * nx),
      NonNegOrInf (M.mul_rn (pk (finProdFinEquiv.symm m).1) (pl (finProdFinEquiv.symm m).2)) :=
    fun m => nonNegOrInf_mul_rn M (pkl _).1 (pll _).1
  have low := card_low M hsup fnn fun m => hA _ _
  set F0 := (1 / 10 ^ 140 : ℝ) with hF0
  set fl := lit M (1 / 10 ^ 140) with hfl
  set fl2 := lit M (1 / 10 ^ 150) with hfl2
  have c1 := lit_dec M (x := 1 / 10 ^ 140) (ten_pow_ge (by norm_num)) (by norm_num)
  have c2 := lit_dec M (x := 1 / 10 ^ 150) (ten_pow_ge (by norm_num)) (by norm_num)
  rw [← hfl] at c1
  rw [← hfl2] at c2
  have fl0 : 0 ≤ fl.val := le_trans (mul_nonneg q0 (by norm_num)) c1.2.1
  have fl20 : 0 ≤ fl2.val := le_trans (mul_nonneg q0 (by norm_num)) c2.2.1
  set z := M.mul_rn float64Zero (M.mul_rn ck cl) with hz
  have znn : NonNegOrInf z := nonNegOrInf_mul_rn M nonNegOrInf_zero (nonNegOrInf_mul_rn M ckl.1 cll.1)
  set supR' := M.add_rn supR z with hsupR
  have snn : NonNegOrInf supR' := nonNegOrInf_add_rn M low.1 znn
  have cs := clampLow_spec c2.1 fl20 snn
  set base := clampLow fl2 supR' with hbase
  -- the logarithms
  have lb : ∀ j, |Real.log (b j)| ≤ 710 := fun j => log_size_710 (hL j).2.2.1 (hL j).2.2.2
  obtain ⟨exf, e0, e1, e2, e3, esum⟩ := hex
  have pt147 : |(pt : ℝ)| ≤ 147 := by
    have h1' := abs_nonneg (ps : ℝ)
    have h2' : (0 : ℝ) ≤ pd := Nat.cast_nonneg _
    have h3' : (0 : ℝ) ≤ nq := Nat.cast_nonneg _
    linarith
  have ps147 : |(ps : ℝ)| ≤ 147 := by
    have h1' := abs_nonneg (pt : ℝ)
    have h2' : (0 : ℝ) ≤ pd := Nat.cast_nonneg _
    have h3' : (0 : ℝ) ≤ nq := Nat.cast_nonneg _
    linarith
  have t1 := power_term M (exf 0) e0 pt147 (hL 0).1 (hL 0).2.1 (lb 0) (hL 5).1 (hL 5).2.1 (lb 5)
  have t2 := power_term M (exf 1) e1 ps147 (hL 1).1 (hL 1).2.1 (lb 1) (hL 3).1 (hL 3).2.1 (lb 3)
  have pd0 : (0 : ℝ) ≤ pd := Nat.cast_nonneg _
  have nq0 : (0 : ℝ) ≤ nq := Nat.cast_nonneg _
  have pd147 : (pd : ℝ) ≤ 147 := by
    have h1' := abs_nonneg (pt : ℝ)
    have h2' := abs_nonneg (ps : ℝ)
    linarith
  have nq147 : (nq : ℝ) ≤ 147 := by
    have h1' := abs_nonneg (pt : ℝ)
    have h2' := abs_nonneg (ps : ℝ)
    linarith
  have t3 := expo_term M (exf 2) e2 pd0 pd147 (hL 4).1 (hL 4).2.1 (lb 4)
  have nqint : nq ≤ 147 := by exact_mod_cast nq147
  have two : (M.mul_rn float64Two (ex 3)).IsFin ∧ (M.mul_rn float64Two (ex 3)).val = (nq : ℝ) := by
    have prod : float64Two.val * (ex 3).val = (nq : ℝ) := by rw [val_float64Two, e3]; ring
    have big : (147 : ℝ) ≤ 2 ^ (1000 : ℤ) :=
      le_trans (show (147 : ℝ) ≤ 2 ^ (8 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num))
    have k := holds.fields.mul_ok M isFin_float64Two (exf 3)
      (show |float64Two.val * (ex 3).val| ≤ 2 ^ (1000 : ℤ) by rw [prod, abs_of_nonneg nq0]; exact nq147.trans big)
    refine ⟨k.1, ?_⟩
    rw [mul_rn_val M k.1, prod]
    have : IsFloat64Unbounded ((nq : ℤ) : ℝ) := isFloat64Unbounded_int (by
      rw [abs_of_nonneg (by positivity)]
      have : (nq : ℤ) ≤ 147 := by exact_mod_cast nqint
      exact this.trans (by norm_num))
    rw [Int.cast_natCast] at this
    exact rn_of_unbounded M this
  have t4 := expo_term M two.1 two.2 nq0 nq147 (hL 2).1 (hL 2).2.1 (lb 2)
  have b3 : |(pd : ℝ) * Real.log (b 4)| ≤ 710 * pd := by
    rw [abs_mul, abs_of_nonneg pd0, mul_comm (710 : ℝ)]
    exact mul_le_mul_of_nonneg_left (lb 4) pd0
  have b4 : |(nq : ℝ) * Real.log (b 2)| ≤ 710 * nq := by
    rw [abs_mul, abs_of_nonneg nq0, mul_comm (710 : ℝ)]
    exact mul_le_mul_of_nonneg_left (lb 2) nq0
  have S := expo_sum M t1.1 t2.1 t3.1 t4.1 t1.2.1 t2.2.1 t3.2.1 t4.2.1 t1.2.2 t2.2.2 b3 b4
    (abs_nonneg _) (abs_nonneg _) pd0 nq0 esum
  set e1v := (if 0 ≤ pt then (pt.toNat : ℝ) * Real.log (b 0) else ((-pt).toNat : ℝ) * Real.log (b 5)) with he1
  set e2v := (if 0 ≤ ps then (ps.toNat : ℝ) * Real.log (b 1) else ((-ps).toNat : ℝ) * Real.log (b 3)) with he2
  set E := e1v + e2v + (pd : ℝ) * Real.log (b 4) + (nq : ℝ) * Real.log (b 2) with hE
  set expo := M.add_rn (M.add_rn (M.add_rn
    (open Classical in if Float64Val.lt (ex 0) float64Zero then M.mul_rn (ex 0).neg (L 5) else M.mul_rn (ex 0) (L 0))
    (open Classical in if Float64Val.lt (ex 1) float64Zero then M.mul_rn (ex 1).neg (L 3) else M.mul_rn (ex 1) (L 1)))
    (M.mul_rn (ex 2) (L 4))) (M.mul_rn (M.mul_rn float64Two (ex 3)) (L 2)) with hexpo
  -- the exponential
  have c230 := lit_val M (x := 230) (by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 230)]
    exact le_trans (show (230 : ℝ) ≤ 2 ^ (8 : ℤ) by norm_num) (two_zpow_le_omegaMax (by norm_num)))
  have r230 := abs_le.1 (rn_rel_err_pos M (x := 230)
    (normal_of_ge ((ten_inv (Nat.zero_le 300)).trans (by norm_num))))
  set c := (lit M 230).neg with hc
  have cf : c.IsFin := isFin_neg_iff.2 c230.1
  have cv : c.val = -M.rn 230 := by rw [hc, val_neg, c230.2]
  have u230 : u * 230 ≤ 1 / 10 ^ 15 * 230 := mul_le_mul_of_nonneg_right hu1 (by norm_num)
  have arg : (clampLow c expo).IsFin ∧ expo.val ≤ (clampLow c expo).val ∧
      -231 ≤ (clampLow c expo).val := by
    have c231 : -231 ≤ c.val := by rw [cv]; linarith [r230.2]
    unfold clampLow
    split_ifs with h
    · refine ⟨cf, ?_, c231⟩
      obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin S.1
      obtain ⟨w, hw, ew⟩ := exists_finite_of_isFin cf
      rw [ev, ew] at h ⊢
      exact le_of_lt (show v < w from h)
    · refine ⟨S.1, le_rfl, c231.trans ?_⟩
      obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin S.1
      obtain ⟨w, hw, ew⟩ := exists_finite_of_isFin cf
      rw [ev, ew] at h ⊢
      exact not_lt.1 (show ¬ (v < w) from h)
  have gx := (hg.1 arg.1)
  have gnn : NonNegOrInf g := gx.1
  have pnn : NonNegOrInf (M.mul_rn base g) := nonNegOrInf_mul_rn M cs.1 gnn
  have cf' := clampLow_spec c1.1 fl0 pnn
  set cl1 := clampLow fl (M.mul_rn base g) with hcl1
  set f10 := one_plus M (1 / 10 ^ 10) with hf10
  have F := one_plus_ten M
  rw [← hf10] at F
  have f10nn : NonNegOrInf f10 := one_plus_nni M (by norm_num)
  have onn : NonNegOrInf (M.mul_rn cl1 f10) := nonNegOrInf_mul_rn M cf'.1 f10nn
  refine ⟨onn.1, fun hf => ?_⟩
  have m3 := mul_low M cf'.1 f10nn hf
  obtain ⟨pf, ple, pfl⟩ := cf'.2 m3.1
  have m2 := mul_low M cs.1 gnn pf
  obtain ⟨sf, sle, sfl⟩ := cs.2 m2.1
  have gf := m2.2.1
  have a1 := add_low M low.1 znn sf
  have Af : ∀ k l, (A k l).IsFin := by
    intro k l
    have := ((low.2 a1.1).1 (finProdFinEquiv (k, l))).2
    simpa only [Equiv.symm_apply_apply] using this
  have small140 : (1 : ℝ) / 10 ^ 141 ≤ fl.val := by
    refine le_trans ?_ c1.2.1
    have h1' : (1 : ℝ) / 10 ^ 141 ≤ (1 - 1 / 10 ^ 15) * (1 / 10 ^ 140) := by norm_num
    exact h1'.trans (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))
  have cl141 : (1 : ℝ) / 10 ^ 141 ≤ cl1.val := small140.trans pfl
  -- the value is at least the floor, and at least `cl1`
  have f1' : 1 ≤ f10.val := by
    have : 3 * u ≤ 1 / 10 ^ 10 := by unfold u; norm_num
    linarith [F.2.1]
  have outge : (1 - u) * (cl1.val * f10.val) ≤ (M.mul_rn cl1 f10).val := by
    rw [mul_rn_val M hf]
    refine rn_ge_of_normal M (normal_of_ge ?_)
    have h1' := mul_le_mul cl141 f1' zero_le_one (le_trans (by positivity) cl141)
    rw [mul_one] at h1'
    exact (ten_inv (show 141 ≤ 300 by norm_num)).trans h1'
  have cl10 : 0 ≤ cl1.val := le_trans (by positivity) cl141
  have out150 : 1 / 10 ^ 150 ≤ (M.mul_rn cl1 f10).val := by
    have h1' := mul_le_mul_of_nonneg_left (mul_le_mul cl141 f1' zero_le_one cl10) q0
    rw [mul_one] at h1'
    have h2' : (1 : ℝ) / 10 ^ 150 ≤ (1 - 1 / 10 ^ 15) * (1 / 10 ^ 141) := by norm_num
    have h3' : (1 - 1 / 10 ^ 15) * (1 / 10 ^ 141) ≤ (1 - u) * (1 / 10 ^ 141 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    linarith
  refine ⟨out150, Af, ?_⟩
  -- the exact value
  set P := ∑ k : Fin nt, ∑ l : Fin nx, n 0 ^ k.val * n 1 ^ l.val * (A k l).val with hP
  set G := tpow (n 4) (n 7) pt * tpow (n 5) (n 8) ps * n 9 ^ pd * n 6 ^ nq with hG
  change P * G ≤ (M.mul_rn cl1 f10).val
  have N00 : (0 : ℝ) ≤ N0.val := by linarith
  have N10 : (0 : ℝ) ≤ N1.val := by linarith
  have A0 : ∀ k l, 0 ≤ (A k l).val := fun k l => (hA k l).2 (Af k l)
  have P0 : 0 ≤ P := by
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
    rw [n0, n1]
    exact mul_nonneg (mul_nonneg (pow_nonneg N00 _) (pow_nonneg N10 _)) (A0 k l)
  have b0' : ∀ j, 0 < b j := fun j => lt_of_lt_of_le (by positivity) (hL j).2.2.1
  -- the powers in `G` are at most `exp E`
  have tp : ∀ (up down bu bd : ℝ) (p : ℤ), 0 ≤ up → up ≤ bu → 0 < bu → 0 ≤ down → down ≤ bd → 0 < bd →
      0 ≤ tpow up down p ∧ tpow up down p ≤ Real.exp (if 0 ≤ p then (p.toNat : ℝ) * Real.log bu
        else ((-p).toNat : ℝ) * Real.log bd) := by
    intro up down bu bd p u0 uu u1 d0 dd d1
    unfold tpow
    split_ifs with h
    · refine ⟨pow_nonneg u0 _, ?_⟩
      rw [Real.exp_nat_mul, Real.exp_log u1]
      exact pow_le_pow_left₀ u0 uu _
    · refine ⟨pow_nonneg d0 _, ?_⟩
      rw [Real.exp_nat_mul, Real.exp_log d1]
      exact pow_le_pow_left₀ d0 dd _
  have g1 := tp (n 4) (n 7) (b 0) (b 5) pt n4.1 n4.2 (b0' 0) n7.1 n7.2 (b0' 5)
  have g2 := tp (n 5) (n 8) (b 1) (b 3) ps n5.1 n5.2 (b0' 1) n8.1 n8.2 (b0' 3)
  rw [← he1] at g1
  rw [← he2] at g2
  have g3 : n 9 ^ pd ≤ Real.exp ((pd : ℝ) * Real.log (b 4)) := by
    rw [Real.exp_nat_mul, Real.exp_log (b0' 4)]
    exact pow_le_pow_left₀ n9.1 n9.2 _
  have g4 : n 6 ^ nq ≤ Real.exp ((nq : ℝ) * Real.log (b 2)) := by
    rw [Real.exp_nat_mul, Real.exp_log (b0' 2)]
    exact pow_le_pow_left₀ n6.1 n6.2 _
  have G0 : 0 ≤ G := mul_nonneg (mul_nonneg (mul_nonneg g1.1 g2.1) (pow_nonneg n9.1 _)) (pow_nonneg n6.1 _)
  have GE : G ≤ Real.exp E := by
    rw [hE, Real.exp_add, Real.exp_add, Real.exp_add, hG]
    refine mul_le_mul (mul_le_mul (mul_le_mul g1.2 g2.2 g2.1 (Real.exp_pos _).le) g3 (pow_nonneg n9.1 _)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) g4 (pow_nonneg n6.1 _)
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le)
  have gexp : (1 - 95 / 10 ^ 12) * Real.exp E ≤ g.val ∧ (2 : ℝ) ^ (-463 : ℤ) ≤ g.val :=
    exp_card_low (a := (clampLow c expo).val) (gx.2 gf) (le_trans S.2.1 arg.2.1) arg.2.2
  have baseP : (1 - 2600 * u) * P ≤ base.val := by
    have supge : (1 - u) * supR.val ≤ base.val := by
      have z0 : 0 ≤ z.val := znn.2 a1.2.1
      refine le_trans ?_ sle
      refine le_trans (mul_le_mul_of_nonneg_left ?_ q0) a1.2.2.2.2
      linarith
    rw [hP, n0, n1]
    exact base_low M h0 h1 size hA pkl pll hsup a1.1 supge (c2.2.1.trans sfl) A0
  have base151 : (1 : ℝ) / 10 ^ 151 ≤ base.val := by
    refine le_trans ?_ sfl
    refine le_trans ?_ c2.2.1
    have h1' : (1 : ℝ) / 10 ^ 151 ≤ (1 - 1 / 10 ^ 15) * (1 / 10 ^ 150) := by norm_num
    exact h1'.trans (mul_le_mul_of_nonneg_right (by linarith) (by norm_num))
  exact maj_assemble base151 gexp.2 m2.2.2.2.2 ple F.2.1 outge baseP gexp.1 P0 GE

end models.cell_models
