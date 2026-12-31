import Audit.bounds.SubCellDef
import Audit.bounds.SubCellSample

/-!
# `_sub_cell_suprema`: rounding lemmas and step 3 (the stored nodes)

Page: `second_model_suprema.md`, section `_sub_cell_suprema`, step 3 and the rounding of `rss`, `ez_t`, `ez_x`.
`node_t`, `node_h` say where the stored nodes lie in the sub-cell; `kappa_low` is the lower bound of `kappa`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-- Exact value of the product that is not lost: 0 or in the normal range (range monitor, test `:840`). -/
def Kept (x : ℝ) : Prop := x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|

lemma abs_rn_ge {x : ℝ} (h : Kept x) : (1 - u) * |x| ≤ |M.rn x| := by
  have h1 := rn_rel_err M h
  have h2 := abs_sub_abs_le_abs_sub x (M.rn x)
  rw [abs_sub_comm] at h2
  linarith

lemma rn_ge_kept {x : ℝ} (h : Kept x) (x0 : 0 ≤ x) : (1 - u) * x ≤ M.rn x := by
  have := abs_rn_ge M h
  rwa [abs_of_nonneg x0, abs_of_nonneg (rn_nonneg M x0)] at this

lemma u_small : u ≤ 1 / 10 ^ 15 := u_le

lemma normal_of_ge {x : ℝ} (h : 1 / 10 ^ 300 ≤ x) : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := by
  refine le_trans ?_ h
  rw [show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by
    rw [show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (10 : ℝ) ^ 300 = (10 ^ 3) ^ 100 := by rw [← pow_mul]
    _ ≤ (2 ^ 10) ^ 100 := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = 2 ^ 1000 := by rw [← pow_mul]
    _ ≤ 2 ^ 1022 := pow_le_pow_right₀ one_le_two (by norm_num)

lemma tiny {x : ℝ} (h : 1 / 10 ^ 40 ≤ x) : 1 / 10 ^ 300 ≤ x :=
  le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 40 ≤ 300))) h

/-- A rounded value of a number that is at least `10^-300`. -/
lemma rn_two {x : ℝ} (h : 1 / 10 ^ 300 ≤ x) : (1 - u) * x ≤ M.rn x ∧ M.rn x ≤ (1 + u) * x :=
  ⟨rn_ge_of_normal M (normal_of_ge h), rn_le_of_normal M (normal_of_ge h)⟩

lemma fin_rn {x : ℝ} (h : |x| ≤ 10 ^ 30) : |M.rn x| ≤ omegaMax := by
  refine abs_rn_le_omegaMax M (h.trans ?_)
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 30 ≤ 100)).trans ten_pow_100_le_omegaMax

lemma add_ok {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : |a.val + b.val| ≤ 10 ^ 30) :
    (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  have f := (add_rn_isFin_iff M).2 ⟨ha, hb, fin_rn M h⟩
  exact ⟨f, add_rn_val M f⟩

lemma sub_ok {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : |a.val - b.val| ≤ 10 ^ 30) :
    (M.sub_rn a b).IsFin ∧ (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  have f := (sub_rn_isFin_iff M).2 ⟨ha, hb, fin_rn M h⟩
  exact ⟨f, sub_rn_val M f⟩

lemma mul_ok {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : |a.val * b.val| ≤ 10 ^ 30) :
    (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  have f := (mul_rn_isFin_iff M).2 ⟨ha, hb, fin_rn M h⟩
  exact ⟨f, mul_rn_val M f⟩

lemma lit_small {x : ℝ} (h : |x| ≤ 10 ^ 30) : (lit M x).IsFin ∧ (lit M x).val = M.rn x :=
  lit_val M (h.trans ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 30 ≤ 100)).trans
    ten_pow_100_le_omegaMax))

/-- A whole number of moderate size is stored exactly. -/
lemma lit_nat {k : ℕ} (h : k ≤ 100000) : (lit M (k : ℝ)).IsFin ∧ (lit M (k : ℝ)).val = k := by
  have hk : (k : ℝ) ≤ 100000 := by exact_mod_cast h
  obtain ⟨f, v⟩ := lit_small M (x := (k : ℝ)) (by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hk.trans (by norm_num))
  exact ⟨f, by rw [v, rn_of_isFloat64 M (isFloat64_natCast (by omega))]⟩

lemma roundUp_ge : (ru1 M).IsFin ∧ 1 + 9000 * u ≤ (ru1 M).val ∧ (ru1 M).val ≤ 1 + 9020 * u := by
  have eu : u = (2 : ℝ) ^ (-53 : ℤ) := u_eq
  have eu' : u = 1 / 9007199254740992 := by rw [eu]; norm_num
  obtain ⟨ef, ev⟩ := lit_small M (x := 1 / 10 ^ 12) (by rw [abs_of_nonneg (by positivity)]; norm_num)
  have e := rn_two M (x := 1 / 10 ^ 12) (tiny (by norm_num))
  rw [← ev] at e
  have elo : 1 / 10 ^ 12 - 1 / 10 ^ 27 ≤ (lit M (1 / 10 ^ 12)).val := by
    refine le_trans ?_ e.1; rw [eu']; norm_num
  have ehi : (lit M (1 / 10 ^ 12)).val ≤ 1 / 10 ^ 12 + 1 / 10 ^ 27 := by
    refine e.2.trans ?_; rw [eu']; norm_num
  have e0 : 0 ≤ (lit M (1 / 10 ^ 12)).val := le_trans (by norm_num) elo
  obtain ⟨f, v⟩ := add_ok M (a := float64One) (b := lit M (1 / 10 ^ 12)) trivial ef (by
    rw [val_float64One, abs_of_nonneg (by linarith)]
    norm_num at ehi ⊢; linarith)
  have r := rn_two M (x := 1 + (lit M (1 / 10 ^ 12)).val) (tiny (le_trans (by norm_num) (le_add_of_nonneg_right e0)))
  rw [val_float64One] at v
  rw [← v] at r
  refine ⟨f, ?_, ?_⟩
  · refine le_trans ?_ r.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right elo 1) one_sub_u_nonneg)
    rw [eu']; norm_num
  · refine r.2.trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add_right ehi 1) one_add_u_pos.le).trans ?_
    rw [eu']; norm_num

/-! ## `rss` -/

lemma nn_square (x : Float64Val) : NonNegOrInf (M.mul_rn x x) := by
  refine ⟨fun hneg => ?_, fun f => by rw [mul_rn_val M f]; exact rn_nonneg M (mul_self_nonneg _)⟩
  rw [M.mul_rn_eq] at hneg
  rcases x with ⟨y, hy⟩ | _ | _ | _
  · simp only [ieeeMul] at hneg
    unfold roundRNVal at hneg
    split_ifs at hneg with h1 h2
    have z : y * y = 0 := le_antisymm (not_lt.1 h2) (mul_self_nonneg y)
    rw [z, rn_zero, abs_zero] at h1
    exact h1 omegaMax_nonneg
  all_goals simp [ieeeMul] at hneg

/-- `rss` is not below `(1-u)^(n+1)` times the root of the sum of the squares. -/
lemma rss_lower {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val} (h : r ∈ rss M x) (rf : r.IsFin)
    (kept : ∀ i, Kept ((x i).val * (x i).val)) :
    (∀ i, (x i).IsFin) ∧ 0 ≤ r.val ∧ (1 - u) ^ (n + 1) * Real.sqrt (∑ i, (x i).val ^ 2) ≤ r.val := by
  unfold rss at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨s, hs, rfl⟩ := h
  have nn : ∀ i, NonNegOrInf (M.mul_rn (x i) (x i)) := fun i => nn_square M (x i)
  have sqf := sqrt_rn_isFin_args M rf
  obtain ⟨-, low⟩ := Assume.torch.sum_lower M hs nn
  obtain ⟨terms, bound⟩ := low sqf.1
  have xf : ∀ i, (x i).IsFin := fun i => (mul_rn_isFin_args M (terms i)).1
  have each : ∀ i, (1 - u) * (x i).val ^ 2 ≤ (M.mul_rn (x i) (x i)).val := by
    intro i
    rw [mul_rn_val M (terms i), sq]
    exact rn_ge_kept M (kept i) (mul_self_nonneg _)
  set S := ∑ i, (x i).val ^ 2 with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sum2 : (1 - u) * S ≤ ∑ i, (M.mul_rn (x i) (x i)).val := by
    rw [hS, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => each i
  have s1 : (1 - u) ^ n * S ≤ s.val := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have : S = 0 := by rw [hS]; simp
      rw [this, mul_zero]
      refine le_trans (mul_nonneg (one_sub_u_pow_nonneg (0 - 1)) ?_) bound
      exact Finset.sum_nonneg fun (i : Fin 0) _ => Fin.elim0 i
    have e : (1 - u) ^ n = (1 - u) ^ (n - 1) * (1 - u) := by
      rw [← pow_succ]; congr 1; omega
    rw [e, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left sum2 (one_sub_u_pow_nonneg _)) bound
  have s0 : 0 ≤ s.val := le_trans (mul_nonneg (one_sub_u_pow_nonneg _) S0) s1
  have rv := sqrt_rn_val M rf
  have kr : Kept (Real.sqrt s.val) := by
    rcases s0.eq_or_lt with z | p
    · left; rw [← z, Real.sqrt_zero]
    right
    obtain ⟨k, hk⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val sqf.1)
    have k1 : (1 : ℝ) ≤ k := by
      have : (0 : ℝ) < k := by
        by_contra c
        have : s.val ≤ 0 := by
          rw [hk]; exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) etaMin_nonneg
        linarith
      have : (0 : ℤ) < k := by exact_mod_cast this
      exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    have low : etaMin ≤ s.val := by
      rw [hk]; exact le_mul_of_one_le_left etaMin_nonneg k1
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have a : (2 : ℝ) ^ (-537 : ℤ) ≤ Real.sqrt s.val := by
      refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) low)
      rw [etaMin_eq, pow_two, ← zpow_add₀ two_ne_zero]; norm_num
    exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -537)) a
  have r1 : (1 - u) * Real.sqrt s.val ≤ (M.sqrt_rn s).val := by
    rw [rv]; exact rn_ge_kept M kr (Real.sqrt_nonneg _)
  refine ⟨xf, le_trans (mul_nonneg one_sub_u_nonneg (Real.sqrt_nonneg _)) r1, le_trans ?_ r1⟩
  have key : (1 - u) ^ n * Real.sqrt S ≤ Real.sqrt s.val := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ s1)
    rw [mul_pow, Real.sq_sqrt S0]
    refine mul_le_mul_of_nonneg_right ?_ S0
    rw [← pow_mul]
    exact one_sub_u_pow_anti (by omega)
  rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left key one_sub_u_nonneg

/-! ## Step 3: the nodes -/

/-- What the sub-cell is. `half` widths and `leastT`, `leastX`: `least` is the smallest stored half width over all
sub-cells (line 412), so it is not above the one of this sub-cell; the widths follow from the tests `:413-415`. -/
structure SubCellOk : Prop where
  fin : D.ta.IsFin ∧ D.tb.IsFin ∧ D.ha.IsFin ∧ D.hb.IsFin ∧ D.leastT.IsFin ∧ D.leastX.IsFin
  ta0 : 0 ≤ D.ta.val
  tb1 : D.tb.val ≤ 1
  wideT : 125 / 10 ^ 9 ≤ (D.tb.val - D.ta.val) / 2
  ha0 : 0 ≤ D.ha.val
  hb1 : D.hb.val ≤ 16 / 10
  wideX : 250 / 10 ^ 9 ≤ (D.hb.val - D.ha.val) / 2
  leastT0 : 0 < D.leastT.val
  leastT1 : D.leastT.val ≤ (M.div_rn (M.sub_rn D.tb D.ta) (lit M 2)).val
  leastX0 : 0 < D.leastX.val
  leastX1 : D.leastX.val ≤ (M.div_rn (M.sub_rn D.hb D.ha) (lit M 2)).val

lemma two_lit : (lit M 2).IsFin ∧ (lit M 2).val = 2 := by
  have h := lit_nat M (k := 2) (by norm_num)
  norm_num at h ⊢
  exact h

/-- The stored centre and half width of `[a, b]` in `[0, 2]`. -/
lemma centre_half {a b : Float64Val} (af : a.IsFin) (bf : b.IsFin) (a0 : 0 ≤ a.val) (b2 : b.val ≤ 2)
    (w : 1 / 10 ^ 7 ≤ (b.val - a.val) / 2) :
    (M.div_rn (M.add_rn a b) (lit M 2)).IsFin ∧ (M.div_rn (M.sub_rn b a) (lit M 2)).IsFin ∧
    |(M.div_rn (M.add_rn a b) (lit M 2)).val - (a.val + b.val) / 2| ≤ 3 * u * ((a.val + b.val) / 2) + etaMin ∧
    |(M.div_rn (M.sub_rn b a) (lit M 2)).val - (b.val - a.val) / 2| ≤ 3 * u * ((b.val - a.val) / 2) := by
  have u0 := u_pos
  have u1 := u_small
  obtain ⟨tf, tv⟩ := two_lit M
  have ab : a.val < b.val := by
    have : (0 : ℝ) < 1 / 10 ^ 7 := by norm_num
    linarith
  obtain ⟨sf, sv⟩ := add_ok M af bf (by
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith : a.val + b.val ≤ 4) (by norm_num))
  obtain ⟨df, dv⟩ := sub_ok M bf af (by
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith : b.val - a.val ≤ 2) (by norm_num))
  have se := rn_add_err M (isFloat64Unbounded_val af) (isFloat64Unbounded_val bf)
  rw [← sv, abs_of_nonneg (by linarith : 0 ≤ a.val + b.val)] at se
  have dn : 1 / 10 ^ 300 ≤ b.val - a.val := tiny (by norm_num at w ⊢; linarith)
  have de := rn_two M dn
  rw [← dv] at de
  have s0 : 0 ≤ (M.add_rn a b).val := by rw [sv]; exact rn_nonneg M (by linarith)
  have s4 : (M.add_rn a b).val ≤ 5 := by
    have := (abs_le.1 se).2
    have : u * (a.val + b.val) ≤ 1 / 10 ^ 15 * 4 := mul_le_mul u1 (by linarith) (by linarith) (by positivity)
    norm_num at this; linarith
  have d0 : 0 ≤ (M.sub_rn b a).val := by rw [dv]; exact rn_nonneg M (by linarith)
  have d4 : (M.sub_rn b a).val ≤ 3 := by
    have : (1 + u) * (b.val - a.val) ≤ (1 + 1 / 10 ^ 15) * 2 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    norm_num at this; linarith [de.2]
  have half : ∀ s : Float64Val, s.IsFin → 0 ≤ s.val → s.val ≤ 5 →
      (M.div_rn s (lit M 2)).IsFin ∧ (M.div_rn s (lit M 2)).val = M.rn (s.val / 2) := by
    intro s f h0 h5
    have ne : (lit M 2).val ≠ 0 := by rw [tv]; norm_num
    have fin : (M.div_rn s (lit M 2)).IsFin := by
      rw [div_rn_finite M f tf ne, roundRNVal_isFin_iff, tv]
      exact fin_rn M (by rw [abs_of_nonneg (by linarith)]; exact le_trans (by linarith : s.val / 2 ≤ 3) (by norm_num))
    exact ⟨fin, by rw [div_rn_val M f tf fin, tv]⟩
  obtain ⟨mf, mv⟩ := half _ sf s0 s4
  obtain ⟨rf, rv⟩ := half _ df d0 (d4.trans (by norm_num))
  refine ⟨mf, rf, ?_, ?_⟩
  · rw [mv]
    have e1 := abs_rn_sub_le_of_nonneg M (show 0 ≤ (M.add_rn a b).val / 2 by linarith)
    have t := abs_le.1 e1
    have s := abs_le.1 se
    have su : (M.add_rn a b).val ≤ (a.val + b.val) * (1 + u) := by linarith [s.2]
    have p : u * ((M.add_rn a b).val / 2) ≤ u * ((a.val + b.val) / 2 * (1 + u)) :=
      mul_le_mul_of_nonneg_left (by linarith) u0.le
    have q : u * u * (a.val + b.val) ≤ u * (a.val + b.val) / 10 := by
      have := mul_le_mul_of_nonneg_right (show u * u ≤ u / 10 by
        have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 by norm_num at u1 ⊢; linarith) u0.le
        linarith) (show 0 ≤ a.val + b.val by linarith)
      linarith
    have eta : etaMin / 2 ≤ etaMin := by linarith [etaMin_nonneg]
    have uab : 0 ≤ u * (a.val + b.val) := mul_nonneg u0.le (by linarith)
    have uu : 0 ≤ u * u * (a.val + b.val) := mul_nonneg (mul_nonneg u0.le u0.le) (by linarith)
    rw [abs_le]
    constructor <;> linarith [t.1, t.2, s.1, s.2]
  · rw [rv]
    have dn2 : 1 / 10 ^ 300 ≤ (M.sub_rn b a).val / 2 := by
      refine tiny ?_
      have h1 : (1 - u) * (b.val - a.val) ≥ 1 / 2 * (2 / 10 ^ 7) :=
        mul_le_mul (by norm_num at u1 ⊢; linarith) (by norm_num at w ⊢; linarith) (by norm_num)
          one_sub_u_nonneg
      have h2 := de.1
      norm_num at h1 h2 ⊢; linarith
    have r := rn_two M dn2
    have w0 : 0 ≤ b.val - a.val := by linarith
    have uu : u * u * (b.val - a.val) ≤ u * (b.val - a.val) / 10 := by
      have := mul_le_mul_of_nonneg_right (show u * u ≤ u / 10 by
        have := mul_le_mul_of_nonneg_left (show u ≤ 1 / 10 by norm_num at u1 ⊢; linarith) u0.le
        linarith) w0
      linarith
    have hi : M.rn ((M.sub_rn b a).val / 2) ≤ (1 + u) * ((1 + u) * (b.val - a.val) / 2) :=
      r.2.trans (mul_le_mul_of_nonneg_left (by linarith [de.2]) one_add_u_pos.le)
    have lo : (1 - u) * ((1 - u) * (b.val - a.val) / 2) ≤ M.rn ((M.sub_rn b a).val / 2) :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith [de.1]) one_sub_u_nonneg) r.1
    have uab : 0 ≤ u * (b.val - a.val) := mul_nonneg u0.le w0
    have uu0 : 0 ≤ u * u * (b.val - a.val) := mul_nonneg (mul_nonneg u0.le u0.le) w0
    have e1 : (1 + u) * ((1 + u) * (b.val - a.val) / 2)
        = (b.val - a.val) / 2 + u * (b.val - a.val) + u * u * (b.val - a.val) / 2 := by ring
    have e2 : (1 - u) * ((1 - u) * (b.val - a.val) / 2)
        = (b.val - a.val) / 2 - u * (b.val - a.val) + u * u * (b.val - a.val) / 2 := by ring
    rw [e1] at hi
    rw [e2] at lo
    rw [abs_le]
    constructor <;> linarith

lemma etaMin_le1 : etaMin ≤ 1 := by
  rw [etaMin_eq]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)

/-- One stored node `rn(c' + rn(r' y))` for a stored zero `y`. `K` bounds the exact centre plus half width. -/
lemma node_near {c' r' y : Float64Val} (cf : c'.IsFin) (rf : r'.IsFin) (yf : y.IsFin) {c r z K : ℝ}
    (hc : |c'.val - c| ≤ 3 * u * c + etaMin) (hr : |r'.val - r| ≤ 3 * u * r) (hy : |y.val - z| ≤ 105 * u)
    (y1 : |y.val| ≤ 1) (z1 : |z| ≤ 1) (r0 : 1 / 10 ^ 7 ≤ r) (c0 : 0 ≤ c) (r2 : r ≤ 2) (c2 : c ≤ 2)
    (hK : c + r ≤ K) (K1 : 1 ≤ K) :
    (M.add_rn c' (M.mul_rn r' y)).IsFin ∧
      |(M.add_rn c' (M.mul_rn r' y)).val - (c + r * z)| ≤ 4 * u * K + 110 * u * r := by
  have u0 := u_pos
  have u1 := u_small
  have rp : 0 ≤ r := le_trans (by positivity) r0
  have ur : u * r ≤ 1 / 10 ^ 15 * 2 := mul_le_mul u1 r2 rp (by positivity)
  have uc : u * c ≤ 1 / 10 ^ 15 * 2 := mul_le_mul u1 c2 c0 (by positivity)
  have eta : etaMin ≤ u / 10 ^ 100 := by
    rw [etaMin_eq, u_eq, le_div_iff₀ (by positivity)]
    have h : (10 : ℝ) ^ 100 ≤ 2 ^ (400 : ℤ) := by
      rw [show (2 : ℝ) ^ (400 : ℤ) = (2 ^ 4) ^ 100 by
        rw [← pow_mul]; norm_cast]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    refine (mul_le_mul_of_nonneg_left h (zpow_nonneg zero_le_two _)).trans ?_
    rw [← zpow_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have eta0 := etaMin_nonneg
  have rv : |r'.val| ≤ 3 := by
    have h := abs_le.1 hr
    rw [abs_le]; constructor <;> norm_num at ur ⊢ <;> linarith
  have prod : |r'.val * y.val| ≤ |r'.val| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) y1
  obtain ⟨pf, pv⟩ := mul_ok M rf yf (prod.trans (rv.trans (by norm_num)))
  have pe := abs_rn_sub_le M (r'.val * y.val)
  rw [← pv] at pe
  have rr : |r'.val| ≤ r * (1 + 3 * u) := by
    have := abs_sub_abs_le_abs_sub r'.val r
    rw [abs_of_nonneg rp] at this
    linarith
  have cv : |c'.val| ≤ 3 := by
    have h := abs_le.1 hc
    have : etaMin ≤ 1 := etaMin_le1
    rw [abs_le]; constructor <;> norm_num at uc ⊢ <;> linarith
  have pr : |(M.mul_rn r' y).val| ≤ 4 := by
    have h1 := abs_sub_abs_le_abs_sub (M.mul_rn r' y).val (r'.val * y.val)
    have h2 : u * |r'.val * y.val| ≤ 1 / 10 ^ 15 * 3 :=
      mul_le_mul u1 (prod.trans rv) (abs_nonneg _) (by positivity)
    have h3 := etaMin_le1
    have h4 := prod.trans rv
    have h5 : u * |r'.val * y.val| ≤ 1 / 10 := h2.trans (by norm_num)
    linarith
  obtain ⟨sf, sv⟩ := add_ok M cf pf (by
    refine (abs_add_le _ _).trans ?_
    exact le_trans (add_le_add cv pr) (by norm_num))
  refine ⟨sf, ?_⟩
  have se := rn_add_err M (isFloat64Unbounded_val cf) (isFloat64Unbounded_val pf)
  rw [← sv] at se
  -- the exact size of the sum
  have e3 : |r'.val * y.val - r * z| ≤ 3 * u * r + 105 * u * r := by
    have e : r'.val * y.val - r * z = (r'.val - r) * y.val + r * (y.val - z) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) y1).trans hr
    · rw [abs_mul, abs_of_nonneg rp, mul_comm _ r]
      exact (mul_le_mul_of_nonneg_left hy rp).trans (le_of_eq (by ring))
  have e4 : |(M.mul_rn r' y).val - r'.val * y.val| ≤ u * r * (1 + 3 * u) + etaMin := by
    refine pe.trans (add_le_add ?_ (by linarith))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (prod.trans rr) u0.le
  have rz : |r * z| ≤ r := by
    rw [abs_mul, abs_of_nonneg rp]; exact mul_le_of_le_one_right rp z1
  have size : |c'.val + (M.mul_rn r' y).val| ≤ (c + r) * (1 + 1 / 10 ^ 10) := by
    have ex : c'.val + (M.mul_rn r' y).val = (c + r * z) + ((c'.val - c) +
        ((M.mul_rn r' y).val - r'.val * y.val) + (r'.val * y.val - r * z)) := by ring
    have h1 : |c + r * z| ≤ c + r := by
      refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg c0)) rz)
    have h2 : |(c'.val - c) + ((M.mul_rn r' y).val - r'.val * y.val) + (r'.val * y.val - r * z)| ≤
        (c + r) / 10 ^ 10 := by
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      refine (add_le_add (add_le_add hc e4) e3).trans ?_
      have a : u * c ≤ 1 / 10 ^ 15 * c := mul_le_mul_of_nonneg_right u1 c0
      have b : u * r ≤ 1 / 10 ^ 15 * r := mul_le_mul_of_nonneg_right u1 rp
      have d : u * r * (3 * u) ≤ u * r := by
        refine mul_le_of_le_one_right (mul_nonneg u0.le rp) ?_
        norm_num at u1 ⊢; linarith
      have g : etaMin ≤ r / 10 ^ 50 := by
        refine eta.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : u * 10 ^ 50 ≤ 1 / 10 ^ 15 * 10 ^ 50 := mul_le_mul_of_nonneg_right u1 (by positivity)
        have h6 : (1 : ℝ) / 10 ^ 15 * 10 ^ 50 ≤ 1 / 10 ^ 7 * 10 ^ 100 := by norm_num
        exact h5.trans (h6.trans (mul_le_mul_of_nonneg_right r0 (by positivity)))
      norm_num at a b g ⊢; linarith
    rw [ex]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
  have e5 : |(M.add_rn c' (M.mul_rn r' y)).val - (c'.val + (M.mul_rn r' y).val)| ≤
      u * ((c + r) * (1 + 1 / 10 ^ 10)) := se.trans (mul_le_mul_of_nonneg_left size u0.le)
  have total : (M.add_rn c' (M.mul_rn r' y)).val - (c + r * z) =
      ((M.add_rn c' (M.mul_rn r' y)).val - (c'.val + (M.mul_rn r' y).val)) + (c'.val - c) +
        ((M.mul_rn r' y).val - r'.val * y.val) + (r'.val * y.val - r * z) := by ring
  rw [total]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add e5 hc) e4) e3).trans ?_
  have a : u * c ≤ u * K := mul_le_mul_of_nonneg_left (by linarith) u0.le
  have b : u * r ≤ u * K := mul_le_mul_of_nonneg_left (by linarith) u0.le
  have d : u * r * (3 * u) ≤ u * r / 10 := by
    have := mul_le_mul_of_nonneg_left (show 3 * u ≤ 1 / 10 by norm_num at u1 ⊢; linarith)
      (mul_nonneg u0.le rp)
    linarith
  have g : etaMin ≤ u * r := by
    refine eta.trans ?_
    rw [div_le_iff₀ (by positivity)]
    rw [mul_assoc]
    refine le_mul_of_one_le_right u0.le ?_
    exact le_trans (by norm_num : (1 : ℝ) ≤ 1 / 10 ^ 7 * 10 ^ 100) (mul_le_mul_of_nonneg_right r0 (by positivity))
  have h6 : u * c ≤ u * r * (2 * 10 ^ 7) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ u0.le
    norm_num at r0 ⊢; linarith
  have uK : 0 ≤ u * K := mul_nonneg u0.le (by linarith)
  have ur0 : 0 ≤ u * r := mul_nonneg u0.le rp
  have c2' : u * (c + r) ≤ u * K := mul_le_mul_of_nonneg_left hK u0.le
  have d' : u * r * (3 * u) = 3 * (u * u * r) := by ring
  have e7 : u * r * (1 + 3 * u) = u * r + u * r * (3 * u) := by ring
  have e8 : u * ((c + r) * (1 + 1 / 10 ^ 10)) = u * c + u * r + (u * c + u * r) / 10 ^ 10 := by ring
  rw [e8, e7]
  have e9 : u * (c + r) = u * c + u * r := by ring
  linarith

end bounds.second_model_suprema.SubCell
