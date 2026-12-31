import NSOrbit.Statements.Rnd3aB
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd04Main
import NSOrbit.Proofs.Rnd201Main

open scoped BigOperators Classical
open NSOrbit.Rnd3a

namespace NSOrbit.LapRnd219Aux1

lemma u_eq_zpow : u = (2 : ℝ) ^ (-53 : ℤ) := rfl

lemma u_pos : (0 : ℝ) < u := by norm_num [u]

lemma u_lt_one : u < 1 := by norm_num [u]

lemma one_sub_u_pos : 0 < 1 - u := by linarith [u_lt_one]

lemma one_sub_u_le_one : 1 - u ≤ 1 := by linarith [u_pos]

lemma one_sub_u_pow_pos (k : ℕ) : 0 < (1 - u) ^ k :=
  pow_pos one_sub_u_pos k

lemma one_sub_u_pow_le_one (k : ℕ) : (1 - u) ^ k ≤ 1 :=
  pow_le_one₀ one_sub_u_pos.le one_sub_u_le_one

lemma bernoulli_one_sub_u (k : ℕ) : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have hmul : (1 - (n : ℝ) * u) * (1 - u) ≤ (1 - u) ^ n * (1 - u) :=
      mul_le_mul_of_nonneg_right ih one_sub_u_pos.le
    have hsq : 0 ≤ (n : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg u)
    linarith

lemma rn_zero (M : ArithModel) : M.rn 0 = 0 :=
  (rnd_01 M).1.2.2.1 0 RoundingBallsAux.isFloat64_zero.1

lemma rn_nonneg (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.rn x := by
  rw [← rn_zero M]
  exact (rnd_01 M).1.1 hx

lemma rn_mono (M : ArithModel) {x y : ℝ} (hxy : x ≤ y) : M.rn x ≤ M.rn y :=
  (rnd_01 M).1.1 hxy

lemma rn_id (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) : M.rn x = x :=
  (rnd_01 M).1.2.2.1 x hx

lemma isFloat64_two : IsFloat64 (2 : ℝ) := by
  simpa using RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)

lemma isFloat64_three : IsFloat64 (3 : ℝ) := by
  refine ⟨⟨3, 0, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  have h4 : IsFloat64 (4 : ℝ) := by
    convert RoundingBallsAux.isFloat64_zpow 2 (by norm_num) (by norm_num) using 1
    norm_num
  have h := h4.2
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; linarith

lemma isFloat64_eight : IsFloat64 (8 : ℝ) := by
  convert RoundingBallsAux.isFloat64_zpow 3 (by norm_num) (by norm_num) using 1
  norm_num

lemma isFloat64_half : IsFloat64 ((1 : ℝ) / 2) := by
  simpa [one_div] using RoundingBallsAux.isFloat64_zpow (-1) (by norm_num) (by norm_num)

lemma isFloat64_nat {n : ℕ} (hn : n ≤ 1000) : IsFloat64 (n : ℝ) := by
  have h1000 : (n : ℝ) ≤ (2 : ℝ) ^ (10 : ℤ) := by
    have : n ≤ 1024 := le_trans hn (by norm_num)
    exact_mod_cast (by norm_num; exact this : (n : ℝ) ≤ (2 : ℝ) ^ (10 : ℤ))
  have h2_10 : IsFloat64 ((2 : ℝ) ^ (10 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow 10 (by norm_num) (by norm_num)
  refine ⟨⟨(n : ℤ), 0, ?_, by norm_num, by simp⟩, ?_⟩
  · rw [abs_of_nonneg (Int.natCast_nonneg n)]; omega
  · rw [abs_of_nonneg (Nat.cast_nonneg n)]
    have h := h2_10.2
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (10 : ℤ))] at h
    exact le_trans h1000 h

lemma toFloat_val_of_isFin (M : ArithModel) {r : ℝ} (h : (toFloat M r).IsFin) :
    (toFloat M r).val = M.rn r := by
  unfold toFloat roundRNVal at h ⊢
  by_cases hbd : |M.rn r| ≤ omegaMax
  · rw [dif_pos hbd]; rfl
  · rw [dif_neg hbd] at h
    split_ifs at h <;> simp [Float64Val.IsFin] at h

lemma toFloat_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    toFloat M x = .finite x hx := by
  have h := rn_id M hx.1
  unfold toFloat roundRNVal
  rw [dif_pos (by rw [h]; exact hx.2)]
  congr 1

lemma toFloat_val_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    (toFloat M x).val = x := by
  rw [toFloat_exact M hx]; rfl

lemma add_rn_isFin_args (M : ArithModel) {a b : Float64Val}
    (h : (M.add_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.add_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h ⊢

lemma add_rn_val (M : ArithModel) {a b : Float64Val}
    (h : (M.add_rn a b).IsFin) : (M.add_rn a b).val = M.rn (a.val + b.val) := by
  have ⟨ha, hb⟩ := add_rn_isFin_args M h
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      have heq : M.add_rn (.finite av hav) (.finite bv hbv) = toFloat M (av + bv) := by
        rw [M.add_rn_eq]; rfl
      rw [heq] at h ⊢
      exact toFloat_val_of_isFin M h
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

lemma sub_rn_val (M : ArithModel) {a b : Float64Val}
    (h : (M.sub_rn a b).IsFin) : (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      have heq : M.sub_rn (.finite av hav) (.finite bv hbv) = toFloat M (av - bv) := by
        rw [M.sub_rn_eq]
        change ieeeAdd (roundRNVal M.rn M.rn_mem) (.finite av hav) (.finite (-bv) _) = _
        simp only [ieeeAdd, ← sub_eq_add_neg, toFloat]
      rw [heq] at h ⊢
      exact toFloat_val_of_isFin M h
    | _ =>
      rw [M.sub_rn_eq] at h
      simp [ieeeAdd, Float64Val.neg, Float64Val.IsFin] at h
  | _ =>
    rw [M.sub_rn_eq] at h
    cases b <;> simp [ieeeAdd, Float64Val.neg, Float64Val.IsFin] at h

lemma mul_rn_isFin_args (M : ArithModel) {a b : Float64Val}
    (h : (M.mul_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.mul_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeMul, Float64Val.IsFin] at h ⊢
  all_goals split_ifs at h <;> simp at h

lemma mul_rn_val (M : ArithModel) {a b : Float64Val}
    (h : (M.mul_rn a b).IsFin) : (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  have ⟨ha, hb⟩ := mul_rn_isFin_args M h
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      have heq : M.mul_rn (.finite av hav) (.finite bv hbv) = toFloat M (av * bv) := by
        rw [M.mul_rn_eq]; rfl
      rw [heq] at h ⊢
      exact toFloat_val_of_isFin M h
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

lemma div_rn_val (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hb0 : b.val ≠ 0) (h : (M.div_rn a b).IsFin) :
    (M.div_rn a b).val = M.rn (a.val / b.val) := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      have heq : M.div_rn (.finite av hav) (.finite bv hbv) = toFloat M (av / bv) := by
        rw [M.div_rn_fin av hav bv hbv hb0]; rfl
      rw [heq] at h ⊢
      exact toFloat_val_of_isFin M h
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

lemma eval_isFin_of_inRange {M : ArithModel} {L : ArithLibsV5} {e : FloatExpr}
    (h : e.InRange M L) : (e.eval M L).IsFin := by
  induction e with
  | held x => exact h
  | lit q => exact h
  | add a b => exact h.2.2
  | sub a b => exact h.2.2
  | mul a b => exact h.2.2.1
  | div a b => exact h.2.2.1
  | neg a ih =>
    have ha := ih h
    cases he : a.eval M L <;> simp [FloatExpr.eval, he, Float64Val.neg, Float64Val.IsFin] at ha ⊢
  | absv a ih =>
    have ha := ih h
    cases he : a.eval M L <;> simp [FloatExpr.eval, he, Float64Val.abs, Float64Val.IsFin] at ha ⊢
  | maxPy a b iha ihb =>
    have ha := iha h.1; have hb := ihb h.2
    simp only [FloatExpr.eval, pyMax]
    split_ifs <;> assumption
  | minPy a b iha ihb =>
    have ha := iha h.1; have hb := ihb h.2
    simp only [FloatExpr.eval, pyMin]
    split_ifs <;> assumption
  | sq a => exact h.2.1
  | pow a y => exact h.2.1
  | fn f a => exact h.2
  | single a => exact h.2.1
  | ifNonzero c a b _ iha ihb =>
    simp only [FloatExpr.eval]
    have h' := h.2
    split_ifs at h' ⊢ with ht
    · exact iha h'
    · exact ihb h'
  | ifAbsGe x y a b _ _ iha ihb =>
    simp only [FloatExpr.eval]
    have h' := h.2.2
    split_ifs at h' ⊢ with ht
    · exact iha h'
    · exact ihb h'

lemma val_of_flt_zero {v : Float64Val} (hv : v.IsFin) (h : flt float64Zero v) :
    0 < v.val := by
  cases v with
  | finite x hx => exact h
  | _ => simp [Float64Val.IsFin] at hv

lemma truthy_iff_ne_zero {v : Float64Val} (hv : v.IsFin) :
    truthy v ↔ v.val ≠ 0 := by
  cases v with
  | finite x hx => rfl
  | _ => simp [Float64Val.IsFin] at hv

lemma toFloat_inv_pow100 (M : ArithModel) :
    ∃ c hc, toFloat M (1 / 10 ^ 100) = .finite c hc ∧ (2 : ℝ) ^ (-400 : ℤ) ≤ c := by
  have hpos : (0 : ℝ) ≤ 1 / 10 ^ 100 := by positivity
  have h1 : IsFloat64 (1 : ℝ) := RoundingBallsAux.isFloat64_one
  have h2 : IsFloat64 ((2 : ℝ) ^ (-400 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow (-400) (by norm_num) (by norm_num)
  have hle_r : (2 : ℝ) ^ (-400 : ℤ) ≤ 1 / 10 ^ 100 := by
    rw [show (1 : ℝ) / 10 ^ 100 = (10 ^ 100 : ℝ)⁻¹ by simp [one_div],
      le_inv_comm₀ (by positivity) (by positivity)]
    have hstep : (10 : ℝ) ^ 100 ≤ ((2 : ℝ) ^ 4) ^ 100 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) 100
    have hpow : ((2 : ℝ) ^ 4) ^ 100 = ((2 : ℝ) ^ (-400 : ℤ))⁻¹ := by
      rw [← pow_mul, ← zpow_neg, show -(-400 : ℤ) = (400 : ℕ) by norm_num, zpow_natCast]
    exact hstep.trans_eq hpow
  have hle_1 : (1 : ℝ) / 10 ^ 100 ≤ 1 := by norm_num
  have hrn_ge : (2 : ℝ) ^ (-400 : ℤ) ≤ M.rn (1 / 10 ^ 100) := by
    have := rn_mono M hle_r; rwa [rn_id M h2.1] at this
  have hrn_le : M.rn (1 / 10 ^ 100) ≤ 1 := by
    have := rn_mono M hle_1; rwa [rn_id M h1.1] at this
  have hnn : 0 ≤ M.rn (1 / 10 ^ 100) := le_trans (by positivity) hrn_ge
  have hbd : |M.rn (1 / 10 ^ 100)| ≤ omegaMax := by
    rw [abs_of_nonneg hnn]
    exact hrn_le.trans (by simpa using h1.2)
  exact ⟨M.rn (1 / 10 ^ 100), ⟨M.rn_mem _, hbd⟩, by unfold toFloat roundRNVal; exact dif_pos hbd, hrn_ge⟩

lemma toFloat_pow100 (M : ArithModel) :
    ∃ c hc, toFloat M (10 ^ 100) = .finite c hc ∧ c ≤ (2 : ℝ) ^ (400 : ℤ) := by
  have h2 : IsFloat64 ((2 : ℝ) ^ (400 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow 400 (by norm_num) (by norm_num)
  have hle_r : (10 : ℝ) ^ 100 ≤ (2 : ℝ) ^ (400 : ℤ) := by
    have hstep : (10 : ℝ) ^ 100 ≤ ((2 : ℝ) ^ 4) ^ 100 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) 100
    have hpow : ((2 : ℝ) ^ 4) ^ 100 = (2 : ℝ) ^ (400 : ℤ) := by
      rw [← pow_mul, show (400 : ℤ) = (400 : ℕ) by norm_num, zpow_natCast]
    exact hstep.trans_eq hpow
  have hrn_le : M.rn (10 ^ 100) ≤ (2 : ℝ) ^ (400 : ℤ) := by
    have := rn_mono M hle_r; rwa [rn_id M h2.1] at this
  have hnn : 0 ≤ M.rn (10 ^ 100) := rn_nonneg M (by positivity)
  have hbd : |M.rn (10 ^ 100)| ≤ omegaMax := by
    rw [abs_of_nonneg hnn]
    exact hrn_le.trans (by simpa using h2.2)
  exact ⟨M.rn (10 ^ 100), ⟨M.rn_mem _, hbd⟩, by unfold toFloat roundRNVal; exact dif_pos hbd, hrn_le⟩

lemma val_nonneg_of_admissible {M : ArithModel} {v : Float64Val}
    (hv : Admissible M v) : v.IsFin ∧ 0 ≤ v.val := by
  rcases hv with rfl | ⟨hlo, hhi⟩
  · exact ⟨trivial, le_rfl⟩
  · obtain ⟨c1, hc1, heq1, hc1_lo⟩ := toFloat_inv_pow100 M
    obtain ⟨c2, hc2, heq2, _⟩ := toFloat_pow100 M
    rw [heq1] at hlo
    rw [heq2] at hhi
    cases v with
    | finite x hx =>
      simp only [flt] at hlo
      refine ⟨trivial, ?_⟩
      change 0 ≤ x
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (-400 : ℤ) by positivity]
    | posInf => simp [flt] at hhi
    | negInf => simp [flt] at hlo
    | nan => simp [flt] at hlo

lemma sqInDomain_of_admissible {M : ArithModel} {v : Float64Val}
    (hv : Admissible M v) : Rnd3aB.SqInDomain v.val := by
  rcases hv with rfl | ⟨hlo, hhi⟩
  · left; rfl
  · right
    obtain ⟨c1, hc1, heq1, hc1_lo⟩ := toFloat_inv_pow100 M
    obtain ⟨c2, hc2, heq2, hc2_hi⟩ := toFloat_pow100 M
    rw [heq1] at hlo
    rw [heq2] at hhi
    cases v with
    | finite x hx =>
      simp only [flt] at hlo hhi
      simp only [Float64Val.val]
      have hlo_f : (2 : ℝ) ^ (-400 : ℤ) ≤ x := le_trans hc1_lo (le_of_lt hlo)
      have hhi_f : x ≤ (2 : ℝ) ^ (400 : ℤ) := le_trans (le_of_lt hhi) hc2_hi
      constructor
      · have hsq : (2 : ℝ) ^ (-800 : ℤ) ≤ x ^ 2 := by
          calc (2 : ℝ) ^ (-800 : ℤ) = ((2 : ℝ) ^ (-400 : ℤ)) ^ 2 := by
                rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            _ ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hlo_f 2
        have hle : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-800 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
        linarith
      · have hsq : x ^ 2 ≤ (2 : ℝ) ^ (800 : ℤ) := by
          calc x ^ 2 ≤ ((2 : ℝ) ^ (400 : ℤ)) ^ 2 :=
                pow_le_pow_left₀ (le_trans (by positivity) hlo_f) hhi_f 2
            _ = (2 : ℝ) ^ (800 : ℤ) := by
                rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        have h2_800 : IsFloat64 ((2 : ℝ) ^ (800 : ℤ)) :=
          RoundingBallsAux.isFloat64_zpow 800 (by norm_num) (by norm_num)
        exact le_trans hsq (by simpa using h2_800.2)
    | posInf => simp [flt] at hhi
    | negInf => simp [flt] at hlo
    | nan => simp [flt] at hlo

def HasLower (k : ℕ) (y y' : ℝ) : Prop :=
  (1 - u) ^ k * y ≤ y'

lemma hasLower_zero (y : ℝ) : HasLower 0 y y := by
  simp [HasLower]

lemma hasLower_mono {j k : ℕ} {y y' : ℝ} (hy : 0 ≤ y) (hjk : j ≤ k)
    (h : HasLower j y y') : HasLower k y y' :=
  le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one one_sub_u_pos.le one_sub_u_le_one hjk) hy) h

lemma hasLower_trans {j k : ℕ} {y y' y'' : ℝ}
    (h1 : HasLower j y y') (h2 : HasLower k y' y'') : HasLower (j + k) y y'' := by
  unfold HasLower at *
  rw [pow_add]
  calc (1 - u) ^ j * (1 - u) ^ k * y
      = (1 - u) ^ k * ((1 - u) ^ j * y) := by ring
    _ ≤ (1 - u) ^ k * y' := mul_le_mul_of_nonneg_left h1 (one_sub_u_pow_pos k).le
    _ ≤ y'' := h2

lemma hasLower_mul {j k : ℕ} {y z y' z' : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h1 : HasLower j y y') (h2 : HasLower k z z') :
    HasLower (j + k) (y * z) (y' * z') := by
  unfold HasLower at *
  rw [pow_add]
  calc (1 - u) ^ j * (1 - u) ^ k * (y * z)
      = ((1 - u) ^ j * y) * ((1 - u) ^ k * z) := by ring
    _ ≤ y' * z' := mul_le_mul h1 h2 (mul_nonneg (one_sub_u_pow_pos k).le hz)
        (le_trans (mul_nonneg (one_sub_u_pow_pos j).le hy) h1)

lemma hasLower_div_right_exact {j : ℕ} {y z y' : ℝ}
    (hz : 0 < z) (h1 : HasLower j y y') : HasLower j (y / z) (y' / z) := by
  unfold HasLower at *
  have := div_le_div_of_nonneg_right h1 hz.le
  rwa [mul_div_assoc] at this

lemma hasLower_add {j k : ℕ} {y z y' z' : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h1 : HasLower j y y') (h2 : HasLower k z z') :
    HasLower (max j k) (y + z) (y' + z') := by
  have h1' := hasLower_mono hy (le_max_left j k) h1
  have h2' := hasLower_mono hz (le_max_right j k) h2
  unfold HasLower at *
  linarith

lemma hasLower_nonneg {k : ℕ} {y y' : ℝ} (hy : 0 ≤ y) (h : HasLower k y y') :
    0 ≤ y' :=
  le_trans (mul_nonneg (one_sub_u_pow_pos k).le hy) h

lemma hasLower_one_of_noted (M : ArithModel) {r : ℝ} (hr : 0 ≤ r)
    (hnoted : Noted M (toFloat M r) (r ≠ 0)) :
    HasLower 1 r (toFloat M r).val := by
  have hval := toFloat_val_of_isFin M hnoted.1
  rw [hval]
  unfold HasLower; rw [pow_one]
  by_cases hr0 : r = 0
  · subst hr0; rw [rn_zero M]; simp
  · by_cases hsub : r < (2 : ℝ) ^ (-1022 : ℤ)
    · have hne : (toFloat M r).val ≠ 0 := fun h0 => hnoted.2.2.1 h0 hr0
      have hge := hnoted.2.2.2 hne
      rw [hval, abs_of_nonneg (rn_nonneg M hr)] at hge
      have hle : (1 - u) * r ≤ r := by nlinarith [u_pos]
      linarith
    · push Not at hsub
      have herr := ((rnd_01 M).2.2.2.1 r).1 (Or.inl (by rwa [abs_of_nonneg hr]))
      rw [abs_of_nonneg hr] at herr
      linarith [(abs_le.mp herr).1]

lemma rn_add_rel_err (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) :
    |M.rn (a + b) - (a + b)| ≤ u * |a + b| := by
  by_cases hsm : |a + b| ≤ (2 : ℝ) ^ (-1021 : ℤ)
  · have hd := ((rnd_01 M).2.2.2.2 a b ha hb).2.2.2.2 hsm
    have heq : M.rn (a + b) = a + b := by linarith
    rw [heq, sub_self, abs_zero]
    exact mul_nonneg u_pos.le (abs_nonneg _)
  · push Not at hsm
    have hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a + b| := by
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-1021 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith
    exact ((rnd_01 M).2.2.2.1 (a + b)).1 (Or.inl hge)

lemma hasLower_add_rn (M : ArithModel) {a b : Float64Val}
    (ha_nn : 0 ≤ a.val) (hb_nn : 0 ≤ b.val) (hfin : (M.add_rn a b).IsFin) :
    HasLower 1 (a.val + b.val) (M.add_rn a b).val := by
  have ⟨ha, hb⟩ := add_rn_isFin_args M hfin
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      rw [add_rn_val M hfin]
      have herr := rn_add_rel_err M hav.1 hbv.1
      simp only [Float64Val.val] at ha_nn hb_nn ⊢
      rw [abs_of_nonneg (add_nonneg ha_nn hb_nn)] at herr
      unfold HasLower; rw [pow_one]
      linarith [(abs_le.mp herr).1]
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

lemma hasLower_mul_rn_noted (M : ArithModel) {a b : Float64Val}
    (ha_nn : 0 ≤ a.val) (hb_nn : 0 ≤ b.val)
    (hnoted : Noted M (M.mul_rn a b) (a.val ≠ 0 ∧ b.val ≠ 0)) :
    HasLower 1 (a.val * b.val) (M.mul_rn a b).val := by
  have ⟨ha, hb⟩ := mul_rn_isFin_args M hnoted.1
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      have heq : M.mul_rn (.finite av hav) (.finite bv hbv) = toFloat M (av * bv) := by
        rw [M.mul_rn_eq]; rfl
      rw [heq] at hnoted ⊢
      have hnoted' : Noted M (toFloat M (av * bv)) (av * bv ≠ 0) :=
        ⟨hnoted.1, hnoted.2.1, fun h0 hne => hnoted.2.2.1 h0 (mul_ne_zero_iff.mp hne), hnoted.2.2.2⟩
      exact hasLower_one_of_noted M (mul_nonneg ha_nn hb_nn) hnoted'
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

lemma hasLower_div_rn_noted (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (ha_nn : 0 ≤ a.val) (hb_pos : 0 < b.val)
    (hnoted : Noted M (M.div_rn a b) (a.val ≠ 0)) :
    HasLower 1 (a.val / b.val) (M.div_rn a b).val := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      have heq : M.div_rn (.finite av hav) (.finite bv hbv) = toFloat M (av / bv) := by
        rw [M.div_rn_fin av hav bv hbv (ne_of_gt hb_pos)]; rfl
      rw [heq] at hnoted ⊢
      have hnoted' : Noted M (toFloat M (av / bv)) (av / bv ≠ 0) :=
        ⟨hnoted.1, hnoted.2.1,
          fun h0 hne => hnoted.2.2.1 h0 (fun h => hne (by
            have h' : av = 0 := h
            rw [h', zero_div])),
          hnoted.2.2.2⟩
      exact hasLower_one_of_noted M (div_nonneg ha_nn hb_pos.le) hnoted'
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

lemma hasLower_mul_UP_ge (M : ArithModel) (L : ArithLibsV5) {j : ℕ} {y : ℝ}
    {v : FloatExpr} (hy : 0 ≤ y) (hj : j ≤ 5000)
    (hv : HasLower j y (v.num M L))
    (hinr : (v * UP).InRange M L) :
    y ≤ (v * UP).num M L := by
  have hUP : (UP.eval M L).IsFin ∧ (UP.eval M L).val = 1 + 9008 * u := (rnd_201 M L).2.2.2.2.1
  have hUP_nn : 0 ≤ (UP.eval M L).val := by rw [hUP.2]; linarith [u_pos]
  have hUP_ne : (UP.eval M L).val ≠ 0 := by rw [hUP.2]; linarith [u_pos]
  have hv_nn : 0 ≤ v.num M L := hasLower_nonneg hy hv
  have hnoted : Noted M (M.mul_rn (v.eval M L) (UP.eval M L))
      ((v.eval M L).val ≠ 0 ∧ (UP.eval M L).val ≠ 0) := hinr.2.2
  have hmul : HasLower 1 (v.num M L * (UP.eval M L).val) ((v * UP).num M L) :=
    hasLower_mul_rn_noted M hv_nn hUP_nn hnoted
  have hcomp : HasLower (j + 1) (y * (1 + 9008 * u)) ((v * UP).num M L) := by
    have h1 := hasLower_mul hy hUP_nn hv (hasLower_zero (UP.eval M L).val)
    have h2 := hasLower_trans h1 hmul
    rw [hUP.2] at h2
    simpa [Nat.add_zero] using h2
  unfold HasLower at hcomp
  have hbern := bernoulli_one_sub_u (j + 1)
  have hj' : (j : ℝ) ≤ 5000 := by exact_mod_cast hj
  have hu_small : u ≤ (1 : ℝ) / 10 ^ 10 := by norm_num [u]
  have hcoef : 1 ≤ (1 - ((j : ℝ) + 1) * u) * (1 + 9008 * u) := by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : ((j : ℝ) + 1) * u ≤ 5001 * u := mul_le_mul_of_nonneg_right (by linarith) u_pos.le
    have h2 : 9008 * ((j : ℝ) + 1) * u ^ 2 ≤ 9008 * 5001 * (1 / 10 ^ 10) * u := by
      have : 9008 * ((j : ℝ) + 1) * u ^ 2 = (9008 * (((j : ℝ) + 1) * u)) * u := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by nlinarith) u_pos.le
    nlinarith
  have hcoef' : 1 ≤ (1 - u) ^ (j + 1) * (1 + 9008 * u) :=
    le_trans hcoef (mul_le_mul_of_nonneg_right (by simpa using hbern) (by linarith [u_pos]))
  calc y = 1 * y := (one_mul y).symm
    _ ≤ (1 - u) ^ (j + 1) * (1 + 9008 * u) * y := mul_le_mul_of_nonneg_right hcoef' hy
    _ = (1 - u) ^ (j + 1) * (y * (1 + 9008 * u)) := by ring
    _ ≤ (v * UP).num M L := hcomp

lemma upward_ge_of_hasLower (M : ArithModel) (L : ArithLibsV5) {j : ℕ} {y : ℝ}
    {v : FloatExpr} (hy : 0 ≤ y) (hj : j ≤ 5000)
    (hv : HasLower j y (v.num M L))
    (hinr : (upward v).InRange M L) :
    y ≤ (upward v).num M L := by
  have hmul_inr : (v * UP).InRange M L := hinr.1
  have he_inr : (FloatExpr.ifNonzero v 1e-300 0).InRange M L := hinr.2.1
  have hadd_fin : (upward v).eval M L |>.IsFin := hinr.2.2
  have hp_ge : y ≤ (v * UP).num M L := hasLower_mul_UP_ge M L hy hj hv hmul_inr
  have hp_fin : (v * UP).eval M L |>.IsFin := eval_isFin_of_inRange hmul_inr
  have he_fin : (FloatExpr.ifNonzero v 1e-300 0).eval M L |>.IsFin := eval_isFin_of_inRange he_inr
  have he_nn : 0 ≤ (FloatExpr.ifNonzero v 1e-300 0).num M L := by
    simp only [FloatExpr.num, FloatExpr.eval]
    split_ifs with ht
    · have hfin : ((1e-300 : FloatExpr).eval M L).IsFin := by
        have h' := he_inr.2
        rw [if_pos ht] at h'
        exact eval_isFin_of_inRange h'
      change 0 ≤ (toFloat M ((OfScientific.ofScientific 1 true 300 : ℚ) : ℝ)).val
      rw [toFloat_val_of_isFin M hfin]
      apply rn_nonneg M
      have hq : (0 : ℚ) ≤ OfScientific.ofScientific 1 true 300 := by
        simp only [OfScientific.ofScientific, Rat.ofScientific, if_true]
        rw [← Rat.num_nonneg]
        change 0 ≤ (1 : ℤ) / ((1 : ℕ).gcd (10 ^ 300) : ℤ)
        exact Int.ediv_nonneg (by norm_num) (Int.natCast_nonneg _)
      exact_mod_cast hq
    · change 0 ≤ (toFloat M ((0 : ℕ) : ℝ)).val
      rw [Nat.cast_zero, toFloat_val_exact M RoundingBallsAux.isFloat64_zero]
  have hp_le_res : (v * UP).num M L ≤ (upward v).num M L := by
    change (v * UP).num M L ≤ (M.add_rn ((v * UP).eval M L) ((FloatExpr.ifNonzero v 1e-300 0).eval M L)).val
    rw [add_rn_val M hadd_fin]
    have he_nn' : 0 ≤ ((FloatExpr.ifNonzero v 1e-300 0).eval M L).val := he_nn
    cases hp : (v * UP).eval M L with
    | finite pv hpv =>
      have hpv_le : pv ≤ pv + ((FloatExpr.ifNonzero v 1e-300 0).eval M L).val := by linarith
      simp only [FloatExpr.num, hp, Float64Val.val]
      have hmono := rn_mono M hpv_le
      rwa [rn_id M hpv.1] at hmono
    | _ => simp [hp, Float64Val.IsFin] at hp_fin
  exact le_trans hp_ge hp_le_res

lemma upward_nonneg (M : ArithModel) (L : ArithLibsV5) {v : FloatExpr}
    (hv_nn : 0 ≤ v.num M L) (hinr : (upward v).InRange M L) :
    0 ≤ (upward v).num M L :=
  upward_ge_of_hasLower M L (j := 0) le_rfl (by omega) (by simpa [HasLower] using hv_nn) hinr

lemma hasLower_sq_of_sqInDomain (M : ArithModel) (L : ArithLibsV5)
    (hO : OutsideFactsV5 M L) {z : Float64Val} (hz_fin : z.IsFin) (hdom : Rnd3aB.SqInDomain z.val)
    (hinr : (FloatExpr.sq (FloatExpr.held z)).InRange M L) :
    HasLower 10 (z.val ^ 2) ((FloatExpr.sq (FloatExpr.held z)).num M L) := by
  have hrel := hO.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pySite z.val 2
    (Or.inr (by norm_num)) (by norm_num)
  have hzsq_eq : z.val ^ (2 : ℤ) = z.val ^ (2 : ℕ) := zpow_natCast z.val 2
  rw [hzsq_eq] at hrel
  have hnoted : Noted M ((FloatExpr.sq (FloatExpr.held z)).eval M L) (z.val ≠ 0) := hinr.2
  have heq_eval : (FloatExpr.sq (FloatExpr.held z)).eval M L =
      toFloat M (L.powIntHost pySite z.val 2) := by
    cases z with
    | finite x hx => rfl
    | _ => simp [Float64Val.IsFin] at hz_fin
  rw [heq_eval] at hnoted
  change HasLower 10 (z.val ^ 2) ((FloatExpr.sq (FloatExpr.held z)).eval M L).val
  rw [heq_eval]
  rcases hdom with hz0 | ⟨hlo, hhi⟩
  · have hpow0 : L.powIntHost pySite z.val 2 = 0 := hrel.1 (by simp [hz0])
    rw [hz0] at hpow0 ⊢
    simp [hpow0, HasLower, toFloat_val_exact M RoundingBallsAux.isFloat64_zero]
  · have hz_ne : z.val ≠ 0 := by
      intro h
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-1022 : ℤ) := zpow_pos (by norm_num) _
      rw [h, zero_pow (by norm_num)] at hlo
      linarith
    have hnn_sq : 0 ≤ z.val ^ 2 := sq_nonneg z.val
    have herr := hrel.2.1 (by rwa [abs_of_nonneg hnn_sq]) (by rwa [abs_of_nonneg hnn_sq])
    rw [abs_of_nonneg hnn_sq] at herr
    have hlow9 : HasLower 9 (z.val ^ 2) (L.powIntHost pySite z.val 2) := by
      unfold HasLower
      have h1 : (1 - u) ^ 9 ≤ 1 - 8 * u := by
        have hu_sm : u ≤ (1 : ℝ) / 100 := by norm_num [u]
        have hu1 : u ≤ 1 := by linarith
        have hu2 : u ^ 2 ≤ u / 100 := by nlinarith [u_pos]
        have hu2_1 : u ^ 2 ≤ 1 := by nlinarith [u_pos]
        have hu3 : u ^ 3 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
        have hu4 : u ^ 4 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
        have hu5 : u ^ 5 ≤ u ^ 2 := by nlinarith [pow_nonneg u_pos.le 3]
        have hu6 : u ^ 6 ≤ u ^ 2 := by nlinarith [pow_nonneg u_pos.le 4]
        have hu7 : u ^ 7 ≤ u ^ 2 := by nlinarith [pow_nonneg u_pos.le 5]
        have hu8 : u ^ 8 ≤ u ^ 2 := by nlinarith [pow_nonneg u_pos.le 6]
        have hu9 : u ^ 9 ≤ u ^ 2 := by nlinarith [pow_nonneg u_pos.le 7]
        have h9 : (1 - u) ^ 9 = 1 - 9 * u + 36 * u ^ 2 - 84 * u ^ 3 + 126 * u ^ 4
            - 126 * u ^ 5 + 84 * u ^ 6 - 36 * u ^ 7 + 9 * u ^ 8 - u ^ 9 := by ring
        rw [h9]
        nlinarith [u_pos, sq_nonneg u, pow_nonneg u_pos.le 3, pow_nonneg u_pos.le 4,
          pow_nonneg u_pos.le 5, pow_nonneg u_pos.le 6, pow_nonneg u_pos.le 7,
          pow_nonneg u_pos.le 8, pow_nonneg u_pos.le 9]
      have h2 : (1 - 8 * u) * z.val ^ 2 ≤ L.powIntHost pySite z.val 2 := by
        linarith [(abs_le.mp herr).1]
      exact le_trans (mul_le_mul_of_nonneg_right h1 hnn_sq) h2
    have hpos_pow : 0 < L.powIntHost pySite z.val 2 :=
      lt_of_lt_of_le (mul_pos (one_sub_u_pow_pos 9) (lt_of_lt_of_le (zpow_pos (by norm_num) (-1022)) hlo)) hlow9
    have hnoted' : Noted M (toFloat M (L.powIntHost pySite z.val 2)) (L.powIntHost pySite z.val 2 ≠ 0) :=
      ⟨hnoted.1, hnoted.2.1, fun h0 _ => hnoted.2.2.1 h0 hz_ne, hnoted.2.2.2⟩
    exact hasLower_trans hlow9 (hasLower_one_of_noted M hpos_pow.le hnoted')

lemma kappa9_props (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L) :
    (kappa9.eval M L).IsFin ∧ 3 / Real.sqrt 8 ≤ (kappa9.eval M L).val := by
  have h8 : IsFloat64 (8 : ℝ) := isFloat64_eight
  have h3 : IsFloat64 (3 : ℝ) := isFloat64_three
  have hhalf : IsFloat64 ((1 : ℝ) / 2) := isFloat64_half
  have hsqrt8_eq : (8 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 8 := (Real.sqrt_eq_rpow 8).symm
  have hsqrt8_lo : 2 ≤ Real.sqrt 8 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsqrt8_hi : Real.sqrt 8 ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hpow_rel := hO.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pySite 8 (1 / 2) (by norm_num)
  rw [hsqrt8_eq] at hpow_rel
  have h2_neg : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt 8 := by
    have hle : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    rw [zpow_one] at hle
    exact le_trans hle hsqrt8_lo
  have h3_le_om : (3 : ℝ) ≤ omegaMax := by
    have h := h3.2; rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at h
  have herr_p : |L.powHost pySite 8 (1 / 2) - Real.sqrt 8| ≤ 8 * u * Real.sqrt 8 := by
    have h1 := hpow_rel.2.1 (by rwa [abs_of_nonneg (by linarith)])
      (by rw [abs_of_nonneg (by linarith)]; linarith)
    rwa [abs_of_nonneg (by linarith : 0 ≤ Real.sqrt 8)] at h1
  have h4 : IsFloat64 (4 : ℝ) := by
    convert RoundingBallsAux.isFloat64_zpow 2 (by norm_num) (by norm_num) using 1
    norm_num
  have h1_le_om : (1 : ℝ) ≤ omegaMax := by linarith
  have hp_lo : (1 - 8 * u) * Real.sqrt 8 ≤ L.powHost pySite 8 (1 / 2) := by
    linarith [(abs_le.mp herr_p).1]
  have hp_hi : L.powHost pySite 8 (1 / 2) ≤ (1 + 8 * u) * Real.sqrt 8 := by
    linarith [(abs_le.mp herr_p).2]
  have hu_sm : u ≤ (1 : ℝ) / 10 ^ 10 := by norm_num [u]
  have hp_val_pos : 1 ≤ L.powHost pySite 8 (1 / 2) := by nlinarith
  have hp_val_le : L.powHost pySite 8 (1 / 2) ≤ 4 := by nlinarith
  have hp_rn_fin : (toFloat M (L.powHost pySite 8 (1 / 2))).IsFin := by
    unfold toFloat roundRNVal
    have hnn : 0 ≤ M.rn (L.powHost pySite 8 (1 / 2)) := rn_nonneg M (by linarith)
    have hle : M.rn (L.powHost pySite 8 (1 / 2)) ≤ 4 := by
      have hm := rn_mono M hp_val_le; rwa [rn_id M h4.1] at hm
    have h4_om : (4 : ℝ) ≤ omegaMax := by simpa using h4.2
    rw [dif_pos (by rw [abs_of_nonneg hnn]; linarith)]; trivial
  have hp_rn_val : (toFloat M (L.powHost pySite 8 (1 / 2))).val = M.rn (L.powHost pySite 8 (1 / 2)) :=
    toFloat_val_of_isFin M hp_rn_fin
  have hp_rn_ge1 : 1 ≤ M.rn (L.powHost pySite 8 (1 / 2)) := by
    have hm := rn_mono M hp_val_pos
    rwa [rn_id M RoundingBallsAux.isFloat64_one.1] at hm
  have hp_rn_err : |M.rn (L.powHost pySite 8 (1 / 2)) - L.powHost pySite 8 (1 / 2)| ≤
      u * L.powHost pySite 8 (1 / 2) := by
    have h1_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ 0)
      rwa [zpow_zero] at this
    have h1 := ((rnd_01 M).2.2.2.1 (L.powHost pySite 8 (1 / 2))).1
      (Or.inl (by rw [abs_of_nonneg (by linarith)]; linarith))
    rwa [abs_of_nonneg (by linarith : 0 ≤ L.powHost pySite 8 (1 / 2))] at h1
  have hp_rn_hi : M.rn (L.powHost pySite 8 (1 / 2)) ≤ (1 + 10 * u) * Real.sqrt 8 := by
    have := (abs_le.mp hp_rn_err).2
    nlinarith
  have hpow_eval : (FloatExpr.pow 8 (1 / 2)).eval M L = toFloat M (L.powHost pySite 8 (1 / 2)) := by
    change libValue M (fun x => L.powHost pySite x (1 / 2)) (toFloat M 8) = _
    rw [toFloat_exact M h8]
    rfl
  set d := (FloatExpr.div 3 (FloatExpr.pow 8 (1 / 2))).eval M L
  have hd_eq : d = toFloat M (3 / M.rn (L.powHost pySite 8 (1 / 2))) := by
    change M.div_rn (toFloat M 3) ((FloatExpr.pow 8 (1 / 2)).eval M L) = _
    rw [toFloat_exact M h3, hpow_eval]
    cases hfp : toFloat M (L.powHost pySite 8 (1 / 2)) with
    | finite vp hvp =>
      have hvp_eq : vp = M.rn (L.powHost pySite 8 (1 / 2)) := by
        have := hp_rn_val; rw [hfp] at this; exact this
      rw [M.div_rn_fin 3 h3 vp hvp (by rw [hvp_eq]; linarith), hvp_eq]; rfl
    | _ =>
      have : (toFloat M (L.powHost pySite 8 (1 / 2))).IsFin := hp_rn_fin
      rw [hfp] at this; cases this
  have hq_lo : 3 / ((1 + 10 * u) * Real.sqrt 8) ≤ 3 / M.rn (L.powHost pySite 8 (1 / 2)) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) hp_rn_hi
  have hq_hi : 3 / M.rn (L.powHost pySite 8 (1 / 2)) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hq_ge_half : (1 : ℝ) / 2 ≤ 3 / M.rn (L.powHost pySite 8 (1 / 2)) := by
    have : 3 / ((1 + 10 * u) * Real.sqrt 8) ≥ 1 / 2 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (mul_pos (by linarith [u_pos]) (by linarith))]
      nlinarith
    linarith
  have hd_fin : d.IsFin := by
    rw [hd_eq]; unfold toFloat roundRNVal
    have hnn := rn_nonneg M (by linarith : 0 ≤ 3 / M.rn (L.powHost pySite 8 (1 / 2)))
    have hle : M.rn (3 / M.rn (L.powHost pySite 8 (1 / 2))) ≤ 3 := by
      have hm := rn_mono M hq_hi; rwa [rn_id M h3.1] at hm
    rw [dif_pos (by rw [abs_of_nonneg hnn]; linarith)]; trivial
  have hd_val : d.val = M.rn (3 / M.rn (L.powHost pySite 8 (1 / 2))) := by
    rw [hd_eq] at hd_fin ⊢; exact toFloat_val_of_isFin M hd_fin
  have hd_err : |d.val - 3 / M.rn (L.powHost pySite 8 (1 / 2))| ≤
      u * (3 / M.rn (L.powHost pySite 8 (1 / 2))) := by
    rw [hd_val]
    have hge_half : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -1)
      norm_num at this ⊢; exact this
    have hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ 3 / M.rn (L.powHost pySite 8 (1 / 2)) :=
      le_trans hge_half hq_ge_half
    have h1 := ((rnd_01 M).2.2.2.1 (3 / M.rn (L.powHost pySite 8 (1 / 2)))).1
      (Or.inl (by rwa [abs_of_nonneg (by linarith : 0 ≤ 3 / M.rn (L.powHost pySite 8 (1 / 2)))]))
    rwa [abs_of_nonneg (by linarith : 0 ≤ 3 / M.rn (L.powHost pySite 8 (1 / 2)))] at h1
  have hd_lo : (1 - u) * (3 / ((1 + 10 * u) * Real.sqrt 8)) ≤ d.val := by
    have h1 : (1 - u) * (3 / M.rn (L.powHost pySite 8 (1 / 2))) ≤ d.val := by
      linarith [(abs_le.mp hd_err).1]
    exact le_trans (mul_le_mul_of_nonneg_left hq_lo one_sub_u_pos.le) h1
  have hd_hi : d.val ≤ 4 := by
    have h1 : d.val ≤ (1 + u) * (3 / M.rn (L.powHost pySite 8 (1 / 2))) := by
      linarith [(abs_le.mp hd_err).2]
    have h2 : (1 + u) * (3 / M.rn (L.powHost pySite 8 (1 / 2))) ≤ (1 + u) * 3 :=
      mul_le_mul_of_nonneg_left hq_hi (by linarith [u_pos])
    nlinarith
  have hUP := (rnd_201 M L).2.2.2.2.1
  have hk_eq : kappa9.eval M L = M.mul_rn d (UP.eval M L) := rfl
  have hk_fin : (kappa9.eval M L).IsFin := by
    rw [hk_eq]
    cases hd' : d with
    | finite dv hdv =>
      cases hup' : UP.eval M L with
      | finite uv huv =>
        have hdv_nn : 0 ≤ dv := by
          have : 0 ≤ d.val := le_trans (mul_nonneg one_sub_u_pos.le
            (div_nonneg (by norm_num) (mul_nonneg (by linarith [u_pos]) (by linarith)))) hd_lo
          simpa [hd', Float64Val.val] using this
        have hdv_le : dv ≤ 4 := by simpa [hd', Float64Val.val] using hd_hi
        have huv_eq : uv = 1 + 9008 * u := by
          have h := hUP.2
          change (UP.eval M L).val = 1 + 9008 * u at h
          rw [hup'] at h; exact h
        have hprod_nn : 0 ≤ dv * uv := by rw [huv_eq]; nlinarith
        have hprod_le : dv * uv ≤ 8 := by rw [huv_eq]; nlinarith
        have h8_om : (8 : ℝ) ≤ omegaMax := by simpa using h8.2
        rw [M.mul_rn_eq]; change (roundRNVal M.rn M.rn_mem (dv * uv)).IsFin
        unfold roundRNVal
        rw [dif_pos (by
          rw [abs_of_nonneg (rn_nonneg M hprod_nn)]
          have : M.rn (dv * uv) ≤ 8 := by rw [← rn_id M h8.1]; exact rn_mono M hprod_le
          linarith)]; trivial
      | _ => simp [hup', Float64Val.IsFin] at hUP
    | _ => simp [hd', Float64Val.IsFin] at hd_fin
  refine ⟨hk_fin, ?_⟩
  rw [hk_eq] at hk_fin ⊢
  rw [mul_rn_val M hk_fin]
  have hUP_eq : (UP.eval M L).val = 1 + 9008 * u := hUP.2
  rw [hUP_eq]
  have hd_nn : 0 ≤ d.val := le_trans (mul_nonneg one_sub_u_pos.le
    (div_nonneg (by norm_num) (mul_nonneg (by linarith [u_pos]) (by linarith)))) hd_lo
  have hprod_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ d.val * (1 + 9008 * u) := by
    have : (1 : ℝ) / 4 ≤ d.val := by
      have : (1 - u) * (1 / 2) ≤ d.val := by
        have : (1 : ℝ) / 2 ≤ 3 / ((1 + 10 * u) * Real.sqrt 8) := by
          rw [div_le_div_iff₀ (by norm_num) (mul_pos (by linarith [u_pos]) (by linarith))]; nlinarith
        exact le_trans (mul_le_mul_of_nonneg_left this one_sub_u_pos.le) hd_lo
      nlinarith
    have h2_le : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -2)
      norm_num at this ⊢; exact this
    nlinarith
  have hprod_err := ((rnd_01 M).2.2.2.1 (d.val * (1 + 9008 * u))).1
    (Or.inl (by rwa [abs_of_nonneg (mul_nonneg hd_nn (by linarith [u_pos]))]))
  rw [abs_of_nonneg (mul_nonneg hd_nn (by linarith [u_pos]))] at hprod_err
  have hlo1 : (1 - u) * (d.val * (1 + 9008 * u)) ≤ M.rn (d.val * (1 + 9008 * u)) := by
    linarith [(abs_le.mp hprod_err).1]
  have hcoef : 1 + 10 * u ≤ (1 - u) * (1 - u) * (1 + 9008 * u) := by
    have heq : (1 - u) * (1 - u) * (1 + 9008 * u) =
        1 + 9006 * u - 18015 * u ^ 2 + 9008 * u ^ 3 := by ring
    rw [heq]
    have hu2 : 18015 * u ^ 2 ≤ u := by
      have hm := mul_le_mul_of_nonneg_right (show 18015 * u ≤ 1 by linarith [hu_sm]) u_pos.le
      linarith
    have h3 : 0 ≤ 9008 * u ^ 3 := mul_nonneg (by norm_num) (pow_nonneg u_pos.le 3)
    linarith [u_pos, hu2, h3]
  have hsq8_pos : 0 < Real.sqrt 8 := by linarith [hsqrt8_lo]
  have h1u_pos : 0 < 1 + 10 * u := by linarith [u_pos]
  have hden_pos : 0 < (1 + 10 * u) * Real.sqrt 8 := mul_pos h1u_pos hsq8_pos
  have hstep1 : 3 / Real.sqrt 8 = (1 + 10 * u) * (3 / ((1 + 10 * u) * Real.sqrt 8)) := by
    field_simp [hsq8_pos.ne', h1u_pos.ne']
  have hstep2 : (1 + 10 * u) * (3 / ((1 + 10 * u) * Real.sqrt 8)) ≤
      ((1 - u) * (1 - u) * (1 + 9008 * u)) * (3 / ((1 + 10 * u) * Real.sqrt 8)) :=
    mul_le_mul_of_nonneg_right hcoef (div_nonneg (by norm_num) hden_pos.le)
  have hstep3 : ((1 - u) * (1 - u) * (1 + 9008 * u)) * (3 / ((1 + 10 * u) * Real.sqrt 8)) =
      (1 - u) * (((1 - u) * (3 / ((1 + 10 * u) * Real.sqrt 8))) * (1 + 9008 * u)) := by ring
  have hstep4 : (1 - u) * (((1 - u) * (3 / ((1 + 10 * u) * Real.sqrt 8))) * (1 + 9008 * u)) ≤
      (1 - u) * (d.val * (1 + 9008 * u)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hd_lo (add_nonneg zero_le_one (mul_nonneg (by norm_num) u_pos.le)))
      one_sub_u_pos.le
  exact hstep1.le.trans (hstep2.trans (hstep3.le.trans (hstep4.trans hlo1)))

end NSOrbit.LapRnd219Aux1
