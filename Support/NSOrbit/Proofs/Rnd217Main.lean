import NSOrbit.Statements.Rnd3aB
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd04Main
import NSOrbit.Proofs.Rnd201Main

open scoped BigOperators Classical
open NSOrbit.Rnd3a

namespace NSOrbit.Rnd217Main

private lemma u_eq_zpow : u = (2 : ℝ) ^ (-53 : ℤ) := rfl

private lemma u_pos : (0 : ℝ) < u := by norm_num [u]

private lemma u_lt_one : u < 1 := by norm_num [u]

private lemma one_sub_u_pos : 0 < 1 - u := by linarith [u_lt_one]

private lemma one_sub_u_le_one : 1 - u ≤ 1 := by linarith [u_pos]

private lemma one_sub_u_pow_pos (k : ℕ) : 0 < (1 - u) ^ k :=
  pow_pos one_sub_u_pos k

private lemma one_sub_u_pow_le_one (k : ℕ) : (1 - u) ^ k ≤ 1 :=
  pow_le_one₀ one_sub_u_pos.le one_sub_u_le_one

private lemma bernoulli_one_sub_u (k : ℕ) : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have hmul : (1 - (n : ℝ) * u) * (1 - u) ≤ (1 - u) ^ n * (1 - u) :=
      mul_le_mul_of_nonneg_right ih one_sub_u_pos.le
    have hsq : 0 ≤ (n : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg u)
    linarith

private lemma rn_zero (M : ArithModel) : M.rn 0 = 0 :=
  (rnd_01 M).1.2.2.1 0 RoundingBallsAux.isFloat64_zero.1

private lemma rn_nonneg (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.rn x := by
  rw [← rn_zero M]
  exact (rnd_01 M).1.1 hx

private lemma rn_mono (M : ArithModel) {x y : ℝ} (hxy : x ≤ y) : M.rn x ≤ M.rn y :=
  (rnd_01 M).1.1 hxy

private lemma rn_id (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) : M.rn x = x :=
  (rnd_01 M).1.2.2.1 x hx

private lemma isFloat64_two : IsFloat64 (2 : ℝ) := by
  simpa using RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)

private lemma isFloat64_three : IsFloat64 (3 : ℝ) := by
  refine ⟨⟨3, 0, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  have h4 : IsFloat64 (4 : ℝ) := by
    convert RoundingBallsAux.isFloat64_zpow 2 (by norm_num) (by norm_num) using 1
    norm_num
  have h := h4.2
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; linarith

private lemma isFloat64_eight : IsFloat64 (8 : ℝ) := by
  convert RoundingBallsAux.isFloat64_zpow 3 (by norm_num) (by norm_num) using 1
  norm_num

private lemma isFloat64_half : IsFloat64 ((1 : ℝ) / 2) := by
  simpa [one_div] using RoundingBallsAux.isFloat64_zpow (-1) (by norm_num) (by norm_num)

private lemma isFloat64_nat {n : ℕ} (hn : n ≤ 1000) : IsFloat64 (n : ℝ) := by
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

private lemma toFloat_val_of_isFin (M : ArithModel) {r : ℝ} (h : (toFloat M r).IsFin) :
    (toFloat M r).val = M.rn r := by
  unfold toFloat roundRNVal at h ⊢
  by_cases hbd : |M.rn r| ≤ omegaMax
  · rw [dif_pos hbd]; rfl
  · rw [dif_neg hbd] at h
    split_ifs at h <;> simp [Float64Val.IsFin] at h

private lemma toFloat_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    toFloat M x = .finite x hx := by
  have h := rn_id M hx.1
  unfold toFloat roundRNVal
  rw [dif_pos (by rw [h]; exact hx.2)]
  congr 1

private lemma toFloat_val_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    (toFloat M x).val = x := by
  rw [toFloat_exact M hx]; rfl

private lemma add_rn_isFin_args (M : ArithModel) {a b : Float64Val}
    (h : (M.add_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.add_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h ⊢

private lemma add_rn_val (M : ArithModel) {a b : Float64Val}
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

private lemma sub_rn_val (M : ArithModel) {a b : Float64Val}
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

private lemma mul_rn_isFin_args (M : ArithModel) {a b : Float64Val}
    (h : (M.mul_rn a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [M.mul_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeMul, Float64Val.IsFin] at h ⊢
  all_goals split_ifs at h <;> simp at h

private lemma mul_rn_val (M : ArithModel) {a b : Float64Val}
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

private lemma div_rn_val (M : ArithModel) {a b : Float64Val}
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

private lemma eval_isFin_of_inRange {M : ArithModel} {L : ArithLibsV5} {e : FloatExpr}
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

private lemma val_of_flt_zero {v : Float64Val} (hv : v.IsFin) (h : flt float64Zero v) :
    0 < v.val := by
  cases v with
  | finite x hx => exact h
  | _ => simp [Float64Val.IsFin] at hv

private lemma truthy_iff_ne_zero {v : Float64Val} (hv : v.IsFin) :
    truthy v ↔ v.val ≠ 0 := by
  cases v with
  | finite x hx => rfl
  | _ => simp [Float64Val.IsFin] at hv

private lemma toFloat_inv_pow100 (M : ArithModel) :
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

private lemma toFloat_pow100 (M : ArithModel) :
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

private lemma val_nonneg_of_admissible {M : ArithModel} {v : Float64Val}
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

private lemma sqInDomain_of_admissible {M : ArithModel} {v : Float64Val}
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

private def HasLower (k : ℕ) (y y' : ℝ) : Prop :=
  (1 - u) ^ k * y ≤ y'

private lemma hasLower_zero (y : ℝ) : HasLower 0 y y := by
  simp [HasLower]

private lemma hasLower_mono {j k : ℕ} {y y' : ℝ} (hy : 0 ≤ y) (hjk : j ≤ k)
    (h : HasLower j y y') : HasLower k y y' :=
  le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one one_sub_u_pos.le one_sub_u_le_one hjk) hy) h

private lemma hasLower_trans {j k : ℕ} {y y' y'' : ℝ}
    (h1 : HasLower j y y') (h2 : HasLower k y' y'') : HasLower (j + k) y y'' := by
  unfold HasLower at *
  rw [pow_add]
  calc (1 - u) ^ j * (1 - u) ^ k * y
      = (1 - u) ^ k * ((1 - u) ^ j * y) := by ring
    _ ≤ (1 - u) ^ k * y' := mul_le_mul_of_nonneg_left h1 (one_sub_u_pow_pos k).le
    _ ≤ y'' := h2

private lemma hasLower_mul {j k : ℕ} {y z y' z' : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h1 : HasLower j y y') (h2 : HasLower k z z') :
    HasLower (j + k) (y * z) (y' * z') := by
  unfold HasLower at *
  rw [pow_add]
  calc (1 - u) ^ j * (1 - u) ^ k * (y * z)
      = ((1 - u) ^ j * y) * ((1 - u) ^ k * z) := by ring
    _ ≤ y' * z' := mul_le_mul h1 h2 (mul_nonneg (one_sub_u_pow_pos k).le hz)
        (le_trans (mul_nonneg (one_sub_u_pow_pos j).le hy) h1)

private lemma hasLower_div_right_exact {j : ℕ} {y z y' : ℝ}
    (hz : 0 < z) (h1 : HasLower j y y') : HasLower j (y / z) (y' / z) := by
  unfold HasLower at *
  have := div_le_div_of_nonneg_right h1 hz.le
  rwa [mul_div_assoc] at this

private lemma hasLower_add {j k : ℕ} {y z y' z' : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h1 : HasLower j y y') (h2 : HasLower k z z') :
    HasLower (max j k) (y + z) (y' + z') := by
  have h1' := hasLower_mono hy (le_max_left j k) h1
  have h2' := hasLower_mono hz (le_max_right j k) h2
  unfold HasLower at *
  linarith

private lemma hasLower_nonneg {k : ℕ} {y y' : ℝ} (hy : 0 ≤ y) (h : HasLower k y y') :
    0 ≤ y' :=
  le_trans (mul_nonneg (one_sub_u_pow_pos k).le hy) h

private lemma hasLower_one_of_noted (M : ArithModel) {r : ℝ} (hr : 0 ≤ r)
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

private lemma rn_add_rel_err (M : ArithModel) {a b : ℝ}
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

private lemma hasLower_add_rn (M : ArithModel) {a b : Float64Val}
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

private lemma hasLower_mul_rn_noted (M : ArithModel) {a b : Float64Val}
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

private lemma hasLower_div_rn_noted (M : ArithModel) {a b : Float64Val}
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

private lemma hasLower_mul_UP_ge (M : ArithModel) (L : ArithLibsV5) {j : ℕ} {y : ℝ}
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

private lemma upward_ge_of_hasLower (M : ArithModel) (L : ArithLibsV5) {j : ℕ} {y : ℝ}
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

private lemma upward_nonneg (M : ArithModel) (L : ArithLibsV5) {v : FloatExpr}
    (hv_nn : 0 ≤ v.num M L) (hinr : (upward v).InRange M L) :
    0 ≤ (upward v).num M L :=
  upward_ge_of_hasLower M L (j := 0) le_rfl (by omega) (by simpa [HasLower] using hv_nn) hinr

private lemma hasLower_sq_of_sqInDomain (M : ArithModel) (L : ArithLibsV5)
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

private lemma kappa9_props (M : ArithModel) (L : ArithLibsV5) (hO : OutsideFactsV5 M L) :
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

private lemma add_rn_comm (M : ArithModel) (a b : Float64Val) : M.add_rn a b = M.add_rn b a := by
  rw [M.add_rn_eq, M.add_rn_eq]
  cases a <;> cases b <;> simp [ieeeAdd, add_comm]

private lemma roundRNVal_neg (M : ArithModel) (r : ℝ) :
    roundRNVal M.rn M.rn_mem (-r) = (roundRNVal M.rn M.rn_mem r).neg := by
  have hneg_rn : M.rn (-r) = -M.rn r := (rnd_01 M).1.2.1 r
  unfold roundRNVal
  have habs : |M.rn (-r)| = |M.rn r| := by rw [hneg_rn, abs_neg]
  by_cases hbd : |M.rn r| ≤ omegaMax
  · rw [dif_pos (by rwa [habs]), dif_pos hbd]
    simp only [Float64Val.neg]
    congr 1
  · rw [dif_neg (by rwa [habs]), dif_neg hbd]
    by_cases hpos : 0 < r
    · rw [if_neg (by linarith), if_pos hpos]; rfl
    · have hne : r ≠ 0 := by
        intro h0; subst h0; rw [rn_zero M, abs_zero] at hbd
        exact hbd (by simpa using RoundingBallsAux.isFloat64_zero.2)
      have hneg : r < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
      rw [if_pos (by linarith), if_neg hpos]; rfl

private lemma add_rn_sub_rn_eq_sumExactOrdered_snd (M : ArithModel) {a b s : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hs : s.IsFin) :
    M.add_rn (M.sub_rn a s) b = M.sub_rn b (M.sub_rn s a) := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      cases s with
      | finite sv hsv =>
        rw [M.add_rn_eq, M.sub_rn_eq, M.sub_rn_eq, M.sub_rn_eq]
        simp only [ieeeAdd, Float64Val.neg]
        have hneg_eq : roundRNVal M.rn M.rn_mem (sv + -av) =
            (roundRNVal M.rn M.rn_mem (av + -sv)).neg := by
          rw [show sv + -av = -(av + -sv) by ring]
          exact roundRNVal_neg M (av + -sv)
        rw [hneg_eq]
        cases roundRNVal M.rn M.rn_mem (av + -sv) with
        | finite x hx =>
          simp only [Float64Val.neg, ieeeAdd]; congr 1; ring
        | posInf => simp [Float64Val.neg]
        | negInf => simp [Float64Val.neg]
        | nan => simp [Float64Val.neg]
      | _ => simp [Float64Val.IsFin] at hs
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma fastTwoSum_ordered (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hord : |b.val| ≤ |a.val| ∨ a.val = 0)
    (ht_fin : (M.add_rn a b).IsFin) :
    let t := M.add_rn a b
    let e := M.add_rn (M.sub_rn a t) b
    e.IsFin ∧ t.val + e.val = a.val + b.val := by
  have h4 := (rnd_04 M a b).2 (by
    intro av hav bv hbv ha_eq hb_eq
    simpa [ha_eq, hb_eq, Float64Val.val] using hord)
  cases ha_eq : a with
  | finite av hav =>
    cases hb_eq : b with
    | finite bv hbv =>
      cases ht_eq : M.add_rn a b with
      | finite tv htv =>
        have he_fin : (sumExactOrdered M a b).2.IsFin :=
          h4.2.2 av hav bv hbv tv htv ha_eq hb_eq ht_eq
        have heq_e : M.add_rn (M.sub_rn a (M.add_rn a b)) b = (sumExactOrdered M a b).2 :=
          add_rn_sub_rn_eq_sumExactOrdered_snd M ha hb ht_fin
        dsimp only
        rw [← ha_eq, ← hb_eq, heq_e]
        refine ⟨he_fin, ?_⟩
        cases he_eq : (sumExactOrdered M a b).2 with
        | finite ev hev =>
          have hpair : sumExactOrdered M a b = (.finite tv htv, .finite ev hev) := by
            apply Prod.ext
            · simpa [sumExactOrdered] using ht_eq
            · exact he_eq
          obtain ⟨av', hav', bv', hbv', h1, h2, _, hsum, _⟩ := h4.2.1 tv htv ev hev hpair
          have h1 : av' = av := by rw [ha_eq] at h1; exact (Float64Val.finite.inj h1).symm
          have h2 : bv' = bv := by rw [hb_eq] at h2; exact (Float64Val.finite.inj h2).symm
          rw [h1, h2] at hsum
          rw [ht_eq, ha_eq, hb_eq]
          exact hsum
        | _ => simp [he_eq, Float64Val.IsFin] at he_fin
      | _ => simp [ht_eq, Float64Val.IsFin] at ht_fin
    | _ => simp [hb_eq, Float64Val.IsFin] at hb
  | _ => simp [ha_eq, Float64Val.IsFin] at ha

private lemma sumPlain_fold_hasLower (M : ArithModel) (L : ArithLibsV5) :
    ∀ (xs : List FloatExpr) (s : FloatExpr) (S : ℝ),
      0 ≤ S → HasLower 0 S (s.num M L) →
      (∀ x ∈ xs, 0 ≤ x.num M L) →
      (xs.foldl (fun a x => a + x) s).InRange M L →
      HasLower xs.length (S + (xs.map fun x => x.num M L).sum)
        ((xs.foldl (fun a x => a + x) s).num M L)
  | [], s, S, hS, hs, _, _ => by simpa using hs
  | x :: xs, s, S, hS, hs, hxs, hinr => by
    have hstep_inr : ∀ (ys : List FloatExpr) (a : FloatExpr),
        (ys.foldl (fun a x => a + x) a).InRange M L → a.InRange M L := by
      intro ys
      induction ys with
      | nil => intro a h; exact h
      | cons y ys ih => intro a h; exact (ih (a + y) h).1
    have hadd_inr : (s + x).InRange M L := hstep_inr xs (s + x) hinr
    have hx_nn : 0 ≤ x.num M L := hxs x (List.mem_cons_self ..)
    have h1 : HasLower 1 (S + x.num M L) ((s + x).num M L) := by
      have hS_le : S ≤ s.num M L := by simpa [HasLower] using hs
      have hs_nn : 0 ≤ s.num M L := le_trans hS hS_le
      have hfin : (M.add_rn (s.eval M L) (x.eval M L)).IsFin := hadd_inr.2.2
      have h := hasLower_add_rn M hs_nn hx_nn hfin
      have hS_le' : S ≤ (s.eval M L).val := hS_le
      have hsum_le : S + x.num M L ≤ (s.eval M L).val + (x.eval M L).val := by
        change S + (x.eval M L).val ≤ _; linarith
      unfold HasLower at h ⊢
      exact le_trans (mul_le_mul_of_nonneg_left hsum_le (one_sub_u_pow_pos 1).le) h
    have hih := sumPlain_fold_hasLower M L xs (s + x) ((s + x).num M L)
      (hasLower_nonneg (add_nonneg hS hx_nn) h1) (hasLower_zero _)
      (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) hinr
    have hcomp := hasLower_trans
      (hasLower_add (add_nonneg hS hx_nn)
        (List.sum_nonneg (by intro r hr; rcases List.mem_map.mp hr with ⟨z, hz, rfl⟩; exact hxs z (List.mem_cons_of_mem _ hz)))
        h1 (hasLower_zero _)) hih
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
    rw [show xs.length + 1 = 1 + xs.length by omega,
      show S + (x.num M L + (xs.map fun x => x.num M L).sum) =
        (S + x.num M L) + (xs.map fun x => x.num M L).sum by ring]
    exact hcomp

private lemma sumPlain_hasLower (M : ArithModel) (L : ArithLibsV5) (xs : List FloatExpr)
    (hxs : ∀ x ∈ xs, 0 ≤ x.num M L)
    (hinr : (sumPlain xs).InRange M L) :
    HasLower xs.length (xs.map fun x => x.num M L).sum ((sumPlain xs).num M L) := by
  have h := sumPlain_fold_hasLower M L xs 0 0 le_rfl
    (by simp [HasLower, FloatExpr.num, FloatExpr.eval, toFloat_val_exact M RoundingBallsAux.isFloat64_zero])
    hxs hinr
  simpa [sumPlain] using h

private lemma sumStep_fold_inRange_fst {M : ArithModel} {L : ArithLibsV5} :
    ∀ (xs : List FloatExpr) (st : FloatExpr × FloatExpr),
      (xs.foldl sumStep st).1.InRange M L → st.1.InRange M L
  | [], st, h => h
  | x :: xs, st, h => (sumStep_fold_inRange_fst xs (sumStep st x) h).1

private lemma sumStep_fold_inRange_snd {M : ArithModel} {L : ArithLibsV5} :
    ∀ (xs : List FloatExpr) (st : FloatExpr × FloatExpr),
      (xs.foldl sumStep st).2.InRange M L → st.2.InRange M L
  | [], st, h => h
  | x :: xs, st, h => (sumStep_fold_inRange_snd xs (sumStep st x) h).1

private lemma sumCompensated_fold_inv (M : ArithModel) (L : ArithLibsV5) :
    ∀ (xs : List FloatExpr) (st : FloatExpr × FloatExpr) (k : ℕ) (S : ℝ),
      k + xs.length ≤ 2000 →
      0 ≤ S →
      0 ≤ st.1.num M L →
      st.1.num M L ≤ 2 * S →
      |st.2.num M L| ≤ 3 * (k : ℝ) * u * S →
      |st.1.num M L + st.2.num M L - S| ≤ 4 * (k : ℝ) ^ 2 * u ^ 2 * S →
      (∀ x ∈ xs, 0 ≤ x.num M L) →
      (xs.foldl sumStep st).1.InRange M L →
      (xs.foldl sumStep st).2.InRange M L →
      let st' := xs.foldl sumStep st
      let S' := S + (xs.map fun x => x.num M L).sum
      let k' := k + xs.length
      0 ≤ st'.1.num M L ∧
        st'.1.num M L ≤ 2 * S' ∧
        |st'.2.num M L| ≤ 3 * (k' : ℝ) * u * S' ∧
        |st'.1.num M L + st'.2.num M L - S'| ≤ 4 * (k' : ℝ) ^ 2 * u ^ 2 * S'
  | [], st, k, S, _, _, hs0, hs2, hc, herr, _, _, _ => by
    simpa using ⟨hs0, hs2, hc, herr⟩
  | x :: xs, st, k, S, hlen, hS, hs0, hs2, hc, herr, hxs, h1_inr, h2_inr => by
    simp only [List.length_cons] at hlen
    have hstep1_inr : (sumStep st x).1.InRange M L := sumStep_fold_inRange_fst xs (sumStep st x) h1_inr
    have hstep2_inr : (sumStep st x).2.InRange M L := sumStep_fold_inRange_snd xs (sumStep st x) h2_inr
    have hs_fin : (st.1.eval M L).IsFin := eval_isFin_of_inRange hstep1_inr.1
    have hx_fin : (x.eval M L).IsFin := eval_isFin_of_inRange hstep1_inr.2.1
    have ht_fin : ((sumStep st x).1.eval M L).IsFin := hstep1_inr.2.2
    have hc_fin : (st.2.eval M L).IsFin := eval_isFin_of_inRange hstep2_inr.1
    have hc'_fin : ((sumStep st x).2.eval M L).IsFin := hstep2_inr.2.2
    have hx_nn : 0 ≤ x.num M L := hxs x (List.mem_cons_self ..)
    set s := st.1.num M L
    set c := st.2.num M L
    set xv := x.num M L
    set t := (sumStep st x).1.num M L
    set c' := (sumStep st x).2.num M L
    set e := (FloatExpr.ifAbsGe st.1 x (st.1 - (st.1 + x) + x) (x - (st.1 + x) + st.1)).num M L
    have ht_eq : t = M.rn (s + xv) := add_rn_val M ht_fin
    have ht_nn : 0 ≤ t := by rw [ht_eq]; exact rn_nonneg M (add_nonneg hs0 hx_nn)
    have hsum_exact : t + e = s + xv := by
      change (M.add_rn (st.1.eval M L) (x.eval M L)).val +
        (if fle (x.eval M L).abs (st.1.eval M L).abs then
          M.add_rn (M.sub_rn (st.1.eval M L) (M.add_rn (st.1.eval M L) (x.eval M L))) (x.eval M L)
        else
          M.add_rn (M.sub_rn (x.eval M L) (M.add_rn (st.1.eval M L) (x.eval M L))) (st.1.eval M L)).val = s + xv
      split_ifs with hge
      · have hord : |(x.eval M L).val| ≤ |(st.1.eval M L).val| ∨ (st.1.eval M L).val = 0 := by
          left
          cases hx_eq : x.eval M L with
          | finite xv' hxv' =>
            cases hs_eq : st.1.eval M L with
            | finite sv' hsv' =>
              simp only [hx_eq, hs_eq, Float64Val.abs, fle, flt] at hge
              simp only [Float64Val.val]
              rcases hge with hlt | ⟨heq, _⟩
              · exact le_of_lt hlt
              · exact le_of_eq (Float64Val.finite.inj heq)
            | _ => simp [hs_eq, Float64Val.IsFin] at hs_fin
          | _ => simp [hx_eq, Float64Val.IsFin] at hx_fin
        exact (fastTwoSum_ordered M hs_fin hx_fin hord ht_fin).2
      · have hord : |(st.1.eval M L).val| ≤ |(x.eval M L).val| ∨ (x.eval M L).val = 0 := by
          left
          cases hx_eq : x.eval M L with
          | finite xv' hxv' =>
            cases hs_eq : st.1.eval M L with
            | finite sv' hsv' =>
              simp only [hx_eq, hs_eq, Float64Val.abs, fle, flt, not_or, not_lt] at hge
              exact hge.1
            | _ => simp [hs_eq, Float64Val.IsFin] at hs_fin
          | _ => simp [hx_eq, Float64Val.IsFin] at hx_fin
        have hcomm : M.add_rn (st.1.eval M L) (x.eval M L) = M.add_rn (x.eval M L) (st.1.eval M L) :=
          add_rn_comm M _ _
        rw [hcomm]
        have hf := (fastTwoSum_ordered M hx_fin hs_fin hord (by rwa [← hcomm])).2
        change (M.add_rn (x.eval M L) (st.1.eval M L)).val +
            (M.add_rn (M.sub_rn (x.eval M L) (M.add_rn (x.eval M L) (st.1.eval M L))) (st.1.eval M L)).val =
          (st.1.eval M L).val + (x.eval M L).val
        linarith
    have he_bd : |e| ≤ 2 * u * (S + xv) := by
      have he_eq : e = -(M.rn (s + xv) - (s + xv)) := by linarith
      rw [he_eq, abs_neg]
      cases hs_eq : st.1.eval M L with
      | finite sv' hsv' =>
        cases hx_eq : x.eval M L with
        | finite xv' hxv' =>
          have hrel := rn_add_rel_err M hsv'.1 hxv'.1
          have h1 : |M.rn (s + xv) - (s + xv)| ≤ u * |s + xv| := by
            simpa [s, xv, FloatExpr.num, hs_eq, hx_eq, Float64Val.val] using hrel
          rw [abs_of_nonneg (add_nonneg hs0 hx_nn)] at h1
          have h2 : s + xv ≤ 2 * (S + xv) := by linarith
          nlinarith [u_pos]
        | _ => simp [hx_eq, Float64Val.IsFin] at hx_fin
      | _ => simp [hs_eq, Float64Val.IsFin] at hs_fin
    have hc'_eq : c' = M.rn (c + e) := add_rn_val M hc'_fin
    have hc'_err : |c' - (c + e)| ≤ u * |c + e| := by
      rw [hc'_eq]
      have he_fin : (FloatExpr.ifAbsGe st.1 x (st.1 - (st.1 + x) + x) (x - (st.1 + x) + st.1)).eval M L |>.IsFin :=
        eval_isFin_of_inRange hstep2_inr.2.1
      cases hc_eq : st.2.eval M L with
      | finite cv' hcv' =>
        cases he_eq : (FloatExpr.ifAbsGe st.1 x (st.1 - (st.1 + x) + x) (x - (st.1 + x) + st.1)).eval M L with
        | finite ev' hev' =>
          have := rn_add_rel_err M hcv'.1 hev'.1
          simpa [c, e, FloatExpr.num, hc_eq, he_eq, Float64Val.val] using this
        | _ => simp [he_eq, Float64Val.IsFin] at he_fin
      | _ => simp [hc_eq, Float64Val.IsFin] at hc_fin
    have hce_abs : |c + e| ≤ (3 * (k : ℝ) + 2) * u * (S + xv) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hS_le : 3 * (k : ℝ) * u * S ≤ 3 * (k : ℝ) * u * (S + xv) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) u_pos.le)
      calc |c + e| ≤ |c| + |e| := abs_add_le c e
        _ ≤ 3 * (k : ℝ) * u * S + 2 * u * (S + xv) := add_le_add hc he_bd
        _ ≤ 3 * (k : ℝ) * u * (S + xv) + 2 * u * (S + xv) := add_le_add hS_le le_rfl
        _ = (3 * (k : ℝ) + 2) * u * (S + xv) := by ring
    have hu_sm : u ≤ (1 : ℝ) / 10 ^ 10 := by norm_num [u]
    have hk_le : (k : ℝ) ≤ 2000 := by exact_mod_cast (by omega : k ≤ 2000)
    have hS'_nn : 0 ≤ S + xv := add_nonneg hS hx_nn
    have hc'_bd : |c'| ≤ 3 * ((k + 1 : ℕ) : ℝ) * u * (S + xv) := by
      have h1 : |c'| ≤ (1 + u) * |c + e| := by
        have := abs_sub_abs_le_abs_sub c' (c + e)
        linarith
      have h2 : (1 + u) * (3 * (k : ℝ) + 2) ≤ 3 * ((k + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      calc |c'| ≤ (1 + u) * |c + e| := h1
        _ ≤ (1 + u) * ((3 * (k : ℝ) + 2) * u * (S + xv)) :=
            mul_le_mul_of_nonneg_left hce_abs (by linarith [u_pos])
        _ = ((1 + u) * (3 * (k : ℝ) + 2)) * (u * (S + xv)) := by ring
        _ ≤ (3 * ((k + 1 : ℕ) : ℝ)) * (u * (S + xv)) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg u_pos.le hS'_nn)
        _ = 3 * ((k + 1 : ℕ) : ℝ) * u * (S + xv) := by ring
    have herr'_bd : |t + c' - (S + xv)| ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 * u ^ 2 * (S + xv) := by
      have hsplit : t + c' - (S + xv) = (s + c - S) + (c' - (c + e)) := by linarith
      rw [hsplit]
      have h1 : |s + c - S| + |c' - (c + e)| ≤
          4 * (k : ℝ) ^ 2 * u ^ 2 * (S + xv) + (3 * (k : ℝ) + 2) * u ^ 2 * (S + xv) := by
        have hstep1 : 4 * (k : ℝ) ^ 2 * u ^ 2 * S ≤ 4 * (k : ℝ) ^ 2 * u ^ 2 * (S + xv) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hstep2 : u * |c + e| ≤ (3 * (k : ℝ) + 2) * u ^ 2 * (S + xv) := by
          have := mul_le_mul_of_nonneg_left hce_abs u_pos.le
          linarith
        linarith
      have h2 : 4 * (k : ℝ) ^ 2 + (3 * (k : ℝ) + 2) ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h3 : (4 * (k : ℝ) ^ 2 + (3 * (k : ℝ) + 2)) * (u ^ 2 * (S + xv)) ≤
          4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (u ^ 2 * (S + xv)) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg u) hS'_nn)
      calc |(s + c - S) + (c' - (c + e))|
          ≤ |s + c - S| + |c' - (c + e)| := abs_add_le _ _
        _ ≤ _ := h1
        _ = (4 * (k : ℝ) ^ 2 + (3 * (k : ℝ) + 2)) * (u ^ 2 * (S + xv)) := by ring
        _ ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (u ^ 2 * (S + xv)) := h3
        _ = 4 * ((k + 1 : ℕ) : ℝ) ^ 2 * u ^ 2 * (S + xv) := by ring
    have ht_le_2 : t ≤ 2 * (S + xv) := by
      have h1 : t ≤ (S + xv) + |t + c' - (S + xv)| + |c'| := by
        have := le_abs_self (t + c' - (S + xv))
        have := neg_le_abs c'
        linarith
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2000 := by exact_mod_cast (by omega : k + 1 ≤ 2000)
      have hc_sm : 3 * ((k + 1 : ℕ) : ℝ) * u + 4 * ((k + 1 : ℕ) : ℝ) ^ 2 * u ^ 2 ≤ 1 := by
        have h1' : ((k + 1 : ℕ) : ℝ) * u ≤ 2000 * ((1 : ℝ) / 10 ^ 10) :=
          mul_le_mul hk1 hu_sm u_pos.le (by norm_num)
        have h2' : 0 ≤ ((k + 1 : ℕ) : ℝ) * u := mul_nonneg (Nat.cast_nonneg (k + 1)) u_pos.le
        nlinarith
      have : (3 * ((k + 1 : ℕ) : ℝ) * u + 4 * ((k + 1 : ℕ) : ℝ) ^ 2 * u ^ 2) * (S + xv) ≤
          1 * (S + xv) := mul_le_mul_of_nonneg_right hc_sm hS'_nn
      linarith
    have hih := sumCompensated_fold_inv M L xs (sumStep st x) (k + 1) (S + xv)
      (by omega) hS'_nn ht_nn ht_le_2 hc'_bd herr'_bd
      (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) h1_inr h2_inr
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
    have hkeq : k + 1 + xs.length = k + (xs.length + 1) := by omega
    have hSeq : S + xv + (xs.map fun x => x.num M L).sum =
        S + (xv + (xs.map fun x => x.num M L).sum) := by ring
    rwa [hkeq, hSeq] at hih

private lemma sumCompensated_hasLower (M : ArithModel) (L : ArithLibsV5) (xs : List FloatExpr)
    (hlen : xs.length ≤ 2000)
    (hxs : ∀ x ∈ xs, 0 ≤ x.num M L)
    (hinr : (sumCompensated xs).InRange M L) :
    HasLower 3 (xs.map fun x => x.num M L).sum ((sumCompensated xs).num M L) := by
  set st := xs.foldl sumStep (0, 0)
  have hS_nn : 0 ≤ (xs.map fun x => x.num M L).sum :=
    List.sum_nonneg (by intro r hr; rcases List.mem_map.mp hr with ⟨z, hz, rfl⟩; exact hxs z hz)
  set S := (xs.map fun x => x.num M L).sum
  have h0_eq : ((0 : FloatExpr).num M L) = 0 := by
    change (toFloat M ((0 : ℕ) : ℝ)).val = 0
    rw [Nat.cast_zero, toFloat_val_exact M RoundingBallsAux.isFloat64_zero]
  have hc_inr : st.2.InRange M L := hinr.1
  have hbranch := hinr.2
  have hfin_s : st.1.InRange M L := by
    split_ifs at hbranch with ht
    · exact hbranch.1
    · exact hbranch
  have hinv := sumCompensated_fold_inv M L xs (0, 0) 0 0 (by omega) le_rfl
    (by rw [h0_eq]) (by rw [h0_eq]; norm_num) (by simp [h0_eq]) (by simp [h0_eq])
    hxs hfin_s hc_inr
  simp only [zero_add] at hinv
  have ⟨_, _, _, herr⟩ := hinv
  have hu_sm : u ≤ (1 : ℝ) / 10 ^ 10 := by norm_num [u]
  have hn_le : (xs.length : ℝ) ≤ 2000 := by exact_mod_cast hlen
  have hnu_sm : 4 * (xs.length : ℝ) ^ 2 * u ≤ (1 : ℝ) / 2 := by
    have h1 : (xs.length : ℝ) ^ 2 * u ≤ 2000 ^ 2 * ((1 : ℝ) / 10 ^ 10) := by
      have : (xs.length : ℝ) ^ 2 ≤ 2000 ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) xs.length]
      nlinarith [u_pos]
    linarith
  have h1_3u : (1 - u) ^ 3 ≤ 1 - 2 * u := by
    have h3 : (1 - u) ^ 3 = 1 - 3 * u + 3 * u ^ 2 - u ^ 3 := by ring
    have hsq : 3 * u ^ 2 ≤ u := by nlinarith [u_pos, hu_sm]
    rw [h3]; linarith [pow_nonneg u_pos.le 3]
  have hfinal_err : |(sumCompensated xs).num M L - S| ≤ 2 * u * S := by
    change |(if truthy (st.2.eval M L) then M.add_rn (st.1.eval M L) (st.2.eval M L) else st.1.eval M L).val - S| ≤ _
    have h4n2 : 4 * (xs.length : ℝ) ^ 2 * u ^ 2 * S ≤ (u / 2) * S := by
      have hm := mul_le_mul_of_nonneg_right hnu_sm (mul_nonneg u_pos.le hS_nn)
      linarith
    split_ifs with ht
    · have hadd_fin : (M.add_rn (st.1.eval M L) (st.2.eval M L)).IsFin := by
        rw [if_pos ht] at hbranch; exact hbranch.2.2
      rw [add_rn_val M hadd_fin]
      have hs_fin := eval_isFin_of_inRange hfin_s
      have hc_fin := eval_isFin_of_inRange hc_inr
      cases hs_eq : st.1.eval M L with
      | finite sv hsv =>
        cases hc_eq : st.2.eval M L with
        | finite cv hcv =>
          have hrel := rn_add_rel_err M hsv.1 hcv.1
          have hrel' : |M.rn (st.1.num M L + st.2.num M L) - (st.1.num M L + st.2.num M L)| ≤
              u * |st.1.num M L + st.2.num M L| := by
            simpa [FloatExpr.num, hs_eq, hc_eq, Float64Val.val] using hrel
          have hsc_abs : |st.1.num M L + st.2.num M L| ≤ (1 + u / 2) * S := by
            have := abs_sub_abs_le_abs_sub (st.1.num M L + st.2.num M L) S
            rw [abs_of_nonneg hS_nn] at this
            linarith
          have herr' : |sv + cv - S| ≤ 4 * (xs.length : ℝ) ^ 2 * u ^ 2 * S := by
            have h := herr
            change |((st.1.eval M L).val + (st.2.eval M L).val) - S| ≤ _ at h
            rw [hs_eq, hc_eq] at h; exact h
          have hsc_abs' : |sv + cv| ≤ (1 + u / 2) * S := by
            have h := hsc_abs
            change |(st.1.eval M L).val + (st.2.eval M L).val| ≤ _ at h
            rw [hs_eq, hc_eq] at h; exact h
          have hsum_bd : |M.rn (sv + cv) - S| ≤ u * |sv + cv| + |sv + cv - S| := by
            have htri := abs_sub_le (M.rn (sv + cv)) (sv + cv) S
            linarith [hrel]
          have h1 : u * |sv + cv| ≤ u * (1 + u / 2) * S := by
            have := mul_le_mul_of_nonneg_left hsc_abs' u_pos.le
            linarith
          have h3 : u * (1 + u / 2) + u / 2 ≤ 2 * u := by
            have : u ^ 2 ≤ u := by nlinarith [u_pos, hu_sm]
            linarith
          have h3S : (u * (1 + u / 2) + u / 2) * S ≤ 2 * u * S :=
            mul_le_mul_of_nonneg_right h3 hS_nn
          have hgoal : |M.rn (sv + cv) - S| ≤ 2 * u * S := by linarith
          exact hgoal
        | _ => simp [hc_eq, Float64Val.IsFin] at hc_fin
      | _ => simp [hs_eq, Float64Val.IsFin] at hs_fin
    · have hc0 : st.2.num M L = 0 := by
        have hc_fin := eval_isFin_of_inRange hc_inr
        by_contra hne
        exact ht ((truthy_iff_ne_zero hc_fin).mpr hne)
      rw [hc0, add_zero] at herr
      have : (u / 2) * S ≤ 2 * u * S := mul_le_mul_of_nonneg_right (by linarith [u_pos]) hS_nn
      exact le_trans herr (le_trans h4n2 this)
  unfold HasLower
  have : (1 - 2 * u) * S ≤ (sumCompensated xs).num M L := by linarith [(abs_le.mp hfinal_err).1]
  exact le_trans (mul_le_mul_of_nonneg_right h1_3u hS_nn) this

private lemma pySum_hasLower (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (xs : List FloatExpr)
    (hlen : xs.length ≤ 2000)
    (hxs : ∀ x ∈ xs, 0 ≤ x.num M L)
    (hinr : (pySum cs xs).InRange M L) :
    HasLower (max xs.length 3) (xs.map fun x => x.num M L).sum ((pySum cs xs).num M L) := by
  have hS_nn : 0 ≤ (xs.map fun x => x.num M L).sum :=
    List.sum_nonneg (by intro r hr; rcases List.mem_map.mp hr with ⟨z, hz, rfl⟩; exact hxs z hz)
  cases cs with
  | false =>
    exact hasLower_mono hS_nn (le_max_left _ _) (sumPlain_hasLower M L xs hxs hinr)
  | true =>
    exact hasLower_mono hS_nn (le_max_right _ _) (sumCompensated_hasLower M L xs hlen hxs hinr)

private lemma longHarmonicStep_inRange {M : ArithModel} {L : ArithLibsV5} {n : Option ℤ}
    {out : LongTerms} {y : LongPart}
    (h0 : (upward (out.h0 + longF n y * FloatExpr.held y.eS)).InRange M L)
    (h1 : (upward (out.h1 + longF n y * kappa9 * FloatExpr.held y.eG)).InRange M L)
    (h2 : (upward (out.h2 + 2 * longU n y * FloatExpr.sq (FloatExpr.held y.eW))).InRange M L)
    (h3 : (upward (out.h3 + 2 * longU n y * FloatExpr.sq (FloatExpr.held y.eO))).InRange M L)
    (h4 : (upward (out.h4 + 1 / (if longHigh n y then FloatExpr.held y.upH else FloatExpr.held y.upL))).InRange M L) :
    out.h0.InRange M L ∧ out.h1.InRange M L ∧ out.h2.InRange M L ∧
      out.h3.InRange M L ∧ out.h4.InRange M L :=
  ⟨h0.1.1.1, h1.1.1.1, h2.1.1.1, h3.1.1.1, h4.1.1.1⟩

private lemma longHarmonic_fold_inRange {M : ArithModel} {L : ArithLibsV5} {n : Option ℤ} :
    ∀ (ys : List LongPart) (out : LongTerms),
      let H := ys.foldl (fun out y =>
        ⟨upward (out.h0 + longF n y * FloatExpr.held y.eS),
         upward (out.h1 + longF n y * kappa9 * FloatExpr.held y.eG),
         upward (out.h2 + 2 * longU n y * FloatExpr.sq (FloatExpr.held y.eW)),
         upward (out.h3 + 2 * longU n y * FloatExpr.sq (FloatExpr.held y.eO)),
         upward (out.h4 + 1 / (if longHigh n y then FloatExpr.held y.upH else FloatExpr.held y.upL))⟩) out
      H.h0.InRange M L ∧ H.h1.InRange M L ∧ H.h2.InRange M L ∧ H.h3.InRange M L ∧ H.h4.InRange M L →
      out.h0.InRange M L ∧ out.h1.InRange M L ∧ out.h2.InRange M L ∧ out.h3.InRange M L ∧ out.h4.InRange M L
  | [], out, h => h
  | y :: ys, out, h => by
    have h1 := longHarmonic_fold_inRange ys _ h
    exact longHarmonicStep_inRange h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2

private lemma pyMax_val_eq_max {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    (pyMax a b).val = max a.val b.val := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      unfold pyMax
      by_cases hlt : flt (.finite av hav) (.finite bv hbv)
      · rw [if_pos hlt]
        have hlt' : av < bv := hlt
        exact (max_eq_right (le_of_lt hlt')).symm
      · rw [if_neg hlt]
        have hle' : bv ≤ av := le_of_not_gt hlt
        exact (max_eq_left hle').symm
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma longHarmonic_fold_ge (M : ArithModel) (L : ArithLibsV5) (n : Option ℤ)
    (hO : OutsideFactsV5 M L) :
    ∀ (ys : List LongPart) (out : LongTerms) (oe : ℝ × ℝ × ℝ × ℝ × ℝ),
      (∀ y ∈ ys, (∀ v ∈ [y.eS, y.eG, y.eW, y.eO, y.beta, y.upL, y.upH], Admissible M v) ∧
        ∀ v ∈ [y.beta, y.upL, y.upH], flt float64Zero v) →
      0 ≤ oe.1 → 0 ≤ oe.2.1 → 0 ≤ oe.2.2.1 → 0 ≤ oe.2.2.2.1 → 0 ≤ oe.2.2.2.2 →
      oe.1 ≤ out.h0.num M L → oe.2.1 ≤ out.h1.num M L → oe.2.2.1 ≤ out.h2.num M L →
      oe.2.2.2.1 ≤ out.h3.num M L → oe.2.2.2.2 ≤ out.h4.num M L →
      let H := ys.foldl (fun out y =>
        ⟨upward (out.h0 + longF n y * FloatExpr.held y.eS),
         upward (out.h1 + longF n y * kappa9 * FloatExpr.held y.eG),
         upward (out.h2 + 2 * longU n y * FloatExpr.sq (FloatExpr.held y.eW)),
         upward (out.h3 + 2 * longU n y * FloatExpr.sq (FloatExpr.held y.eO)),
         upward (out.h4 + 1 / (if longHigh n y then FloatExpr.held y.upH else FloatExpr.held y.upL))⟩) out
      let He := ys.foldl (fun out y =>
        let hi : Prop := longHigh n y
        let f0 : ℝ := if hi then 1 + 1 / y.beta.val else y.beta.val
        let f : ℝ := if n = none then max f0 y.beta.val else f0
        let uSrc : ℝ := if hi then y.upL.val + y.upH.val else y.upH.val
        let uRow : ℝ := if hi then y.upH.val else y.upL.val
        (out.1 + f * y.eS.val, out.2.1 + f * (3 / Real.sqrt 8) * y.eG.val,
          out.2.2.1 + 2 * uSrc * y.eW.val ^ 2, out.2.2.2.1 + 2 * uSrc * y.eO.val ^ 2,
          out.2.2.2.2 + 1 / uRow)) oe
      H.h0.InRange M L ∧ H.h1.InRange M L ∧ H.h2.InRange M L ∧ H.h3.InRange M L ∧ H.h4.InRange M L →
      He.1 ≤ H.h0.num M L ∧ He.2.1 ≤ H.h1.num M L ∧ He.2.2.1 ≤ H.h2.num M L ∧
        He.2.2.2.1 ≤ H.h3.num M L ∧ He.2.2.2.2 ≤ H.h4.num M L
  | [], out, oe, _, _, _, _, _, _, h0, h1, h2, h3, h4, _ => ⟨h0, h1, h2, h3, h4⟩
  | y :: ys, out, oe, hys, hoe0, hoe1, hoe2, hoe3, hoe4, h0, h1, h2, h3, h4, hHinr => by
    have hstep_inr := longHarmonic_fold_inRange ys _ hHinr
    have hy := hys y (List.mem_cons_self ..)
    have h_eS := val_nonneg_of_admissible (hy.1 y.eS (by simp))
    have h_eG := val_nonneg_of_admissible (hy.1 y.eG (by simp))
    have h_eW := val_nonneg_of_admissible (hy.1 y.eW (by simp))
    have h_eO := val_nonneg_of_admissible (hy.1 y.eO (by simp))
    have h_beta_a := val_nonneg_of_admissible (hy.1 y.beta (by simp))
    have h_upL_a := val_nonneg_of_admissible (hy.1 y.upL (by simp))
    have h_upH_a := val_nonneg_of_admissible (hy.1 y.upH (by simp))
    have h_beta_pos : 0 < y.beta.val := val_of_flt_zero h_beta_a.1 (hy.2 y.beta (by simp))
    have h_upL_pos : 0 < y.upL.val := val_of_flt_zero h_upL_a.1 (hy.2 y.upL (by simp))
    have h_upH_pos : 0 < y.upH.val := val_of_flt_zero h_upH_a.1 (hy.2 y.upH (by simp))
    have h_k9 := kappa9_props M L hO
    have hk9_pos : 0 ≤ (3 : ℝ) / Real.sqrt 8 := by positivity

    set hi := longHigh n y
    set f0e : ℝ := if hi then 1 + 1 / y.beta.val else y.beta.val
    set fe : ℝ := if n = none then max f0e y.beta.val else f0e
    set uSrce : ℝ := if hi then y.upL.val + y.upH.val else y.upH.val
    set uRowe : ℝ := if hi then y.upH.val else y.upL.val
    have hfe_nn : 0 ≤ fe := by
      dsimp only [fe, f0e]; split_ifs <;> positivity
    have huSrce_nn : 0 ≤ uSrce := by
      dsimp only [uSrce]; split_ifs <;> positivity
    have huRowe_pos : 0 < uRowe := by
      dsimp only [uRowe]; split_ifs <;> assumption
    have hF_inr : (longF n y).InRange M L := hstep_inr.1.1.1.2.1.1
    have hF_ge : fe ≤ (longF n y).num M L := by
      have hf0_ge : f0e ≤ (if hi then upward (1 + 1 / FloatExpr.held y.beta) else FloatExpr.held y.beta).num M L := by
        dsimp only [f0e]
        split_ifs with hhi
        · have hf0_inr : (upward (1 + 1 / FloatExpr.held y.beta)).InRange M L := by
            dsimp only [longF] at hF_inr
            by_cases hn : n = none
            · rw [if_pos hn] at hF_inr; have h := hF_inr.1; rwa [if_pos hhi] at h
            · rw [if_neg hn] at hF_inr; rwa [if_pos hhi] at hF_inr
          have hadd_inr : (1 + 1 / FloatExpr.held y.beta).InRange M L := hf0_inr.1.1
          have hdiv_inr : (1 / FloatExpr.held y.beta).InRange M L := hadd_inr.2.1
          have h1_val : (1 : FloatExpr).num M L = 1 := by
            change (toFloat M ((1 : ℕ) : ℝ)).val = 1
            rw [Nat.cast_one, toFloat_val_exact M RoundingBallsAux.isFloat64_one]
          have h1_nn : 0 ≤ (1 : FloatExpr).num M L := by rw [h1_val]; norm_num
          have hdiv : HasLower 1 (1 / y.beta.val) ((1 / FloatExpr.held y.beta).num M L) := by
            have h := hasLower_div_rn_noted M hdiv_inr.1 h_beta_a.1 h1_nn h_beta_pos hdiv_inr.2.2
            have h1_eval : (toFloat M ((1 : ℕ) : ℝ)).val = 1 := h1_val
            change HasLower 1 ((toFloat M ((1 : ℕ) : ℝ)).val / y.beta.val)
              ((M.div_rn (toFloat M ((1 : ℕ) : ℝ)) y.beta).val) at h
            rwa [h1_eval] at h
          have hadd : HasLower 2 (1 + 1 / y.beta.val) ((1 + 1 / FloatExpr.held y.beta).num M L) := by
            have hadd_rn := hasLower_add_rn M h1_nn (hasLower_nonneg (by positivity) hdiv) hadd_inr.2.2
            have hstep := hasLower_add zero_le_one (by positivity) (hasLower_zero 1) hdiv
            have hstep' : HasLower 1 (1 + 1 / y.beta.val)
                ((1 : FloatExpr).num M L + (1 / FloatExpr.held y.beta).num M L) := by
              rw [h1_val]; simpa using hstep
            exact hasLower_trans hstep' hadd_rn
          exact upward_ge_of_hasLower M L (by positivity) (by omega) hadd hf0_inr
        · exact le_rfl
      dsimp only [longF, fe]
      by_cases hn : n = none
      · rw [if_pos hn, if_pos hn]
        have hfin0 : ((if hi then upward (1 + 1 / FloatExpr.held y.beta) else FloatExpr.held y.beta).eval M L).IsFin := by
          dsimp only [longF] at hF_inr; rw [if_pos hn] at hF_inr
          exact eval_isFin_of_inRange hF_inr.1
        change max f0e y.beta.val ≤ (pyMax ((if hi then upward (1 + 1 / FloatExpr.held y.beta) else FloatExpr.held y.beta).eval M L) y.beta).val
        rw [pyMax_val_eq_max hfin0 h_beta_a.1]
        exact max_le_max hf0_ge le_rfl
      · rw [if_neg hn, if_neg hn]
        exact hf0_ge
    have hF_nn : 0 ≤ (longF n y).num M L := le_trans hfe_nn hF_ge

    have hU_inr : (longU n y).InRange M L := hstep_inr.2.2.1.1.1.2.1.1.2.1
    have hU_ge : uSrce ≤ (longU n y).num M L := by
      dsimp only [longU, uSrce]
      split_ifs with hhi
      · have hU_inr' : (upward (FloatExpr.held y.upL + FloatExpr.held y.upH)).InRange M L := by
          dsimp only [longU] at hU_inr; rwa [if_pos hhi] at hU_inr
        have hsum_inr : (FloatExpr.held y.upL + FloatExpr.held y.upH).InRange M L := hU_inr'.1.1
        have hsum := hasLower_add_rn M h_upL_a.2 h_upH_a.2 hsum_inr.2.2
        exact upward_ge_of_hasLower M L (by positivity) (by omega) hsum hU_inr'
      · exact le_rfl
    have hU_nn : 0 ≤ (longU n y).num M L := le_trans huSrce_nn hU_ge

    have hs0_ge : oe.1 + fe * y.eS.val ≤ (upward (out.h0 + longF n y * FloatExpr.held y.eS)).num M L := by
      have ha_inr := hstep_inr.1.1.1
      have hm_inr := ha_inr.2.1
      have hm : HasLower 1 ((longF n y).num M L * y.eS.val) ((longF n y * FloatExpr.held y.eS).num M L) :=
        hasLower_mul_rn_noted M hF_nn h_eS.2 hm_inr.2.2
      have hs := hasLower_trans
        (hasLower_add (le_trans hoe0 h0) (mul_nonneg hF_nn h_eS.2) (hasLower_zero _) hm)
        (hasLower_add_rn M (le_trans hoe0 h0) (hasLower_nonneg (mul_nonneg hF_nn h_eS.2) hm) ha_inr.2.2)
      have hge := upward_ge_of_hasLower M L (add_nonneg (le_trans hoe0 h0) (mul_nonneg hF_nn h_eS.2))
        (by omega) hs hstep_inr.1
      have : fe * y.eS.val ≤ (longF n y).num M L * y.eS.val := mul_le_mul_of_nonneg_right hF_ge h_eS.2
      linarith

    have hs1_ge : oe.2.1 + fe * (3 / Real.sqrt 8) * y.eG.val ≤
        (upward (out.h1 + longF n y * kappa9 * FloatExpr.held y.eG)).num M L := by
      have ha_inr := hstep_inr.2.1.1.1
      have hm2_inr := ha_inr.2.1
      have hm1_inr := hm2_inr.1
      have hk9_nn : 0 ≤ kappa9.num M L := le_trans hk9_pos h_k9.2
      have hm1 : HasLower 1 ((longF n y).num M L * kappa9.num M L) ((longF n y * kappa9).num M L) :=
        hasLower_mul_rn_noted M hF_nn hk9_nn hm1_inr.2.2
      have hm2 : HasLower 2 ((longF n y).num M L * kappa9.num M L * y.eG.val)
          ((longF n y * kappa9 * FloatExpr.held y.eG).num M L) := by
        have hmul := hasLower_mul_rn_noted M (hasLower_nonneg (mul_nonneg hF_nn hk9_nn) hm1) h_eG.2 hm2_inr.2.2
        exact hasLower_trans (hasLower_mul (mul_nonneg hF_nn hk9_nn) h_eG.2 hm1 (hasLower_zero _)) hmul
      have hprod_nn : 0 ≤ (longF n y).num M L * kappa9.num M L * y.eG.val :=
        mul_nonneg (mul_nonneg hF_nn hk9_nn) h_eG.2
      have hs := hasLower_trans
        (hasLower_add (le_trans hoe1 h1) hprod_nn (hasLower_zero _) hm2)
        (hasLower_add_rn M (le_trans hoe1 h1) (hasLower_nonneg hprod_nn hm2) ha_inr.2.2)
      have hge := upward_ge_of_hasLower M L (add_nonneg (le_trans hoe1 h1) hprod_nn)
        (by omega) hs hstep_inr.2.1
      have hmono : fe * (3 / Real.sqrt 8) * y.eG.val ≤ (longF n y).num M L * kappa9.num M L * y.eG.val := by
        apply mul_le_mul_of_nonneg_right _ h_eG.2
        exact mul_le_mul hF_ge h_k9.2 hk9_pos hF_nn
      linarith

    have hs2_ge : oe.2.2.1 + 2 * uSrce * y.eW.val ^ 2 ≤
        (upward (out.h2 + 2 * longU n y * FloatExpr.sq (FloatExpr.held y.eW))).num M L := by
      have ha_inr := hstep_inr.2.2.1.1.1
      have hm2_inr := ha_inr.2.1
      have hm1_inr := hm2_inr.1
      have hsq_inr := hm2_inr.2.1
      have h2_val : (2 : FloatExpr).num M L = 2 := by
        change (toFloat M ((2 : ℕ) : ℝ)).val = 2
        rw [Nat.cast_two, toFloat_val_exact M isFloat64_two]
      have h2_nn : 0 ≤ (2 : FloatExpr).num M L := by rw [h2_val]; norm_num
      have hm1 : HasLower 1 (2 * (longU n y).num M L) ((2 * longU n y).num M L) := by
        have h := hasLower_mul_rn_noted M h2_nn hU_nn hm1_inr.2.2
        have h2_eval : (toFloat M ((2 : ℕ) : ℝ)).val = 2 := h2_val
        change HasLower 1 ((toFloat M ((2 : ℕ) : ℝ)).val * (longU n y).num M L) _ at h
        rwa [h2_eval] at h
      have hsq := hasLower_sq_of_sqInDomain M L hO h_eW.1 (sqInDomain_of_admissible (hy.1 y.eW (by simp))) hsq_inr
      have h2U_nn : 0 ≤ 2 * (longU n y).num M L := mul_nonneg (by norm_num) hU_nn
      have hprod_nn : 0 ≤ 2 * (longU n y).num M L * y.eW.val ^ 2 := mul_nonneg h2U_nn (sq_nonneg _)
      have hm2 : HasLower 12 (2 * (longU n y).num M L * y.eW.val ^ 2)
          ((2 * longU n y * FloatExpr.sq (FloatExpr.held y.eW)).num M L) := by
        have hmul := hasLower_mul_rn_noted M (hasLower_nonneg h2U_nn hm1)
          (hasLower_nonneg (sq_nonneg _) hsq) hm2_inr.2.2
        exact hasLower_trans (hasLower_mul h2U_nn (sq_nonneg _) hm1 hsq) hmul
      have hs := hasLower_trans
        (hasLower_add (le_trans hoe2 h2) hprod_nn (hasLower_zero _) hm2)
        (hasLower_add_rn M (le_trans hoe2 h2) (hasLower_nonneg hprod_nn hm2) ha_inr.2.2)
      have hge := upward_ge_of_hasLower M L (add_nonneg (le_trans hoe2 h2) hprod_nn)
        (by omega) hs hstep_inr.2.2.1
      have hmono : 2 * uSrce * y.eW.val ^ 2 ≤ 2 * (longU n y).num M L * y.eW.val ^ 2 := by
        nlinarith [sq_nonneg y.eW.val]
      linarith

    have hs3_ge : oe.2.2.2.1 + 2 * uSrce * y.eO.val ^ 2 ≤
        (upward (out.h3 + 2 * longU n y * FloatExpr.sq (FloatExpr.held y.eO))).num M L := by
      have ha_inr := hstep_inr.2.2.2.1.1.1
      have hm2_inr := ha_inr.2.1
      have hm1_inr := hm2_inr.1
      have hsq_inr := hm2_inr.2.1
      have h2_val : (2 : FloatExpr).num M L = 2 := by
        change (toFloat M ((2 : ℕ) : ℝ)).val = 2
        rw [Nat.cast_two, toFloat_val_exact M isFloat64_two]
      have h2_nn : 0 ≤ (2 : FloatExpr).num M L := by rw [h2_val]; norm_num
      have hm1 : HasLower 1 (2 * (longU n y).num M L) ((2 * longU n y).num M L) := by
        have h := hasLower_mul_rn_noted M h2_nn hU_nn hm1_inr.2.2
        have h2_eval : (toFloat M ((2 : ℕ) : ℝ)).val = 2 := h2_val
        change HasLower 1 ((toFloat M ((2 : ℕ) : ℝ)).val * (longU n y).num M L) _ at h
        rwa [h2_eval] at h
      have hsq := hasLower_sq_of_sqInDomain M L hO h_eO.1 (sqInDomain_of_admissible (hy.1 y.eO (by simp))) hsq_inr
      have h2U_nn : 0 ≤ 2 * (longU n y).num M L := mul_nonneg (by norm_num) hU_nn
      have hprod_nn : 0 ≤ 2 * (longU n y).num M L * y.eO.val ^ 2 := mul_nonneg h2U_nn (sq_nonneg _)
      have hm2 : HasLower 12 (2 * (longU n y).num M L * y.eO.val ^ 2)
          ((2 * longU n y * FloatExpr.sq (FloatExpr.held y.eO)).num M L) := by
        have hmul := hasLower_mul_rn_noted M (hasLower_nonneg h2U_nn hm1)
          (hasLower_nonneg (sq_nonneg _) hsq) hm2_inr.2.2
        exact hasLower_trans (hasLower_mul h2U_nn (sq_nonneg _) hm1 hsq) hmul
      have hs := hasLower_trans
        (hasLower_add (le_trans hoe3 h3) hprod_nn (hasLower_zero _) hm2)
        (hasLower_add_rn M (le_trans hoe3 h3) (hasLower_nonneg hprod_nn hm2) ha_inr.2.2)
      have hge := upward_ge_of_hasLower M L (add_nonneg (le_trans hoe3 h3) hprod_nn)
        (by omega) hs hstep_inr.2.2.2.1
      have hmono : 2 * uSrce * y.eO.val ^ 2 ≤ 2 * (longU n y).num M L * y.eO.val ^ 2 := by
        nlinarith [sq_nonneg y.eO.val]
      linarith

    have hs4_ge : oe.2.2.2.2 + 1 / uRowe ≤
        (upward (out.h4 + 1 / (if longHigh n y then FloatExpr.held y.upH else FloatExpr.held y.upL))).num M L := by
      have ha_inr := hstep_inr.2.2.2.2.1.1
      have hd_inr := ha_inr.2.1
      have huR_fin : ((if longHigh n y then FloatExpr.held y.upH else FloatExpr.held y.upL).eval M L).IsFin := by
        by_cases hhi : longHigh n y
        · rw [if_pos hhi]; exact h_upH_a.1
        · rw [if_neg hhi]; exact h_upL_a.1
      have huR_eq : (if longHigh n y then FloatExpr.held y.upH else FloatExpr.held y.upL).num M L = uRowe := by
        by_cases hhi : longHigh n y
        · rw [if_pos hhi]; dsimp only [uRowe, hi]; rw [if_pos hhi]; rfl
        · rw [if_neg hhi]; dsimp only [uRowe, hi]; rw [if_neg hhi]; rfl
      have h1_val : (1 : FloatExpr).num M L = 1 := by
        change (toFloat M ((1 : ℕ) : ℝ)).val = 1
        rw [Nat.cast_one, toFloat_val_exact M RoundingBallsAux.isFloat64_one]
      have h1_nn : 0 ≤ (1 : FloatExpr).num M L := by rw [h1_val]; norm_num
      have hd : HasLower 1 (1 / uRowe)
          ((1 / (if longHigh n y then FloatExpr.held y.upH else FloatExpr.held y.upL)).num M L) := by
        have h := hasLower_div_rn_noted M hd_inr.1 huR_fin h1_nn
          (by rw [show ((if longHigh n y then FloatExpr.held y.upH else FloatExpr.held y.upL).eval M L).val = uRowe from huR_eq]; exact huRowe_pos) hd_inr.2.2
        have h1_eval : (toFloat M ((1 : ℕ) : ℝ)).val = 1 := h1_val
        change HasLower 1 ((toFloat M ((1 : ℕ) : ℝ)).val /
          ((if longHigh n y then FloatExpr.held y.upH else FloatExpr.held y.upL).eval M L).val) _ at h
        rwa [h1_eval, show ((if longHigh n y then FloatExpr.held y.upH else FloatExpr.held y.upL).eval M L).val = uRowe from huR_eq] at h
      have h1uR_nn : 0 ≤ 1 / uRowe := div_nonneg zero_le_one huRowe_pos.le
      have hoe4_nn : 0 ≤ oe.2.2.2.2 + 1 / uRowe := add_nonneg hoe4 h1uR_nn
      have hs := hasLower_trans
        (hasLower_add hoe4 h1uR_nn (show HasLower 0 oe.2.2.2.2 (out.h4.num M L) by simpa [HasLower] using h4) hd)
        (hasLower_add_rn M (le_trans hoe4 h4) (hasLower_nonneg h1uR_nn hd) ha_inr.2.2)
      exact upward_ge_of_hasLower M L hoe4_nn (j := 2) (by omega) hs hstep_inr.2.2.2.2
    exact longHarmonic_fold_ge M L n hO ys _ _
      (fun z hz => hys z (List.mem_cons_of_mem _ hz))
      (add_nonneg hoe0 (mul_nonneg hfe_nn h_eS.2))
      (add_nonneg hoe1 (mul_nonneg (mul_nonneg hfe_nn hk9_pos) h_eG.2))
      (add_nonneg hoe2 (mul_nonneg (mul_nonneg (by norm_num) huSrce_nn) (sq_nonneg _)))
      (add_nonneg hoe3 (mul_nonneg (mul_nonneg (by norm_num) huSrce_nn) (sq_nonneg _)))
      (add_nonneg hoe4 (div_nonneg zero_le_one huRowe_pos.le))
      hs0_ge hs1_ge hs2_ge hs3_ge hs4_ge hHinr

private lemma longHExact_nonneg (M : ArithModel) (n : Option ℤ) (x : CellBounds)
    (hx : x.Tested M) :
    let He := Rnd3aB.longHExact n x
    0 ≤ He.1 ∧ 0 ≤ He.2.1 ∧ 0 ≤ He.2.2.1 ∧ 0 ≤ He.2.2.2.1 ∧ 0 ≤ He.2.2.2.2 := by
  have haux : ∀ (ys : List LongPart) (oe : ℝ × ℝ × ℝ × ℝ × ℝ),
      (∀ y ∈ ys, (∀ v ∈ [y.eS, y.eG, y.eW, y.eO, y.beta, y.upL, y.upH], Admissible M v) ∧
        ∀ v ∈ [y.beta, y.upL, y.upH], flt float64Zero v) →
      0 ≤ oe.1 → 0 ≤ oe.2.1 → 0 ≤ oe.2.2.1 → 0 ≤ oe.2.2.2.1 → 0 ≤ oe.2.2.2.2 →
      let He := ys.foldl (fun out y =>
        let hi : Prop := longHigh n y
        let f0 : ℝ := if hi then 1 + 1 / y.beta.val else y.beta.val
        let f : ℝ := if n = none then max f0 y.beta.val else f0
        let uSrc : ℝ := if hi then y.upL.val + y.upH.val else y.upH.val
        let uRow : ℝ := if hi then y.upH.val else y.upL.val
        (out.1 + f * y.eS.val, out.2.1 + f * (3 / Real.sqrt 8) * y.eG.val,
          out.2.2.1 + 2 * uSrc * y.eW.val ^ 2, out.2.2.2.1 + 2 * uSrc * y.eO.val ^ 2,
          out.2.2.2.2 + 1 / uRow)) oe
      0 ≤ He.1 ∧ 0 ≤ He.2.1 ∧ 0 ≤ He.2.2.1 ∧ 0 ≤ He.2.2.2.1 ∧ 0 ≤ He.2.2.2.2 := by
    intro ys
    induction ys with
    | nil => intro oe _ h0 h1 h2 h3 h4; exact ⟨h0, h1, h2, h3, h4⟩
    | cons y ys ih =>
      intro oe hys h0 h1 h2 h3 h4
      have hy := hys y (List.mem_cons_self ..)
      have heS := (val_nonneg_of_admissible (hy.1 y.eS (by simp))).2
      have heG := (val_nonneg_of_admissible (hy.1 y.eG (by simp))).2
      have hb := (val_nonneg_of_admissible (hy.1 y.beta (by simp))).2
      have hL := (val_nonneg_of_admissible (hy.1 y.upL (by simp))).2
      have hH := (val_nonneg_of_admissible (hy.1 y.upH (by simp))).2
      apply ih _ (fun z hz => hys z (List.mem_cons_of_mem _ hz))
      · refine add_nonneg h0 (mul_nonneg ?_ heS); split_ifs <;> positivity
      · refine add_nonneg h1 (mul_nonneg (mul_nonneg ?_ (by positivity)) heG); split_ifs <;> positivity
      · refine add_nonneg h2 (mul_nonneg (mul_nonneg (by norm_num) ?_) (sq_nonneg _)); split_ifs <;> positivity
      · refine add_nonneg h3 (mul_nonneg (mul_nonneg (by norm_num) ?_) (sq_nonneg _)); split_ifs <;> positivity
      · refine add_nonneg h4 (div_nonneg zero_le_one ?_); split_ifs <;> positivity
  exact haux x.hi (0, 0, 0, 0, 0) hx.2 le_rfl le_rfl le_rfl le_rfl le_rfl

private lemma rnd217_a (M : ArithModel) (L : ArithLibsV5) (n : Option ℤ) (x : CellBounds)
    (hO : OutsideFactsV5 M L) (hx : x.Tested M) (hH : Rnd3aB.longHInRange M L n x) :
    let H := longHarmonicTerms n x
    let He := Rnd3aB.longHExact n x
    He.1 ≤ H.h0.num M L ∧ He.2.1 ≤ H.h1.num M L ∧ He.2.2.1 ≤ H.h2.num M L ∧
      He.2.2.2.1 ≤ H.h3.num M L ∧ He.2.2.2.2 ≤ H.h4.num M L := by
  have h0 : (0 : ℝ) ≤ (0 : FloatExpr).num M L := by
    change 0 ≤ (toFloat M ((0 : ℕ) : ℝ)).val
    rw [Nat.cast_zero, toFloat_val_exact M RoundingBallsAux.isFloat64_zero]
  exact longHarmonic_fold_ge M L n hO x.hi ⟨0, 0, 0, 0, 0⟩ (0, 0, 0, 0, 0) hx.2
    le_rfl le_rfl le_rfl le_rfl le_rfl h0 h0 h0 h0 h0 hH

private lemma ifAny_eval_cases (M : ArithModel) (L : ArithLibsV5) (cs : List FloatExpr)
    (a b : FloatExpr) :
    ((ifAny cs a b).eval M L = a.eval M L ∧ ∃ c ∈ cs, truthy (c.eval M L)) ∨
    ((ifAny cs a b).eval M L = b.eval M L ∧ ∀ c ∈ cs, ¬ truthy (c.eval M L)) := by
  induction cs with
  | nil => right; exact ⟨rfl, fun _ h => by cases h⟩
  | cons c cs ih =>
    simp only [ifAny, List.foldr_cons, FloatExpr.eval]
    by_cases ht : truthy (c.eval M L)
    · left; rw [if_pos ht]; exact ⟨rfl, c, List.mem_cons_self .., ht⟩
    · rw [if_neg ht]
      rcases ih with ⟨heq, c', hc', ht'⟩ | ⟨heq, hall⟩
      · left; exact ⟨heq, c', List.mem_cons_of_mem _ hc', ht'⟩
      · right; refine ⟨heq, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact ht
        · exact hall z hmem

private lemma ifAny_inRange_cases (M : ArithModel) (L : ArithLibsV5) (cs : List FloatExpr)
    (a b : FloatExpr) (h : (ifAny cs a b).InRange M L) :
    ((∃ c ∈ cs, truthy (c.eval M L)) → a.InRange M L) ∧
    ((∀ c ∈ cs, ¬ truthy (c.eval M L)) → b.InRange M L) := by
  induction cs with
  | nil =>
    refine ⟨?_, fun _ => h⟩
    rintro ⟨_, hm, _⟩; exact nomatch hm
  | cons c cs ih =>
    simp only [ifAny, List.foldr_cons, FloatExpr.InRange] at h
    have h' := h.2
    by_cases ht : truthy (c.eval M L)
    · rw [if_pos ht] at h'
      exact ⟨fun _ => h', fun hall => absurd ht (hall c (List.mem_cons_self ..))⟩
    · rw [if_neg ht] at h'
      have ih' := ih h'
      exact ⟨fun ⟨z, hz, htz⟩ => by
          rcases List.mem_cons.mp hz with rfl | hmem
          · exact absurd htz ht
          · exact ih'.1 ⟨z, hmem, htz⟩,
        fun hall => ih'.2 (fun z hz => hall z (List.mem_cons_of_mem _ hz))⟩

private lemma free_field_val {f : FreeNumbers} (hf : Rnd3aB.FreeNumbersFinNN f) :
    (f.upsilon.IsFin ∧ 0 ≤ f.upsilon.val) ∧
    (f.upsilonPerp.IsFin ∧ 0 ≤ f.upsilonPerp.val) ∧
    (f.upsilonB.IsFin ∧ 0 ≤ f.upsilonB.val) ∧
    (f.beta1.IsFin ∧ 0 ≤ f.beta1.val) ∧
    (f.beta2.IsFin ∧ 0 ≤ f.beta2.val) ∧
    (f.beta3.IsFin ∧ 0 ≤ f.beta3.val) ∧
    (f.ell.IsFin ∧ 0 ≤ f.ell.val) ∧
    (f.L.IsFin ∧ 0 ≤ f.L.val) := by
  refine ⟨hf _ (by simp), hf _ (by simp), hf _ (by simp), hf _ (by simp),
    hf _ (by simp), hf _ (by simp), hf _ (by simp), hf _ (by simp)⟩

private lemma list_sum_map_eq_filter_recip {M : ArithModel} {L : ArithLibsV5}
    (vs : List Float64Val) (hfin : ∀ v ∈ vs, v.IsFin) :
    ((vs.filter fun v => decide (truthy v)).map fun v => 1 / v.val).sum =
      (vs.map fun v => if v.val ≠ 0 then 1 / v.val else 0).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hv := hfin v (List.mem_cons_self ..)
    have hrest := ih (fun w hw => hfin w (List.mem_cons_of_mem _ hw))
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h0 : v.val ≠ 0
    · have ht : truthy v := (truthy_iff_ne_zero hv).mpr h0
      simp only [decide_eq_true ht, if_true, List.map_cons, List.sum_cons, if_pos h0, hrest]
    · have ht : ¬ truthy v := fun h => h0 ((truthy_iff_ne_zero hv).mp h)
      simp only [decide_eq_false ht, Bool.false_eq_true, if_false, if_neg h0, zero_add, hrest]

private lemma list_forall_hasLower_recip (M : ArithModel) (L : ArithLibsV5)
    (vs : List Float64Val) (hnn : ∀ v ∈ vs, v.IsFin ∧ 0 ≤ v.val)
    (hinr : ∀ v ∈ vs.filter (fun v => decide (truthy v)), (1 / FloatExpr.held v).InRange M L) :
    ∀ e ∈ (vs.filter fun v => decide (truthy v)).map (fun v => 1 / FloatExpr.held v),
      0 ≤ e.num M L := by
  intro e he
  rcases List.mem_map.mp he with ⟨v, hv, rfl⟩
  have hmem : v ∈ vs := (List.mem_filter.mp hv).1
  have ht : truthy v := of_decide_eq_true (List.mem_filter.mp hv).2
  have ⟨hfin, hval_nn⟩ := hnn v hmem
  have hv_pos : 0 < v.val := lt_of_le_of_ne hval_nn (Ne.symm ((truthy_iff_ne_zero hfin).mp ht))
  have hd_inr := hinr v hv
  have h1_val : (1 : FloatExpr).num M L = 1 := by
    change (toFloat M ((1 : ℕ) : ℝ)).val = 1
    rw [Nat.cast_one, toFloat_val_exact M RoundingBallsAux.isFloat64_one]
  have h1_nn : 0 ≤ (1 : FloatExpr).num M L := by rw [h1_val]; norm_num
  have hl := hasLower_div_rn_noted M hd_inr.1 hfin h1_nn hv_pos hd_inr.2.2
  have h1_eval : (toFloat M ((1 : ℕ) : ℝ)).val = 1 := h1_val
  change HasLower 1 ((toFloat M ((1 : ℕ) : ℝ)).val / v.val) _ at hl
  rw [h1_eval] at hl
  exact hasLower_nonneg (by positivity) hl

private lemma list_sum_hasLower_recip (M : ArithModel) (L : ArithLibsV5)
    (vs : List Float64Val) (hnn : ∀ v ∈ vs, v.IsFin ∧ 0 ≤ v.val)
    (hinr : ∀ v ∈ vs.filter (fun v => decide (truthy v)), (1 / FloatExpr.held v).InRange M L) :
    HasLower 1 ((vs.filter fun v => decide (truthy v)).map fun v => 1 / v.val).sum
      (((vs.filter fun v => decide (truthy v)).map fun v => 1 / FloatExpr.held v).map
        fun e => e.num M L).sum := by
  induction vs with
  | nil => simp [HasLower]
  | cons v vs ih =>
    have hnn_rest : ∀ w ∈ vs, w.IsFin ∧ 0 ≤ w.val := fun w hw => hnn w (List.mem_cons_of_mem _ hw)
    have hinr_rest : ∀ w ∈ vs.filter (fun w => decide (truthy w)), (1 / FloatExpr.held w).InRange M L :=
      fun w hw => hinr w (by simp only [List.filter_cons]; split_ifs <;> simp [hw])
    have hih := ih hnn_rest hinr_rest
    simp only [List.filter_cons]
    by_cases ht : truthy v
    · simp only [decide_eq_true ht, if_true, List.map_cons, List.sum_cons]
      have ⟨hfin, hval_nn⟩ := hnn v (List.mem_cons_self ..)
      have hv_pos : 0 < v.val := lt_of_le_of_ne hval_nn (Ne.symm ((truthy_iff_ne_zero hfin).mp ht))
      have hd_inr := hinr v (by simp [List.filter_cons, ht])
      have h1_val : (1 : FloatExpr).num M L = 1 := by
        change (toFloat M ((1 : ℕ) : ℝ)).val = 1
        rw [Nat.cast_one, toFloat_val_exact M RoundingBallsAux.isFloat64_one]
      have h1_nn : 0 ≤ (1 : FloatExpr).num M L := by rw [h1_val]; norm_num
      have h1 := hasLower_div_rn_noted M hd_inr.1 hfin h1_nn hv_pos hd_inr.2.2
      have h1_eval : (toFloat M ((1 : ℕ) : ℝ)).val = 1 := h1_val
      change HasLower 1 ((toFloat M ((1 : ℕ) : ℝ)).val / v.val) _ at h1
      rw [h1_eval] at h1
      have h1' : HasLower 1 (1 / v.val) ((1 / FloatExpr.held v).num M L) := h1
      have hrest_nn : 0 ≤ ((vs.filter fun v => decide (truthy v)).map fun v => 1 / v.val).sum :=
        List.sum_nonneg (by
          intro r hr; rcases List.mem_map.mp hr with ⟨w, hw, rfl⟩
          exact div_nonneg zero_le_one (hnn_rest w (List.mem_filter.mp hw).1).2)
      simpa using hasLower_add (div_nonneg zero_le_one hv_pos.le) hrest_nn h1' hih
    · simp only [decide_eq_false ht, Bool.false_eq_true, if_false]
      exact hih

private lemma pySum_inRange_elems {M : ArithModel} {L : ArithLibsV5} {cs : Bool}
    {xs : List FloatExpr} (hinr : (pySum cs xs).InRange M L) :
    ∀ x ∈ xs, x.InRange M L := by
  intro x hx
  cases cs with
  | false =>
    have haux : ∀ (ys : List FloatExpr) (s : FloatExpr),
        (ys.foldl (fun a y => a + y) s).InRange M L → ∀ y ∈ ys, y.InRange M L := by
      intro ys
      induction ys with
      | nil => intro _ _ _ h; cases h
      | cons z zs ih =>
        intro s h y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · have hstep : ∀ (ws : List FloatExpr) (a : FloatExpr),
              (ws.foldl (fun a y => a + y) a).InRange M L → a.InRange M L := by
            intro ws
            induction ws with
            | nil => intro a ha; exact ha
            | cons w ws ihw => intro a ha; exact (ihw (a + w) ha).1
          exact (hstep zs (s + y) h).2.1
        · exact ih (s + z) h y hmem
    exact haux xs 0 hinr x hx
  | true =>
    have hfin_s : (xs.foldl sumStep (0, 0)).1.InRange M L := by
      have hbranch := hinr.2
      split_ifs at hbranch with ht
      · exact hbranch.1
      · exact hbranch
    have haux : ∀ (ys : List FloatExpr) (st : FloatExpr × FloatExpr),
        (ys.foldl sumStep st).1.InRange M L → ∀ y ∈ ys, y.InRange M L := by
      intro ys
      induction ys with
      | nil => intro _ _ _ h; cases h
      | cons z zs ih =>
        intro st h y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact (sumStep_fold_inRange_fst zs (sumStep st y) h).2.1
        · exact ih (sumStep st z) h y hmem
    exact haux xs (0, 0) hfin_s x hx

private lemma offAdded_step (M : ArithModel) (L : ArithLibsV5) (cs : Bool)
    (base exactBase : ℝ) (baseExpr : FloatExpr) (xs : List FloatExpr) (ys : List ℝ)
    (K : ℕ) (hK : K ≤ 10) (hlen : xs.length < 1000)
    (hb_nn : 0 ≤ exactBase) (hb_ge : exactBase ≤ baseExpr.num M L) (hb_eq : base = baseExpr.num M L)
    (hxy : List.Forall₂ (fun x y => 0 ≤ y ∧ HasLower K y (x.num M L)) xs ys)
    (hinr : ((baseExpr + pySum cs xs) * UP).InRange M L) :
    exactBase + ys.sum ≤ ((baseExpr + pySum cs xs) * UP).num M L := by
  have hsum_inr : (pySum cs xs).InRange M L := hinr.1.2.1
  have hadd_inr : (baseExpr + pySum cs xs).InRange M L := hinr.1
  have hsum_aux : ∀ {xs' : List FloatExpr} {ys' : List ℝ},
      List.Forall₂ (fun x y => 0 ≤ y ∧ HasLower K y (x.num M L)) xs' ys' →
      (∀ x ∈ xs', 0 ≤ x.num M L) ∧ 0 ≤ ys'.sum ∧
        HasLower K ys'.sum (xs'.map fun x => x.num M L).sum := by
    intro xs' ys' h
    induction h with
    | nil =>
      refine ⟨?_, by simp, by simp [HasLower]⟩
      intro _ hm; exact nomatch hm
    | cons hxy' _ ih =>
      refine ⟨?_, add_nonneg hxy'.1 ih.2.1, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hasLower_nonneg hxy'.1 hxy'.2
        · exact ih.1 x hmem
      · simp only [List.map_cons, List.sum_cons]
        simpa [Nat.max_self] using hasLower_add hxy'.1 ih.2.1 hxy'.2 ih.2.2
  have ⟨hxs_nn, hys_nn, hsum_terms⟩ := hsum_aux hxy
  have hpy := pySum_hasLower M L cs xs (by omega) hxs_nn hsum_inr
  have hpy' : HasLower (K + max xs.length 3) ys.sum ((pySum cs xs).num M L) :=
    hasLower_trans hsum_terms hpy
  have hb_nn' : 0 ≤ baseExpr.num M L := le_trans hb_nn hb_ge
  have hadd_step : HasLower (K + max xs.length 3) (baseExpr.num M L + ys.sum)
      (baseExpr.num M L + (pySum cs xs).num M L) := by
    simpa [Nat.max_eq_right (Nat.zero_le _)] using
      hasLower_add hb_nn' hys_nn (hasLower_zero _) hpy'
  have hadd_rn := hasLower_add_rn M hb_nn' (hasLower_nonneg hys_nn hpy') hadd_inr.2.2
  have htot := hasLower_trans hadd_step hadd_rn
  have hge := hasLower_mul_UP_ge M L (add_nonneg hb_nn' hys_nn) (by omega) htot hinr
  linarith

end NSOrbit.Rnd217Main

namespace NSOrbit

theorem rnd_217 : RND_217 := by
  refine ⟨Rnd217Main.rnd217_a, ?_⟩
  intro M L cs epsA upsFreq beta upsR box x f low n nu w off
    hO hx hnp hf hfnn heps_fin heps_nn hupf_fin hupf_nn
    hbeta_fin hbeta_pos hupsR_fin hupsR_pos hoff hoff_len hH
    mc oa hoa_xOm hoa_xS hoa_xV hoa_ups
  have hHa := Rnd217Main.rnd217_a M L (some n) x hO hx hH
  have hHe_nn := Rnd217Main.longHExact_nonneg M (some n) x hx
  set He := Rnd3aB.longHExact (some n) x
  set H := longHarmonicTerms (some n) x
  set k9 : ℝ := 3 / Real.sqrt 8
  have hk9_nn : 0 ≤ k9 := by positivity
  have h_k9 := Rnd217Main.kappa9_props M L hO
  have h_eS := Rnd217Main.val_nonneg_of_admissible (hx.1 x.eS (by simp))
  have h_eG := Rnd217Main.val_nonneg_of_admissible (hx.1 x.eG (by simp))
  have hff := Rnd217Main.free_field_val hfnn
  have h_ups := hff.1
  have h_upsP := hff.2.1
  have h_upsB := hff.2.2.1
  have h_b1 := hff.2.2.2.1
  have h_b2 := hff.2.2.2.2.1
  have h_b3 := hff.2.2.2.2.2.1
  have h_ell := hff.2.2.2.2.2.2.1
  have h_L := hff.2.2.2.2.2.2.2
  have h_ell_pos : 0 < f.ell.val := Rnd217Main.val_of_flt_zero h_ell.1 hf.positive.2.2.2.1
  have h_L_pos : 0 < f.L.val := Rnd217Main.val_of_flt_zero h_L.1 hf.positive.2.2.2.2
  have h_upsP_zero : f.upsilonPerp.val = 0 := by
    by_contra hne
    have hflt : flt float64Zero f.upsilonPerp := by
      cases hu : f.upsilonPerp with
      | finite v hv =>
        simp only [hu, Float64Val.val] at h_upsP hne
        exact lt_of_le_of_ne h_upsP.2 (Ne.symm hne)
      | _ => simp [hu, Float64Val.IsFin] at h_upsP
    rcases hf.upsilonPerp.mp hflt with hw | ho
    · rw [hnp.2.2.1] at hw; exact hw rfl
    · rw [hnp.2.2.2.1] at ho; exact ho rfl

  have hmc_xOm_inr : mc.xOm.InRange M L := by
    by_cases he : off = []
    · simpa [oa, offAdded, he] using hoa_xOm
    · simp only [oa, offAdded, if_neg he] at hoa_xOm; exact hoa_xOm.1.1
  have hmc_xS_inr : mc.xS.InRange M L := by
    by_cases he : off = []
    · simpa [oa, offAdded, he] using hoa_xS
    · simp only [oa, offAdded, if_neg he] at hoa_xS; exact hoa_xS.1.1
  have hmc_xV_inr : mc.xV.InRange M L := by
    by_cases he : off = []
    · simpa [oa, offAdded, he] using hoa_xV
    · simp only [oa, offAdded, if_neg he] at hoa_xV; exact hoa_xV.1.1
  have hmc_ups_inr : mc.ups.InRange M L := by
    by_cases he : off = []
    · simpa [oa, offAdded, he] using hoa_ups
    · simp only [oa, offAdded, if_neg he] at hoa_ups; exact hoa_ups.1.1
  have hH_zero_of_not_any : (∀ c ∈ [H.h0, H.h1, H.h2, H.h3, H.h4], ¬ truthy (c.eval M L)) →
      He.1 = 0 ∧ He.2.1 = 0 ∧ He.2.2.1 = 0 ∧ He.2.2.2.1 = 0 ∧ He.2.2.2.2 = 0 := by
    intro hall
    have h0 : H.h0.num M L = 0 := by
      by_contra hne
      exact hall H.h0 (by simp) ((Rnd217Main.truthy_iff_ne_zero (Rnd217Main.eval_isFin_of_inRange hH.1)).mpr hne)
    have h1 : H.h1.num M L = 0 := by
      by_contra hne
      exact hall H.h1 (by simp) ((Rnd217Main.truthy_iff_ne_zero (Rnd217Main.eval_isFin_of_inRange hH.2.1)).mpr hne)
    have h2 : H.h2.num M L = 0 := by
      by_contra hne
      exact hall H.h2 (by simp) ((Rnd217Main.truthy_iff_ne_zero (Rnd217Main.eval_isFin_of_inRange hH.2.2.1)).mpr hne)
    have h3 : H.h3.num M L = 0 := by
      by_contra hne
      exact hall H.h3 (by simp) ((Rnd217Main.truthy_iff_ne_zero (Rnd217Main.eval_isFin_of_inRange hH.2.2.2.1)).mpr hne)
    have h4 : H.h4.num M L = 0 := by
      by_contra hne
      exact hall H.h4 (by simp) ((Rnd217Main.truthy_iff_ne_zero (Rnd217Main.eval_isFin_of_inRange hH.2.2.2.2)).mpr hne)
    exact ⟨le_antisymm (h0 ▸ hHa.1) hHe_nn.1,
      le_antisymm (h1 ▸ hHa.2.1) hHe_nn.2.1,
      le_antisymm (h2 ▸ hHa.2.2.1) hHe_nn.2.2.1,
      le_antisymm (h3 ▸ hHa.2.2.2.1) hHe_nn.2.2.2.1,
      le_antisymm (h4 ▸ hHa.2.2.2.2) hHe_nn.2.2.2.2⟩

  have hmc_xOm_ge : 2 * x.eS.val + 2 * He.1 ≤ mc.xOm.num M L := by
    set xOm0 := upward (2 * FloatExpr.held x.eS + FloatExpr.held f.beta1 * FloatExpr.held x.pS)
    have hxOm0_ge : ∀ (hinr0 : xOm0.InRange M L), 2 * x.eS.val ≤ xOm0.num M L := by
      intro hinr0
      have hadd_inr := hinr0.1.1
      have hm1_inr := hadd_inr.1
      have hm2_inr := hadd_inr.2.1
      have h2_val : (2 : FloatExpr).num M L = 2 := by
        change (toFloat M ((2 : ℕ) : ℝ)).val = 2
        rw [Nat.cast_two, Rnd217Main.toFloat_val_exact M Rnd217Main.isFloat64_two]
      have h2_nn : 0 ≤ (2 : FloatExpr).num M L := by rw [h2_val]; norm_num
      have hm1 : Rnd217Main.HasLower 1 (2 * x.eS.val) ((2 * FloatExpr.held x.eS).num M L) := by
        have h := Rnd217Main.hasLower_mul_rn_noted M h2_nn h_eS.2 hm1_inr.2.2
        have h2_eval : (toFloat M ((2 : ℕ) : ℝ)).val = 2 := h2_val
        change Rnd217Main.HasLower 1 ((toFloat M ((2 : ℕ) : ℝ)).val * x.eS.val) _ at h
        rwa [h2_eval] at h
      have hm2_zero : (FloatExpr.held f.beta1 * FloatExpr.held x.pS).num M L = 0 := by
        have hp_val : x.pS.val = 0 := by rw [hnp.1]; rfl
        rw [show (FloatExpr.held f.beta1 * FloatExpr.held x.pS).num M L =
            M.rn (f.beta1.val * x.pS.val) from Rnd217Main.mul_rn_val M hm2_inr.2.2.1,
          hp_val, mul_zero, Rnd217Main.rn_zero M]
      have h2eS_nn : 0 ≤ 2 * x.eS.val := mul_nonneg (by norm_num) h_eS.2
      have hm2_nn : 0 ≤ ((FloatExpr.held f.beta1 * FloatExpr.held x.pS).eval M L).val := by
        change 0 ≤ (FloatExpr.held f.beta1 * FloatExpr.held x.pS).num M L
        rw [hm2_zero]
      have hadd_step : Rnd217Main.HasLower 1 (2 * x.eS.val)
          ((2 * FloatExpr.held x.eS).num M L + (FloatExpr.held f.beta1 * FloatExpr.held x.pS).num M L) := by
        rw [hm2_zero, add_zero]; exact hm1
      have hadd := Rnd217Main.hasLower_trans hadd_step
        (Rnd217Main.hasLower_add_rn M (Rnd217Main.hasLower_nonneg h2eS_nn hm1) hm2_nn hadd_inr.2.2)
      exact Rnd217Main.upward_ge_of_hasLower M L h2eS_nn (by omega) hadd hinr0
    rcases Rnd217Main.ifAny_eval_cases M L [H.h0, H.h1, H.h2, H.h3, H.h4]
      (upward (xOm0 + 2 * H.h0)) xOm0 with ⟨heq, hany⟩ | ⟨heq, hall⟩
    · have hbr_inr := (Rnd217Main.ifAny_inRange_cases M L _ _ _ hmc_xOm_inr).1 hany
      have h0_ge := hxOm0_ge hbr_inr.1.1.1
      have h2eS_nn : 0 ≤ 2 * x.eS.val := mul_nonneg (by norm_num) h_eS.2
      have hH0_nn : 0 ≤ H.h0.num M L := le_trans hHe_nn.1 hHa.1
      have h2_val : (2 : FloatExpr).num M L = 2 := by
        change (toFloat M ((2 : ℕ) : ℝ)).val = 2
        rw [Nat.cast_two, Rnd217Main.toFloat_val_exact M Rnd217Main.isFloat64_two]
      have h2_nn : 0 ≤ (2 : FloatExpr).num M L := by rw [h2_val]; norm_num
      have hm : Rnd217Main.HasLower 1 (2 * H.h0.num M L) ((2 * H.h0).num M L) := by
        have h := Rnd217Main.hasLower_mul_rn_noted M h2_nn hH0_nn hbr_inr.1.1.2.1.2.2
        have h2_eval : (toFloat M ((2 : ℕ) : ℝ)).val = 2 := h2_val
        change Rnd217Main.HasLower 1 ((toFloat M ((2 : ℕ) : ℝ)).val * H.h0.num M L) _ at h
        rwa [h2_eval] at h
      have h2H0_nn : 0 ≤ 2 * H.h0.num M L := mul_nonneg (by norm_num) hH0_nn
      have hs := Rnd217Main.hasLower_trans
        (Rnd217Main.hasLower_add (le_trans h2eS_nn h0_ge) h2H0_nn (Rnd217Main.hasLower_zero _) hm)
        (Rnd217Main.hasLower_add_rn M (le_trans h2eS_nn h0_ge) (Rnd217Main.hasLower_nonneg h2H0_nn hm) hbr_inr.1.1.2.2)
      have hge := Rnd217Main.upward_ge_of_hasLower M L (add_nonneg (le_trans h2eS_nn h0_ge) h2H0_nn) (by omega) hs hbr_inr
      change 2 * x.eS.val + 2 * He.1 ≤ (mc.xOm.eval M L).val
      change (mc.xOm.eval M L) = _ at heq
      rw [heq]; change _ ≤ (upward (xOm0 + 2 * H.h0)).num M L; linarith [h0_ge, hHa.1, hge]
    · have hbr_inr := (Rnd217Main.ifAny_inRange_cases M L _ _ _ hmc_xOm_inr).2 hall
      have h0_ge := hxOm0_ge hbr_inr
      have hHz := hH_zero_of_not_any hall
      change 2 * x.eS.val + 2 * He.1 ≤ (mc.xOm.eval M L).val
      change (mc.xOm.eval M L) = _ at heq
      rw [heq]; change _ ≤ xOm0.num M L; linarith

  have hmc_xS_ge : (k9 * x.eG.val + He.2.1) * (f.L.val + f.ell.val) ≤ mc.xS.num M L := by
    set g := kappa9 * FloatExpr.held x.eG
    set L_e := FloatExpr.held f.L
    set ell_e := FloatExpr.held f.ell
    set xS0 := upward (g * (L_e + ell_e) + kappa9 * FloatExpr.held x.pG * FloatExpr.held f.beta3)
    have hxS0_ge : ∀ (hinr0 : xS0.InRange M L), k9 * x.eG.val * (f.L.val + f.ell.val) ≤ xS0.num M L := by
      intro hinr0
      have hadd_inr := hinr0.1.1
      have hm_inr := hadd_inr.1
      have hg_inr := hm_inr.1
      have hLe_inr := hm_inr.2.1
      have hp_inr := hadd_inr.2.1
      have hk9_nn : 0 ≤ kappa9.num M L := le_trans hk9_nn h_k9.2
      have hg : Rnd217Main.HasLower 1 (kappa9.num M L * x.eG.val) (g.num M L) :=
        Rnd217Main.hasLower_mul_rn_noted M hk9_nn h_eG.2 hg_inr.2.2
      have hLe : Rnd217Main.HasLower 1 (f.L.val + f.ell.val) ((L_e + ell_e).num M L) :=
        Rnd217Main.hasLower_add_rn M h_L.2 h_ell.2 hLe_inr.2.2
      have hk9eG_nn : 0 ≤ kappa9.num M L * x.eG.val := mul_nonneg hk9_nn h_eG.2
      have hLell_nn : 0 ≤ f.L.val + f.ell.val := add_nonneg h_L.2 h_ell.2
      have hm : Rnd217Main.HasLower 3 (kappa9.num M L * x.eG.val * (f.L.val + f.ell.val))
          ((g * (L_e + ell_e)).num M L) := by
        have hmul := Rnd217Main.hasLower_mul_rn_noted M (Rnd217Main.hasLower_nonneg hk9eG_nn hg)
          (Rnd217Main.hasLower_nonneg hLell_nn hLe) hm_inr.2.2
        exact Rnd217Main.hasLower_trans (Rnd217Main.hasLower_mul hk9eG_nn hLell_nn hg hLe) hmul
      have hp_zero : (kappa9 * FloatExpr.held x.pG * FloatExpr.held f.beta3).num M L = 0 := by
        have hp_val : x.pG.val = 0 := by rw [hnp.2.1]; rfl
        have h1_z : (kappa9 * FloatExpr.held x.pG).num M L = 0 := by
          rw [show (kappa9 * FloatExpr.held x.pG).num M L =
              M.rn (kappa9.num M L * x.pG.val) from Rnd217Main.mul_rn_val M hp_inr.1.2.2.1,
            hp_val, mul_zero, Rnd217Main.rn_zero M]
        rw [show (kappa9 * FloatExpr.held x.pG * FloatExpr.held f.beta3).num M L =
            M.rn ((kappa9 * FloatExpr.held x.pG).num M L * f.beta3.val) from Rnd217Main.mul_rn_val M hp_inr.2.2.1,
          h1_z, zero_mul, Rnd217Main.rn_zero M]
      have hp_nn : 0 ≤ ((kappa9 * FloatExpr.held x.pG * FloatExpr.held f.beta3).eval M L).val := by
        change 0 ≤ (kappa9 * FloatExpr.held x.pG * FloatExpr.held f.beta3).num M L; rw [hp_zero]
      have hm_nn : 0 ≤ kappa9.num M L * x.eG.val * (f.L.val + f.ell.val) :=
        mul_nonneg hk9eG_nn hLell_nn
      have hadd_step : Rnd217Main.HasLower 3 (kappa9.num M L * x.eG.val * (f.L.val + f.ell.val))
          ((g * (L_e + ell_e)).num M L + (kappa9 * FloatExpr.held x.pG * FloatExpr.held f.beta3).num M L) := by
        rw [hp_zero, add_zero]; exact hm
      have hadd := Rnd217Main.hasLower_trans hadd_step
        (Rnd217Main.hasLower_add_rn M (Rnd217Main.hasLower_nonneg hm_nn hm) hp_nn hadd_inr.2.2)
      have hge := Rnd217Main.upward_ge_of_hasLower M L hm_nn (by omega) hadd hinr0
      have hmono : k9 * x.eG.val * (f.L.val + f.ell.val) ≤ kappa9.num M L * x.eG.val * (f.L.val + f.ell.val) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_right h_k9.2 h_eG.2
      exact le_trans hmono hge
    rcases Rnd217Main.ifAny_eval_cases M L [H.h0, H.h1, H.h2, H.h3, H.h4]
      (upward (xS0 + H.h1 * (L_e + ell_e))) xS0 with ⟨heq, hany⟩ | ⟨heq, hall⟩
    · have hbr_inr := (Rnd217Main.ifAny_inRange_cases M L _ _ _ hmc_xS_inr).1 hany
      have h0_ge := hxS0_ge hbr_inr.1.1.1
      have hrm_inr := hbr_inr.1.1.2.1
      have hLe : Rnd217Main.HasLower 1 (f.L.val + f.ell.val) ((L_e + ell_e).num M L) :=
        Rnd217Main.hasLower_add_rn M h_L.2 h_ell.2 hrm_inr.2.1.2.2
      have hH1_nn : 0 ≤ H.h1.num M L := le_trans hHe_nn.2.1 hHa.2.1
      have hLell_nn : 0 ≤ f.L.val + f.ell.val := add_nonneg h_L.2 h_ell.2
      have hbase_nn : 0 ≤ xS0.num M L := le_trans (mul_nonneg (mul_nonneg hk9_nn h_eG.2) hLell_nn) h0_ge
      have hm : Rnd217Main.HasLower 2 (H.h1.num M L * (f.L.val + f.ell.val))
          ((H.h1 * (L_e + ell_e)).num M L) := by
        have hmul := Rnd217Main.hasLower_mul_rn_noted M hH1_nn
          (Rnd217Main.hasLower_nonneg hLell_nn hLe) hrm_inr.2.2
        exact Rnd217Main.hasLower_trans (Rnd217Main.hasLower_mul hH1_nn hLell_nn
          (Rnd217Main.hasLower_zero _) hLe) hmul
      have hprod_nn : 0 ≤ H.h1.num M L * (f.L.val + f.ell.val) := mul_nonneg hH1_nn hLell_nn
      have hs := Rnd217Main.hasLower_trans
        (Rnd217Main.hasLower_add hbase_nn hprod_nn (Rnd217Main.hasLower_zero _) hm)
        (Rnd217Main.hasLower_add_rn M hbase_nn (Rnd217Main.hasLower_nonneg hprod_nn hm) hbr_inr.1.1.2.2)
      have hge := Rnd217Main.upward_ge_of_hasLower M L (add_nonneg hbase_nn hprod_nn) (by omega) hs hbr_inr
      change _ ≤ (mc.xS.eval M L).val
      change (mc.xS.eval M L) = _ at heq
      rw [heq]; change _ ≤ (upward (xS0 + H.h1 * (L_e + ell_e))).num M L
      have hH1_mono : He.2.1 * (f.L.val + f.ell.val) ≤ H.h1.num M L * (f.L.val + f.ell.val) :=
        mul_le_mul_of_nonneg_right hHa.2.1 hLell_nn
      linarith [h0_ge, hH1_mono, hge]
    · have hbr_inr := (Rnd217Main.ifAny_inRange_cases M L _ _ _ hmc_xS_inr).2 hall
      have h0_ge := hxS0_ge hbr_inr
      have hHz := hH_zero_of_not_any hall
      change _ ≤ (mc.xS.eval M L).val
      change (mc.xS.eval M L) = _ at heq
      rw [heq]; change _ ≤ xS0.num M L; rw [hHz.2.1, add_zero]; exact h0_ge

  have hmc_xV_ge : 2 * (k9 * x.eG.val + He.2.1) / f.L.val ≤ mc.xV.num M L := by
    set g := kappa9 * FloatExpr.held x.eG
    set L_e := FloatExpr.held f.L
    set xV0 := upward (2 * g / L_e + kappa9 * FloatExpr.held x.pG * FloatExpr.held f.beta2)
    have hxV0_ge : ∀ (hinr0 : xV0.InRange M L), 2 * (k9 * x.eG.val) / f.L.val ≤ xV0.num M L := by
      intro hinr0
      have hadd_inr := hinr0.1.1
      have hd_inr := hadd_inr.1
      have h2g_inr := hd_inr.1
      have hg_inr := h2g_inr.2.1
      have hp_inr := hadd_inr.2.1
      have hk9_nn : 0 ≤ kappa9.num M L := le_trans hk9_nn h_k9.2
      have hg : Rnd217Main.HasLower 1 (kappa9.num M L * x.eG.val) (g.num M L) :=
        Rnd217Main.hasLower_mul_rn_noted M hk9_nn h_eG.2 hg_inr.2.2
      have h2_val : (2 : FloatExpr).num M L = 2 := by
        change (toFloat M ((2 : ℕ) : ℝ)).val = 2
        rw [Nat.cast_two, Rnd217Main.toFloat_val_exact M Rnd217Main.isFloat64_two]
      have h2_nn : 0 ≤ (2 : FloatExpr).num M L := by rw [h2_val]; norm_num
      have hk9eG_nn : 0 ≤ kappa9.num M L * x.eG.val := mul_nonneg hk9_nn h_eG.2
      have h2k9eG_nn : 0 ≤ 2 * (kappa9.num M L * x.eG.val) := mul_nonneg (by norm_num) hk9eG_nn
      have h2g : Rnd217Main.HasLower 2 (2 * (kappa9.num M L * x.eG.val)) ((2 * g).num M L) := by
        have hmul := Rnd217Main.hasLower_mul_rn_noted M h2_nn
          (Rnd217Main.hasLower_nonneg hk9eG_nn hg) h2g_inr.2.2
        have hs := Rnd217Main.hasLower_mul (by norm_num) hk9eG_nn (Rnd217Main.hasLower_zero 2) hg
        have hs' : Rnd217Main.HasLower 1 (2 * (kappa9.num M L * x.eG.val)) ((2 : FloatExpr).num M L * g.num M L) := by
          rw [h2_val]; simpa using hs
        exact Rnd217Main.hasLower_trans hs' hmul
      have hd : Rnd217Main.HasLower 3 (2 * (kappa9.num M L * x.eG.val) / f.L.val) ((2 * g / L_e).num M L) := by
        have hdiv := Rnd217Main.hasLower_div_rn_noted M (Rnd217Main.eval_isFin_of_inRange h2g_inr) h_L.1
          (Rnd217Main.hasLower_nonneg h2k9eG_nn h2g) h_L_pos hd_inr.2.2
        exact Rnd217Main.hasLower_trans (Rnd217Main.hasLower_div_right_exact h_L_pos h2g) hdiv
      have hp_zero : (kappa9 * FloatExpr.held x.pG * FloatExpr.held f.beta2).num M L = 0 := by
        have hp_val : x.pG.val = 0 := by rw [hnp.2.1]; rfl
        have h1_z : (kappa9 * FloatExpr.held x.pG).num M L = 0 := by
          rw [show (kappa9 * FloatExpr.held x.pG).num M L =
              M.rn (kappa9.num M L * x.pG.val) from Rnd217Main.mul_rn_val M hp_inr.1.2.2.1,
            hp_val, mul_zero, Rnd217Main.rn_zero M]
        rw [show (kappa9 * FloatExpr.held x.pG * FloatExpr.held f.beta2).num M L =
            M.rn ((kappa9 * FloatExpr.held x.pG).num M L * f.beta2.val) from Rnd217Main.mul_rn_val M hp_inr.2.2.1,
          h1_z, zero_mul, Rnd217Main.rn_zero M]
      have hp_nn : 0 ≤ ((kappa9 * FloatExpr.held x.pG * FloatExpr.held f.beta2).eval M L).val := by
        change 0 ≤ (kappa9 * FloatExpr.held x.pG * FloatExpr.held f.beta2).num M L; rw [hp_zero]
      have hdiv_nn : 0 ≤ 2 * (kappa9.num M L * x.eG.val) / f.L.val :=
        div_nonneg h2k9eG_nn h_L_pos.le
      have hadd_step : Rnd217Main.HasLower 3 (2 * (kappa9.num M L * x.eG.val) / f.L.val)
          ((2 * g / L_e).num M L + (kappa9 * FloatExpr.held x.pG * FloatExpr.held f.beta2).num M L) := by
        rw [hp_zero, add_zero]; exact hd
      have hadd := Rnd217Main.hasLower_trans hadd_step
        (Rnd217Main.hasLower_add_rn M (Rnd217Main.hasLower_nonneg hdiv_nn hd) hp_nn hadd_inr.2.2)
      have hge := Rnd217Main.upward_ge_of_hasLower M L hdiv_nn (by omega) hadd hinr0
      have hmono : 2 * (k9 * x.eG.val) / f.L.val ≤ 2 * (kappa9.num M L * x.eG.val) / f.L.val := by
        apply div_le_div_of_nonneg_right _ h_L_pos.le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_k9.2 h_eG.2) (by norm_num)
      exact le_trans hmono hge
    rcases Rnd217Main.ifAny_eval_cases M L [H.h0, H.h1, H.h2, H.h3, H.h4]
      (upward (xV0 + 2 * H.h1 / L_e)) xV0 with ⟨heq, hany⟩ | ⟨heq, hall⟩
    · have hbr_inr := (Rnd217Main.ifAny_inRange_cases M L _ _ _ hmc_xV_inr).1 hany
      have h0_ge := hxV0_ge hbr_inr.1.1.1
      have hrd_inr := hbr_inr.1.1.2.1
      have h2_val : (2 : FloatExpr).num M L = 2 := by
        change (toFloat M ((2 : ℕ) : ℝ)).val = 2
        rw [Nat.cast_two, Rnd217Main.toFloat_val_exact M Rnd217Main.isFloat64_two]
      have h2_nn : 0 ≤ (2 : FloatExpr).num M L := by rw [h2_val]; norm_num
      have hH1_nn : 0 ≤ H.h1.num M L := le_trans hHe_nn.2.1 hHa.2.1
      have hbase_nn : 0 ≤ xV0.num M L := le_trans (div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hk9_nn h_eG.2)) h_L_pos.le) h0_ge
      have hm : Rnd217Main.HasLower 1 (2 * H.h1.num M L) ((2 * H.h1).num M L) := by
        have h := Rnd217Main.hasLower_mul_rn_noted M h2_nn hH1_nn hrd_inr.1.2.2
        have h2_eval : (toFloat M ((2 : ℕ) : ℝ)).val = 2 := h2_val
        change Rnd217Main.HasLower 1 ((toFloat M ((2 : ℕ) : ℝ)).val * H.h1.num M L) _ at h
        rwa [h2_eval] at h
      have h2H1_nn : 0 ≤ 2 * H.h1.num M L := mul_nonneg (by norm_num) hH1_nn
      have hdiv_nn : 0 ≤ 2 * H.h1.num M L / f.L.val := div_nonneg h2H1_nn h_L_pos.le
      have hd : Rnd217Main.HasLower 2 (2 * H.h1.num M L / f.L.val) ((2 * H.h1 / L_e).num M L) := by
        have hdiv := Rnd217Main.hasLower_div_rn_noted M (Rnd217Main.eval_isFin_of_inRange hrd_inr.1) h_L.1
          (Rnd217Main.hasLower_nonneg h2H1_nn hm) h_L_pos hrd_inr.2.2
        exact Rnd217Main.hasLower_trans (Rnd217Main.hasLower_div_right_exact h_L_pos hm) hdiv
      have hs := Rnd217Main.hasLower_trans
        (Rnd217Main.hasLower_add hbase_nn hdiv_nn (Rnd217Main.hasLower_zero _) hd)
        (Rnd217Main.hasLower_add_rn M hbase_nn (Rnd217Main.hasLower_nonneg hdiv_nn hd) hbr_inr.1.1.2.2)
      have hge := Rnd217Main.upward_ge_of_hasLower M L (add_nonneg hbase_nn hdiv_nn) (by omega) hs hbr_inr
      change _ ≤ (mc.xV.eval M L).val
      change (mc.xV.eval M L) = _ at heq
      rw [heq]; change _ ≤ (upward (xV0 + 2 * H.h1 / L_e)).num M L
      have hadd_div : 2 * (k9 * x.eG.val + He.2.1) / f.L.val =
          2 * (k9 * x.eG.val) / f.L.val + 2 * He.2.1 / f.L.val := by ring
      rw [hadd_div]
      have hmono : 2 * He.2.1 / f.L.val ≤ 2 * H.h1.num M L / f.L.val :=
        div_le_div_of_nonneg_right (by linarith [hHa.2.1]) h_L_pos.le
      linarith [h0_ge, hmono, hge]
    · have hbr_inr := (Rnd217Main.ifAny_inRange_cases M L _ _ _ hmc_xV_inr).2 hall
      have h0_ge := hxV0_ge hbr_inr
      have hHz := hH_zero_of_not_any hall
      change _ ≤ (mc.xV.eval M L).val
      change (mc.xV.eval M L) = _ at heq
      rw [heq]; change _ ≤ xV0.num M L; rw [hHz.2.1, add_zero]; exact h0_ge

  set upsB : Float64Val := if low then f.upsilonB else float64Zero
  set U0 : ℝ := (if f.upsilon.val ≠ 0 then 1 / f.upsilon.val else 0) +
    (if upsFreq.val ≠ 0 then 1 / upsFreq.val else 0) +
    (if low ∧ f.upsilonB.val ≠ 0 then 1 / f.upsilonB.val else 0)
  have hU0_nn : 0 ≤ U0 := by
    dsimp only [U0]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · split_ifs; exact div_nonneg zero_le_one h_ups.2; exact le_rfl
    · split_ifs; exact div_nonneg zero_le_one hupf_nn; exact le_rfl
    · split_ifs; exact div_nonneg zero_le_one h_upsB.2; exact le_rfl
  have hmc_ups_ge : U0 + He.2.2.2.2 ≤ mc.ups.num M L := by
    set vs := [f.upsilon, f.upsilonPerp, upsFreq, upsB]
    set xs := (vs.filter fun v => decide (truthy v)).map fun v => 1 / FloatExpr.held v
    set ups0 := upward (pySum cs xs)
    have hvs_nn : ∀ v ∈ vs, v.IsFin ∧ 0 ≤ v.val := by
      intro v hv
      simp only [vs, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact h_ups
      · exact h_upsP
      · exact ⟨hupf_fin, hupf_nn⟩
      · dsimp only [upsB]; split_ifs
        · exact h_upsB
        · exact ⟨trivial, le_rfl⟩
    have hxs_len : xs.length ≤ 4 := by
      calc xs.length = (vs.filter fun v => decide (truthy v)).length := by simp [xs]
        _ ≤ vs.length := List.length_filter_le _ _
        _ = 4 := by simp [vs]
    have hU0_eq : ((vs.filter fun v => decide (truthy v)).map fun v => 1 / v.val).sum = U0 := by
      rw [Rnd217Main.list_sum_map_eq_filter_recip (M := M) (L := L) vs (fun v hv => (hvs_nn v hv).1)]
      simp only [vs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h_upsP_zero,
        ne_eq, not_true_eq_false, if_false, zero_add]
      have hupsB_if : (if upsB.val ≠ 0 then 1 / upsB.val else 0) =
          (if low ∧ f.upsilonB.val ≠ 0 then 1 / f.upsilonB.val else 0) := by
        dsimp only [upsB]
        by_cases hl : low
        · simp [hl]
        · simp [hl, float64Zero, Float64Val.val]
      rw [hupsB_if]; dsimp only [U0]; ring
    have hups0_ge : ∀ (hinr0 : ups0.InRange M L), U0 ≤ ups0.num M L := by
      intro hinr0
      have hpy_inr : (pySum cs xs).InRange M L := hinr0.1.1
      have helem_inr : ∀ v ∈ vs.filter (fun v => decide (truthy v)), (1 / FloatExpr.held v).InRange M L := by
        intro v hv
        exact Rnd217Main.pySum_inRange_elems hpy_inr _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
      have hxs_nn := Rnd217Main.list_forall_hasLower_recip M L vs hvs_nn helem_inr
      have hsum_l := Rnd217Main.list_sum_hasLower_recip M L vs hvs_nn helem_inr
      rw [hU0_eq] at hsum_l
      have hpy_l := Rnd217Main.pySum_hasLower M L cs xs (by omega) hxs_nn hpy_inr
      have htot : Rnd217Main.HasLower (1 + max xs.length 3) U0 ((pySum cs xs).num M L) :=
        Rnd217Main.hasLower_trans hsum_l (by simpa [xs, List.map_map] using hpy_l)
      exact Rnd217Main.upward_ge_of_hasLower M L hU0_nn (by omega) htot hinr0
    rcases Rnd217Main.ifAny_eval_cases M L [H.h0, H.h1, H.h2, H.h3, H.h4]
      (upward (ups0 + H.h4)) ups0 with ⟨heq, hany⟩ | ⟨heq, hall⟩
    · have hbr_inr := (Rnd217Main.ifAny_inRange_cases M L _ _ _ hmc_ups_inr).1 hany
      have h0_ge := hups0_ge hbr_inr.1.1.1
      have hH4_nn : 0 ≤ H.h4.num M L := le_trans hHe_nn.2.2.2.2 hHa.2.2.2.2
      have hbase_nn : 0 ≤ ups0.num M L := le_trans hU0_nn h0_ge
      have hs := Rnd217Main.hasLower_trans
        (Rnd217Main.hasLower_add hbase_nn hH4_nn (Rnd217Main.hasLower_zero _) (Rnd217Main.hasLower_zero _))
        (Rnd217Main.hasLower_add_rn M hbase_nn hH4_nn hbr_inr.1.1.2.2)
      have hge := Rnd217Main.upward_ge_of_hasLower M L (add_nonneg hbase_nn hH4_nn) (by omega) hs hbr_inr
      change _ ≤ (mc.ups.eval M L).val
      change (mc.ups.eval M L) = _ at heq
      rw [heq]; change _ ≤ (upward (ups0 + H.h4)).num M L; linarith [h0_ge, hHa.2.2.2.2, hge]
    · have hbr_inr := (Rnd217Main.ifAny_inRange_cases M L _ _ _ hmc_ups_inr).2 hall
      have h0_ge := hups0_ge hbr_inr
      have hHz := hH_zero_of_not_any hall
      change _ ≤ (mc.ups.eval M L).val
      change (mc.ups.eval M L) = _ at heq
      rw [heq]; change _ ≤ ups0.num M L; linarith

  have forall₂_map : ∀ {R : FloatExpr → ℝ → Prop} {l : List ClassNumbers}
      {f' : ClassNumbers → FloatExpr} {g' : ClassNumbers → ℝ},
      (∀ a ∈ l, R (f' a) (g' a)) → List.Forall₂ R (l.map f') (l.map g') := by
    intro R l f' g' h
    induction l with
    | nil => exact .nil
    | cons a l ih =>
      exact .cons (h a (List.mem_cons_self ..)) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
  by_cases hoff_empty : off = []
  · subst hoff_empty
    simp only [oa, offAdded, if_true, List.map_nil, List.sum_nil, add_zero, List.length_nil,
      Nat.cast_zero, zero_div] at hoa_xOm hoa_xS hoa_xV hoa_ups ⊢
    exact ⟨hmc_xOm_ge, hmc_xS_ge, hmc_xV_ge, hmc_ups_ge⟩
  · simp only [oa, offAdded, if_neg hoff_empty] at hoa_xOm hoa_xS hoa_xV hoa_ups ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    ·
      have hxy : List.Forall₂ (fun (e : FloatExpr) (r : ℝ) => 0 ≤ r ∧ Rnd217Main.HasLower 1 r (e.num M L))
          (off.map fun y => FloatExpr.held beta * FloatExpr.held y.S)
          (off.map fun y => beta.val * y.S.val) := by
        refine forall₂_map fun y hy_mem => ?_
        have hy := hoff y hy_mem
        have hnode := Rnd217Main.pySum_inRange_elems hoa_xOm.1.2.1 _ (List.mem_map.mpr ⟨y, hy_mem, rfl⟩)
        exact ⟨mul_nonneg hbeta_pos.le hy.2.1, Rnd217Main.hasLower_mul_rn_noted M hbeta_pos.le hy.2.1 hnode.2.2⟩
      have h2eS_H_nn : 0 ≤ 2 * x.eS.val + 2 * He.1 :=
        add_nonneg (mul_nonneg (by norm_num) h_eS.2) (mul_nonneg (by norm_num) hHe_nn.1)
      exact Rnd217Main.offAdded_step M L cs (mc.xOm.num M L) (2 * x.eS.val + 2 * He.1) mc.xOm
        _ _ 1 (by omega) (by simpa using hoff_len) h2eS_H_nn hmc_xOm_ge rfl hxy hoa_xOm
    ·
      have hxy : List.Forall₂ (fun (e : FloatExpr) (r : ℝ) => 0 ≤ r ∧ Rnd217Main.HasLower 4 r (e.num M L))
          (off.map fun y => FloatExpr.held beta * 0.5 * FloatExpr.held y.kappa * FloatExpr.held y.G * FloatExpr.held f.ell)
          (off.map fun y => beta.val * (1 / 2 : ℝ) * y.kappa.val * y.G.val * f.ell.val) := by
        refine forall₂_map fun y hy_mem => ?_
        have hy := hoff y hy_mem
        have hnode := Rnd217Main.pySum_inRange_elems hoa_xS.1.2.1 _ (List.mem_map.mpr ⟨y, hy_mem, rfl⟩)
        have hhalf_val : (0.5 : FloatExpr).num M L = (1 : ℝ) / 2 := by
          have : (0.5 : FloatExpr) = FloatExpr.lit (1 / 2) := by
            change FloatExpr.lit _ = FloatExpr.lit _; congr 1; norm_num
          rw [this]; exact Rnd217Main.toFloat_val_exact M Rnd217Main.isFloat64_half
        have hhalf_nn : 0 ≤ (0.5 : FloatExpr).num M L := by rw [hhalf_val]; norm_num
        have hb2_nn : 0 ≤ beta.val * (1 / 2 : ℝ) := mul_nonneg hbeta_pos.le (by norm_num)
        have hbk_nn : 0 ≤ beta.val * (1 / 2 : ℝ) * y.kappa.val := mul_nonneg hb2_nn hy.2.2.2.2.2
        have hbkG_nn : 0 ≤ beta.val * (1 / 2 : ℝ) * y.kappa.val * y.G.val := mul_nonneg hbk_nn hy.2.2.2.1
        have hm1 : Rnd217Main.HasLower 1 (beta.val * (1 / 2 : ℝ)) ((FloatExpr.held beta * 0.5).num M L) := by
          have h := Rnd217Main.hasLower_mul_rn_noted M hbeta_pos.le hhalf_nn hnode.1.1.1.2.2
          have hhalf_eval : ((0.5 : FloatExpr).eval M L).val = (1 : ℝ) / 2 := hhalf_val
          change Rnd217Main.HasLower 1 (beta.val * ((0.5 : FloatExpr).eval M L).val) _ at h
          rwa [hhalf_eval] at h
        have hm2 : Rnd217Main.HasLower 2 (beta.val * (1 / 2 : ℝ) * y.kappa.val)
            ((FloatExpr.held beta * 0.5 * FloatExpr.held y.kappa).num M L) := by
          have hmul := Rnd217Main.hasLower_mul_rn_noted M (Rnd217Main.hasLower_nonneg hb2_nn hm1)
            hy.2.2.2.2.2 hnode.1.1.2.2
          exact Rnd217Main.hasLower_trans (Rnd217Main.hasLower_mul hb2_nn hy.2.2.2.2.2 hm1 (Rnd217Main.hasLower_zero _)) hmul
        have hm3 : Rnd217Main.HasLower 3 (beta.val * (1 / 2 : ℝ) * y.kappa.val * y.G.val)
            ((FloatExpr.held beta * 0.5 * FloatExpr.held y.kappa * FloatExpr.held y.G).num M L) := by
          have hmul := Rnd217Main.hasLower_mul_rn_noted M (Rnd217Main.hasLower_nonneg hbk_nn hm2)
            hy.2.2.2.1 hnode.1.2.2
          exact Rnd217Main.hasLower_trans (Rnd217Main.hasLower_mul hbk_nn hy.2.2.2.1 hm2 (Rnd217Main.hasLower_zero _)) hmul
        have hm4 : Rnd217Main.HasLower 4 (beta.val * (1 / 2 : ℝ) * y.kappa.val * y.G.val * f.ell.val)
            ((FloatExpr.held beta * 0.5 * FloatExpr.held y.kappa * FloatExpr.held y.G * FloatExpr.held f.ell).num M L) := by
          have hmul := Rnd217Main.hasLower_mul_rn_noted M (Rnd217Main.hasLower_nonneg hbkG_nn hm3)
            h_ell_pos.le hnode.2.2
          exact Rnd217Main.hasLower_trans (Rnd217Main.hasLower_mul hbkG_nn h_ell_pos.le hm3 (Rnd217Main.hasLower_zero _)) hmul
        exact ⟨mul_nonneg hbkG_nn h_ell_pos.le, hm4⟩
      have hbase_nn : 0 ≤ (k9 * x.eG.val + He.2.1) * (f.L.val + f.ell.val) :=
        mul_nonneg (add_nonneg (mul_nonneg hk9_nn h_eG.2) hHe_nn.2.1) (add_nonneg h_L.2 h_ell.2)
      exact Rnd217Main.offAdded_step M L cs (mc.xS.num M L) ((k9 * x.eG.val + He.2.1) * (f.L.val + f.ell.val)) mc.xS
        _ _ 4 (by omega) (by simpa using hoff_len) hbase_nn hmc_xS_ge rfl hxy hoa_xS
    ·
      have hxy : List.Forall₂ (fun (e : FloatExpr) (r : ℝ) => 0 ≤ r ∧ Rnd217Main.HasLower 4 r (e.num M L))
          (off.map fun y => FloatExpr.held beta * 0.5 * FloatExpr.held y.kappa * FloatExpr.held y.G / FloatExpr.held f.ell)
          (off.map fun y => beta.val * (1 / 2 : ℝ) * y.kappa.val * y.G.val / f.ell.val) := by
        refine forall₂_map fun y hy_mem => ?_
        have hy := hoff y hy_mem
        have hnode := Rnd217Main.pySum_inRange_elems hoa_xV.1.2.1 _ (List.mem_map.mpr ⟨y, hy_mem, rfl⟩)
        have hhalf_val : (0.5 : FloatExpr).num M L = (1 : ℝ) / 2 := by
          have : (0.5 : FloatExpr) = FloatExpr.lit (1 / 2) := by
            change FloatExpr.lit _ = FloatExpr.lit _; congr 1; norm_num
          rw [this]; exact Rnd217Main.toFloat_val_exact M Rnd217Main.isFloat64_half
        have hhalf_nn : 0 ≤ (0.5 : FloatExpr).num M L := by rw [hhalf_val]; norm_num
        have hb2_nn : 0 ≤ beta.val * (1 / 2 : ℝ) := mul_nonneg hbeta_pos.le (by norm_num)
        have hbk_nn : 0 ≤ beta.val * (1 / 2 : ℝ) * y.kappa.val := mul_nonneg hb2_nn hy.2.2.2.2.2
        have hbkG_nn : 0 ≤ beta.val * (1 / 2 : ℝ) * y.kappa.val * y.G.val := mul_nonneg hbk_nn hy.2.2.2.1
        have hm1 : Rnd217Main.HasLower 1 (beta.val * (1 / 2 : ℝ)) ((FloatExpr.held beta * 0.5).num M L) := by
          have h := Rnd217Main.hasLower_mul_rn_noted M hbeta_pos.le hhalf_nn hnode.1.1.1.2.2
          have hhalf_eval : ((0.5 : FloatExpr).eval M L).val = (1 : ℝ) / 2 := hhalf_val
          change Rnd217Main.HasLower 1 (beta.val * ((0.5 : FloatExpr).eval M L).val) _ at h
          rwa [hhalf_eval] at h
        have hm2 : Rnd217Main.HasLower 2 (beta.val * (1 / 2 : ℝ) * y.kappa.val)
            ((FloatExpr.held beta * 0.5 * FloatExpr.held y.kappa).num M L) := by
          have hmul := Rnd217Main.hasLower_mul_rn_noted M (Rnd217Main.hasLower_nonneg hb2_nn hm1)
            hy.2.2.2.2.2 hnode.1.1.2.2
          exact Rnd217Main.hasLower_trans (Rnd217Main.hasLower_mul hb2_nn hy.2.2.2.2.2 hm1 (Rnd217Main.hasLower_zero _)) hmul
        have hm3 : Rnd217Main.HasLower 3 (beta.val * (1 / 2 : ℝ) * y.kappa.val * y.G.val)
            ((FloatExpr.held beta * 0.5 * FloatExpr.held y.kappa * FloatExpr.held y.G).num M L) := by
          have hmul := Rnd217Main.hasLower_mul_rn_noted M (Rnd217Main.hasLower_nonneg hbk_nn hm2)
            hy.2.2.2.1 hnode.1.2.2
          exact Rnd217Main.hasLower_trans (Rnd217Main.hasLower_mul hbk_nn hy.2.2.2.1 hm2 (Rnd217Main.hasLower_zero _)) hmul
        have hm4 : Rnd217Main.HasLower 4 (beta.val * (1 / 2 : ℝ) * y.kappa.val * y.G.val / f.ell.val)
            ((FloatExpr.held beta * 0.5 * FloatExpr.held y.kappa * FloatExpr.held y.G / FloatExpr.held f.ell).num M L) := by
          have hdiv := Rnd217Main.hasLower_div_rn_noted M (Rnd217Main.eval_isFin_of_inRange hnode.1) h_ell.1
            (Rnd217Main.hasLower_nonneg hbkG_nn hm3) h_ell_pos hnode.2.2
          exact Rnd217Main.hasLower_trans (Rnd217Main.hasLower_div_right_exact h_ell_pos hm3) hdiv
        exact ⟨div_nonneg hbkG_nn h_ell_pos.le, hm4⟩
      have hbase_nn : 0 ≤ 2 * (k9 * x.eG.val + He.2.1) / f.L.val :=
        div_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hk9_nn h_eG.2) hHe_nn.2.1)) h_L_pos.le
      exact Rnd217Main.offAdded_step M L cs (mc.xV.num M L) (2 * (k9 * x.eG.val + He.2.1) / f.L.val) mc.xV
        _ _ 4 (by omega) (by simpa using hoff_len) hbase_nn hmc_xV_ge rfl hxy hoa_xV
    ·
      have hdiv_inr := hoa_ups.1.2.1
      have hlen_f : IsFloat64 (off.length : ℝ) := Rnd217Main.isFloat64_nat (by omega)
      have hlen_val : (FloatExpr.lit (off.length : ℝ)).num M L = (off.length : ℝ) :=
        Rnd217Main.toFloat_val_exact M hlen_f
      have hlen_nn : 0 ≤ (FloatExpr.lit (off.length : ℝ)).num M L := by rw [hlen_val]; exact Nat.cast_nonneg _
      have hd : Rnd217Main.HasLower 1 ((off.length : ℝ) / upsR.val)
          ((FloatExpr.lit (off.length : ℝ) / FloatExpr.held upsR).num M L) := by
        have h := Rnd217Main.hasLower_div_rn_noted M hdiv_inr.1 hupsR_fin hlen_nn hupsR_pos hdiv_inr.2.2
        have hlen_eval : ((FloatExpr.lit (off.length : ℝ)).eval M L).val = (off.length : ℝ) := hlen_val
        change Rnd217Main.HasLower 1 (((FloatExpr.lit (off.length : ℝ)).eval M L).val / upsR.val) _ at h
        rwa [hlen_eval] at h
      have hadd_inr := hoa_ups.1
      have hU_ex_nn : 0 ≤ U0 + He.2.2.2.2 := add_nonneg hU0_nn hHe_nn.2.2.2.2
      have hU_mc_nn : 0 ≤ mc.ups.num M L := le_trans hU_ex_nn hmc_ups_ge
      have hdiv_nn : 0 ≤ (off.length : ℝ) / upsR.val := div_nonneg (Nat.cast_nonneg _) hupsR_pos.le
      have htot := Rnd217Main.hasLower_trans
        (Rnd217Main.hasLower_add hU_mc_nn hdiv_nn (Rnd217Main.hasLower_zero _) hd)
        (Rnd217Main.hasLower_add_rn M hU_mc_nn (Rnd217Main.hasLower_nonneg hdiv_nn hd) hadd_inr.2.2)
      have hge := Rnd217Main.hasLower_mul_UP_ge M L (add_nonneg hU_mc_nn hdiv_nn) (by omega) htot hoa_ups
      linarith [hmc_ups_ge, hge]

end NSOrbit
