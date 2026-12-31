import Audit.Common.Prog
import Audit.checks.data_conditions_log2

/-!
# Helper for `data_conditions.lean`: `holds_piece_verdict` (lines 433-481), its proof, and facts on lists

The theorem `holds_piece_verdict.contract` stands in `data_conditions.lean`; it is `holds_piece_verdict.core` here.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Classical

namespace checks.data_conditions

/-! ### Python's `max` and `min` over rounded numbers that are not "not a number" -/

/-- The order of the numbers that are not "not a number". -/
noncomputable def ext : Float64Val → EReal
  | .finite x _ => (x : EReal)
  | .posInf => ⊤
  | .negInf => ⊥
  | .nan => ⊥

lemma le_ext {a b : Float64Val} (ha : a ≠ .nan) (hb : b ≠ .nan) : a.le b ↔ ext a ≤ ext b := by
  rcases a with ⟨x, hx⟩ | _ | _ | _ <;> rcases b with ⟨y, hy⟩ | _ | _ | _ <;>
    simp_all [Float64Val.le, ext, EReal.coe_le_coe_iff]

lemma lt_ext {a b : Float64Val} (ha : a ≠ .nan) (hb : b ≠ .nan) : a.lt b ↔ ext a < ext b := by
  rcases a with ⟨x, hx⟩ | _ | _ | _ <;> rcases b with ⟨y, hy⟩ | _ | _ | _ <;>
    simp_all [Float64Val.lt, ext, EReal.coe_lt_coe_iff, EReal.coe_lt_top, EReal.bot_lt_coe]

/-- `max(a, x)` of Python. -/
noncomputable def pymax (a x : Float64Val) : Float64Val := if a.lt x then x else a

/-- `min(a, x)` of Python. -/
noncomputable def pymin (a x : Float64Val) : Float64Val := if x.lt a then x else a

lemma foldl_max_le {f : Float64Val} (hf : f ≠ .nan) : ∀ (l : List Float64Val) (s : Float64Val), s ≠ .nan →
    (∀ x ∈ l, x ≠ .nan) → (l.foldl pymax s).le f → s.le f ∧ ∀ x ∈ l, x.le f
  | [], s, _, _, h => ⟨h, fun _ c => by simp at c⟩
  | y :: l, s, sn, ln, h => by
      have yn : y ≠ .nan := ln y List.mem_cons_self
      have pn : pymax s y ≠ .nan := by unfold pymax; split_ifs <;> assumption
      obtain ⟨a, b⟩ := foldl_max_le hf l (pymax s y) pn (fun x hx => ln x (List.mem_cons_of_mem _ hx)) h
      rw [le_ext pn hf] at a
      have two : ext s ≤ ext (pymax s y) ∧ ext y ≤ ext (pymax s y) := by
        unfold pymax
        split_ifs with c
        · exact ⟨((lt_ext sn yn).1 c).le, le_rfl⟩
        · exact ⟨le_rfl, not_lt.1 fun d => c ((lt_ext sn yn).2 d)⟩
      refine ⟨(le_ext sn hf).2 (two.1.trans a), fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (le_ext yn hf).2 (two.2.trans a)
      · exact b x hx

lemma le_foldl_min {f : Float64Val} (hf : f ≠ .nan) : ∀ (l : List Float64Val) (s : Float64Val), s ≠ .nan →
    (∀ x ∈ l, x ≠ .nan) → f.le (l.foldl pymin s) → f.le s ∧ ∀ x ∈ l, f.le x
  | [], s, _, _, h => ⟨h, fun _ c => by simp at c⟩
  | y :: l, s, sn, ln, h => by
      have yn : y ≠ .nan := ln y List.mem_cons_self
      have pn : pymin s y ≠ .nan := by unfold pymin; split_ifs <;> assumption
      obtain ⟨a, b⟩ := le_foldl_min hf l (pymin s y) pn (fun x hx => ln x (List.mem_cons_of_mem _ hx)) h
      rw [le_ext hf pn] at a
      have two : ext (pymin s y) ≤ ext s ∧ ext (pymin s y) ≤ ext y := by
        unfold pymin
        split_ifs with c
        · exact ⟨((lt_ext yn sn).1 c).le, le_rfl⟩
        · exact ⟨le_rfl, not_lt.1 fun d => c ((lt_ext yn sn).2 d)⟩
      refine ⟨(le_ext hf sn).2 (a.trans two.1), fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (le_ext hf yn).2 (a.trans two.2)
      · exact b x hx

/-! ### Least and greatest of a list of reals -/

noncomputable def least : List ℝ → ℝ
  | [] => 0
  | [a] => a
  | a :: b :: l => min a (least (b :: l))

noncomputable def greatest : List ℝ → ℝ
  | [] => 0
  | [a] => a
  | a :: b :: l => max a (greatest (b :: l))

lemma least_le : ∀ (l : List ℝ), ∀ a ∈ l, least l ≤ a
  | [], a, h => by simp at h
  | [b], a, h => by rw [List.mem_singleton] at h; rw [h]; exact le_rfl
  | b :: c :: l, a, h => by
      rw [least]
      rcases List.mem_cons.1 h with rfl | h
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (least_le (c :: l) a h)

lemma le_greatest : ∀ (l : List ℝ), ∀ a ∈ l, a ≤ greatest l
  | [], a, h => by simp at h
  | [b], a, h => by rw [List.mem_singleton] at h; rw [h]; exact le_rfl
  | b :: c :: l, a, h => by
      rw [greatest]
      rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact le_trans (le_greatest (c :: l) a h) (le_max_right _ _)

lemma le_least {x : ℝ} : ∀ (l : List ℝ), l ≠ [] → (∀ a ∈ l, x ≤ a) → x ≤ least l
  | [], h, _ => (h rfl).elim
  | [b], _, h => h b List.mem_cons_self
  | b :: c :: l, _, h => by
      rw [least]
      exact _root_.le_min (h b List.mem_cons_self)
        (le_least (c :: l) (by simp) fun a ha => h a (List.mem_cons_of_mem _ ha))

/-! ### Rounded comparisons -/

/-- A rounded quotient of a number `≥ 0` that passes `≤ f`: the rounded value is at most `f`. -/
lemma round_le (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) {f : ℝ} (hf : IsFloat64 f)
    (h : (roundRNVal M.rn M.rn_mem x).le (.finite f hf)) : M.rn x ≤ f := by
  unfold roundRNVal at h
  split_ifs at h with h1 h2
  · exact h
  · exact h.elim
  · exact absurd (le_antisymm (not_lt.1 h2) x0 ▸ h1) (by
      rw [not_not, rn_zero, abs_zero]; exact omegaMax_nonneg)

/-- A rounded quotient that passes `f ≤`: the rounded value is at least `f`, or it overflowed. -/
lemma le_round (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) {f : ℝ} (hf : IsFloat64 f) (f1 : f ≤ 1)
    (h : (Float64Val.finite f hf).le (roundRNVal M.rn M.rn_mem x)) : f ≤ M.rn x := by
  unfold roundRNVal at h
  split_ifs at h with h1 h2
  · exact h
  · have big : 1 < x := by
      by_contra c
      apply h1
      rw [abs_of_nonneg (rn_nonneg M x0)]
      exact le_trans (rn_le_of_le M isFloat64Unbounded_one (not_lt.1 c)) one_le_omegaMax
    exact le_trans f1 (le_rn_of_le M isFloat64Unbounded_one big.le)
  · exact h.elim

/-- The quotient test `side <= 2`: the exact quotient is at most `2 (1 + u)`. -/
lemma at_most_two (M : ArithModel) {x : ℝ} (h : M.rn x ≤ 2) : x ≤ 2 * (1 + u) := by
  have g : IsFloat64Unbounded (((4503599627370497 : ℤ) : ℝ) * (2 : ℝ) ^ (-51 : ℤ)) :=
    isFloat64Unbounded_dyadic (by norm_num) (by norm_num)
  have := le_mid M h g (by norm_num)
  refine le_trans this (le_of_eq ?_)
  unfold u
  norm_num

/-- The quotient test `arc <= 2.05`: the exact quotient is at most `2.05 (1 + u)`. -/
lemma at_most_205 (M : ArithModel) {x : ℝ} (h : M.rn x ≤ M.rn (205 / 100)) : x ≤ 205 / 100 * (1 + u) := by
  have f : IsFloat64Unbounded (((4616189618054758 : ℤ) : ℝ) * (2 : ℝ) ^ (-51 : ℤ)) :=
    isFloat64Unbounded_dyadic (by norm_num) (by norm_num)
  have g : IsFloat64Unbounded (((4616189618054759 : ℤ) : ℝ) * (2 : ℝ) ^ (-51 : ℤ)) :=
    isFloat64Unbounded_dyadic (by norm_num) (by norm_num)
  have near := M.rn_nearest (205 / 100) _ f
  have d : |((4616189618054758 : ℤ) : ℝ) * (2 : ℝ) ^ (-51 : ℤ) - 205 / 100| = 2 / 5 * (2 : ℝ) ^ (-51 : ℤ) := by
    rw [abs_of_nonpos (by norm_num)]
    norm_num
  rw [d] at near
  have a := (abs_le.1 near).2
  have h' : M.rn x ≤ 205 / 100 + 2 / 5 * (2 : ℝ) ^ (-51 : ℤ) := by linarith
  have := le_mid M h' g (by norm_num)
  refine le_trans this ?_
  unfold u
  norm_num

/-- The held values of one arc: if the quotient `w / c` is at least about `0.49`, the exact value at `v` is at least
`0.4899 c`, and it is at most `(1 + 7u)` times the held one. -/
lemma arc_held (M : ArithModel) {c v : Float64Val} (cf : c.IsFin) (vf : v.IsFin)
    (c_lo : 1 / 10 ^ 100 ≤ c.val) (c_hi : c.val ≤ 10 ^ 100) (v0 : 0 ≤ v.val) (vc : v.val < c.val)
    (wf : (M.sqrt_rn (M.sub_rn (M.mul_rn c c) (M.mul_rn v v))).IsFin)
    (ratio : 489999 / 1000000 * c.val ≤ (M.sqrt_rn (M.sub_rn (M.mul_rn c c) (M.mul_rn v v))).val) :
    4899 / 10000 * c.val ≤ Real.sqrt (c.val ^ 2 - v.val ^ 2) ∧
    (1 - 61 / 10 * u) * Real.sqrt (c.val ^ 2 - v.val ^ 2) ≤
      (M.sqrt_rn (M.sub_rn (M.mul_rn c c) (M.mul_rn v v))).val := by
  have u0 := u_nonneg
  have ue : u = 1 / 9007199254740992 := by unfold u; norm_num
  obtain ⟨sf, s0⟩ := sqrt_rn_isFin_args M wf
  obtain ⟨af, bf⟩ := sub_rn_isFin_args M sf
  have wv := sqrt_rn_val M wf
  have sv := sub_rn_val M sf
  have av := mul_rn_val M af
  have bv := mul_rn_val M bf
  set w := (M.sqrt_rn (M.sub_rn (M.mul_rn c c) (M.mul_rn v v))).val with hw
  set s := (M.sub_rn (M.mul_rn c c) (M.mul_rn v v)).val with hs
  set A := (M.mul_rn c c).val with hA
  set B := (M.mul_rn v v).val with hB
  set C := c.val with hC
  set V := v.val with hV
  have C0 : 0 < C := lt_of_lt_of_le (by positivity) c_lo
  have C2 : 1 / 10 ^ 200 ≤ C ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) c_lo 2
    refine le_trans (le_of_eq ?_) this
    rw [div_pow, one_pow, ← pow_mul]
  have V2 : V ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ v0 vc.le 2
  have eta : etaMin ≤ u * C ^ 2 := by
    refine le_trans eta_tiny (mul_le_mul_of_nonneg_left (le_trans ?_ C2) u0)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have uC : 0 ≤ u * C ^ 2 := mul_nonneg u0 (sq_nonneg _)
  have eta3 : etaMin ≤ u * C ^ 2 / 1000 := by
    refine le_trans eta_tiny (le_trans (mul_le_mul_of_nonneg_left (show (1 : ℝ) / 10 ^ 250 ≤ C ^ 2 / 1000 from ?_) u0)
      (le_of_eq (by ring)))
    refine le_trans ?_ (div_le_div_of_nonneg_right C2 (by norm_num))
    rw [div_div, show (1000 : ℝ) = 10 ^ 3 by norm_num, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have Ae : |A - C ^ 2| ≤ u * C ^ 2 + etaMin := by
    rw [av, ← sq]
    exact err M (le_of_eq (abs_of_nonneg (sq_nonneg C)))
  have Be : |B - V ^ 2| ≤ u * V ^ 2 + etaMin := by
    rw [bv, ← sq]
    exact err M (le_of_eq (abs_of_nonneg (sq_nonneg V)))
  have se : |s - (A - B)| ≤ u * |A - B| + etaMin := by
    rw [sv]; exact err M le_rfl
  have small : u * C ^ 2 ≤ C ^ 2 / 10 ^ 15 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 15 from u_le) (sq_nonneg C)
    refine le_trans this (le_of_eq (by ring))
  have a1 := abs_le.1 Ae
  have b1 := abs_le.1 Be
  set z := C ^ 2 - V ^ 2 with hz
  have z0 : 0 ≤ z := by rw [hz]; linarith only [V2]
  have zC : z ≤ C ^ 2 := by rw [hz]; linarith only [sq_nonneg V]
  have uV : u * V ^ 2 ≤ u * C ^ 2 := mul_le_mul_of_nonneg_left V2 u0
  have AB : |A - B - z| ≤ u * C ^ 2 + u * V ^ 2 + 2 * etaMin := by
    rw [abs_le]
    constructor <;> rw [hz] <;> linarith only [a1.1, a1.2, b1.1, b1.2]
  have AB1 := abs_le.1 AB
  have ABs : |A - B| ≤ z + u * C ^ 2 + u * V ^ 2 + 2 * etaMin := by
    have p1 := mul_nonneg u0 (sq_nonneg C)
    have p2 := mul_nonneg u0 (sq_nonneg V)
    have p3 := etaMin_pos
    rw [abs_le]
    constructor <;> linarith only [AB1.1, AB1.2, z0, p1, p2, p3]
  have se' : |s - z| ≤ 201 / 100 * (u * C ^ 2) := by
    have uz : u * z + u * V ^ 2 = u * C ^ 2 := by rw [hz]; ring
    have u3 : u ≤ 1 / 1000 := by rw [ue]; norm_num
    have m1 := mul_le_mul_of_nonneg_right u3 (mul_nonneg u0 (sq_nonneg C))
    have m2 := mul_le_mul_of_nonneg_right u3 (mul_nonneg u0 (sq_nonneg V))
    have m3 := mul_le_mul_of_nonneg_right u3 etaMin_pos.le
    have h1 := mul_le_mul_of_nonneg_left ABs u0
    have t := abs_sub_le s (A - B) z
    have p3 := etaMin_pos
    linarith only [se, h1, t, AB, uz, m1, m2, m3, uV, eta3, p3]
  -- the square root
  have rs0 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
  have we : |w - Real.sqrt s| ≤ u * Real.sqrt s + etaMin := by
    rw [wv]; exact err M (le_of_eq (abs_of_nonneg rs0))
  have w1 := abs_le.1 we
  have eta2 : etaMin ≤ u * C / 10 ^ 100 := by
    have h1 : etaMin ≤ u * (1 / 10 ^ 250) := eta_tiny
    have h2 : (1 : ℝ) / 10 ^ 250 ≤ C / 10 ^ 100 := by
      have : (1 : ℝ) / 10 ^ 200 ≤ C / 10 ^ 100 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_right c_lo (show (0 : ℝ) ≤ 10 ^ 200 by positivity)
        refine le_trans (le_of_eq ?_) this
        rw [one_mul, one_div, inv_mul_eq_div, eq_div_iff (by positivity), ← pow_add]
      exact le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))) this
    refine le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 u0) (le_of_eq (by ring)))
  have eC : u * C / 10 ^ 100 ≤ C / 10 ^ 100 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_of_le_one_left C0.le (by rw [ue]; norm_num)
  have tiny : etaMin ≤ C / 10 ^ 15 := le_trans eta2 (le_trans eC
    (div_le_div_of_nonneg_left C0.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have rs : 4899985 / 10000000 * C ≤ Real.sqrt s := by
    have h : w ≤ (1 + u) * Real.sqrt s + etaMin := by linarith only [w1.2]
    by_contra c'
    rw [not_le] at c'
    have h1 := mul_le_mul_of_nonneg_left c'.le (show 0 ≤ 1 + u by linarith)
    have h2 : u * (4899985 / 10000000 * C) ≤ C / 10 ^ 15 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 ^ 15 from u_le)
        (show 0 ≤ 4899985 / 10000000 * C by positivity)
      refine le_trans this ?_
      have e : (1 : ℝ) / 10 ^ 15 * (4899985 / 10000000 * C) = (4899985 / 10000000) * (C / 10 ^ 15) := by ring
      rw [e]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    have h3 : C / 10 ^ 15 ≤ C / 10000000000 := div_le_div_of_nonneg_left C0.le (by positivity) (by norm_num)
    linarith only [ratio, h, h1, h2, h3, tiny, C0]
  have s_lo : 240098 / 1000000 * C ^ 2 ≤ s := by
    have h := pow_le_pow_left₀ (by positivity) rs 2
    rw [Real.sq_sqrt s0, mul_pow] at h
    refine le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg C)) h
  have z_lo : 24005 / 100000 * C ^ 2 ≤ z := by
    have h := (abs_le.1 se').2
    have h1 : u * C ^ 2 ≤ C ^ 2 / 10000000 :=
      le_trans small (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by norm_num))
    linarith only [h, h1, s_lo, sq_nonneg C]
  refine ⟨?_, ?_⟩
  · refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow]
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg C)) z_lo
  · have zs : (1 - 98 / 10 * u) * z ≤ s := by
      have h := (abs_le.1 se').1
      have h1 : 201 / 100 * (u * C ^ 2) ≤ 98 / 10 * u * z := by
        have h2 := mul_le_mul_of_nonneg_left z_lo u0
        have h3 := mul_nonneg u0 z0
        nlinarith only [h2, h3, u0, z0, uC]
      linarith only [h, h1]
    have k0 : 0 ≤ 1 - 5 * u := by rw [ue]; norm_num
    have r1 : (1 - 5 * u) * Real.sqrt z ≤ Real.sqrt s := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt z0]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ z0) zs
      rw [ue]; norm_num
    have rz : 48 / 100 * C ≤ Real.sqrt z := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow]
      exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg C)) z_lo
    have er : etaMin ≤ u / 10 * Real.sqrt z := by
      refine le_trans eta2 (le_trans (div_le_div_of_nonneg_left (mul_nonneg u0 C0.le) (by norm_num)
        (show (100 : ℝ) ≤ 10 ^ 100 by
          exact le_trans (show (100 : ℝ) ≤ 10 ^ 2 by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num)))) ?_)
      have h8 := mul_le_mul_of_nonneg_left rz u0
      have h9 := mul_nonneg u0 C0.le
      linarith only [h8, h9]
    have h : (1 - u) * Real.sqrt s - etaMin ≤ w := by linarith only [w1.1]
    have h1 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ 1 - u by rw [ue]; norm_num)
    have h2 : (1 - 61 / 10 * u) * Real.sqrt z ≤ w := by
      have h3 := mul_nonneg (mul_nonneg u0 u0) (Real.sqrt_nonneg z)
      nlinarith only [h, h1, h3, er, u0]
    exact h2

/-! ## `holds_piece_verdict` (lines 433-481) -/

/-- One entry of `holds_piece_inputs`: the piece (`q[2]` its kind, `q[3] = a`, `q[4] = b`), kind and constant `c` of
its lower and upper side, the held values `w i e` of side `i` at end `e`, the held distance `D` and, for a ring
`3 <= i < last`, the held outer radius. -/
structure Piece where
  kind : Float64Val
  a : Float64Val
  b : Float64Val
  side : Fin 2 → ℤ × Float64Val
  w : Fin 2 → Fin 2 → Float64Val
  D : Float64Val
  outer : Option Float64Val

/-- The list `values`: kind, constant, value, for both sides at both ends. -/
def Piece.values (p : Piece) : List (ℤ × Float64Val × Float64Val) :=
  [((p.side 0).1, (p.side 0).2, p.w 0 0), ((p.side 0).1, (p.side 0).2, p.w 0 1),
    ((p.side 1).1, (p.side 1).2, p.w 1 0), ((p.side 1).1, (p.side 1).2, p.w 1 1)]

/-- `HOLDS_OUTER = 1 + 10^-9` (line 29), a fraction. -/
noncomputable def HOLDS_OUTER : ℝ := 1 + 1 / 10 ^ 9

/-- Lines 446-461: the faults of a piece in a ring with held outer radius `o`. All comparisons are exact. -/
noncomputable def ringFaults (o : Float64Val) (p : Piece) : List String :=
  if ¬ (o.IsFin ∧ 0 < o.val) then ["outer radius of the ring not finite or not positive"] else
    (if ¬ p.b.val ≤ o.val * HOLDS_OUTER then ["outer coordinate above the outer radius of the ring"] else []) ++
    p.values.flatMap fun x =>
      if ¬ x.2.2.IsFin then [] else
        (if ¬ 0 ≤ x.2.2.val then ["side value negative in a ring"] else []) ++
        (if x.1 = 2 ∧ ¬ x.2.1.val ≤ o.val * HOLDS_OUTER
          then ["arc radius above the outer radius of the ring"] else []) ++
        (if ¬ x.2.2.val ≤ o.val * HOLDS_OUTER then ["side value above the outer radius of the ring"] else [])

/-- Lines 444-468: the faults of one piece. -/
noncomputable def pieceFaults (p : Piece) : List String :=
  (match p.outer with
    | some o => ringFaults o p
    | none => []) ++
  (if p.kind = float64Two then ["polar piece"] else []) ++
  (if ¬ float64Zero.le p.a then ["outer coordinate negative or not a number"] else []) ++
  p.values.flatMap fun x => if ¬ (x.2.2.IsFin ∧ x.2.1.IsFin ∧ p.D.IsFin) then ["not finite"] else []

/-- Where Python does not stop: `Fraction` of `q[4]` and of an arc radius needs a finite number, and line 467 divides
by `D`. -/
def Runs (p : Piece) : Prop :=
  (∀ o, p.outer = some o → o.IsFin → 0 < o.val →
      p.b.IsFin ∧ ∀ x ∈ p.values, x.2.2.IsFin → x.1 = 2 → x.2.1.IsFin) ∧
  (∀ x ∈ p.values, x.2.2.IsFin → x.2.1.IsFin → p.D.IsFin → p.D.val ≠ 0)

/-- The values that reach lines 467-470: all of value, constant and `D` finite. -/
noncomputable def goodValues (p : Piece) : List (ℤ × Float64Val × Float64Val) :=
  p.values.filter fun x => decide (x.2.2.IsFin ∧ x.2.1.IsFin ∧ p.D.IsFin)

noncomputable def sideQuotients (M : ArithModel) (p : Piece) : List Float64Val :=
  (goodValues p).map fun x => M.div_rn x.2.2.abs p.D

noncomputable def arcQuotients (M : ArithModel) (p : Piece) : List Float64Val :=
  ((goodValues p).filter fun x => x.1 = 2).map fun x => M.div_rn x.2.1 p.D

noncomputable def arcValues (M : ArithModel) (p : Piece) : List Float64Val :=
  ((goodValues p).filter fun x => x.1 = 2).map fun x =>
    if x.2.1 = float64Zero then .negInf else M.div_rn x.2.2 x.2.1

/-- All faults, lines 440-478. -/
noncomputable def allFaults (M : ArithModel) (found : List (Option Piece)) : List String :=
  let pieces := found.filterMap id
  (found.flatMap fun e => match e with
    | none => ["a box, Rd or a knot radius not finite"]
    | some p => pieceFaults p) ++
  (if ¬ ((pieces.flatMap (sideQuotients M)).foldl pymax float64Zero).le float64Two
    then ["side value > 2 D_K"] else []) ++
  (if ¬ ((pieces.flatMap (arcQuotients M)).foldl pymax float64Zero).le (lit M (205 / 100))
    then ["arc radius > 2.05 D_K"] else []) ++
  (if ¬ (lit M (49 / 100)).le ((pieces.flatMap (arcValues M)).foldl pymin .posInf)
    then ["arc value < 0.49 radius"] else [])

/-- `holds_piece_verdict`, lines 433-481: the truth value. -/
noncomputable def holds_piece_verdict (M : ArithModel) (found : List (Option Piece)) : Prog Bool := do
  Prog.require (∀ p, some p ∈ found → Runs p)
  pure (decide (found ≠ [] ∧ (∃ p, some p ∈ found ∧ p.outer.isSome) ∧ allFaults M found = []))

/-- `covers.boundary_value` (`holds/covers.py:26-31`), the value of one side at `v` as the program computes it. -/
noncomputable def boundary_value (M : ArithModel) (kind : ℤ) (c v : Float64Val) : Float64Val :=
  if kind = 0 then c else if kind = 1 then M.mul_rn c v else
    if v.lt c then M.sqrt_rn (M.sub_rn (M.mul_rn c c) (M.mul_rn v v)) else .negInf

/-- The exact value of a side. -/
noncomputable def sideValue (kind : ℤ) (c v : ℝ) : ℝ :=
  if kind = 0 then c else if kind = 1 then c * v else Real.sqrt (c ^ 2 - v ^ 2)

/-- What is assumed about an entry: it was made as `holds_piece_inputs` makes it (`made`); `D` is `math.hypot` with
relative error below `2u` of the exact distance `D0` of `(r2, z2)` from 0 (`hypot`); the box is not tiny (`big`,
`holds/covers.py:78`: coordinates are 0 or in `[10^-12, 10^12]`); sides have the kinds 0, 1, 2; a line has a constant
`>= 0` (`holds/covers.py:90-103`); an arc radius is 0 or of moderate size. -/
structure Made (M : ArithModel) (p : Piece) (D0 : ℝ) : Prop where
  made : ∀ i e, p.w i e = boundary_value M (p.side i).1 (p.side i).2 (![p.a, p.b] e)
  hypot : |p.D.val - D0| ≤ 2 * u * D0
  big : 1 / 10 ^ 12 ≤ D0
  kinds : ∀ i, (p.side i).1 = 0 ∨ (p.side i).1 = 1 ∨ (p.side i).1 = 2
  line : ∀ i, (p.side i).1 = 1 → (p.side i).2.IsFin → 0 ≤ (p.side i).2.val
  radius : ∀ i, (p.side i).1 = 2 → (p.side i).2.IsFin →
    (p.side i).2.val = 0 ∨ (1 / 10 ^ 100 ≤ (p.side i).2.val ∧ (p.side i).2.val ≤ 10 ^ 100)

private lemma mem_values (p : Piece) (i e : Fin 2) : ((p.side i).1, (p.side i).2, p.w i e) ∈ p.values := by
  unfold Piece.values
  fin_cases i <;> fin_cases e <;> simp

private lemma nil_of_ite {c : Prop} [Decidable c] {s : String} (h : (if c then [s] else []) = []) : ¬ c := by
  intro hc
  rw [if_pos hc] at h
  exact List.cons_ne_nil _ _ h

private lemma round_ne_nan (M : ArithModel) (x : ℝ) : roundRNVal M.rn M.rn_mem x ≠ .nan := by
  unfold roundRNVal
  split_ifs <;> simp

/-- **`holds_piece_verdict`** (page). If the value is true: there is a piece in a ring, no special entry, and every piece
has a kind that is not 2 and `a >= 0`. For every piece that is `Made`, with `D0` the exact distance of `(r2, z2)` from
0: constants, held values and `D` are finite, and an arc has `c > a`, `c > b`; `|side value| <= 2 (1 + 10u) D0` on
`[a, b]`; an arc has `c <= 2.05 (1 + 4u) D0` and value `>= 0.4899 c` on `[a, b]`; in a ring `b`, the arc radii and the
held values are at most `(1 + 10^-9) R`, and the held values are `>= 0`. -/
theorem holds_piece_verdict.core (M : ArithModel) (found : List (Option Piece))
    (out : true ∈ holds_piece_verdict M found) :
    found ≠ [] ∧ (∃ p, some p ∈ found ∧ p.outer.isSome) ∧ none ∉ found ∧
    ∀ p, some p ∈ found → p.kind ≠ float64Two ∧ float64Zero.le p.a ∧ ∀ D0, Made M p D0 →
      (∀ i, (p.side i).2.IsFin ∧ (∀ e, (p.w i e).IsFin) ∧ p.D.IsFin ∧
        ((p.side i).1 ≠ 0 → p.a.IsFin ∧ p.b.IsFin) ∧
        ((p.side i).1 = 2 → p.a.val < (p.side i).2.val ∧ p.b.val < (p.side i).2.val)) ∧
      (∀ i v, (p.side i).1 = 0 ∨ (p.a.val ≤ v ∧ v ≤ p.b.val) →
        |sideValue (p.side i).1 (p.side i).2.val v| ≤ 2 * (1 + 10 * u) * D0) ∧
      (∀ i, (p.side i).1 = 2 → (p.side i).2.val ≤ 205 / 100 * (1 + 4 * u) * D0 ∧
        ∀ v, p.a.val ≤ v → v ≤ p.b.val →
          4899 / 10000 * (p.side i).2.val ≤ Real.sqrt ((p.side i).2.val ^ 2 - v ^ 2)) ∧
      (∀ o, p.outer = some o → o.IsFin ∧ 0 < o.val ∧ p.b.IsFin ∧ p.b.val ≤ o.val * HOLDS_OUTER ∧
        ∀ i, ((p.side i).1 = 2 → (p.side i).2.val ≤ o.val * HOLDS_OUTER) ∧
          ∀ e, 0 ≤ (p.w i e).val ∧ (p.w i e).val ≤ o.val * HOLDS_OUTER) := by
  have u0 := u_nonneg
  have ue : u = 1 / 9007199254740992 := by unfold u; norm_num
  unfold holds_piece_verdict at out
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at out
  obtain ⟨_, runs, h⟩ := out
  obtain ⟨ne, ring, faults⟩ := of_decide_eq_true h.symm
  unfold allFaults at faults
  simp only [List.append_eq_nil_iff] at faults
  obtain ⟨⟨⟨f0, f1⟩, f2⟩, f3⟩ := faults
  have entry := List.flatMap_eq_nil_iff.1 f0
  refine ⟨ne, ring, fun c => List.cons_ne_nil _ _ (entry _ c), fun p hp => ?_⟩
  have own : pieceFaults p = [] := entry _ hp
  unfold pieceFaults at own
  simp only [List.append_eq_nil_iff] at own
  obtain ⟨⟨⟨ringf, polar⟩, a_ok⟩, finf⟩ := own
  have kind := nil_of_ite polar
  have a0 := not_not.1 (nil_of_ite a_ok)
  refine ⟨kind, a0, fun D0 mk => ?_⟩
  have fin3 : ∀ i e, (p.w i e).IsFin ∧ (p.side i).2.IsFin ∧ p.D.IsFin := by
    intro i e
    exact not_not.1 (nil_of_ite (List.flatMap_eq_nil_iff.1 finf _ (mem_values p i e)))
  have good : ∀ i e, ((p.side i).1, (p.side i).2, p.w i e) ∈ goodValues p := fun i e =>
    List.mem_filter.2 ⟨mem_values p i e, decide_eq_true (fin3 i e)⟩
  have Df : p.D.IsFin := (fin3 0 0).2.2
  have D00 : 0 < D0 := lt_of_lt_of_le (by positivity) mk.big
  have De := abs_le.1 mk.hypot
  have Dpos : 0 < p.D.val := by
    have : 2 * u * D0 ≤ D0 / 10 := by
      have := mul_le_mul_of_nonneg_right (show 2 * u ≤ 1 / 10 by rw [ue]; norm_num) D00.le
      linarith
    linarith [De.1]
  have Dhi : p.D.val ≤ (1 + 2 * u) * D0 := by linarith [De.2]
  -- the three maxima and minima
  have inpieces : p ∈ found.filterMap id := List.mem_filterMap.2 ⟨some p, hp, rfl⟩
  have finq : ∀ q ∈ found.filterMap id, ∀ x ∈ goodValues q, x.2.2.IsFin ∧ x.2.1.IsFin ∧ q.D.IsFin ∧ q.D.val ≠ 0 := by
    intro q hq x hx
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 hq
    rw [id_eq] at eq
    rw [eq] at he
    obtain ⟨hx, fx⟩ := List.mem_filter.1 hx
    have fx' := of_decide_eq_true fx
    exact ⟨fx'.1, fx'.2.1, fx'.2.2, (runs q he).2 x hx fx'.1 fx'.2.1 fx'.2.2⟩
  have absf : ∀ x : Float64Val, x.IsFin → x.abs.IsFin ∧ x.abs.val = |x.val| := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hx
    exact ⟨trivial, rfl⟩
  have z_nan : float64Zero ≠ .nan := by simp [float64Zero]
  have two_nan : float64Two ≠ .nan := by simp [float64Two]
  have side := (foldl_max_le two_nan _ _ z_nan (by
    intro q hq
    obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    obtain ⟨g1, -, g3, g4⟩ := finq r hr x hx
    rw [div_rn_finite M (absf _ g1).1 g3 g4]
    exact round_ne_nan M _) (not_not.1 (nil_of_ite f1))).2
  have cap : IsFloat64 (M.rn (205 / 100)) := by
    refine ⟨M.rn_mem _, abs_rn_le_omegaMax M ?_⟩
    rw [abs_of_nonneg (by norm_num)]
    exact le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
      (by norm_num : 1 ≤ 100)) ten_pow_100_le_omegaMax)
  have litc : lit M (205 / 100) = .finite (M.rn (205 / 100)) cap := by
    unfold lit roundRNVal
    rw [dif_pos cap.2]
  have litc_nan : lit M (205 / 100) ≠ .nan := by rw [litc]; simp
  have arc := (foldl_max_le litc_nan _ _ z_nan (by
    intro q hq
    obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    obtain ⟨-, g2, g3, g4⟩ := finq r hr x (List.mem_filter.1 hx).1
    rw [div_rn_finite M g2 g3 g4]
    exact round_ne_nan M _) (not_not.1 (nil_of_ite f2))).2
  have low : IsFloat64 (M.rn (49 / 100)) := by
    refine ⟨M.rn_mem _, abs_rn_le_omegaMax M ?_⟩
    rw [abs_of_nonneg (by norm_num)]
    exact le_trans (by norm_num) one_le_omegaMax
  have litl : lit M (49 / 100) = .finite (M.rn (49 / 100)) low := by
    unfold lit roundRNVal
    rw [dif_pos low.2]
  have litl_nan : lit M (49 / 100) ≠ .nan := by rw [litl]; simp
  have val := (le_foldl_min litl_nan _ _ (by simp : (Float64Val.posInf) ≠ .nan) (by
    intro q hq
    obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    obtain ⟨g1, g2, -, -⟩ := finq r hr x (List.mem_filter.1 hx).1
    split_ifs with c0
    · simp
    · have cv : x.2.1.val ≠ 0 := fun c => c0 (by
        obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin g2
        rw [ey] at c ⊢
        change y = 0 at c
        subst c
        rfl)
      rw [div_rn_finite M g1 g2 cv]
      exact round_ne_nan M _) (not_not.1 (nil_of_ite f3))).2
  -- each held value against D
  have size : ∀ i e, |(p.w i e).val| ≤ 2 * (1 + u) * ((1 + 2 * u) * D0) := by
    intro i e
    have mem : M.div_rn (p.w i e).abs p.D ∈ (found.filterMap id).flatMap (sideQuotients M) :=
      List.mem_flatMap.2 ⟨p, inpieces, List.mem_map.2 ⟨_, good i e, rfl⟩⟩
    have h := side _ mem
    rw [div_rn_finite M (absf _ (fin3 i e).1).1 Df Dpos.ne', (absf _ (fin3 i e).1).2] at h
    have q0 : 0 ≤ |(p.w i e).val| / p.D.val := div_nonneg (abs_nonneg _) Dpos.le
    have h' := at_most_two M (round_le M q0 isFloat64_two h)
    rw [div_le_iff₀ Dpos] at h'
    exact le_trans h' (mul_le_mul_of_nonneg_left Dhi (by linarith))
  -- the arcs
  have arcf : ∀ i, (p.side i).1 = 2 →
      p.a.IsFin ∧ p.b.IsFin ∧ p.a.val < (p.side i).2.val ∧ p.b.val < (p.side i).2.val ∧ 0 ≤ p.a.val ∧
      1 / 10 ^ 100 ≤ (p.side i).2.val ∧ (p.side i).2.val ≤ 10 ^ 100 ∧
      (p.side i).2.val ≤ 205 / 100 * (1 + 4 * u) * D0 ∧
      (∀ e, (M.sqrt_rn (M.sub_rn (M.mul_rn (p.side i).2 (p.side i).2)
          (M.mul_rn (![p.a, p.b] e) (![p.a, p.b] e)))) = p.w i e) := by
    intro i k
    have cf : (p.side i).2.IsFin := (fin3 i 0).2.1
    have form : ∀ e, (![p.a, p.b] e).lt (p.side i).2 ∧
        p.w i e = M.sqrt_rn (M.sub_rn (M.mul_rn (p.side i).2 (p.side i).2)
          (M.mul_rn (![p.a, p.b] e) (![p.a, p.b] e))) := by
      intro e
      have m := mk.made i e
      rw [boundary_value, k, if_neg (by norm_num), if_neg (by norm_num)] at m
      split_ifs at m with c
      · exact ⟨c, m⟩
      · have := (fin3 i e).1
        rw [m] at this
        exact this.elim
    have vf : ∀ e, (![p.a, p.b] e).IsFin := by
      intro e
      have h := (fin3 i e).1
      rw [(form e).2] at h
      obtain ⟨sf, -⟩ := sqrt_rn_isFin_args M h
      obtain ⟨-, bf⟩ := sub_rn_isFin_args M sf
      exact (mul_rn_isFin_args M bf).1
    have af : p.a.IsFin := vf 0
    have bf : p.b.IsFin := vf 1
    have lt : ∀ e, (![p.a, p.b] e).val < (p.side i).2.val := by
      intro e
      have h := (form e).1
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin (vf e)
      obtain ⟨c, hc, ec⟩ := exists_finite_of_isFin cf
      rw [ey, ec] at h ⊢
      exact h
    have a00 : 0 ≤ p.a.val := by
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin af
      rw [ey] at a0 ⊢
      exact a0
    have c0 : 0 < (p.side i).2.val := lt_of_le_of_lt a00 (lt 0)
    have range := (mk.radius i k cf).resolve_left c0.ne'
    have cq : (p.side i).2.val ≤ 205 / 100 * (1 + 4 * u) * D0 := by
      have mem : M.div_rn (p.side i).2 p.D ∈ (found.filterMap id).flatMap (arcQuotients M) :=
        List.mem_flatMap.2 ⟨p, inpieces, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨good i 0, decide_eq_true k⟩, rfl⟩⟩
      have h := arc _ mem
      rw [div_rn_finite M cf Df Dpos.ne', litc] at h
      have q0 : 0 ≤ (p.side i).2.val / p.D.val := div_nonneg c0.le Dpos.le
      have h' := at_most_205 M (round_le M q0 cap h)
      rw [div_le_iff₀ Dpos] at h'
      refine le_trans h' (le_trans (mul_le_mul_of_nonneg_left Dhi (by positivity)) ?_)
      have k4 : (1 + u) * (1 + 2 * u) ≤ 1 + 4 * u := by rw [ue]; norm_num
      have := mul_le_mul_of_nonneg_right k4 (show (0 : ℝ) ≤ 205 / 100 * D0 by positivity)
      linarith
    exact ⟨af, bf, lt 0, lt 1, a00, range.1, range.2, cq, fun e => (form e).2.symm⟩
  have D12 : etaMin ≤ u * D0 := by
    refine le_trans eta_tiny (mul_le_mul_of_nonneg_left (le_trans ?_ mk.big) u0)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have k10 : (1 + u) * (1 + 2 * u) ≤ 1 + 10 * u := by rw [ue]; norm_num
  have size10 : ∀ i e, |(p.w i e).val| ≤ 2 * (1 + 10 * u) * D0 := by
    intro i e
    refine le_trans (size i e) ?_
    have := mul_le_mul_of_nonneg_right k10 (show 0 ≤ 2 * D0 by linarith)
    linarith
  -- the quotient `w / c` of an arc
  have ratio : ∀ i, (p.side i).1 = 2 → ∀ e, 489999 / 1000000 * (p.side i).2.val ≤ (p.w i e).val := by
    intro i k e
    obtain ⟨-, -, -, -, -, clo, -, -, form⟩ := arcf i k
    have c0 : 0 < (p.side i).2.val := lt_of_lt_of_le (by positivity) clo
    have cf : (p.side i).2.IsFin := (fin3 i 0).2.1
    have wf := (fin3 i e).1
    have w0 : 0 ≤ (p.w i e).val := by
      rw [← form e] at wf ⊢
      rw [sqrt_rn_val M wf]
      exact rn_nonneg M (Real.sqrt_nonneg _)
    have nz : (p.side i).2 ≠ float64Zero := fun c => by
      rw [c, val_float64Zero] at c0
      exact lt_irrefl _ c0
    have mem : (if (p.side i).2 = float64Zero then .negInf else M.div_rn (p.w i e) (p.side i).2)
        ∈ (found.filterMap id).flatMap (arcValues M) :=
      List.mem_flatMap.2 ⟨p, inpieces, List.mem_map.2 ⟨_, List.mem_filter.2 ⟨good i e, decide_eq_true k⟩, rfl⟩⟩
    have h := val _ mem
    rw [if_neg nz, div_rn_finite M wf cf c0.ne', litl] at h
    have q0 : 0 ≤ (p.w i e).val / (p.side i).2.val := div_nonneg w0 c0.le
    have f1 : M.rn (49 / 100) ≤ 1 := rn_le_of_le M isFloat64Unbounded_one (by norm_num)
    have h' := le_round M q0 low f1 h
    have e1 := (abs_le.1 (err M (x := (49 : ℝ) / 100) (X := 49 / 100) (by rw [abs_of_nonneg]; norm_num))).1
    have e2 := (abs_le.1 (err M (x := (p.w i e).val / (p.side i).2.val)
      (X := (p.w i e).val / (p.side i).2.val) (by rw [abs_of_nonneg q0]))).2
    have eta : etaMin ≤ u := eta_le_u
    have big : 489999 / 1000000 ≤ (p.w i e).val / (p.side i).2.val := by
      by_contra c
      rw [not_le] at c
      have h1 := mul_le_mul_of_nonneg_left c.le u0
      rw [ue] at h1 e1 e2 eta
      linarith
    rwa [le_div_iff₀ c0] at big
  refine ⟨fun i => ?_, fun i v hv => ?_, fun i k => ?_, fun o ho => ?_⟩
  · have vf : (p.side i).1 ≠ 0 → p.a.IsFin ∧ p.b.IsFin := by
      intro k0
      rcases mk.kinds i with k | k | k
      · exact (k0 k).elim
      · have h : ∀ e, (![p.a, p.b] e).IsFin := by
          intro e
          have m := mk.made i e
          rw [boundary_value, k, if_neg (by norm_num), if_pos rfl] at m
          have f := (fin3 i e).1
          rw [m] at f
          exact (mul_rn_isFin_args M f).2
        exact ⟨h 0, h 1⟩
      · exact ⟨(arcf i k).1, (arcf i k).2.1⟩
    exact ⟨(fin3 i 0).2.1, fun e => (fin3 i e).1, Df, vf,
      fun k => ⟨(arcf i k).2.2.1, (arcf i k).2.2.2.1⟩⟩
  · rcases mk.kinds i with k | k | k
    · have m := mk.made i 0
      rw [boundary_value, if_pos k] at m
      have h := size10 i 0
      rw [m] at h
      rw [sideValue, if_pos k]
      exact h
    · obtain ⟨av, vb⟩ := hv.resolve_left (by rw [k]; norm_num)
      have cf : (p.side i).2.IsFin := (fin3 i 0).2.1
      have c0 := mk.line i k cf
      have m := mk.made i 1
      rw [boundary_value, k, if_neg (by norm_num), if_pos rfl] at m
      change p.w i 1 = M.mul_rn (p.side i).2 p.b at m
      have wf := (fin3 i 1).1
      have v0 : 0 ≤ v := by
        have af : 0 ≤ p.a.val := by
          rcases ea : p.a with ⟨y, hy⟩ | _ | _ | _
          · rw [ea] at a0; exact a0
          all_goals exact le_refl _
        linarith
      have b0 : 0 ≤ p.b.val := le_trans v0 vb
      have cb : 0 ≤ (p.side i).2.val * p.b.val := mul_nonneg c0 b0
      have hw : (p.w i 1).val = M.rn ((p.side i).2.val * p.b.val) := by
        rw [m] at wf ⊢
        exact mul_rn_val M wf
      have e1 := (abs_le.1 (err M (x := (p.side i).2.val * p.b.val)
        (X := (p.side i).2.val * p.b.val) (by rw [abs_of_nonneg cb]))).1
      have s := (abs_le.1 (size i 1)).2
      rw [sideValue, k, if_neg (by norm_num), if_pos rfl, abs_of_nonneg (mul_nonneg c0 v0)]
      refine le_trans (mul_le_mul_of_nonneg_left vb c0) ?_
      have key : (p.side i).2.val * p.b.val * (1 - u) ≤ 2 * (1 + 10 * u) * D0 * (1 - u) := by
        have k3 : (1 + u) * (1 + 2 * u) * 2 + u ≤ 2 * (1 + 10 * u) * (1 - u) := by rw [ue]; norm_num
        have h1 := mul_le_mul_of_nonneg_right k3 D00.le
        linarith
      exact le_of_mul_le_mul_right key (show 0 < 1 - u by rw [ue]; norm_num)
    · obtain ⟨av, vb⟩ := hv.resolve_left (by rw [k]; norm_num)
      obtain ⟨af, bf, ca, cbb, a00, clo, chi, -, form⟩ := arcf i k
      have cf : (p.side i).2.IsFin := (fin3 i 0).2.1
      have wf := (fin3 i 0).1
      have f0 := form 0
      change M.sqrt_rn (M.sub_rn (M.mul_rn (p.side i).2 (p.side i).2) (M.mul_rn p.a p.a)) = p.w i 0 at f0
      rw [← f0] at wf
      have r := ratio i k 0
      rw [← f0] at r
      have held := (arc_held M cf af clo chi a00 ca wf r).2
      rw [f0] at held
      have s := (abs_le.1 (size i 0)).2
      rw [sideValue, k, if_neg (by norm_num), if_neg (by norm_num), abs_of_nonneg (Real.sqrt_nonneg _)]
      have mono : Real.sqrt ((p.side i).2.val ^ 2 - v ^ 2)
          ≤ Real.sqrt ((p.side i).2.val ^ 2 - p.a.val ^ 2) := by
        have := pow_le_pow_left₀ a00 av 2
        exact Real.sqrt_le_sqrt (by linarith)
      refine le_trans mono ?_
      have k3 : (1 + u) * (1 + 2 * u) ≤ (1 + 10 * u) * (1 - 61 / 10 * u) := by rw [ue]; norm_num
      have h1 := mul_le_mul_of_nonneg_right k3 (show 0 ≤ 2 * D0 by linarith)
      have key : (1 - 61 / 10 * u) * Real.sqrt ((p.side i).2.val ^ 2 - p.a.val ^ 2)
          ≤ (1 - 61 / 10 * u) * (2 * (1 + 10 * u) * D0) := by linarith
      exact le_of_mul_le_mul_left key (show 0 < 1 - 61 / 10 * u by rw [ue]; norm_num)
  · obtain ⟨af, bf, ca, cbb, a00, clo, chi, cq, form⟩ := arcf i k
    refine ⟨cq, fun v av vb => ?_⟩
    have b0 : 0 ≤ p.b.val := le_trans a00 (le_trans av vb)
    have cf : (p.side i).2.IsFin := (fin3 i 0).2.1
    have wf := (fin3 i 1).1
    have f1' := form 1
    change M.sqrt_rn (M.sub_rn (M.mul_rn (p.side i).2 (p.side i).2) (M.mul_rn p.b p.b)) = p.w i 1 at f1'
    rw [← f1'] at wf
    have r := ratio i k 1
    rw [← f1'] at r
    have held := (arc_held M cf bf clo chi b0 cbb wf r).1
    refine le_trans held (Real.sqrt_le_sqrt ?_)
    have := pow_le_pow_left₀ (le_trans a00 av) vb 2
    linarith
  · have rf := ringf
    rw [ho] at rf
    change ringFaults o p = [] at rf
    unfold ringFaults at rf
    have good_o : o.IsFin ∧ 0 < o.val := by
      by_contra c
      rw [if_pos c] at rf
      exact List.cons_ne_nil _ _ rf
    rw [if_neg (not_not_intro good_o), List.append_eq_nil_iff] at rf
    have hb : p.b.val ≤ o.val * HOLDS_OUTER := not_not.1 fun c => by
      have h := rf.1
      rw [if_pos c] at h
      exact List.cons_ne_nil _ _ h
    have vals := List.flatMap_eq_nil_iff.1 rf.2
    have each : ∀ i e, 0 ≤ (p.w i e).val ∧ ((p.side i).1 = 2 → (p.side i).2.val ≤ o.val * HOLDS_OUTER) ∧
        (p.w i e).val ≤ o.val * HOLDS_OUTER := by
      intro i e
      have h := vals _ (mem_values p i e)
      simp only [if_neg (not_not_intro (fin3 i e).1), List.append_eq_nil_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have g2 := nil_of_ite h2
      exact ⟨not_not.1 (nil_of_ite h1), fun k => not_not.1 fun c => g2 ⟨k, c⟩, not_not.1 (nil_of_ite h3)⟩
    have bfin := ((runs p hp).1 o ho good_o.1 good_o.2).1
    exact ⟨good_o.1, good_o.2, bfin, hb, fun i => ⟨fun k => (each i 0).2.1 k,
      fun e => ⟨(each i e).1, (each i e).2.2⟩⟩⟩


/-- A result exists wherever Python does not stop. -/
theorem holds_piece_verdict.exists_core (M : ArithModel) (found : List (Option Piece))
    (runs : ∀ p, some p ∈ found → Runs p) : ∃ r, r ∈ holds_piece_verdict M found := by
  unfold holds_piece_verdict
  refine Prog.exists_bind (Prog.exists_require runs) fun _ _ => Prog.exists_pure _

/-- A piece in a ring whose two sides are the constant 1, with `D = 1`. -/
noncomputable def onePiece : Piece where
  kind := float64Zero
  a := float64Zero
  b := float64Zero
  side := fun _ => (0, float64One)
  w := fun _ _ => float64One
  D := float64One
  outer := some float64One

/-- The assumptions of the contract can hold together: the value is true for `onePiece`, and the entry is as `Made`
says with `D0 = 1`. -/
theorem holds_piece_verdict.example_core (M : ArithModel) :
    true ∈ holds_piece_verdict M [some onePiece] ∧ Made M onePiece 1 := by
  have u0 := u_nonneg
  have one : float64One.val = 1 := val_float64One
  have zero : float64Zero.val = 0 := val_float64Zero
  have le00 : float64Zero.le float64Zero := by
    change float64Zero.val ≤ float64Zero.val
    exact le_rfl
  have outerle : (1 : ℝ) ≤ 1 * HOLDS_OUTER := by unfold HOLDS_OUTER; norm_num
  have outer0 : (0 : ℝ) ≤ 1 * HOLDS_OUTER := by unfold HOLDS_OUTER; norm_num
  have q : M.div_rn float64One.abs float64One = float64One := by
    have a : float64One.abs = float64One := by simp [Float64Val.abs, float64One]
    rw [a, div_rn_finite M isFin_float64One isFin_float64One (by rw [one]; norm_num), one, div_one]
    exact roundRNVal_eq_finite_of_rn_eq M _ (rn_of_isFloat64 M (by
      have h : IsFloat64 (1 : ℝ) := by
        have := isFloat64_int (n := 1) (by norm_num)
        simpa using this
      exact h))
  have runs : ∀ p, some p ∈ [some onePiece] → Runs p := by
    intro p hp
    rw [List.mem_singleton, Option.some.injEq] at hp
    subst hp
    refine ⟨fun o _ _ _ => ⟨isFin_float64Zero, fun x hx _ k => ?_⟩, fun x _ _ _ _ => ?_⟩
    · simp [Piece.values, onePiece] at hx
      rcases hx with rfl
      exact absurd k (by norm_num)
    · show float64One.val ≠ 0
      rw [one]; norm_num
  have faults : pieceFaults onePiece = [] := by
    have fin1 := isFin_float64One
    have n01 : (0 : ℝ) < float64One.val := by rw [one]; norm_num
    simp [pieceFaults, ringFaults, onePiece, Piece.values, fin1, le00, one, zero, outerle, outer0,
      show float64Zero ≠ float64Two from fun c => by
        have := congrArg Float64Val.val c
        rw [val_float64Zero, val_float64Two] at this
        norm_num at this]
    all_goals (unfold HOLDS_OUTER; norm_num)
  have good : goodValues onePiece = onePiece.values := by
    unfold goodValues
    refine List.filter_eq_self.2 fun x hx => decide_eq_true ?_
    simp [Piece.values, onePiece] at hx
    rcases hx with rfl
    exact ⟨isFin_float64One, isFin_float64One, isFin_float64One⟩
  have arcs : (onePiece.values.filter fun x => x.1 = 2) = [] := by
    simp [Piece.values, onePiece]
  have sides : sideQuotients M onePiece = [float64One, float64One, float64One, float64One] := by
    unfold sideQuotients
    rw [good]
    simp [Piece.values, onePiece, q]
  have litc : (float64Zero).le (lit M (205 / 100)) ∧ float64Zero.le float64Two := by
    refine ⟨?_, ?_⟩
    · have b : |(205 : ℝ) / 100| ≤ omegaMax := by
        rw [abs_of_nonneg (by norm_num)]
        exact le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
          (by norm_num : 1 ≤ 100)) ten_pow_100_le_omegaMax)
      obtain ⟨f, v⟩ := lit_val M b
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin f
      rw [ey]
      change (0 : ℝ) ≤ y
      have : y = M.rn (205 / 100) := by rw [← v, ey]; rfl
      rw [this]
      exact rn_nonneg M (by norm_num)
    · change (0 : ℝ) ≤ float64Two.val
      rw [val_float64Two]; norm_num
  have maxs : ([float64One, float64One, float64One, float64One].foldl pymax float64Zero) = float64One := by
    have lt : float64Zero.lt float64One := by
      change (0 : ℝ) < float64One.val
      rw [one]; norm_num
    have nlt : ¬ float64One.lt float64One := by
      change ¬ float64One.val < float64One.val
      exact lt_irrefl _
    simp [pymax, lt, nlt]
  have le12 : float64One.le float64Two := by
    change float64One.val ≤ float64Two.val
    rw [one, val_float64Two]; norm_num
  refine ⟨?_, ?_⟩
  · unfold holds_piece_verdict
    simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure]
    refine ⟨(), runs, (decide_eq_true ⟨by simp, ⟨onePiece, by simp, rfl⟩, ?_⟩).symm⟩
    have p1 : [some onePiece].filterMap id = [onePiece] := by simp
    have p2 : [onePiece].flatMap (sideQuotients M) = [float64One, float64One, float64One, float64One] := by
      simp [sides]
    have p3 : [onePiece].flatMap (arcQuotients M) = [] := by
      simp [arcQuotients, good, arcs]
    have p4 : [onePiece].flatMap (arcValues M) = [] := by
      simp [arcValues, good, arcs]
    have l49 : (lit M (49 / 100)).le .posInf := by
      have b : |(49 : ℝ) / 100| ≤ omegaMax := by
        rw [abs_of_nonneg (by norm_num)]
        exact le_trans (by norm_num) one_le_omegaMax
      obtain ⟨f, -⟩ := lit_val M b
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin f
      rw [ey]
      exact trivial
    unfold allFaults
    simp only [p1, p2, p3, p4, maxs, List.foldl_nil]
    simp [faults, le12, litc.1, l49]
  · refine ⟨fun i e => ?_, ?_, ?_, fun _ => Or.inl rfl, fun i k => absurd k (by simp [onePiece]),
      fun i k => absurd k (by simp [onePiece])⟩
    · simp [onePiece, boundary_value]
    · show |float64One.val - 1| ≤ 2 * u * 1
      rw [one, sub_self, abs_zero]; linarith
    · norm_num

end checks.data_conditions

#print axioms checks.data_conditions.holds_piece_verdict.core
