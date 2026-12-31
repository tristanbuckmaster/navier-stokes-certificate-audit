import Audit.Common.Prog
import Audit.Common.Float
import Audit.Common.Library
import NSOrbit.Proofs.KitFloat

/-!
# `final.py`

Page: `final.md`. `upper_end`, `gather` (one step), `pin_charge`, `last_inequalities`.

The last two compute in the balls of Arb. The standing fact used is: every ball contains the exact result, and a
comparison is true only if it holds for all numbers of the balls (`Assumptions.md`, section 5). So an input is a point
of its stored ball (the theorems hold for every choice of points), and a ball whose size the program reads (an upper
end, a test) stays a ball or becomes "any number on the right side".

The supporting theorems about `upperDecimal` (RND-313) and about the parameters of the weights (RND-565) do not say what
`upper_end` does, so they are not used: the proof is new and uses only the facts on rounding of `KitFloat`.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Classical

namespace final

/-- `int.bit_length` of `man`. -/
def bit_length (man : ℤ) : ℤ := (Nat.size man.natAbs : ℤ)

/-- `float(q)` of an exact fraction (Python; `Assumptions.md`, section 8, L10): one of the two doubles next to `q`,
that is a double with no other double strictly between it and `q`; or an overflow (`none`). Nothing is assumed about
when the overflow happens. -/
def float_of_fraction (q : ℝ) : Prog (Option Float64Val) :=
  Prog.any fun r => ∀ x, r = some x →
    ∃ y : ℝ, ∃ hy : IsFloat64 y, x = .finite y hy ∧ ∀ z : ℝ, IsFloat64 z → ¬ (min y q < z ∧ z < max y q)

theorem float_of_fraction.exists_result (q : ℝ) : ∃ r, r ∈ float_of_fraction q :=
  ⟨none, fun _ h => by simp at h⟩

/-- `math.nextafter(y, inf)` of a finite double `y`: the least double above `y`, or `+∞`. All doubles are multiples of
`etaMin`, so this is `y + etaMin` rounded upwards. -/
noncomputable def nextafter_inf (M : ArithModel) (y : ℝ) : Float64Val := roundRUVal M.ru M.ru_mem (y + etaMin)

/-- `final.upper_end`, lines 76-92. `v` is `none` if the ball is not finite; else it is `(man, exp)` of `man_exp()` of
the upper end of the ball. The number `-0.0` of line 86 is `float64Zero`: the sign of zero is not kept. -/
noncomputable irreducible_def upper_end (M : ArithModel) (v : Option (ℤ × ℤ)) : Prog Float64Val :=
  match v with
  | none => pure .posInf
  | some (man, exp) =>
    if man = 0 then pure float64Zero
    else if 1100 < exp + bit_length man then
      pure (if 0 < man then .posInf else .finite (-omegaMax) isFloat64_neg_omegaMax)
    else if exp + bit_length man < -1100 then
      pure (if 0 < man then lit M etaMin else float64Zero)
    else do
      let x ← float_of_fraction ((man : ℝ) * (2 : ℝ) ^ exp)
      match x with
      | none => pure .posInf
      | some x => pure (if ¬ x.IsFin ∨ (man : ℝ) * (2 : ℝ) ^ exp ≤ x.val then x else nextafter_inf M x.val)

theorem upper_end.exists_result (M : ArithModel) (v : Option (ℤ × ℤ)) : ∃ E, E ∈ upper_end M v := by
  rw [upper_end_def]
  rcases v with _ | ⟨man, exp⟩
  · exact Prog.exists_pure _
  dsimp only
  split_ifs <;> try exact Prog.exists_pure _
  all_goals
    refine Prog.exists_bind (float_of_fraction.exists_result _) fun x _ => ?_
    cases x <;> exact Prog.exists_pure _

/-! ### The size of `man * 2 ^ exp` -/

private lemma abs_scaled (man exp : ℤ) : |(man : ℝ) * (2 : ℝ) ^ exp| = (man.natAbs : ℝ) * (2 : ℝ) ^ exp := by
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ exp by positivity), Nat.cast_natAbs, Int.cast_abs]

private lemma scaled_lt (man exp : ℤ) : |(man : ℝ) * (2 : ℝ) ^ exp| < (2 : ℝ) ^ (exp + bit_length man) := by
  have h : (man.natAbs : ℝ) < (2 : ℝ) ^ Nat.size man.natAbs := by exact_mod_cast Nat.lt_size_self man.natAbs
  rw [abs_scaled, add_comm, bit_length, zpow_add₀ (two_ne_zero' ℝ), zpow_natCast]
  exact mul_lt_mul_of_pos_right h (by positivity)

private lemma le_scaled {man : ℤ} (h : man ≠ 0) (exp : ℤ) :
    (2 : ℝ) ^ (exp + bit_length man - 1) ≤ |(man : ℝ) * (2 : ℝ) ^ exp| := by
  have hn : man.natAbs ≠ 0 := by simpa using h
  have hs : 0 < Nat.size man.natAbs := Nat.size_pos.2 (Nat.pos_of_ne_zero hn)
  have h2 : 2 ^ (Nat.size man.natAbs - 1) ≤ man.natAbs := Nat.lt_size.1 (by omega)
  have h3 : (2 : ℝ) ^ (Nat.size man.natAbs - 1) ≤ (man.natAbs : ℝ) := by exact_mod_cast h2
  have e : exp + bit_length man - 1 = ((Nat.size man.natAbs - 1 : ℕ) : ℤ) + exp := by
    rw [bit_length, Nat.cast_sub hs]; push_cast; ring
  rw [abs_scaled, e, zpow_add₀ (two_ne_zero' ℝ), zpow_natCast]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

private lemma isFloat64_etaMin : IsFloat64 etaMin := isFloat64_zpow (by norm_num) (by norm_num)

private lemma lit_etaMin (M : ArithModel) : lit M etaMin = .finite etaMin isFloat64_etaMin :=
  roundRNVal_eq_self M isFloat64_etaMin

/-- The last branch: the double next to the exact end, one step up if it lies below. -/
private lemma step_up (M : ArithModel) {q : ℝ} {x : Float64Val} (h : some x ∈ float_of_fraction q) :
    let E := if ¬ x.IsFin ∨ q ≤ x.val then x else nextafter_inf M x.val
    E = .posInf ∨ E.IsFin ∧ q ≤ E.val := by
  obtain ⟨y, hy, rfl, next⟩ := h x rfl
  intro E
  have fin : (Float64Val.finite y hy).IsFin := trivial
  have val : (Float64Val.finite y hy).val = y := rfl
  by_cases hq : q ≤ y
  · have hE : E = .finite y hy := if_pos (Or.inr hq)
    exact Or.inr (hE ▸ ⟨fin, hq⟩)
  have hE : E = nextafter_inf M y := if_neg (by
    rintro (c | c)
    · exact c fin
    · exact hq c)
  rw [hE]
  have yq : y < q := lt_of_not_ge hq
  have η0 : 0 < etaMin := etaMin_pos
  have ylow : -omegaMax ≤ y := (abs_le.1 hy.2).1
  have ru_ge : y + etaMin ≤ M.ru (y + etaMin) := M.ru_ge _
  -- a double at or above `y + etaMin` is above `y`, so not below `q`
  have above : |M.ru (y + etaMin)| ≤ omegaMax → q ≤ M.ru (y + etaMin) := fun hb => by
    by_contra hc
    refine next _ ⟨M.ru_mem _, hb⟩ ⟨?_, ?_⟩
    · rw [min_eq_left yq.le]; linarith
    · rw [max_eq_right yq.le]; exact lt_of_not_ge hc
  unfold nextafter_inf roundRUVal
  split_ifs with h1 h2
  · exact Or.inr ⟨trivial, above h1⟩
  · exact Or.inl rfl
  · exact absurd (abs_le.2 ⟨by linarith, ru_le_of_le M isFloat64Unbounded_omegaMax (le_of_not_gt h2)⟩) h1

/-- Every finite double is a whole multiple of `etaMin`. -/
private lemma eta_multiple {x : ℝ} (hx : IsFloat64Unbounded x) : ∃ a : ℤ, x = a * etaMin := by
  obtain ⟨m, e, -, he, rfl⟩ := hx
  refine ⟨m * 2 ^ (e + 1074).toNat, ?_⟩
  have h : (2 : ℝ) ^ e = 2 ^ (e + 1074).toNat * etaMin := by
    have n : ((e + 1074).toNat : ℤ) = e + 1074 := Int.toNat_of_nonneg (by omega)
    unfold etaMin
    rw [← zpow_natCast, n, ← zpow_add₀ (two_ne_zero' ℝ)]
    congr 1
    ring
  push_cast
  rw [h, mul_assoc]

/-- The last branch, in full: with a neighbour `y` of `q` from the conversion, `+∞` comes only for `q > Ω`, and a finite
result is the smallest double not below `q` (if the conversion returns `q` itself when `q` is a double). -/
private lemma last_branch (M : ArithModel) {q : ℝ} {x : Float64Val} (h : some x ∈ float_of_fraction q) {E : Float64Val}
    (e : E = if ¬ x.IsFin ∨ q ≤ x.val then x else nextafter_inf M x.val) :
    (E = .posInf → omegaMax < q) ∧ (E.IsFin → (IsFloat64 q → x.val = q) →
      IsFloat64 E.val ∧ q ≤ E.val ∧ ∀ z : ℝ, IsFloat64 z → q ≤ z → E.val ≤ z) := by
  have up := step_up M h
  dsimp only at up
  rw [← e] at up
  obtain ⟨y, hy, rfl, next⟩ := h x rfl
  have fin : (Float64Val.finite y hy).IsFin := trivial
  have val : (Float64Val.finite y hy).val = y := rfl
  by_cases hq : q ≤ y
  · have hE : E = .finite y hy := e.trans (if_pos (Or.inr hq))
    refine ⟨fun c => by rw [hE] at c; exact Float64Val.noConfusion c, fun _ exact_ => ?_⟩
    rw [hE, val]
    refine ⟨hy, hq, fun z hz hqz => ?_⟩
    by_contra hc
    rcases hqz.lt_or_eq with lt | rfl
    · exact next z hz ⟨by rw [min_eq_right hq]; exact lt, by rw [max_eq_left hq]; exact lt_of_not_ge hc⟩
    · exact hc (le_of_eq (val ▸ exact_ hz))
  have yq : y < q := lt_of_not_ge hq
  have hE : E = nextafter_inf M y := e.trans (if_neg (by
    rintro (c | c)
    · exact c fin
    · exact hq c))
  -- a double above `y` is at least `y + etaMin`
  have gap : ∀ z : ℝ, IsFloat64 z → y < z → y + etaMin ≤ z := fun z hz yz => by
    obtain ⟨a, ha⟩ := eta_multiple hy.1
    obtain ⟨b, hb⟩ := eta_multiple hz.1
    have e0 := etaMin_pos
    rw [ha, hb] at yz ⊢
    have ab : a < b := by exact_mod_cast lt_of_mul_lt_mul_right yz e0.le
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast ab
    calc (a : ℝ) * etaMin + etaMin = ((a : ℝ) + 1) * etaMin := by ring
      _ ≤ b * etaMin := mul_le_mul_of_nonneg_right this e0.le
  have ylow : -omegaMax ≤ y := (abs_le.1 hy.2).1
  have e0 := etaMin_pos
  have ru_ge : y + etaMin ≤ M.ru (y + etaMin) := M.ru_ge _
  constructor
  · intro c
    rw [hE] at c
    unfold nextafter_inf roundRUVal at c
    split_ifs at c with h1 h2
    by_contra hc
    have top : IsFloat64 omegaMax := by
      refine ⟨isFloat64Unbounded_omegaMax, ?_⟩
      rw [abs_of_nonneg omegaMax_nonneg]
    have := gap omegaMax top (lt_of_lt_of_le yq (le_of_not_gt hc))
    exact absurd this (not_le.2 h2)
  · intro f _
    have val' : E.val = M.ru (y + etaMin) ∧ |M.ru (y + etaMin)| ≤ omegaMax := by
      rw [hE] at f ⊢
      unfold nextafter_inf roundRUVal at f ⊢
      split_ifs at f ⊢ with h1 h2
      · exact ⟨rfl, h1⟩
      · exact f.elim
      · exact absurd (abs_le.2 ⟨by linarith, ru_le_of_le M isFloat64Unbounded_omegaMax (le_of_not_gt h2)⟩) h1
    have qE : q ≤ E.val := by
      rcases up with c | c
      · rw [c] at f; exact f.elim
      · exact c.2
    refine ⟨val'.1 ▸ ⟨M.ru_mem _, val'.2⟩, qE, fun z hz hqz => ?_⟩
    rw [val'.1]
    exact ru_le_of_le M hz.1 (gap z hz (lt_of_lt_of_le yq hqz))

/-- `upper_end`. The only assumption is that `man * 2 ^ exp` is not below any point `x` of the ball (`final.md`:
specification of Arb). The result is never "not a number"; it is `+∞` if the ball is not finite; else it is `+∞` or a
finite number not below `x`. Then the branches of the page. In the last one the conversion gives `c`, one of the two
doubles next to `q = man * 2 ^ exp`, or overflows (`x = none`, then `E = +∞`): `+∞` comes besides only for `q > Ω`; and if
the conversion returns `q` itself when `q` is a double (the nearest double, L10), a finite `E` is the smallest double not
below `q`, so for `|q| < etaMin` it is `etaMin` or `0`. -/
theorem upper_end.contract (M : ArithModel) (v : Option (ℤ × ℤ)) (E : Float64Val) (out : E ∈ upper_end M v) :
    E ≠ .nan ∧ (v = none → E = .posInf) ∧
    ∀ man exp, v = some (man, exp) →
      (∀ x : ℝ, x ≤ (man : ℝ) * (2 : ℝ) ^ exp → E = .posInf ∨ E.IsFin ∧ x ≤ E.val) ∧
      (man = 0 → E = float64Zero) ∧
      (man ≠ 0 → 1100 < exp + bit_length man →
        E = if 0 < man then .posInf else .finite (-omegaMax) isFloat64_neg_omegaMax) ∧
      (man ≠ 0 → exp + bit_length man < -1100 → E = if 0 < man then lit M etaMin else float64Zero) ∧
      (man ≠ 0 → -1100 ≤ exp + bit_length man → exp + bit_length man ≤ 1100 →
        ∃ x, x ∈ float_of_fraction ((man : ℝ) * (2 : ℝ) ^ exp) ∧ (x = none → E = .posInf) ∧
          ∀ c, x = some c → (E = .posInf → omegaMax < (man : ℝ) * (2 : ℝ) ^ exp) ∧
            (E.IsFin → (IsFloat64 ((man : ℝ) * (2 : ℝ) ^ exp) → c.val = (man : ℝ) * (2 : ℝ) ^ exp) →
              (man : ℝ) * (2 : ℝ) ^ exp ≤ E.val ∧
              (∀ z : ℝ, IsFloat64 z → (man : ℝ) * (2 : ℝ) ^ exp ≤ z → E.val ≤ z) ∧
              (|(man : ℝ) * (2 : ℝ) ^ exp| < etaMin → E.val = if 0 < man then etaMin else 0))) := by
  -- it is enough to show the last part: it gives `E ≠ nan`
  suffices main : (v = none → E = .posInf) ∧ ∀ man exp, v = some (man, exp) →
      (E = .posInf ∨ E.IsFin ∧ (man : ℝ) * (2 : ℝ) ^ exp ≤ E.val) ∧
      (man = 0 → E = float64Zero) ∧
      (man ≠ 0 → 1100 < exp + bit_length man →
        E = if 0 < man then .posInf else .finite (-omegaMax) isFloat64_neg_omegaMax) ∧
      (man ≠ 0 → exp + bit_length man < -1100 → E = if 0 < man then lit M etaMin else float64Zero) ∧
      (man ≠ 0 → -1100 ≤ exp + bit_length man → exp + bit_length man ≤ 1100 →
        ∃ x, x ∈ float_of_fraction ((man : ℝ) * (2 : ℝ) ^ exp) ∧ (x = none → E = .posInf) ∧
          ∀ c, x = some c → (E = .posInf → omegaMax < (man : ℝ) * (2 : ℝ) ^ exp) ∧
            (E.IsFin → (IsFloat64 ((man : ℝ) * (2 : ℝ) ^ exp) → c.val = (man : ℝ) * (2 : ℝ) ^ exp) →
              (man : ℝ) * (2 : ℝ) ^ exp ≤ E.val ∧
              (∀ z : ℝ, IsFloat64 z → (man : ℝ) * (2 : ℝ) ^ exp ≤ z → E.val ≤ z) ∧
              (|(man : ℝ) * (2 : ℝ) ^ exp| < etaMin → E.val = if 0 < man then etaMin else 0))) by
    refine ⟨?_, main.1, fun man exp h => ?_⟩
    · rcases v with _ | ⟨man, exp⟩
      · rw [main.1 rfl]; simp
      · rcases (main.2 man exp rfl).1 with h | h
        · rw [h]; simp
        · intro hn; rw [hn] at h; exact h.1
    · obtain ⟨c, rest⟩ := main.2 man exp h
      exact ⟨fun x hx => c.imp id fun c => ⟨c.1, hx.trans c.2⟩, rest⟩
  rw [upper_end_def] at out
  refine ⟨fun h => by subst h; exact out, fun man exp h => ?_⟩
  subst h
  dsimp only at out
  by_cases h0 : man = 0
  · rw [if_pos h0] at out
    refine ⟨Or.inr ?_, fun _ => out, fun h => (h h0).elim, fun h => (h h0).elim, fun h => (h h0).elim⟩
    rw [Prog.mem_pure.1 out, h0]
    exact ⟨trivial, by simp [float64Zero, Float64Val.val]⟩
  rw [if_neg h0] at out
  have pos_of : 0 < man → 0 < (man : ℝ) * (2 : ℝ) ^ exp := fun h =>
    mul_pos (by exact_mod_cast h) (by positivity)
  have neg_of : ¬ 0 < man → (man : ℝ) * (2 : ℝ) ^ exp < 0 := fun h =>
    mul_neg_of_neg_of_pos (by exact_mod_cast lt_of_le_of_ne (not_lt.1 h) h0) (by positivity)
  by_cases big : 1100 < exp + bit_length man
  · rw [if_pos big] at out
    have e := Prog.mem_pure.1 out
    refine ⟨?_, fun h => (h0 h).elim, fun _ _ => e, fun _ h => by omega, fun _ _ h => by omega⟩
    rw [e]
    split_ifs with hm
    · exact Or.inl rfl
    refine Or.inr ⟨trivial, ?_⟩
    change _ ≤ -omegaMax
    have h1 := le_scaled h0 exp
    rw [abs_of_neg (neg_of hm)] at h1
    have h2 : (2 : ℝ) ^ (1024 : ℤ) ≤ (2 : ℝ) ^ (exp + bit_length man - 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : omegaMax ≤ (2 : ℝ) ^ (1024 : ℤ) := omegaMax_lt_two_zpow.le
    linarith
  rw [if_neg big] at out
  by_cases small : exp + bit_length man < -1100
  · rw [if_pos small] at out
    have e := Prog.mem_pure.1 out
    refine ⟨?_, fun h => (h0 h).elim, fun _ h => (big h).elim, fun _ _ => e, fun _ h => by omega⟩
    rw [e]
    refine Or.inr ?_
    split_ifs with hm
    · rw [lit_etaMin]
      refine ⟨trivial, ?_⟩
      change _ ≤ etaMin
      have h1 := scaled_lt man exp
      rw [abs_of_pos (pos_of hm)] at h1
      exact h1.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    · exact ⟨trivial, by simpa [float64Zero, Float64Val.val] using (neg_of hm).le⟩
  rw [if_neg small] at out
  obtain ⟨x, hx, out⟩ := Prog.mem_bind.1 out
  have ovf : x = none → E = .posInf := fun h => by subst h; exact out
  have branch : ∀ c, x = some c → E = if ¬ c.IsFin ∨ (man : ℝ) * (2 : ℝ) ^ exp ≤ c.val then c
      else nextafter_inf M c.val := fun c h => by subst h; exact Prog.mem_pure.1 out
  refine ⟨?_, fun h => (h0 h).elim, fun _ h => (big h).elim, fun _ h => (small h).elim, fun _ _ _ =>
    ⟨x, hx, ovf, fun c hc => ?_⟩⟩
  · rcases x with _ | c
    · exact Or.inl (ovf rfl)
    · rw [branch c rfl]; exact step_up M hx
  obtain ⟨top, rest⟩ := last_branch M (hc ▸ hx) (branch c hc)
  refine ⟨top, fun f exact_ => ?_⟩
  obtain ⟨dbl, qE, least⟩ := rest f exact_
  refine ⟨qE, least, fun tiny => ?_⟩
  obtain ⟨a, ha⟩ := eta_multiple dbl.1
  have e0 := etaMin_pos
  have t := abs_lt.1 tiny
  split_ifs with hm
  · refine le_antisymm (least _ isFloat64_etaMin ((le_abs_self _).trans tiny.le)) ?_
    have q0 := pos_of hm
    have a0 : (0 : ℝ) < a := pos_of_mul_pos_left (ha ▸ lt_of_lt_of_le q0 qE) e0.le
    have a1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 0 < a by exact_mod_cast a0)
    rw [ha]; exact le_mul_of_one_le_left e0.le a1
  · have z : IsFloat64 (0 : ℝ) := by simpa using isFloat64_natCast (n := 0) (by norm_num)
    refine le_antisymm (least 0 z (neg_of hm).le) ?_
    have h1 : -etaMin < (a : ℝ) * etaMin := ha ▸ lt_of_lt_of_le t.1 qE
    have a1 : (-1 : ℝ) < a := lt_of_mul_lt_mul_right (by rwa [neg_one_mul]) e0.le
    have a0 : (0 : ℝ) ≤ a := by exact_mod_cast (show 0 ≤ a by
      have : (-1 : ℤ) < a := by exact_mod_cast a1
      omega)
    rw [ha]; exact mul_nonneg a0 e0.le

/-! ## `gather` -/

/-- `final.gather`, ONE STEP (`LEAN_SCOPE.md`), line 178: each entry of the Gram matrix `GH` (the exact value of the stored
number) is made a double (`float`, the nearest one: `lit M`) and written as the short text `shortest` of that double.
The result is the exact value of that text, which `pin_charge` reads. -/
noncomputable def gather {ι : Type} (M : ArithModel) (shortest : Float64Val → ℝ) (GH : ι → ι → ℝ) : ι → ι → ℝ :=
  fun i j => shortest (lit M (GH i j))

/-- A double written with an exponent as small as possible. -/
private lemma normal_form : ∀ (k : ℕ) (m : ℤ), |m| ≤ 2 ^ 53 - 1 →
    ∃ m' e' : ℤ, |m'| ≤ 2 ^ 53 - 1 ∧ -1074 ≤ e' ∧ (m : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 1074) = m' * (2 : ℝ) ^ e' ∧
      (2 ^ 52 ≤ |m'| ∨ e' = -1074) := by
  intro k
  induction k with
  | zero => exact fun m hm => ⟨m, -1074, hm, le_rfl, by norm_num, Or.inr rfl⟩
  | succ k ih =>
    intro m hm
    by_cases h : 2 ^ 52 ≤ |m|
    · exact ⟨m, ((k + 1 : ℕ) : ℤ) - 1074, hm, by omega, rfl, Or.inl h⟩
    have h2 : |2 * m| ≤ 2 ^ 53 - 1 := by
      rw [abs_mul, abs_two]; omega
    obtain ⟨m', e', a, b, c, d⟩ := ih (2 * m) h2
    refine ⟨m', e', a, b, ?_, d⟩
    rw [← c, show (((k + 1 : ℕ) : ℤ) - 1074) = ((k : ℤ) - 1074) + 1 by push_cast; ring,
      zpow_add_one₀ (two_ne_zero' ℝ)]
    push_cast; ring

private lemma unbounded_next {m e : ℤ} (hm : |m| ≤ 2 ^ 53) (he : -1074 ≤ e) :
    IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ e) := by
  rcases eq_or_lt_of_le hm with h | h
  · rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2 ^ 53)).1 h with h | h
    · refine ⟨2 ^ 52, e + 1, by norm_num, by omega, ?_⟩
      rw [h, zpow_add_one₀ (two_ne_zero' ℝ)]; push_cast; ring
    · refine ⟨-2 ^ 52, e + 1, by norm_num, by omega, ?_⟩
      rw [h, zpow_add_one₀ (two_ne_zero' ℝ)]; push_cast; ring
  · exact ⟨m, e, by omega, he, rfl⟩

/-- Every number that rounds to the double `g` is within `u |g| + η/2` of `g`. -/
private lemma near_float (M : ArithModel) {g d : ℝ} (hg : IsFloat64 g) (h : M.rn d = g) :
    |d - g| ≤ u * |g| + etaMin / 2 := by
  obtain ⟨m0, e0, hm0, he0, rfl⟩ := hg.1
  obtain ⟨m, e, hm, he, eq, big⟩ := normal_form (e0 + 1074).toNat m0 hm0
  rw [show ((((e0 + 1074).toNat : ℕ) : ℤ) - 1074) = e0 by omega] at eq
  rw [eq] at h ⊢
  have p : (0 : ℝ) < 2 ^ e := zpow_pos two_pos _
  have one : |(1 : ℤ)| = 1 := by norm_num
  have n1 := M.rn_nearest d _ (unbounded_next (m := m + 1) (by have := abs_add_le m 1; omega) he)
  have n2 := M.rn_nearest d _ (unbounded_next (m := m - 1) (by have := abs_sub m 1; omega) he)
  rw [h] at n1 n2
  push_cast at n1 n2
  set t := d - (m : ℝ) * 2 ^ e with ht
  have a1 : |(m : ℝ) * 2 ^ e - d| = |t| := by rw [ht, abs_sub_comm]
  have a2 : ((m : ℝ) + 1) * 2 ^ e - d = 2 ^ e - t := by rw [ht]; ring
  have a3 : ((m : ℝ) - 1) * 2 ^ e - d = -(2 ^ e + t) := by rw [ht]; ring
  rw [a1, a2] at n1
  rw [a1, a3, abs_neg] at n2
  have s1 := sq_le_sq.2 n1
  have s2 := sq_le_sq.2 n2
  have half : |t| ≤ 2 ^ e / 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  refine half.trans ?_
  rcases big with big | low
  · have h1 : (2 : ℝ) ^ 52 ≤ |(m : ℝ)| := by exact_mod_cast big
    have h2 : u * 2 ^ 52 = 1 / 2 := by rw [u_eq]; norm_num
    have h3 : (1 / 2 : ℝ) * 2 ^ e ≤ u * |(m : ℝ) * 2 ^ e| := by
      rw [abs_mul, abs_of_pos p, ← h2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 p.le) u_nonneg
    linarith [etaMin_nonneg]
  · have h1 : (2 : ℝ) ^ e = etaMin := by rw [low]; rfl
    have h2 : 0 ≤ u * |(m : ℝ) * 2 ^ e| := mul_nonneg u_nonneg (abs_nonneg _)
    linarith

/-- `gather`, the step of line 178.

Hypotheses:
* `stored`: the stored entries are doubles (`holds/stage.py:71` writes each with its exact value);
* `text`: the specification of Python: the short text of a finite double is read back as the same double, and the text
  of 0 is 0.

Concludes, for the new entries: each differs from the stored one by at most `u |GH| + 2^-1075`; equal entries stay
equal (so a symmetric matrix stays symmetric); signs and zeros do not change. -/
theorem gather.contract (M : ArithModel) {ι : Type} (shortest : Float64Val → ℝ) (GH : ι → ι → ℝ)
    (stored : ∀ i j, IsFloat64 (GH i j))
    (text : ∀ x : Float64Val, x.IsFin → lit M (shortest x) = x ∧ (x.val = 0 → shortest x = 0)) :
    (∀ i j, |gather M shortest GH i j - GH i j| ≤ u * |GH i j| + etaMin / 2) ∧
    (∀ i j k l, GH i j = GH k l → gather M shortest GH i j = gather M shortest GH k l) ∧
    (∀ i j, (0 < GH i j → 0 < gather M shortest GH i j) ∧ (GH i j < 0 → gather M shortest GH i j < 0) ∧
      (GH i j = 0 → gather M shortest GH i j = 0)) := by
  have back : ∀ i j, M.rn (gather M shortest GH i j) = GH i j ∧ (GH i j = 0 → gather M shortest GH i j = 0) := by
    intro i j
    have e : lit M (GH i j) = .finite (GH i j) (stored i j) := roundRNVal_eq_self M (stored i j)
    have t := text (lit M (GH i j)) (by rw [e]; trivial)
    have d : gather M shortest GH i j = shortest (lit M (GH i j)) := rfl
    rw [← d] at t
    have f : (lit M (gather M shortest GH i j)).IsFin := by rw [t.1, e]; trivial
    have v : (lit M (gather M shortest GH i j)).val = M.rn (gather M shortest GH i j) := roundRNVal_val M f
    rw [t.1, e] at v
    exact ⟨v.symm, fun h => t.2 (by rw [e]; exact h)⟩
  refine ⟨fun i j => near_float M (stored i j) (back i j).1, fun i j k l h => ?_, fun i j => ⟨?_, ?_, (back i j).2⟩⟩
  · unfold gather; rw [h]
  · intro h
    by_contra c
    have := rn_nonpos M (not_lt.1 c)
    rw [(back i j).1] at this
    linarith
  · intro h
    by_contra c
    have := rn_nonneg M (not_lt.1 c)
    rw [(back i j).1] at this
    linarith

/-- The assumption `text` of `gather.contract` can be met. -/
example (M : ArithModel) : ∃ shortest : Float64Val → ℝ,
    ∀ x : Float64Val, x.IsFin → lit M (shortest x) = x ∧ (x.val = 0 → shortest x = 0) := by
  refine ⟨Float64Val.val, fun x hx => ⟨?_, id⟩⟩
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hx
  exact roundRNVal_eq_self M hv

/-! ## `pin_charge` -/

/-- The quadratic form `c^T G c`. -/
def gram_form {k : ℕ} (G : Fin k → Fin k → ℝ) (c : Fin k → ℝ) : ℝ := ∑ i, ∑ l, c i * G i l * c l

/-- The inner function `root`, lines 489-490: the root of the upper end `U` of the ball of `y`, and 0 if `U` is not
positive. (`√U` of Lean is 0 for `U ≤ 0`.) The result is any such number with `U ≥ y`. -/
def pin_charge.root (y : ℝ) : Prog ℝ := Prog.any fun r => ∃ U, y ≤ U ∧ r = √U

/-- `final.pin_charge`, lines 472-493, for one row `coupling` of the couplings. `G` is the Gram matrix as `gather`
hands it on, `w0` the ball of line 511. The test of the quadratic form (line 488, "not certainly negative") says nothing
about the exact numbers and is left out. -/
noncomputable def pin_charge {k : ℕ} (c_norm eps_chi w0 : ℝ) (G : Fin k → Fin k → ℝ) (coupling : Fin k → ℝ)
    (E_T round_Xi2 round_Xh : ℝ) : Prog Arb := do
  let charge := c_norm * eps_chi / √w0
  Prog.require (0 ≤ E_T ∧ 0 ≤ round_Xi2 ∧ 0 ≤ round_Xh ∧ ∀ i, 0 ≤ G i i)
  let coupling_square := ∑ i, coupling i ^ 2
  let form := gram_form G coupling + 1 / 10 ^ 9 * (∑ i, G i i) * coupling_square
  let r1 ← pin_charge.root form
  let r2 ← pin_charge.root (coupling_square * E_T)
  let r3 ← pin_charge.root (coupling_square * round_Xi2)
  let r4 ← pin_charge.root coupling_square
  Arb.of (min charge (1001 / 1000 * (r1 + r2) + r3 + r4 * round_Xh / √w0))

/-- What the other stages and the tests supply to `pin_charge` (page, *Assumes*). `GH` is the stored Gram matrix, `G0`
the exact one, `N_D` the norm of the difference of the pins for this row, `rho_star` the bound of the rounding of the
stored columns. -/
structure pin_charge.Supplied {k : ℕ} (c_norm eps_chi w0 : ℝ) (G : Fin k → Fin k → ℝ) (coupling : Fin k → ℝ)
    (E_T round_Xi2 round_Xh : ℝ) (GH G0 : Fin k → Fin k → ℝ) (N_D rho_star : ℝ) : Prop where
  /-- line 517 -/
  w0_pos : 0 < w0
  /-- lines 540-541 (`eps_chi` is not negative) -/
  eps_nonneg : 0 ≤ eps_chi
  /-- `adjoint/adjoint_stage.py:227-228` -/
  norm_bound : √(∑ i, coupling i ^ 2) ≤ c_norm
  /-- `merge_parts`, `holds/merge.py`, conclusion 3, first bound -/
  column : √w0 * N_D + √(∑ i, coupling i ^ 2) * rho_star ≤ √(∑ i, coupling i ^ 2) * eps_chi
  /-- the same, second bound -/
  values : √w0 * N_D + √(∑ i, coupling i ^ 2) * rho_star
    ≤ √w0 * (1001 / 1000 * (√(gram_form G0 coupling) + √((∑ i, coupling i ^ 2) * E_T))
        + √((∑ i, coupling i ^ 2) * round_Xi2)) + √(∑ i, coupling i ^ 2) * round_Xh
  /-- a Gram matrix is symmetric and has no negative value -/
  exact_sym : ∀ i l, G0 i l = G0 l i
  exact_nonneg : ∀ x, 0 ≤ gram_form G0 x
  /-- `holds/merge.py:108` -/
  stored_sym : ∀ i l, GH i l = GH l i
  /-- `merge_parts`, conclusion 2, with the test `checks/clauses.py:939-943` (later test) -/
  sum_error : ∀ x : Fin k → ℝ, |gram_form G0 x - gram_form GH x| ≤ 53 / 10 ^ 12 * (∑ i, GH i i) * ∑ i, x i ^ 2
  /-- `gather.contract` -/
  printed : ∀ i l, |G i l - GH i l| ≤ u * |GH i l| + etaMin / 2
  /-- the test `checks/clauses.py:937-939` (later test) -/
  trace : 18 / 10 ^ 5 < ∑ i, GH i i
  /-- `defect/ranges.py:260` -/
  size : k ≤ 1000

private lemma gram_form_sub {k : ℕ} (G H : Fin k → Fin k → ℝ) (x : Fin k → ℝ) :
    gram_form (fun i l => G i l - H i l) x = gram_form G x - gram_form H x := by
  unfold gram_form
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private lemma gram_form_two {k : ℕ} (G : Fin k → Fin k → ℝ) (i l : Fin k) (a b : ℝ) :
    gram_form G (Pi.single i a + Pi.single l b)
      = a * G i i * a + a * G i l * b + b * G l i * a + b * G l l * b := by
  unfold gram_form
  simp [Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, Finset.sum_ite_eq']
  ring

private lemma square_two {k : ℕ} {i l : Fin k} (h : i ≠ l) (a b : ℝ) :
    ∑ j, (Pi.single i a + Pi.single l b : Fin k → ℝ) j ^ 2 = a ^ 2 + b ^ 2 := by
  have e : ∀ j, (Pi.single i a + Pi.single l b : Fin k → ℝ) j ^ 2
      = (if j = i then a ^ 2 else 0) + (if j = l then b ^ 2 else 0) := by
    intro j
    rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    all_goals ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The change from the stored Gram matrix to its short decimal text is paid by `10^-9 trace`. -/
theorem pin_charge.printed_pays {k : ℕ} {c_norm eps_chi w0 : ℝ} {G : Fin k → Fin k → ℝ} {coupling : Fin k → ℝ}
    {E_T round_Xi2 round_Xh : ℝ} {GH G0 : Fin k → Fin k → ℝ} {N_D rho_star : ℝ}
    (s : pin_charge.Supplied c_norm eps_chi w0 G coupling E_T round_Xi2 round_Xh GH G0 N_D rho_star)
    (x : Fin k → ℝ) : gram_form G0 x ≤ gram_form G x + 1 / 10 ^ 9 * (∑ i, G i i) * ∑ i, x i ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ i, GH i i := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i, x i ^ 2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 53 / 10 ^ 12 := ⟨_, rfl⟩
  have T0 : 18 / 10 ^ 5 < T := hT ▸ s.trace
  have Tpos : 0 ≤ T := le_of_lt (lt_trans (by norm_num) T0)
  have S0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun i _ => sq_nonneg _
  have δ0 : 0 ≤ δ := by rw [hδ]; norm_num
  have δT : 0 ≤ δ * T := mul_nonneg δ0 Tpos
  have kR : (k : ℝ) ≤ 1000 := by exact_mod_cast s.size
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have err : ∀ y : Fin k → ℝ, |gram_form (fun i l => G0 i l - GH i l) y| ≤ δ * T * ∑ i, y i ^ 2 := by
    intro y; rw [gram_form_sub, hδ, hT]; exact s.sum_error y
  -- every entry
  have entry : ∀ i l, |G0 i l - GH i l| ≤ δ * T := by
    intro i l
    by_cases h : i = l
    · subst h
      have a := err (Pi.single i 1 + Pi.single i 0)
      rw [gram_form_two] at a
      have z : (Pi.single i 1 + Pi.single i 0 : Fin k → ℝ) = Pi.single i 1 := by
        rw [Pi.single_zero, add_zero]
      have q : ∑ j, (Pi.single i 1 : Fin k → ℝ) j ^ 2 = 1 := by
        simp [Pi.single_apply, ite_pow, Finset.sum_ite_eq']
      rw [z, q] at a
      simpa using a
    have a := abs_le.1 (err (Pi.single i 1 + Pi.single l 1))
    have b := abs_le.1 (err (Pi.single i 1 + Pi.single l (-1)))
    rw [gram_form_two, square_two h] at a b
    rw [abs_le]
    have e1 := s.exact_sym l i
    have e2 := s.stored_sym l i
    rw [e1, e2] at a b
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have diag0 : ∀ i, 0 ≤ G0 i i := by
    intro i
    have a := s.exact_nonneg (Pi.single i 1 + Pi.single i 0)
    rw [gram_form_two] at a
    simpa using a
  have off : ∀ i l, |G0 i l| ≤ (G0 i i + G0 l l) / 2 := by
    intro i l
    by_cases h : i = l
    · subst h; rw [abs_of_nonneg (diag0 i)]; linarith
    have a := s.exact_nonneg (Pi.single i 1 + Pi.single l 1)
    have b := s.exact_nonneg (Pi.single i 1 + Pi.single l (-1))
    rw [gram_form_two] at a b
    rw [s.exact_sym l i] at a b
    rw [abs_le]
    constructor <;> linarith
  -- the traces
  have trace0 : ∑ i, G0 i i ≤ T + k * (δ * T) := by
    have : ∑ i, G0 i i ≤ ∑ i : Fin k, (GH i i + δ * T) :=
      Finset.sum_le_sum fun i _ => by linarith [(abs_le.1 (entry i i)).2]
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hT] at this
  have kδ : (k : ℝ) * δ ≤ 1 / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_right kR δ0
    exact this.trans (by rw [hδ]; norm_num)
  have kδT : (k : ℝ) * (δ * T) ≤ 1 / 10 ^ 6 * T := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right kδ Tpos
  have trace1 : ∑ i, G0 i i ≤ 2 * T := by linarith
  -- the sum of the moduli
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √S := ⟨_, rfl⟩
  have r0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  have rr : r * r = S := by rw [hr]; exact Real.mul_self_sqrt S0
  have xr : ∀ i, |x i| ≤ r := by
    intro i
    rw [hr, ← Real.sqrt_sq_eq_abs, hS]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ i, |x i| := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ i, |x i| * G0 i i := ⟨_, rfl⟩
  have A0 : 0 ≤ A := hA ▸ Finset.sum_nonneg fun i _ => abs_nonneg _
  have Ak : A ≤ k * r := by
    have : ∑ i, |x i| ≤ ∑ _i : Fin k, r := Finset.sum_le_sum fun i _ => xr i
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hA] at this
  have Dr : D ≤ r * (2 * T) := by
    have : ∑ i, |x i| * G0 i i ≤ ∑ i, r * G0 i i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (xr i) (diag0 i)
    rw [← Finset.mul_sum, ← hD] at this
    exact this.trans (mul_le_mul_of_nonneg_left trace1 r0)
  have D0 : 0 ≤ D := hD ▸ Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (diag0 i)
  have GHle : ∀ i l, |GH i l| ≤ (G0 i i + G0 l l) / 2 + δ * T := by
    intro i l
    have h := abs_sub_abs_le_abs_sub (GH i l) (G0 i l)
    rw [abs_sub_comm] at h
    linarith [entry i l, off i l]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = etaMin / 2 := ⟨_, rfl⟩
  have η0 : 0 ≤ η := by rw [hη]; exact div_nonneg etaMin_nonneg zero_le_two
  have term : ∀ i l, x i * (G i l - GH i l) * x l
      ≥ -(u * (|x i| * G0 i i * |x l| / 2 + |x i| * (|x l| * G0 l l) / 2 + δ * T * (|x i| * |x l|))
          + η * (|x i| * |x l|)) := by
    intro i l
    have h1 : |G i l - GH i l| ≤ u * ((G0 i i + G0 l l) / 2 + δ * T) + η :=
      (s.printed i l).trans (add_le_add (mul_le_mul_of_nonneg_left (GHle i l) u_nonneg) hη.ge)
    have h2 : |x i * (G i l - GH i l) * x l| ≤ |x i| * |x l| * (u * ((G0 i i + G0 l l) / 2 + δ * T) + η) := by
      rw [abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x l)))
      calc |x i| * |G i l - GH i l| * |x l| = |x i| * |x l| * |G i l - GH i l| := by ring
        _ ≤ _ := this
    refine le_trans (le_of_eq ?_) (neg_le_of_abs_le h2)
    ring
  have sum : gram_form G x - gram_form GH x ≥ -(u * (D * A + δ * T * (A * A)) + η * (A * A)) := by
    rw [← gram_form_sub]
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun l _ => term i l
    have e1 : ∑ i, ∑ l, |x i| * G0 i i * |x l| / 2 = D * A / 2 := by
      rw [hD, hA, Finset.sum_mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_div]
    have e2 : ∑ i, ∑ l, |x i| * (|x l| * G0 l l) / 2 = A * D / 2 := by
      rw [hD, hA, Finset.sum_mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_div]
    have e3 : ∑ i, ∑ l, δ * T * (|x i| * |x l|) = δ * T * (A * A) := by
      rw [hA, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    have e4 : ∑ i, ∑ l, η * (|x i| * |x l|) = η * (A * A) := by
      rw [hA, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    have e5 : ∑ i, ∑ l, -(u * (|x i| * G0 i i * |x l| / 2 + |x i| * (|x l| * G0 l l) / 2 + δ * T * (|x i| * |x l|))
          + η * (|x i| * |x l|))
        = -(u * (D * A / 2 + A * D / 2 + δ * T * (A * A)) + η * (A * A)) := by
      rw [← e1, ← e2, ← e3, ← e4]
      simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    rw [e5] at h
    refine le_trans (le_of_eq ?_) h
    ring
  have rT : 0 ≤ r * (2 * T) := mul_nonneg r0 (by linarith)
  have DA : D * A ≤ 2000 * (S * T) := by
    have := mul_le_mul Dr Ak A0 rT
    refine this.trans ?_
    have e : r * (2 * T) * (k * r) = 2 * k * (r * r * T) := by ring
    rw [e, rr]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg S0 Tpos)
  have AA : A * A ≤ 1000000 * S := by
    have := mul_le_mul Ak Ak A0 (mul_nonneg k0 r0)
    refine this.trans ?_
    have e : (k : ℝ) * r * (k * r) = k * k * (r * r) := by ring
    rw [e, rr]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul kR kR k0 (by norm_num)).trans (by norm_num)) S0
  -- the trace of the printed matrix
  have traceG : (1 - 4 * u) * T - 1000 * η ≤ ∑ i, G i i := by
    have h : ∀ i, GH i i - (u * (G0 i i + δ * T) + η) ≤ G i i := by
      intro i
      have h1 := (abs_le.1 (s.printed i i)).1
      have h2 : |GH i i| ≤ G0 i i + δ * T := (GHle i i).trans (le_of_eq (by ring))
      have h3 := mul_le_mul_of_nonneg_left h2 u_nonneg
      rw [← hη] at h1
      linarith
    have h' := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← hT] at h'
    have h1 : ∑ i, G0 i i + (k : ℝ) * (δ * T) ≤ 4 * T := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 u_nonneg
    have h3 := mul_le_mul_of_nonneg_right kR η0
    linarith
  have tiny : η ≤ 1 / 10 ^ 30 := by
    have h : etaMin ≤ (2 : ℝ) ^ (-100 : ℤ) := by
      unfold etaMin; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h' : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 / 10 ^ 30 := by norm_num
    rw [hη]; exact (div_le_self etaMin_nonneg one_le_two).trans (h.trans h')
  have δsmall : δ * T * (A * A) ≤ 100 * (S * T) := by
    have h1 := mul_le_mul_of_nonneg_left AA δT
    have h2 : δ * 1000000 ≤ 100 := by rw [hδ]; norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg S0 Tpos)
    nlinarith
  have cost : u * (D * A + δ * T * (A * A)) + η * (A * A) ≤ u * (2100 * (S * T)) + η * (1000000 * S) := by
    refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) u_nonneg) (mul_le_mul_of_nonneg_left AA η0)
  have main : δ * T + u * (2100 * T) + η * 1000000 ≤ 1 / 10 ^ 9 * ((1 - 4 * u) * T - 1000 * η) := by
    have hu : u ≤ 1 / 10 ^ 15 := u_le
    have h1 := mul_le_mul_of_nonneg_right hu Tpos
    rw [hδ]
    nlinarith
  have big := mul_le_mul_of_nonneg_right main S0
  have low := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left traceG (show (0 : ℝ) ≤ 1 / 10 ^ 9 by norm_num)) S0
  have first := (abs_le.1 (s.sum_error x)).2
  rw [← hT, ← hS, ← hδ] at first
  rw [← hS]
  linarith

theorem pin_charge.exists_result {k : ℕ} (c_norm eps_chi w0 : ℝ) (G : Fin k → Fin k → ℝ) (coupling : Fin k → ℝ)
    {E_T round_Xi2 round_Xh : ℝ} (tests : 0 ≤ E_T ∧ 0 ≤ round_Xi2 ∧ 0 ≤ round_Xh ∧ ∀ i, 0 ≤ G i i) :
    ∃ R, R ∈ pin_charge c_norm eps_chi w0 G coupling E_T round_Xi2 round_Xh := by
  have r : ∀ y, ∃ r, r ∈ pin_charge.root y := fun y => ⟨√y, y, le_rfl, rfl⟩
  unfold pin_charge
  refine Prog.exists_bind (Prog.exists_require tests) fun _ _ => ?_
  refine Prog.exists_bind (r _) fun _ _ => ?_
  refine Prog.exists_bind (r _) fun _ _ => ?_
  refine Prog.exists_bind (r _) fun _ _ => ?_
  refine Prog.exists_bind (r _) fun _ _ => ?_
  exact Arb.exists_of _

/-- `pin_charge`. The result is a ball that contains a number `≥ N_D + |c| rho_star / √w0`, where `c` is the row of the
couplings. The assumptions stand in `pin_charge.Supplied`. If the call returns, `E_T`, `R_2`, `r_X` and the diagonal of
`G` are not negative (lines 486-487). -/
theorem pin_charge.contract {k : ℕ} {c_norm eps_chi w0 : ℝ} {G : Fin k → Fin k → ℝ} {coupling : Fin k → ℝ}
    {E_T round_Xi2 round_Xh : ℝ} {GH G0 : Fin k → Fin k → ℝ} {N_D rho_star : ℝ}
    (s : pin_charge.Supplied c_norm eps_chi w0 G coupling E_T round_Xi2 round_Xh GH G0 N_D rho_star)
    (R : Arb) (out : R ∈ pin_charge c_norm eps_chi w0 G coupling E_T round_Xi2 round_Xh) :
    (0 ≤ E_T ∧ 0 ≤ round_Xi2 ∧ 0 ≤ round_Xh ∧ ∀ i, 0 ≤ G i i) ∧
    ∃ A, R.Contains A ∧ N_D + √(∑ i, coupling i ^ 2) * rho_star / √w0 ≤ A := by
  unfold pin_charge at out
  simp only [Prog.mem_bind, Prog.mem_require] at out
  obtain ⟨_, tests, r1, h1, r2, h2, r3, h3, r4, h4, out⟩ := out
  refine ⟨tests, _, out, ?_⟩
  set S := ∑ i, coupling i ^ 2 with hS
  have w : 0 < √w0 := Real.sqrt_pos.2 s.w0_pos
  have e : N_D + √S * rho_star / √w0 = (√w0 * N_D + √S * rho_star) / √w0 := by
    field_simp
  rw [e]
  have ge : ∀ {y r : ℝ}, r ∈ pin_charge.root y → ∀ z, z ≤ y → √z ≤ r := by
    rintro y r ⟨U, hU, rfl⟩ z hz
    exact Real.sqrt_le_sqrt (hz.trans hU)
  refine le_min ?_ ?_
  · refine div_le_div_of_nonneg_right ?_ w.le
    exact s.column.trans (mul_le_mul_of_nonneg_right s.norm_bound s.eps_nonneg)
  have a1 : √(gram_form G0 coupling) ≤ r1 := ge h1 _ (pin_charge.printed_pays s coupling)
  have a2 : √(S * E_T) ≤ r2 := ge h2 _ le_rfl
  have a3 : √(S * round_Xi2) ≤ r3 := ge h3 _ le_rfl
  have a4 : √S ≤ r4 := ge h4 _ le_rfl
  rw [div_le_iff₀ w]
  have v := s.values
  rw [← hS] at v
  refine v.trans ?_
  have x : √S * round_Xh ≤ r4 * round_Xh := mul_le_mul_of_nonneg_right a4 tests.2.2.1
  have y : √w0 * (1001 / 1000 * (√(gram_form G0 coupling) + √(S * E_T)) + √(S * round_Xi2))
      ≤ √w0 * (1001 / 1000 * (r1 + r2) + r3) :=
    mul_le_mul_of_nonneg_left (by linarith) w.le
  have z : (1001 / 1000 * (r1 + r2) + r3 + r4 * round_Xh / √w0) * √w0
      = √w0 * (1001 / 1000 * (r1 + r2) + r3) + r4 * round_Xh := by
    field_simp
  rw [z]
  linarith

/-- The assumptions of `pin_charge.contract` can be met: one component, the Gram matrix 1, the row 0. -/
example : pin_charge.Supplied (k := 1) 0 0 1 (fun _ _ => 1) (fun _ => 0) 0 0 0 (fun _ _ => 1) (fun _ _ => 1) 0 0 :=
  { w0_pos := one_pos
    eps_nonneg := le_rfl
    norm_bound := by simp
    column := by simp
    values := by simp [gram_form]
    exact_sym := fun _ _ => rfl
    exact_nonneg := fun x => by simpa [gram_form] using mul_self_nonneg (x 0)
    stored_sym := fun _ _ => rfl
    sum_error := fun x => by
      rw [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (by simp)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    printed := fun _ _ => by
      rw [sub_self, abs_zero]
      exact add_nonneg (mul_nonneg u_nonneg (abs_nonneg _)) (div_nonneg etaMin_nonneg zero_le_two)
    trace := by norm_num
    size := by norm_num }

/-! ## `last_inequalities`

An input is a point of its stored ball. Sums, products, quotients, roots and minima are then exact numbers. Where the
program reads the upper end of a ball (`root_up`, `square_up`, `pin_charge`, `r_inf`), the model takes any number on the
right side. The ball of `rho` and the balls of `pin_charge` stay balls, and a test holds for all their points. -/

/-- `FLOOR`, line 24. -/
noncomputable def FLOOR : ℝ := 1 / 10 ^ 20

/-- What the function reads from `q` and `p`, under the names of the program. `k` components, `L` blocks. The fields
`omega1_low`, `omega1_high` are those of the count, the weights, the exterior and (M3). `G` is the Gram matrix as
`gather` hands it on. `m2 n i l` is the pairing `m_(n, i l)`, read for `i ≤ l` (test of line 643: each pair once). -/
structure last_inequalities.Input (k L : ℕ) where
  (c w0 t tau c_mu mu sup_epsilon sup_grad_epsilon varkappa beta_c m : ℝ)
  (tl tau_rows_pi : Fin L → ℝ)
  (radius d_a s : Fin k → ℝ)
  (U couplings : Fin k → Fin k → ℝ)
  (omega1_low omega1_high : Fin 4 → ℝ)
  sobolev : Option ℝ
  (x_star x_star_box d_sup eps_chi gradW_lower d_grad d_0 g3 far_gradL3 far_sup gradWs_L3 sup_S tau_pi x_pi beta : ℝ)
  (gradU_L3 U_sup zeta_L2_sup zeta_L3_sup delta_adj c_norm e_row res m0 : Fin k → ℝ)
  m1 : Fin k → Fin k → ℝ
  m2 : Fin k → Fin k → Fin k → ℝ
  G : Fin k → Fin k → ℝ
  (E_T round_Xi2 round_Xh : ℝ)

namespace last_inequalities

variable {k L : ℕ} (X : Input k L)

/-- Line 519. -/
noncomputable def a : ℝ :=
  √((1 + X.sup_epsilon + X.sup_grad_epsilon / √X.w0) ^ 2 / X.c + X.varkappa / X.c_mu) + FLOOR

/-- Line 522. -/
noncomputable def omega_c : ℝ := X.beta_c / 2
/-- Line 523. -/
noncomputable def d_omega : ℝ := ∑ i, X.m * |X.d_a i| * X.radius i
/-- Line 525. -/
noncomputable def P : ℝ := 2 * Real.pi / (omega_c X - d_omega X)
/-- Line 526. -/
noncomputable def P_half : ℝ := P X / 2
/-- Line 535: the sharp constant of Sobolev, or the argument. -/
noncomputable def S_3 : ℝ := X.sobolev.getD (√((4 / √Real.pi) ^ ((2 : ℝ) / 3) / (3 * Real.pi)))
/-- Line 536. -/
noncomputable def L1_w : ℝ := (√(2 * Real.pi))⁻¹ * (√(2 * √X.w0))⁻¹
/-- Lines 537-539: `K_0`, `K_pi`, `K_2` before the division. -/
noncomputable def K_0_undivided : ℝ := a X / √X.c
noncomputable def K_pi_undivided : ℝ := √(X.tau * (1 + (1 / 2) ^ 18) / X.c)
noncomputable def K_2_undivided : ℝ := √(X.t / X.c)

/-- `over_box`, lines 464-469. -/
def over_box (values : Fin k → ℝ) (far : ℝ) : ℝ := (∑ i, X.radius i * values i) + far

/-- Line 554. -/
noncomputable def g3 : ℝ := min (X.g3 + FLOOR) (over_box X X.gradU_L3 X.far_gradL3)
/-- Line 555. -/
def b0 : ℝ := over_box X X.U_sup X.far_sup
/-- Line 556. -/
noncomputable def e_box : ℝ := (S_3 X * g3 X + b0 X) / √X.w0
/-- Lines 548 and 557. -/
noncomputable def epsilon : ℝ := L1_w X * X.d_grad + X.d_0 / √X.w0 + e_box X + FLOOR
/-- Lines 549 and 558. -/
noncomputable def epsilon_prime : ℝ := L1_w X * X.d_grad + X.d_0 / (2 * √X.w0) + e_box X / 2 + FLOOR
/-- Lines 561-567. -/
noncomputable def eta : ℝ := (K_0_undivided X + K_pi_undivided X) * epsilon X
noncomputable def g : ℝ := 1 / (1 - eta X)
noncomputable def K_0 : ℝ := K_0_undivided X * g X
noncomputable def K_pi : ℝ := K_pi_undivided X * g X
noncomputable def K_2 : ℝ := K_2_undivided X * g X
noncomputable def K_N : ℝ := K_0 X + K_pi X
/-- Line 578. -/
noncomputable def k_x : ℝ := √(⨆ l, X.tl l / X.tau_rows_pi l)
/-- Line 579. -/
noncomputable def tau_projected : ℝ := X.tau_pi / (⨆ l, X.tau_rows_pi l) * ⨆ l, X.tl l
/-- Line 581, with `x_pi + F` of line 573. -/
noncomputable def N_prime : ℝ :=
  min (K_pi X * X.x_star) (g X * k_x X * (X.x_pi + FLOOR) / √X.c + K_pi X * X.x_star_box)
/-- Line 586. -/
noncomputable def r_L : ℝ := S_3 X * (X.gradWs_L3 + FLOOR)
/-- Line 587, with `beta + F` of line 572. -/
noncomputable def beta : ℝ := (X.beta + FLOOR) / X.mu
/-- Line 588. -/
noncomputable def M_minus : ℝ := X.sup_S / X.w0 + r_L X / (2 * √X.w0) + epsilon_prime X + FLOOR
/-- Line 589. -/
noncomputable def m_bound : ℝ := 1 / X.w0 + 2 * P_half X * M_minus X
/-- Line 590. -/
noncomputable def rho : ℝ := K_0 X * X.x_star + N_prime X + K_2 X * X.d_sup + FLOOR
/-- Line 594. -/
noncomputable def bracket : ℝ := m_bound X + 2 * P_half X * beta X + 2 * P_half X / K_N X
/-- Lines 614-619: the entry `(i, j)` of `U^T U - I`. -/
def entry (i j : Fin k) : ℝ := (∑ l, X.U l i * X.U l j) - (if i = j then 1 else 0)
/-- Line 635; the factors `zeta + F` are lines 570-571. -/
noncomputable def ell (n : Fin k) : ℝ :=
  min (L1_w X / √X.w0 * (X.zeta_L2_sup n + FLOOR)) (S_3 X * (X.zeta_L3_sup n + FLOOR) / X.w0)
/-- Lines 638-639. `J_a` is `0..k-1` (line 631), so `j = n`. -/
def linear_part (n : Fin k) : ℝ := ∑ i, |X.m1 n i - (if i = n then X.s n else 0)| * X.radius i
/-- Line 644. -/
def quadratic_part (n : Fin k) : ℝ := ∑ i, ∑ l ∈ Finset.Ici i, |X.m2 n i l| * X.radius i * X.radius l
/-- Line 645 without the term `delta`; also `offset` of line 652. -/
noncomputable def offset (n : Fin k) : ℝ := FLOOR + |X.m0 n| + linear_part X n + quadratic_part X n + X.res n

/-- The tests that stop the call, lines 517, 525-531, 540-556, 580, 584, 612, 626-631 and 649. Sizes of lists are in the
types. `NOT_NEGATIVE`: the stored entries are single numbers, not pairs (page, section `ball`). -/
structure Requires : Prop where
  c_mu_pos : 0 < X.c_mu
  c_mu_lt : X.c_mu < 1
  mu_pos : 0 < X.mu
  c_pos : 0 < X.c
  w0_pos : 0 < X.w0
  weights_nonneg : 0 ≤ X.sup_epsilon ∧ 0 ≤ X.sup_grad_epsilon ∧ 0 ≤ X.varkappa
  frequency : d_omega X < omega_c X
  intervals : ∀ i, X.omega1_low i ≤ omega_c X - d_omega X ∧ omega_c X + d_omega X ≤ X.omega1_high i
  c_lt : X.c < 1
  tau_pos : 0 < X.tau
  t_pos : 0 < X.t
  P_pos : 0 < P X
  a_nonneg : 0 ≤ a X
  scalars : 0 ≤ X.x_star ∧ 0 ≤ X.beta ∧ 0 ≤ X.d_sup ∧ 0 ≤ X.x_star_box ∧ 0 ≤ X.eps_chi ∧ 0 ≤ X.x_pi
  lists : ∀ n, 0 ≤ X.zeta_L3_sup n ∧ 0 ≤ X.zeta_L2_sup n ∧ 0 ≤ X.delta_adj n ∧ 0 ≤ X.c_norm n ∧ 0 ≤ X.e_row n ∧ 0 ≤ X.res n
  second : 0 ≤ X.d_grad ∧ 0 ≤ X.d_0
  g3_nonneg : 0 ≤ X.g3
  box : (∀ i, 0 ≤ X.gradU_L3 i ∧ 0 ≤ X.U_sup i) ∧ 0 ≤ X.far_gradL3 ∧ 0 ≤ X.far_sup
  projected : tau_projected X ≤ X.tau * (1 + (1 / 2) ^ 19)
  model : 0 ≤ X.gradWs_L3 ∧ 0 ≤ X.sup_S
  scales : ∀ n, 0 < |X.s n| ∧ |X.s n| * X.radius n ≠ 0
  /-- the test inside `pin_charge`, lines 481-483, one call for each component -/
  pins : Fin k → 0 ≤ X.E_T ∧ 0 ≤ X.round_Xi2 ∧ 0 ≤ X.round_Xh ∧ ∀ i, 0 ≤ X.G i i

/-- The numbers of one run that depend on the size of the balls. `frob` is the value `u` of line 620. -/
structure Balls (k : ℕ) where
  rho : Arb
  r_inf : ℝ
  frob : ℝ
  pin : Fin k → Arb
  root : Fin k → ℝ

end last_inequalities

/-- `final.last_inequalities`, lines 496-673: the tests of the program that stop the call, and the numbers that depend on
the size of the balls. `r_inf` (lines 591-595) is a double of line `double_root_up`, not negative; its choice needs no
argument. `root n` is the root of line 637. All other numbers are the definitions above; the tests are `Tests`. -/
noncomputable def last_inequalities {k L : ℕ} (X : last_inequalities.Input k L) : Prog (last_inequalities.Balls k) := do
  Prog.require (last_inequalities.Requires X)
  let rho ← Arb.of (last_inequalities.rho X)
  let r_inf ← Prog.any fun r : ℝ => 0 ≤ r
  let sq ← Prog.each fun i : Fin k => Prog.each fun j : Fin k =>
    Prog.any fun y : ℝ => last_inequalities.entry X i j ^ 2 ≤ y
  let frob ← Prog.any fun r : ℝ => √(∑ i, ∑ j, sq i j) ≤ r
  let pin ← Prog.each fun n : Fin k =>
    pin_charge (X.c_norm n) X.eps_chi X.w0 X.G (X.couplings n) X.E_T X.round_Xi2 X.round_Xh
  let root ← Prog.each fun n : Fin k => Prog.any fun y : ℝ =>
    ∀ A, (pin n).Contains A → √((X.delta_adj n + FLOOR + A) ^ 2 + (X.e_row n / X.mu) ^ 2) ≤ y
  pure ⟨rho, r_inf, frob, pin, root⟩

namespace last_inequalities

variable {k L : ℕ} (X : Input k L)

/-- The `6 + k` truth values (lines 562, 597-601, 621, 647, 656): what it means that a test is True. -/
structure Tests (B : Balls k) : Prop where
  eta : eta X < 1
  i : 2 * K_N X * L1_w X * B.r_inf < 1
  ii : ∀ x, B.rho.Contains x → 4 * x * x * bracket X ≤ B.r_inf * B.r_inf
  iii : ∀ x, B.rho.Contains x →
    4 * m_bound X * x * x + 4 * P_half X * x * (X.x_star + 2 * L1_w X * x * B.r_inf + 2 * beta X * x)
      ≤ B.r_inf * B.r_inf
  U4 : B.frob < 1
  inclusion : ∀ n x, B.rho.Contains x → offset X n + ell X n * (2 * x) ^ 2 + 2 * x * B.root n ≤ |X.s n| * X.radius n
  N5 : ∀ x, B.rho.Contains x → 2 * x / √X.w0 + FLOOR < X.gradW_lower

/-- What the tests of other stages give (page, *Assumes* and *Why*). -/
structure Stages (GH G0 : Fin k → Fin k → ℝ) (N_D : Fin k → ℝ) (rho_star : ℝ) : Prop where
  /-- `check_consistency`, items 1, 2 and 10 -/
  rows : ∀ l, 0 < X.tl l ∧ X.tl l ≤ X.tau * (1 + (1 / 2) ^ 19)
  rows_pi : ∀ l, 0 < X.tau_rows_pi l
  /-- `check_consistency`, item 8 -/
  w0_le : X.w0 ≤ 39 / 50
  /-- `adjoint/adjoint_stage.py:47`, `defect/ranges.py:255-257` -/
  radius_nonneg : ∀ i, 0 ≤ X.radius i
  /-- `defect/ranges.py:74` (`3 ≤ m`) -/
  m_nonneg : 0 ≤ X.m
  /-- the argument `sobolev` is a number `≥ S₃`, so not negative -/
  S_3_nonneg : 0 ≤ S_3 X
  /-- the suppliers of `pin_charge` for each row -/
  pins : ∀ n, pin_charge.Supplied (X.c_norm n) X.eps_chi X.w0 X.G (X.couplings n) X.E_T X.round_Xi2 X.round_Xh
    GH G0 (N_D n) rho_star

/-- The numbers of a field `v` at one time: `grad = ‖∇v‖`, `lap = ‖Δv‖`, `sup = sup|v|`, `six = ‖v‖₆`, `e = e(v)`, with
the two inequalities from outside (Agmon, Sobolev) and `e ≥ ‖Δv‖² + w₀‖∇v‖²`. -/
def Slice (grad lap sup six e : ℝ) : Prop :=
  0 ≤ grad ∧ 0 ≤ lap ∧ 0 ≤ sup ∧ 0 ≤ six ∧ sup ^ 2 ≤ grad * lap / (2 * Real.pi) ∧ six ≤ S_3 X * grad ∧
    lap ^ 2 + X.w0 * grad ^ 2 ≤ e

/-- The two norms of the rest `δ = Σ q_i W_i + (change of W₀ by κ(q))` at one time: `dsup = sup|δ|`,
`dgrad = ‖∇δ‖₃`, bounded by the stored numbers (`defect/defect.py:219-224`, `adjoint/norms_stage.py:131-134`). -/
def Rest (q : Fin k → ℝ) (dsup dgrad : ℝ) : Prop :=
  0 ≤ dsup ∧ 0 ≤ dgrad ∧ dsup ≤ (∑ i, |q i| * X.U_sup i) + X.far_sup ∧ dgrad ≤ X.g3 + FLOOR ∧
    dgrad ≤ (∑ i, |q i| * X.gradU_L3 i) + X.far_gradL3

/-- (e1) to (e7) of the page, and (d). Each part says: for all exact objects that the stored numbers bound, the
statement holds. -/
structure Concludes (B : Balls k) (N_D : Fin k → ℝ) (rho_star : ℝ) : Prop where
  /-- (e1) `Xn` is the norm of `(W^q - W^s)·∇v + v·∇(W^q - W^s)` at one time; `d = W₀ - W^s` has `sup|d| ≤ d_0`,
  `‖∇d‖₂ ≤ d_grad`. The integrals are over one period. -/
  e1 : ∀ q : Fin k → ℝ, (∀ i, |q i| ≤ X.radius i) →
    ∀ (T : Type) [MeasurableSpace T] (μ : MeasureTheory.Measure T) (grad lap sup six e Xn dsup dgrad : T → ℝ),
      (∀ τ, Slice X (grad τ) (lap τ) (sup τ) (six τ) (e τ) ∧ Rest X q (dsup τ) (dgrad τ) ∧ 0 ≤ Xn τ ∧
        Xn τ ≤ X.d_0 * grad τ + sup τ * X.d_grad + dsup τ * grad τ + six τ * dgrad τ) →
      MeasureTheory.Integrable e μ → MeasureTheory.Integrable (fun τ => Xn τ ^ 2) μ →
      √(∫ τ, Xn τ ^ 2 ∂μ) ≤ epsilon X * √(∫ τ, e τ ∂μ) ∧
        (K_0_undivided X + K_pi_undivided X) * epsilon X = eta X ∧ eta X < 1
  /-- (e2) `Pd`, `Ps`: the parts of `∫(W^q·∇v + v·∇W^q)·(-Δv)` from `W^q - W^s` and from `W^s`; `W3 = ‖∇W^s‖₃`;
  `sup_S` bounds the strain of `W^s`. -/
  e2 : ∀ q : Fin k → ℝ, (∀ i, |q i| ≤ X.radius i) → ∀ grad lap sup six e dsup dgrad Pd Ps W3 : ℝ,
    Slice X grad lap sup six e → Rest X q dsup dgrad →
    |Pd| ≤ (X.d_0 * grad + sup * X.d_grad + dsup * grad + six * dgrad) * lap →
    0 ≤ W3 → W3 ≤ X.gradWs_L3 + FLOOR → -(X.sup_S * grad ^ 2 + six * W3 * lap) ≤ Ps →
    -(M_minus X * e) ≤ Pd + Ps
  /-- (e3) `i` runs over the pairs (cell, label), `blk i` is the block of the label, `f i` the cell factor, `wt i` the
  weight; `pD`, `pF`, `pE` are the norms of the projections of `D^q`, `F₀`, `D^q - F₀`. -/
  e3 : ∀ (ι : Type) [Fintype ι] (blk : ι → Fin L) (f wt pD pF pE : ι → ℝ) (ND NE dsup : ℝ),
    (∀ i, 0 ≤ f i ∧ f i ≤ 1 ∧ 0 ≤ wt i ∧ wt i ≤ X.tl (blk i) * f i / X.c ∧
      0 ≤ pD i ∧ 0 ≤ pF i ∧ 0 ≤ pE i ∧ pD i ≤ pF i + pE i) →
    0 ≤ ND → ND ≤ X.x_star → 0 ≤ NE → NE ≤ X.x_star_box → ∑ i, pD i ^ 2 ≤ ND ^ 2 → ∑ i, pE i ^ 2 ≤ NE ^ 2 →
    ∑ i, X.tau_rows_pi (blk i) * f i * pF i ^ 2 ≤ (X.x_pi + FLOOR) ^ 2 → 0 ≤ dsup → dsup ≤ X.d_sup →
    K_0_undivided X * ND + √(∑ i, wt i * pD i ^ 2) + K_2_undivided X * dsup ≤ (1 - eta X) * (rho X - FLOOR) ∧
      ND ≤ X.x_star
  /-- (e4) the period is at most `P`; `beta`; and (i), (ii), (iii). -/
  e4 : (∀ q : Fin k → ℝ, (∀ i, |q i| ≤ X.radius i) → 0 < 2 * Real.pi / (omega_c X + ∑ i, X.m * X.d_a i * q i) ∧
      2 * Real.pi / (omega_c X + ∑ i, X.m * X.d_a i * q i) ≤ P X) ∧
    (∀ Bsum : ℝ, Bsum ≤ X.beta + FLOOR → Bsum / X.mu ≤ beta X) ∧
    2 * K_N X * L1_w X * B.r_inf < 1 ∧ 4 * rho X * rho X * bracket X ≤ B.r_inf * B.r_inf ∧
    4 * m_bound X * rho X * rho X
      + 4 * P_half X * rho X * (X.x_star + 2 * L1_w X * rho X * B.r_inf + 2 * beta X * rho X) ≤ B.r_inf * B.r_inf
  /-- (e5) -/
  e5 : Matrix.det (Matrix.of X.U) ≠ 0
  /-- (e6), the bound of `∫(v·∇v)·ζ_n`: `Z2`, `Z3` are the norms of `ζ_n` at one time, `Pz` the integral in space. -/
  e6_form : ∀ (n : Fin k) (T : Type) [MeasurableSpace T] (μ : MeasureTheory.Measure T)
    (grad lap sup six e Pz Z2 Z3 : T → ℝ),
    (∀ τ, Slice X (grad τ) (lap τ) (sup τ) (six τ) (e τ) ∧ 0 ≤ Z2 τ ∧ Z2 τ ≤ X.zeta_L2_sup n + FLOOR ∧
      0 ≤ Z3 τ ∧ Z3 τ ≤ X.zeta_L3_sup n + FLOOR ∧
      |Pz τ| ≤ sup τ * grad τ * Z2 τ ∧ |Pz τ| ≤ six τ * grad τ * Z3 τ) →
    MeasureTheory.Integrable e μ → |∫ τ, Pz τ ∂μ| ≤ ell X n * ∫ τ, e τ ∂μ
  /-- (e6), the row of the forces: `β l = <b_l, ζ_n> - U_ln`. -/
  e6_row : ∀ (n : Fin k) (β κ : Fin k → ℝ), √(∑ l, β l ^ 2) ≤ X.e_row n →
    |∑ l, κ l * β l| ≤ X.e_row n * √(∑ l, κ l ^ 2)
  /-- (e6), `o_n(q)`; `far` is the far part of `<D^q, ζ_n>`, and `m0`, `m1`, `m2` are the exact numbers. -/
  e6_offset : ∀ (n : Fin k) (q : Fin k → ℝ) (far : ℝ), (∀ i, |q i| ≤ X.radius i) → |far| ≤ X.res n →
    |X.m0 n + (∑ i, (X.m1 n i - (if i = n then X.s n else 0)) * q i)
        + (∑ i, ∑ l ∈ Finset.Ici i, X.m2 n i l * q i * q l) - far| ≤ offset X n
  /-- (e6), the inclusion with `d_n = delta_adj + F + A`, where `A` bounds the change of the pins. -/
  e6_inclusion : ∀ n, ∃ A, N_D n + √(∑ i, X.couplings n i ^ 2) * rho_star / √X.w0 ≤ A ∧
    ell X n * (2 * rho X) ^ 2 + 2 * rho X * √((X.delta_adj n + FLOOR + A) ^ 2 + (X.e_row n / X.mu) ^ 2)
      + offset X n ≤ |X.s n| * X.radius n
  /-- (e7) `NW` is the norm of `∇W^q`. -/
  e7 : ∀ NW : ℝ, X.gradW_lower ≤ NW → 2 * rho X / √X.w0 < NW
  /-- (d) `up` is the upper end of the ball of `rho`, rounded up to 200 bits. -/
  d : ∀ up : ℝ, B.rho.mid + B.rho.rad ≤ up → up ≤ (B.rho.mid + B.rho.rad) * (1 + (1 / 2) ^ 198) →
    2 * up / √X.w0 < X.gradW_lower

private lemma FLOOR_pos : 0 < FLOOR := by unfold FLOOR; norm_num

private lemma L1_nonneg : 0 ≤ L1_w X := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _))

private lemma L1_sq : L1_w X ^ 2 = 1 / (4 * Real.pi * √X.w0) := by
  unfold L1_w
  rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), one_div, ← mul_inv]
  congr 1; ring

section Facts

variable {X} {GH G0 : Fin k → Fin k → ℝ} {N_D : Fin k → ℝ} {rho_star : ℝ}
variable (h : Requires X) (s : Stages X GH G0 N_D rho_star)
include h s

private lemma g3_nonneg' : 0 ≤ g3 X := by
  refine le_min (add_nonneg h.g3_nonneg FLOOR_pos.le) (add_nonneg ?_ h.box.2.1)
  exact Finset.sum_nonneg fun i _ => mul_nonneg (s.radius_nonneg i) (h.box.1 i).1

private lemma b0_nonneg : 0 ≤ b0 X :=
  add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (s.radius_nonneg i) (h.box.1 i).2) h.box.2.2

private lemma e_box_nonneg : 0 ≤ e_box X :=
  div_nonneg (add_nonneg (mul_nonneg s.S_3_nonneg (g3_nonneg' h s)) (b0_nonneg h s)) (Real.sqrt_nonneg _)

private lemma floor_le_epsilon : FLOOR ≤ epsilon X := by
  have h1 := mul_nonneg (L1_nonneg X) h.second.1
  have h2 : 0 ≤ X.d_0 / √X.w0 := div_nonneg h.second.2 (Real.sqrt_nonneg _)
  have h3 := e_box_nonneg h s
  unfold epsilon; linarith

private lemma floor_le_epsilon' : FLOOR ≤ epsilon_prime X := by
  have h1 := mul_nonneg (L1_nonneg X) h.second.1
  have h2 : 0 ≤ X.d_0 / (2 * √X.w0) := div_nonneg h.second.2 (by positivity)
  have h3 := e_box_nonneg h s
  unfold epsilon_prime; linarith

omit s in
private lemma K_0_undivided_ge : 1 ≤ K_0_undivided X := by
  have c0 := h.c_pos
  have w := h.weights_nonneg
  have h1 : 1 / X.c ≤ (1 + X.sup_epsilon + X.sup_grad_epsilon / √X.w0) ^ 2 / X.c + X.varkappa / X.c_mu := by
    have h2 : 0 ≤ X.sup_grad_epsilon / √X.w0 := div_nonneg w.2.1 (Real.sqrt_nonneg _)
    have h3 : 1 ≤ (1 + X.sup_epsilon + X.sup_grad_epsilon / √X.w0) ^ 2 := one_le_pow₀ (by linarith [w.1])
    have h4 := div_le_div_of_nonneg_right h3 c0.le
    have h5 : 0 ≤ X.varkappa / X.c_mu := div_nonneg w.2.2 h.c_mu_pos.le
    linarith
  have h6 : √(1 / X.c) ≤ a X := (Real.sqrt_le_sqrt h1).trans (le_add_of_nonneg_right FLOOR_pos.le)
  have sc : 0 < √X.c := Real.sqrt_pos.2 c0
  have h7 : √(1 / X.c) / √X.c = 1 / X.c := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_div, Real.mul_self_sqrt c0.le]
  have h8 := div_le_div_of_nonneg_right h6 sc.le
  rw [h7] at h8
  refine le_trans ?_ h8
  rw [le_div_iff₀ c0]; linarith [h.c_lt]

private lemma eta_nonneg : 0 ≤ eta X :=
  mul_nonneg (add_nonneg (zero_le_one.trans (K_0_undivided_ge h)) (Real.sqrt_nonneg _))
    (FLOOR_pos.le.trans (floor_le_epsilon h s))

private lemma g_ge (e1 : eta X < 1) : 1 ≤ g X := by
  have := eta_nonneg h s
  unfold g; rw [le_div_iff₀ (by linarith)]; linarith

private lemma K_N_ge (e1 : eta X < 1) : 1 ≤ K_N X := by
  have g1 := g_ge h s e1
  have k0 := K_0_undivided_ge h
  have h1 : 1 ≤ K_0 X := one_le_mul_of_one_le_of_one_le k0 g1
  have h2 : 0 ≤ K_pi X := mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans g1)
  unfold K_N; linarith

omit s in
private lemma P_half_nonneg : 0 ≤ P_half X := div_nonneg h.P_pos.le zero_le_two

omit s in
private lemma beta_nonneg : 0 ≤ beta X := div_nonneg (add_nonneg h.scalars.2.1 FLOOR_pos.le) h.mu_pos.le

private lemma M_minus_nonneg : 0 ≤ M_minus X := by
  have h1 : 0 ≤ X.sup_S / X.w0 := div_nonneg h.model.2 h.w0_pos.le
  have h2 : 0 ≤ r_L X / (2 * √X.w0) :=
    div_nonneg (mul_nonneg s.S_3_nonneg (add_nonneg h.model.1 FLOOR_pos.le)) (by positivity)
  have h3 := floor_le_epsilon' h s
  have h4 := FLOOR_pos
  unfold M_minus; linarith

private lemma m_bound_ge : 1 / X.w0 ≤ m_bound X :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two (P_half_nonneg h)) (M_minus_nonneg h s))

private lemma floor_le_rho (e1 : eta X < 1) : FLOOR ≤ rho X := by
  have g0 := zero_le_one.trans (g_ge h s e1)
  have k0 : 0 ≤ K_0 X := mul_nonneg (zero_le_one.trans (K_0_undivided_ge h)) g0
  have kp : 0 ≤ K_pi X := mul_nonneg (Real.sqrt_nonneg _) g0
  have k2 : 0 ≤ K_2 X := mul_nonneg (Real.sqrt_nonneg _) g0
  have h1 := mul_nonneg k0 h.scalars.1
  have h2 := mul_nonneg k2 h.scalars.2.2.1
  have h3 : 0 ≤ N_prime X := by
    refine le_min (mul_nonneg kp h.scalars.1) (add_nonneg ?_ (mul_nonneg kp h.scalars.2.2.2.1))
    exact div_nonneg (mul_nonneg (mul_nonneg g0 (Real.sqrt_nonneg _))
      (add_nonneg h.scalars.2.2.2.2.2 FLOOR_pos.le)) (Real.sqrt_nonneg _)
  unfold rho; linarith

/-- (i) and (ii) at a point `x ≥ 0` of the ball of `rho`: the size of the remainder is below the bound `r_inf`. -/
private lemma two_rho {r x : ℝ} (e1 : eta X < 1) (r0 : 0 ≤ r) (x0 : 0 ≤ x) (i : 2 * K_N X * L1_w X * r < 1)
    (ii : 4 * x * x * bracket X ≤ r * r) : 2 * x / √X.w0 ≤ r ∧ 2 * x / √X.w0 < 17 / 10 := by
  have w0 := h.w0_pos
  have sw : 0 < √X.w0 := Real.sqrt_pos.2 w0
  have KN := K_N_ge h s e1
  have br : 1 / X.w0 ≤ bracket X := by
    have h1 := m_bound_ge h s
    have h2 : 0 ≤ 2 * P_half X * beta X :=
      mul_nonneg (mul_nonneg zero_le_two (P_half_nonneg h)) (beta_nonneg h)
    have h3 : 0 ≤ 2 * P_half X / K_N X :=
      div_nonneg (mul_nonneg zero_le_two (P_half_nonneg h)) (zero_le_one.trans KN)
    unfold bracket; linarith
  have first : 2 * x / √X.w0 ≤ r := by
    have h1 : (2 * x / √X.w0) ^ 2 ≤ r ^ 2 := by
      have e : (2 * x / √X.w0) ^ 2 = 4 * x * x * (1 / X.w0) := by
        rw [div_pow, Real.sq_sqrt w0.le]; ring
      rw [e, sq r]
      exact (mul_le_mul_of_nonneg_left br (by positivity)).trans ii
    exact (sq_le_sq₀ (div_nonneg (by linarith) sw.le) r0).1 h1
  refine ⟨first, ?_⟩
  have L0 := L1_nonneg X
  have h1 : 2 * L1_w X * r < 1 := by
    have h2 : 2 * L1_w X * r ≤ 2 * K_N X * L1_w X * r := by
      have := mul_le_mul_of_nonneg_right KN (mul_nonneg (mul_nonneg zero_le_two L0) r0)
      linarith
    linarith
  have h3 : (L1_w X * (2 * x / √X.w0)) ^ 2 < (1 / 2) ^ 2 := by
    have h4 : L1_w X * (2 * x / √X.w0) < 1 / 2 := by
      have := mul_le_mul_of_nonneg_left first L0
      linarith
    exact pow_lt_pow_left₀ h4 (mul_nonneg L0 (div_nonneg (by linarith) sw.le)) two_ne_zero
  rw [mul_pow, L1_sq X] at h3
  have pi0 := Real.pi_pos
  have h5 : (2 * x / √X.w0) ^ 2 < Real.pi * √X.w0 := by
    rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)] at h3
    linarith
  have h6 : √X.w0 ≤ 9 / 10 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [s.w0_le]
  have h7 : Real.pi * √X.w0 ≤ (17 / 10) ^ 2 := by
    have := mul_le_mul Real.pi_lt_d2.le h6 sw.le (by norm_num)
    exact this.trans (by norm_num)
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (h5.trans_le h7)

/-- The bounds of the terms of `W^q - W^s` at one time. -/
private lemma slice_bounds {q : Fin k → ℝ} (hq : ∀ i, |q i| ≤ X.radius i) {grad lap sup six e dsup dgrad : ℝ}
    (sl : Slice X grad lap sup six e) (rs : Rest X q dsup dgrad) :
    0 ≤ e ∧ grad ≤ √e / √X.w0 ∧ lap ≤ √e ∧ sup ≤ L1_w X * √e ∧ grad * lap ≤ e / (2 * √X.w0) ∧
      dsup ≤ b0 X ∧ dsup * grad + six * dgrad ≤ (S_3 X * g3 X + b0 X) * grad := by
  obtain ⟨g0, l0, s0, x0, ag, sob, en⟩ := sl
  obtain ⟨d0, dg0, hs, hg, hq3⟩ := rs
  have w0 := h.w0_pos
  have sw : 0 < √X.w0 := Real.sqrt_pos.2 w0
  have ww : √X.w0 * √X.w0 = X.w0 := Real.mul_self_sqrt w0.le
  have e0 : 0 ≤ e := le_trans (add_nonneg (sq_nonneg _) (mul_nonneg w0.le (sq_nonneg _))) en
  have se : √e * √e = e := Real.mul_self_sqrt e0
  have gl : grad * lap ≤ e / (2 * √X.w0) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (lap - √X.w0 * grad)]
  have b1 : dsup ≤ b0 X := by
    refine hs.trans (add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (hq i) (h.box.1 i).2
  have b2 : dgrad ≤ g3 X := by
    refine le_min hg (hq3.trans (add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl))
    exact mul_le_mul_of_nonneg_right (hq i) (h.box.1 i).1
  have h1 : grad ≤ √e / √X.w0 := by
    rw [le_div_iff₀ sw]
    refine (Real.le_sqrt (mul_nonneg g0 sw.le) e0).2 ?_
    rw [mul_pow, Real.sq_sqrt w0.le]
    linarith [sq_nonneg lap]
  have h2 : lap ≤ √e := by
    refine (Real.le_sqrt l0 e0).2 ?_
    have := mul_nonneg w0.le (sq_nonneg grad)
    linarith
  have h3 : sup ≤ L1_w X * √e := by
    refine (sq_le_sq₀ s0 (mul_nonneg (L1_nonneg X) (Real.sqrt_nonneg _))).1 ?_
    rw [mul_pow, L1_sq X, Real.sq_sqrt e0]
    refine ag.trans ?_
    have pi0 := Real.pi_pos
    have := div_le_div_of_nonneg_right gl (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  refine ⟨e0, h1, h2, h3, gl, b1, ?_⟩
  have h4 : six * dgrad ≤ S_3 X * grad * g3 X :=
    mul_le_mul sob b2 dg0 (mul_nonneg s.S_3_nonneg g0)
  have h5 := mul_le_mul_of_nonneg_right b1 g0
  linarith

end Facts

private lemma minkowski {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    √(∑ i, (x i + y i) ^ 2) ≤ √(∑ i, x i ^ 2) + √(∑ i, y i ^ 2) := by
  have hx : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
  have e : ∑ i, (x i + y i) ^ 2 = ∑ i, x i ^ 2 + 2 * ∑ i, x i * y i + ∑ i, y i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith

/-- (e5): `|U^T U - I|_F < 1` makes `U` invertible. -/
private lemma det_ne (sq : Fin k → Fin k → ℝ) (hsq : ∀ i j, entry X i j ^ 2 ≤ sq i j) {frob : ℝ}
    (hf : √(∑ i, ∑ j, sq i j) ≤ frob) (lt : frob < 1) : Matrix.det (Matrix.of X.U) ≠ 0 := by
  intro det
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 det
  have Uv : ∀ l, ∑ j, X.U l j * v j = 0 := fun l => by
    have := congrFun hv l
    simpa [Matrix.mulVec, dotProduct] using this
  have row : ∀ i, ∑ j, entry X i j * v j = -v i := by
    intro i
    have e : ∑ j, entry X i j * v j = (∑ l, X.U l i * ∑ j, X.U l j * v j) - v i := by
      unfold entry
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    simp [Uv]
  set V := ∑ j, v j ^ 2 with hV
  have V0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have Vpos : 0 < V := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 v0
    exact lt_of_lt_of_le (pow_two_pos_of_ne_zero hj)
      (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ j))
  set S := ∑ i, ∑ j, sq i j with hS
  have sq0 : ∀ i j, 0 ≤ sq i j := fun i j => le_trans (sq_nonneg _) (hsq i j)
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq0 i j
  have S1 : S < 1 := by
    have h1 : √S < 1 := lt_of_le_of_lt hf lt
    have h2 := Real.mul_self_sqrt S0
    nlinarith [Real.sqrt_nonneg S]
  have le : V ≤ S * V := by
    have h1 : ∀ i, v i ^ 2 ≤ (∑ j, sq i j) * V := by
      intro i
      have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => entry X i j) v
      rw [row, neg_sq] at cs
      exact cs.trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => hsq i j) V0)
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
    rwa [← Finset.sum_mul, ← hV, ← hS] at this
  have := mul_lt_mul_of_pos_right S1 Vpos
  linarith

theorem exists_result (h : Requires X) : ∃ B, B ∈ _root_.final.last_inequalities X := by
  unfold _root_.final.last_inequalities
  refine Prog.exists_bind (Prog.exists_require h) fun _ _ => ?_
  refine Prog.exists_bind (Arb.exists_of _) fun _ _ => ?_
  refine Prog.exists_bind ⟨0, le_refl (0 : ℝ)⟩ fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun i => Prog.exists_each fun j => ⟨entry X i j ^ 2, le_refl (entry X i j ^ 2)⟩) fun sq _ => ?_
  refine Prog.exists_bind ⟨√(∑ i, ∑ j, sq i j), le_refl (√(∑ i, ∑ j, sq i j))⟩ fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun n => pin_charge.exists_result _ _ _ _ _ (h.pins n)) fun pin _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun n => ?_) fun _ _ => Prog.exists_pure _
  refine ⟨√((|X.delta_adj n + FLOOR + (pin n).mid| + (pin n).rad) ^ 2 + (X.e_row n / X.mu) ^ 2), fun A hA => ?_⟩
  refine Real.sqrt_le_sqrt (add_le_add (sq_le_sq.2 ?_) le_rfl)
  have h1 : |X.delta_adj n + FLOOR + A| ≤ |X.delta_adj n + FLOOR + (pin n).mid| + (pin n).rad := by
    have e : X.delta_adj n + FLOOR + A = (X.delta_adj n + FLOOR + (pin n).mid) + (A - (pin n).mid) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hA)
  exact h1.trans (le_abs_self _)

/-- **`last_inequalities`** (lines 496-673; page). If the call returns, the tests of `Requires` passed (conclusion (c));
and if all `6 + k` truth values are True, the statements `Concludes` hold: (d) and (e1) to (e7). The numbers `GH`, `G0`,
`N_D`, `rho_star` are those of the pins (`pin_charge.Supplied`). -/
theorem contract {GH G0 : Fin k → Fin k → ℝ} {N_D : Fin k → ℝ} {rho_star : ℝ}
    (s : Stages X GH G0 N_D rho_star) (B : Balls k) (out : B ∈ _root_.final.last_inequalities X) :
    Requires X ∧ (Tests X B → Concludes X B N_D rho_star) := by
  unfold _root_.final.last_inequalities at out
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at out
  obtain ⟨_, h, rhoB, hrho, r, r0, sq, hsq, frob, hf, pin, hpin, root, hroot, rfl⟩ := out
  refine ⟨h, fun T => ?_⟩
  have rho_in : rhoB.Contains (rho X) := hrho
  have e1' : last_inequalities.eta X < 1 := T.eta
  have F0 := FLOOR_pos
  have w0 := h.w0_pos
  have sw : 0 < √X.w0 := Real.sqrt_pos.2 w0
  have rho0 : 0 ≤ rho X := F0.le.trans (floor_le_rho h s e1')
  have eps0 : 0 ≤ epsilon X := F0.le.trans (floor_le_epsilon h s)
  have g1 := g_ge h s e1'
  have rmid : |rho X - rhoB.mid| ≤ rhoB.rad := rho_in
  have upper_in : rhoB.Contains (rhoB.mid + rhoB.rad) := by
    change |rhoB.mid + rhoB.rad - rhoB.mid| ≤ rhoB.rad
    rw [add_sub_cancel_left, abs_of_nonneg rhoB.rad_nonneg]
  have upper0 : 0 ≤ rhoB.mid + rhoB.rad := rho0.trans (Arb.Contains.le_upper rho_in)
  refine
    { e1 := ?_, e2 := ?_, e3 := ?_, e4 := ?_, e5 := ?_, e6_form := ?_, e6_row := ?_, e6_offset := ?_,
      e6_inclusion := ?_, e7 := ?_, d := ?_ }
  · intro q hq T' _ μ grad lap sup six e Xn dsup dgrad hyp ie iX
    refine ⟨?_, rfl, e1'⟩
    have point : ∀ τ, 0 ≤ e τ ∧ Xn τ ^ 2 ≤ epsilon X ^ 2 * e τ := by
      intro τ
      obtain ⟨sl, rs, X0, hX⟩ := hyp τ
      obtain ⟨e0, gb, lb, sb, -, -, rest⟩ := slice_bounds h s hq sl rs
      refine ⟨e0, ?_⟩
      have c1 := mul_le_mul_of_nonneg_left gb h.second.2
      have c2 := mul_le_mul_of_nonneg_right sb h.second.1
      have c3 := mul_le_mul_of_nonneg_left gb
        (add_nonneg (mul_nonneg s.S_3_nonneg (g3_nonneg' h s)) (b0_nonneg h s))
      have total : Xn τ ≤ epsilon X * √(e τ) := by
        have eq : epsilon X * √(e τ) = X.d_0 * (√(e τ) / √X.w0) + L1_w X * √(e τ) * X.d_grad
            + (S_3 X * g3 X + b0 X) * (√(e τ) / √X.w0) + FLOOR * √(e τ) := by
          unfold epsilon e_box; ring
        have := mul_nonneg F0.le (Real.sqrt_nonneg (e τ))
        linarith
      have := pow_le_pow_left₀ X0 total 2
      rwa [mul_pow, Real.sq_sqrt e0] at this
    have int := MeasureTheory.integral_mono iX (ie.const_mul (epsilon X ^ 2)) fun τ => (point τ).2
    rw [MeasureTheory.integral_const_mul] at int
    have := Real.sqrt_le_sqrt int
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq eps0] at this
  · intro q hq grad lap sup six e dsup dgrad Pd Ps W3 sl rs hPd W0 W1 hPs
    obtain ⟨e0, -, lb, sb, gl, -, rest⟩ := slice_bounds h s hq sl rs
    obtain ⟨gr0, l0, s0, x0, -, sob, en⟩ := sl
    have se : √e * √e = e := Real.mul_self_sqrt e0
    have c1 : X.d_0 * (grad * lap) ≤ X.d_0 * (e / (2 * √X.w0)) := mul_le_mul_of_nonneg_left gl h.second.2
    have c2 : sup * lap ≤ L1_w X * e := by
      have := mul_le_mul sb lb l0 (mul_nonneg (L1_nonneg X) (Real.sqrt_nonneg _))
      rwa [mul_assoc, se] at this
    have c2' := mul_le_mul_of_nonneg_right c2 h.second.1
    have B0 := add_nonneg (mul_nonneg s.S_3_nonneg (g3_nonneg' h s)) (b0_nonneg h s)
    have c3 : (dsup * grad + six * dgrad) * lap ≤ (S_3 X * g3 X + b0 X) * (e / (2 * √X.w0)) := by
      have h1 := mul_le_mul_of_nonneg_right rest l0
      have h2 := mul_le_mul_of_nonneg_left gl B0
      rw [mul_assoc] at h1
      exact h1.trans h2
    have c4 : X.sup_S * grad ^ 2 ≤ X.sup_S / X.w0 * e := by
      have h1 : grad ^ 2 ≤ e / X.w0 := by
        rw [le_div_iff₀ w0]
        linarith [sq_nonneg lap]
      refine (mul_le_mul_of_nonneg_left h1 h.model.2).trans (le_of_eq ?_)
      ring
    have c5 : six * W3 * lap ≤ r_L X * (e / (2 * √X.w0)) := by
      have h1 : six * W3 ≤ S_3 X * grad * (X.gradWs_L3 + FLOOR) :=
        mul_le_mul sob W1 W0 (mul_nonneg s.S_3_nonneg gr0)
      have h2 := mul_le_mul_of_nonneg_right h1 l0
      have rl : 0 ≤ r_L X := mul_nonneg s.S_3_nonneg (add_nonneg h.model.1 F0.le)
      have h3 := mul_le_mul_of_nonneg_left gl rl
      refine h2.trans (le_trans (le_of_eq ?_) h3)
      unfold r_L; ring
    have eq : M_minus X * e = X.sup_S / X.w0 * e + r_L X * (e / (2 * √X.w0)) + X.d_0 * (e / (2 * √X.w0))
        + L1_w X * e * X.d_grad + (S_3 X * g3 X + b0 X) * (e / (2 * √X.w0)) + 2 * FLOOR * e := by
      unfold M_minus epsilon_prime e_box; ring
    have Fe := mul_nonneg F0.le e0
    have p := (abs_le.1 hPd).1
    linarith
  · intro ι _ blk f wt pD pF pE ND NE dsup hyp ND0 ND1 NE0 NE1 sD sE sF d0 d1
    refine ⟨?_, ND1⟩
    have c0 := h.c_pos
    have sc : 0 < √X.c := Real.sqrt_pos.2 c0
    have g0 : 0 ≤ g X := zero_le_one.trans g1
    have eg : (1 - last_inequalities.eta X) * g X = 1 := by
      unfold g; rw [mul_one_div_cancel]; exact (sub_pos.2 e1').ne'
    have kp0 : 0 ≤ K_pi_undivided X := Real.sqrt_nonneg _
    have kx0 : 0 ≤ k_x X := Real.sqrt_nonneg _
    have kp2 : K_pi_undivided X ^ 2 = X.tau * (1 + (1 / 2) ^ 18) / X.c :=
      Real.sq_sqrt (div_nonneg (mul_nonneg h.tau_pos.le (by positivity)) c0.le)
    have wtK : ∀ i, wt i ≤ K_pi_undivided X ^ 2 := by
      intro i
      obtain ⟨f0, f1, -, hw, -⟩ := hyp i
      rw [kp2]
      refine hw.trans (div_le_div_of_nonneg_right ?_ c0.le)
      have h1 := (s.rows (blk i)).2
      have h2 : X.tau * (1 + (1 / 2) ^ 19) ≤ X.tau * (1 + (1 / 2) ^ 18) :=
        mul_le_mul_of_nonneg_left (by norm_num) h.tau_pos.le
      exact (mul_le_of_le_one_right (s.rows (blk i)).1.le f1).trans (h1.trans h2)
    -- a sum with the weights is at most `K_pi` times the norm
    have weighted : ∀ (p : ι → ℝ) (N : ℝ), 0 ≤ N → ∑ i, p i ^ 2 ≤ N ^ 2 →
        √(∑ i, wt i * p i ^ 2) ≤ K_pi_undivided X * N := by
      intro p N N0 hp
      rw [Real.sqrt_le_left (mul_nonneg kp0 N0), mul_pow]
      have h1 : ∑ i, wt i * p i ^ 2 ≤ ∑ i, K_pi_undivided X ^ 2 * p i ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (wtK i) (sq_nonneg _)
      rw [← Finset.mul_sum] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
    have first : √(∑ i, wt i * pD i ^ 2) ≤ K_pi_undivided X * X.x_star :=
      (weighted pD ND ND0 sD).trans (mul_le_mul_of_nonneg_left ND1 kp0)
    have second : √(∑ i, wt i * pD i ^ 2)
        ≤ k_x X * (X.x_pi + FLOOR) / √X.c + K_pi_undivided X * X.x_star_box := by
      have w0' : ∀ i, 0 ≤ wt i := fun i => (hyp i).2.2.1
      have h1 : √(∑ i, wt i * pD i ^ 2) ≤ √(∑ i, (√(wt i) * pF i + √(wt i) * pE i) ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
        obtain ⟨-, -, -, -, pD0, pF0, pE0, tri⟩ := hyp i
        rw [← mul_add, mul_pow, Real.sq_sqrt (w0' i)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pD0 tri 2) (w0' i)
      have h2 := h1.trans (minkowski _ _)
      simp only [mul_pow, fun i => Real.sq_sqrt (w0' i)] at h2
      have h3 : √(∑ i, wt i * pE i ^ 2) ≤ K_pi_undivided X * X.x_star_box :=
        (weighted pE NE NE0 sE).trans (mul_le_mul_of_nonneg_left NE1 kp0)
      have xpi : 0 ≤ X.x_pi + FLOOR := add_nonneg h.scalars.2.2.2.2.2 F0.le
      have h4 : √(∑ i, wt i * pF i ^ 2) ≤ k_x X * (X.x_pi + FLOOR) / √X.c := by
        rw [Real.sqrt_le_left (div_nonneg (mul_nonneg kx0 xpi) sc.le), div_pow, mul_pow, Real.sq_sqrt c0.le]
        have ratio0 : 0 ≤ ⨆ l, X.tl l / X.tau_rows_pi l :=
          Real.iSup_nonneg fun l => div_nonneg (s.rows l).1.le (s.rows_pi l).le
        have kx2 : k_x X ^ 2 = ⨆ l, X.tl l / X.tau_rows_pi l := Real.sq_sqrt ratio0
        have term : ∀ i, wt i * pF i ^ 2
            ≤ k_x X ^ 2 / X.c * (X.tau_rows_pi (blk i) * f i * pF i ^ 2) := by
          intro i
          obtain ⟨f0, -, -, hw, -⟩ := hyp i
          have tp := s.rows_pi (blk i)
          have le : X.tl (blk i) ≤ k_x X ^ 2 * X.tau_rows_pi (blk i) := by
            rw [kx2, ← div_le_iff₀ tp]
            exact le_ciSup (f := fun l => X.tl l / X.tau_rows_pi l) (Set.finite_range _).bddAbove (blk i)
          have h5 := hw.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le f0) c0.le)
          refine (mul_le_mul_of_nonneg_right h5 (sq_nonneg _)).trans (le_of_eq ?_)
          ring
        have h6 := Finset.sum_le_sum (s := Finset.univ) fun i _ => term i
        rw [← Finset.mul_sum] at h6
        refine h6.trans ?_
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left sF (div_nonneg (sq_nonneg _) c0.le)
      linarith
    have third : √(∑ i, wt i * pD i ^ 2) ≤ (1 - last_inequalities.eta X) * N_prime X := by
      have pos : 0 ≤ 1 - last_inequalities.eta X := (sub_pos.2 e1').le
      have e1 : (1 - last_inequalities.eta X) * (K_pi X * X.x_star) = K_pi_undivided X * X.x_star := by
        unfold K_pi; linear_combination (K_pi_undivided X * X.x_star) * eg
      have e2 : (1 - last_inequalities.eta X)
            * (g X * k_x X * (X.x_pi + FLOOR) / √X.c + K_pi X * X.x_star_box)
          = k_x X * (X.x_pi + FLOOR) / √X.c + K_pi_undivided X * X.x_star_box := by
        unfold K_pi; linear_combination (k_x X * (X.x_pi + FLOOR) / √X.c + K_pi_undivided X * X.x_star_box) * eg
      unfold N_prime
      rw [mul_min_of_nonneg _ _ pos, e1, e2]
      exact le_min first second
    have total : (1 - last_inequalities.eta X) * (rho X - FLOOR)
        = K_0_undivided X * X.x_star + (1 - last_inequalities.eta X) * N_prime X + K_2_undivided X * X.d_sup := by
      unfold rho K_0 K_2
      linear_combination (K_0_undivided X * X.x_star + K_2_undivided X * X.d_sup) * eg
    have k00 : 0 ≤ K_0_undivided X := zero_le_one.trans (K_0_undivided_ge h)
    have a1 := mul_le_mul_of_nonneg_left ND1 k00
    have a2 := mul_le_mul_of_nonneg_left d1 (show 0 ≤ K_2_undivided X from Real.sqrt_nonneg _)
    rw [total]; linarith
  · have mem := rho_in
    refine ⟨fun q hq => ?_, fun Bsum hB => div_le_div_of_nonneg_right hB h.mu_pos.le, T.i, T.ii _ mem, T.iii _ mem⟩
    have shift : |∑ i, X.m * X.d_a i * q i| ≤ d_omega X := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg s.m_nonneg]
      exact mul_le_mul_of_nonneg_left (hq i) (mul_nonneg s.m_nonneg (abs_nonneg _))
    have low : omega_c X - d_omega X ≤ omega_c X + ∑ i, X.m * X.d_a i * q i := by
      linarith [(abs_le.1 shift).1]
    have pos : 0 < omega_c X - d_omega X := sub_pos.2 h.frequency
    have tp : (0 : ℝ) < 2 * Real.pi := by positivity
    exact ⟨div_pos tp (pos.trans_le low), div_le_div_of_nonneg_left tp.le pos low⟩
  · exact det_ne X sq (fun i j => hsq i j) hf T.U4
  · intro n T' _ μ grad lap sup six e Pz Z2 Z3 hyp ie
    have point : ∀ τ, ‖Pz τ‖ ≤ ell X n * e τ := by
      intro τ
      obtain ⟨sl, z20, z2, z30, z3, p2, p3⟩ := hyp τ
      have rs : Rest X (fun _ => 0) 0 0 := by
        refine ⟨le_rfl, le_rfl, ?_, add_nonneg h.g3_nonneg F0.le, ?_⟩
        · simpa using h.box.2.2
        · simpa using h.box.2.1
      have q0 : ∀ i : Fin k, |(0 : ℝ)| ≤ X.radius i := fun i => by rw [abs_zero]; exact s.radius_nonneg i
      obtain ⟨e0, gb, -, sb, -⟩ := slice_bounds h s q0 sl rs
      obtain ⟨gr0, -, s0, x0, -, sob, en⟩ := sl
      have se : √(e τ) * √(e τ) = e τ := Real.mul_self_sqrt e0
      have zF : 0 ≤ X.zeta_L2_sup n + FLOOR := add_nonneg (h.lists n).2.1 F0.le
      have zF3 : 0 ≤ X.zeta_L3_sup n + FLOOR := add_nonneg (h.lists n).1 F0.le
      have a1 : |Pz τ| ≤ L1_w X / √X.w0 * (X.zeta_L2_sup n + FLOOR) * e τ := by
        have h1 := mul_le_mul sb gb gr0 (mul_nonneg (L1_nonneg X) (Real.sqrt_nonneg _))
        have h2 := mul_le_mul h1 z2 z20 (mul_nonneg (mul_nonneg (L1_nonneg X) (Real.sqrt_nonneg _))
          (div_nonneg (Real.sqrt_nonneg _) sw.le))
        refine p2.trans (h2.trans (le_of_eq ?_))
        have : L1_w X * √(e τ) * (√(e τ) / √X.w0) = L1_w X * (√(e τ) * √(e τ)) / √X.w0 := by ring
        rw [this, se]; ring
      have a2 : |Pz τ| ≤ S_3 X * (X.zeta_L3_sup n + FLOOR) / X.w0 * e τ := by
        have g2 : grad τ * grad τ ≤ e τ / X.w0 := by
          rw [le_div_iff₀ w0]; nlinarith [sq_nonneg (lap τ)]
        have h1 : six τ * grad τ ≤ S_3 X * (e τ / X.w0) := by
          have h3 := mul_le_mul_of_nonneg_right sob gr0
          rw [mul_assoc] at h3
          exact h3.trans (mul_le_mul_of_nonneg_left g2 s.S_3_nonneg)
        have h2 := mul_le_mul h1 z3 z30 (mul_nonneg s.S_3_nonneg (div_nonneg e0 w0.le))
        refine p3.trans (h2.trans (le_of_eq ?_))
        ring
      rw [Real.norm_eq_abs]
      unfold ell
      rw [min_mul_of_nonneg _ _ e0]
      exact le_min a1 a2
    have := MeasureTheory.norm_integral_le_of_norm_le (ie.const_mul (ell X n)) (MeasureTheory.ae_of_all μ point)
    rwa [MeasureTheory.integral_const_mul, Real.norm_eq_abs] at this
  · intro n β κ hβ
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ κ β
    have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun l => -κ l) β
    simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at h2
    have h3 : |∑ l, κ l * β l| ≤ √(∑ l, κ l ^ 2) * √(∑ l, β l ^ 2) := abs_le.2 ⟨by linarith, h1⟩
    rw [mul_comm (X.e_row n)]
    exact h3.trans (mul_le_mul_of_nonneg_left hβ (Real.sqrt_nonneg _))
  · intro n q far hq hfar
    have l1 : |∑ i, (X.m1 n i - (if i = n then X.s n else 0)) * q i| ≤ linear_part X n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hq i) (abs_nonneg _)
    have l2 : |∑ i, ∑ l ∈ Finset.Ici i, X.m2 n i l * q i * q l| ≤ quadratic_part X n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hq i) (abs_nonneg _)) (hq l) (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (s.radius_nonneg i))
    have h1 := abs_sub (X.m0 n + (∑ i, (X.m1 n i - (if i = n then X.s n else 0)) * q i)
        + (∑ i, ∑ l ∈ Finset.Ici i, X.m2 n i l * q i * q l)) far
    have h2 := abs_add_three (X.m0 n) (∑ i, (X.m1 n i - (if i = n then X.s n else 0)) * q i)
      (∑ i, ∑ l ∈ Finset.Ici i, X.m2 n i l * q i * q l)
    unfold offset
    linarith
  · intro n
    obtain ⟨-, A, inA, bound⟩ := pin_charge.contract (s.pins n) (pin n) (hpin n)
    refine ⟨A, bound, ?_⟩
    have incl := T.inclusion n _ rho_in
    have le := hroot n A inA
    have := mul_le_mul_of_nonneg_left le (show 0 ≤ 2 * rho X by linarith)
    change _ + _ * _ + 2 * rho X * root n ≤ _ at incl
    linarith
  · intro NW hNW
    have := T.N5 _ rho_in
    linarith
  · intro up u1 u2
    have i := T.i
    have ii := T.ii _ upper_in
    have N5 := T.N5 _ upper_in
    change 2 * K_N X * L1_w X * r < 1 at i
    change 4 * (rhoB.mid + rhoB.rad) * (rhoB.mid + rhoB.rad) * bracket X ≤ r * r at ii
    change 2 * (rhoB.mid + rhoB.rad) / √X.w0 + FLOOR < X.gradW_lower at N5
    change rhoB.mid + rhoB.rad ≤ up at u1
    change up ≤ (rhoB.mid + rhoB.rad) * (1 + (1 / 2) ^ 198) at u2
    have small := (two_rho h s e1' r0 upper0 i ii).2
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left u2 zero_le_two) sw.le
    have e : 2 * ((rhoB.mid + rhoB.rad) * (1 + (1 / 2) ^ 198)) / √X.w0
        = 2 * (rhoB.mid + rhoB.rad) / √X.w0 + 2 * (rhoB.mid + rhoB.rad) / √X.w0 * (1 / 2) ^ 198 := by ring
    rw [e] at h1
    have h2 := mul_le_mul_of_nonneg_right small.le (show (0 : ℝ) ≤ (1 / 2) ^ 198 by positivity)
    have h3 : (17 / 10 : ℝ) * (1 / 2) ^ 198 < FLOOR := by unfold FLOOR; norm_num
    linarith

/-- (f) of the page: what the `F` of line 645 can pay. If the radii of the balls behind `m0`, `m1`, `m2`, `e_row` are
too small by `lam` (the sum of `m2` is counted on the page), the inclusions without `F` still hold for the exact numbers
`m0'`, `m1'`, `m2'`, `e'`. -/
theorem floor_pays {GH G0 : Fin k → Fin k → ℝ} {N_D : Fin k → ℝ} {rho_star : ℝ} (s : Stages X GH G0 N_D rho_star)
    (B : Balls k) (out : B ∈ _root_.final.last_inequalities X) (T : Tests X B)
    (mu_one : X.mu = 1) (size : k ≤ 100) (radius_le : ∀ i, X.radius i ≤ 1)
    (lam : ℝ) (lam0 : 0 ≤ lam) (small : 103 / 10 ^ 2 * 10 ^ 4 * lam ≤ FLOOR)
    (m0' e' : Fin k → ℝ) (m1' : Fin k → Fin k → ℝ) (m2' : Fin k → Fin k → Fin k → ℝ)
    (h0 : ∀ n, |m0' n - X.m0 n| ≤ lam) (h1 : ∀ n i, |m1' n i - X.m1 n i| ≤ lam)
    (h2 : ∀ n, ∑ i, ∑ l ∈ Finset.Ici i, |m2' n i l - X.m2 n i l| * X.radius i * X.radius l
      ≤ ((∑ i, X.radius i) ^ 2 + ∑ i, X.radius i) * lam)
    (he : ∀ n, 0 ≤ e' n ∧ e' n ≤ X.e_row n + 10 * lam) :
    ∀ n, ∃ A, N_D n + √(∑ i, X.couplings n i ^ 2) * rho_star / √X.w0 ≤ A ∧
      ell X n * (2 * rho X) ^ 2 + 2 * rho X * √((X.delta_adj n + FLOOR + A) ^ 2 + e' n ^ 2) + |m0' n|
        + (∑ i, |m1' n i - (if i = n then X.s n else 0)| * X.radius i)
        + (∑ i, ∑ l ∈ Finset.Ici i, |m2' n i l| * X.radius i * X.radius l) + X.res n ≤ |X.s n| * X.radius n := by
  obtain ⟨h, con⟩ := contract X s B out
  intro n
  obtain ⟨A, bound, incl⟩ := (con T).e6_inclusion n
  refine ⟨A, bound, ?_⟩
  have e1 : eta X < 1 := T.eta
  have rho0 : 0 ≤ rho X := FLOOR_pos.le.trans (floor_le_rho h s e1)
  have sw : 0 < √X.w0 := Real.sqrt_pos.2 h.w0_pos
  -- `2 rho` is small
  have small_rho : 2 * rho X ≤ 2 := by
    unfold _root_.final.last_inequalities at out
    simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at out
    obtain ⟨_, -, rhoB, hrho, r, r0, sq, -, frob, -, pin, -, root, -, rfl⟩ := out
    have i := T.i
    have ii := T.ii _ (show rhoB.Contains (rho X) from hrho)
    change 2 * K_N X * L1_w X * r < 1 at i
    change 4 * rho X * rho X * bracket X ≤ r * r at ii
    have t := (two_rho h s e1 r0 rho0 i ii).2
    have w9 : √X.w0 ≤ 9 / 10 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [s.w0_le]
    rw [div_lt_iff₀ sw] at t
    linarith
  have mu' : X.e_row n / X.mu = X.e_row n := by rw [mu_one, div_one]
  rw [mu'] at incl
  set d := X.delta_adj n + FLOOR + A with hd
  have e0 := (h.lists n).2.2.2.2.1
  have root : √(d ^ 2 + e' n ^ 2) ≤ √(d ^ 2 + X.e_row n ^ 2) + 10 * lam := by
    have q0 : 0 ≤ d ^ 2 + X.e_row n ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have ge : X.e_row n ≤ √(d ^ 2 + X.e_row n ^ 2) :=
      (Real.le_sqrt e0 q0).2 (le_add_of_nonneg_left (sq_nonneg _))
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (by linarith))]
    have sq := Real.sq_sqrt q0
    have h3 := pow_le_pow_left₀ (he n).1 (he n).2 2
    have h4 := mul_le_mul_of_nonneg_left ge (show 0 ≤ 20 * lam by linarith)
    nlinarith
  have root' := mul_le_mul_of_nonneg_left root (show 0 ≤ 2 * rho X by linarith)
  have rho_lam := mul_le_mul_of_nonneg_right small_rho (show 0 ≤ 10 * lam by linarith)
  set R := ∑ i, X.radius i with hR
  have R0 : 0 ≤ R := Finset.sum_nonneg fun i _ => s.radius_nonneg i
  have R100 : R ≤ 100 := by
    have h3 : ∑ i, X.radius i ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => radius_le i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h3
    exact h3.trans (by exact_mod_cast size)
  have b0' : |m0' n| ≤ |X.m0 n| + lam := by
    have := abs_sub_abs_le_abs_sub (m0' n) (X.m0 n)
    linarith [h0 n]
  have b1 : ∑ i, |m1' n i - (if i = n then X.s n else 0)| * X.radius i ≤ linear_part X n + lam * R := by
    unfold linear_part
    rw [hR, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (s.radius_nonneg i)
    have h3 := abs_sub_abs_le_abs_sub (m1' n i - (if i = n then X.s n else 0)) (X.m1 n i - (if i = n then X.s n else 0))
    rw [sub_sub_sub_cancel_right] at h3
    linarith [h1 n i]
  have b2 : ∑ i, ∑ l ∈ Finset.Ici i, |m2' n i l| * X.radius i * X.radius l
      ≤ quadratic_part X n + (R ^ 2 + R) * lam := by
    refine le_trans ?_ (add_le_add le_rfl (h2 n))
    unfold quadratic_part
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (s.radius_nonneg i)) (s.radius_nonneg l)
    have := abs_sub_abs_le_abs_sub (m2' n i l) (X.m2 n i l)
    linarith
  have total : lam + lam * R + (R ^ 2 + R) * lam + 2 * (10 * lam) ≤ FLOOR := by
    have h3 : R ^ 2 ≤ 10000 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right (show 1 + R + R ^ 2 + R + 20 ≤ 10300 by linarith) lam0
    linarith
  unfold offset at incl
  linarith

/-- The assumptions of `last_inequalities.contract` can be met, and all truth values can be True: one component, one
block, all errors 0. -/
example : ∃ (X : Input 1 1) (B : Balls 1), Stages X (fun _ _ => 1) (fun _ _ => 1) (fun _ => 0) 0 ∧
    B ∈ _root_.final.last_inequalities X ∧ Tests X B := by
  let X : Input 1 1 :=
    { c := 1 / 2, w0 := 1 / 2, t := 1 / 2, tau := 1, c_mu := 1 / 2, mu := 1, sup_epsilon := 0, sup_grad_epsilon := 0,
      varkappa := 0, beta_c := 2, m := 1, tl := fun _ => 1, tau_rows_pi := fun _ => 1, radius := fun _ => 1,
      d_a := fun _ => 0, s := fun _ => 1, U := fun _ _ => 1, couplings := fun _ _ => 0, omega1_low := fun _ => 0,
      omega1_high := fun _ => 2, sobolev := some 1, x_star := 0, x_star_box := 0, d_sup := 0, eps_chi := 0,
      gradW_lower := 1, d_grad := 0, d_0 := 0, g3 := 0, far_gradL3 := 0, far_sup := 0, gradWs_L3 := 0, sup_S := 0,
      tau_pi := 1, x_pi := 0, beta := 0, gradU_L3 := fun _ => 0, U_sup := fun _ => 0, zeta_L2_sup := fun _ => 0,
      zeta_L3_sup := fun _ => 0, delta_adj := fun _ => 0, c_norm := fun _ => 0, e_row := fun _ => 0,
      res := fun _ => 0, m0 := fun _ => 0, m1 := fun _ _ => 1, m2 := fun _ _ _ => 0, G := fun _ _ => 1, E_T := 0,
      round_Xi2 := 0, round_Xh := 0 }
  have F0 := FLOOR_pos
  have Fs : FLOOR ≤ 1 / 10 ^ 10 := by unfold FLOOR; norm_num
  have S3 : S_3 X = 1 := rfl
  have dO : d_omega X = 0 := by simp [d_omega, X]
  have oc : omega_c X = 1 := by norm_num [omega_c, X]
  have eP : P X = 2 * Real.pi := by unfold P; rw [oc, dO, sub_zero, div_one]
  have eh : P_half X = Real.pi := by unfold P_half; rw [eP]; ring
  have ea : a X = √2 + FLOOR := by norm_num [a, X]
  have tp : tau_projected X = 1 := by simp [tau_projected, X]
  have stages : Stages X (fun _ _ => 1) (fun _ _ => 1) (fun _ => 0) 0 :=
    { rows := fun _ => by norm_num [X]
      rows_pi := fun _ => by norm_num [X]
      w0_le := by norm_num [X]
      radius_nonneg := fun _ => zero_le_one
      m_nonneg := zero_le_one
      S_3_nonneg := by rw [S3]; exact zero_le_one
      pins := fun _ =>
        { w0_pos := by norm_num [X]
          eps_nonneg := le_rfl
          norm_bound := by simp [X]
          column := by simp [X]
          values := by simp [gram_form, X]
          exact_sym := fun _ _ => rfl
          exact_nonneg := fun x => by simpa [gram_form] using mul_self_nonneg (x 0)
          stored_sym := fun _ _ => rfl
          sum_error := fun x => by
            rw [sub_self, abs_zero]
            exact mul_nonneg (mul_nonneg (by norm_num) (by simp)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          printed := fun _ _ => by
            change |(1 : ℝ) - 1| ≤ _
            rw [sub_self, abs_zero]
            exact add_nonneg (mul_nonneg u_nonneg (abs_nonneg _)) (div_nonneg etaMin_nonneg zero_le_two)
          trace := by norm_num
          size := by norm_num } }
  have req : Requires X :=
    { c_mu_pos := by norm_num [X]
      c_mu_lt := by norm_num [X]
      mu_pos := by norm_num [X]
      c_pos := by norm_num [X]
      w0_pos := by norm_num [X]
      weights_nonneg := by norm_num [X]
      frequency := by rw [dO, oc]; exact one_pos
      intervals := fun _ => by rw [dO, oc]; norm_num [X]
      c_lt := by norm_num [X]
      tau_pos := by norm_num [X]
      t_pos := by norm_num [X]
      P_pos := by rw [eP]; positivity
      a_nonneg := by rw [ea]; exact add_nonneg (Real.sqrt_nonneg _) F0.le
      scalars := by norm_num [X]
      lists := fun _ => by norm_num [X]
      second := by norm_num [X]
      g3_nonneg := le_rfl
      box := by norm_num [X]
      projected := by rw [tp]; norm_num [X]
      model := by norm_num [X]
      scales := fun _ => by norm_num [X]
      pins := fun _ => by norm_num [X] }
  have eg3 : g3 X = 0 := by
    have : over_box X X.gradU_L3 X.far_gradL3 = 0 := by simp [over_box, X]
    unfold g3; rw [this]; exact min_eq_right (by simp only [X, zero_add]; exact F0.le)
  have eb0 : b0 X = 0 := by simp [b0, over_box, X]
  have ebox : e_box X = 0 := by unfold e_box; rw [eg3, eb0]; simp
  have eeps : epsilon X = FLOOR := by
    unfold epsilon; rw [ebox]; simp [X]
  have eeps' : epsilon_prime X = FLOOR := by
    unfold epsilon_prime; rw [ebox]; simp [X]
  have s2 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have shalf : 7 / 10 ≤ √X.w0 := by
    refine (Real.le_sqrt (by norm_num) (by norm_num [X])).2 ?_
    norm_num [X]
  have k0 : K_0_undivided X ≤ 3 := by
    have c7 : (7 : ℝ) / 10 ≤ √X.c := shalf
    unfold K_0_undivided
    rw [ea, div_le_iff₀ (lt_of_lt_of_le (by norm_num) c7)]
    linarith
  have kp : K_pi_undivided X ≤ 2 := by
    unfold K_pi_undivided
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num [X]
  have k00 : 0 ≤ K_0_undivided X := zero_le_one.trans (K_0_undivided_ge req)
  have kp0 : 0 ≤ K_pi_undivided X := Real.sqrt_nonneg _
  have eta_le : eta X ≤ 1 / 2 := by
    unfold eta
    rw [eeps]
    have := mul_le_mul_of_nonneg_right (add_le_add k0 kp) F0.le
    linarith
  have e1 : eta X < 1 := eta_le.trans_lt (by norm_num)
  have g1 := g_ge req stages e1
  have g2 : g X ≤ 2 := by
    unfold g; rw [div_le_iff₀ (by linarith)]; linarith
  have KN1 := K_N_ge req stages e1
  have KN : K_N X ≤ 10 := by
    have h1 := mul_le_mul k0 g2 (zero_le_one.trans g1) (by norm_num)
    have h2 := mul_le_mul kp g2 (zero_le_one.trans g1) (by norm_num)
    unfold K_N K_0 K_pi; linarith
  have L0 := L1_nonneg X
  have L1 : L1_w X ≤ 1 := by
    have h1 : 1 ≤ √(2 * Real.pi) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
    have h2 : 1 ≤ √(2 * √X.w0) := Real.one_le_sqrt.2 (by linarith)
    exact mul_le_one₀ (inv_le_one_of_one_le₀ h1) (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_le_one_of_one_le₀ h2)
  have erho : rho X = FLOOR := by
    have n' : N_prime X = 0 := by
      have x0 : X.x_star = 0 := rfl
      have xb : X.x_star_box = 0 := rfl
      unfold N_prime
      rw [x0, xb, mul_zero, add_zero]
      refine min_eq_left (div_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans g1) (Real.sqrt_nonneg _)) ?_)
        (Real.sqrt_nonneg _))
      exact add_nonneg le_rfl F0.le
    unfold rho; rw [n']; simp [X]
  have br : bracket X ≤ 12 := by
    have rl : r_L X = FLOOR := by unfold r_L; rw [S3]; simp [X]
    have M3 : M_minus X ≤ 3 * FLOOR := by
      have h1 : FLOOR / (2 * √X.w0) ≤ FLOOR := div_le_self F0.le (by linarith)
      have h2 : X.sup_S / X.w0 = 0 := by simp [X]
      unfold M_minus; rw [rl, eeps', h2]; linarith
    have M0 := M_minus_nonneg req stages
    have pi4 := Real.pi_le_four
    have pi0 := Real.pi_pos
    have mb : m_bound X ≤ 3 := by
      have h1 : 1 / X.w0 = 2 := by norm_num [X]
      have h2 := mul_le_mul pi4 M3 M0 (by norm_num)
      unfold m_bound; rw [h1, eh]; linarith
    have eb : beta X = FLOOR := by simp [beta, X]
    have h3 : 2 * Real.pi / K_N X ≤ 8 := (div_le_self (by positivity) KN1).trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_right pi4 F0.le
    unfold bracket; rw [eh, eb]; linarith
  have br0 : 0 ≤ bracket X := by
    have h1 := m_bound_ge req stages
    have h2 : 0 ≤ 1 / X.w0 := div_nonneg zero_le_one req.w0_pos.le
    have h3 : 0 ≤ 2 * P_half X * beta X :=
      mul_nonneg (mul_nonneg zero_le_two (P_half_nonneg req)) (beta_nonneg req)
    have h4 : 0 ≤ 2 * P_half X / K_N X :=
      div_nonneg (mul_nonneg zero_le_two (P_half_nonneg req)) (zero_le_one.trans KN1)
    unfold bracket; linarith
  let B : Balls 1 := ⟨⟨FLOOR, 0, le_rfl⟩, 1 / 100, 0, fun _ => ⟨0, 0, le_rfl⟩, fun _ => FLOOR⟩
  have only : ∀ x, B.rho.Contains x → x = FLOOR := by
    intro x hx
    have h1 : |x - FLOOR| ≤ 0 := hx
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  have pin0 : (⟨0, 0, le_rfl⟩ : Arb) ∈
      pin_charge (X.c_norm 0) X.eps_chi X.w0 X.G (X.couplings 0) X.E_T X.round_Xi2 X.round_Xh := by
    have z : ∀ y : ℝ, y = 0 → (0 : ℝ) ∈ pin_charge.root y := fun y hy => ⟨0, hy.le, Real.sqrt_zero.symm⟩
    unfold pin_charge
    simp only [Prog.mem_bind, Prog.mem_require]
    refine ⟨(), req.pins 0, 0, z _ (by simp [gram_form, X]), 0, z _ (by simp [X]), 0, z _ (by simp [X]), 0,
      z _ (by simp [X]), ?_⟩
    have c0 : X.c_norm 0 = 0 := rfl
    have r0 : X.round_Xh = 0 := rfl
    change |_ - (0 : ℝ)| ≤ (0 : ℝ)
    simp [c0, r0]
  refine ⟨X, B, stages, ?_, ?_⟩
  · unfold _root_.final.last_inequalities
    simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure]
    refine ⟨(), req, B.rho, ?_, 1 / 100, ?_, fun _ _ => 0, ?_, 0, ?_, B.pin, ?_, B.root, ?_, rfl⟩
    · change |rho X - FLOOR| ≤ 0
      rw [erho, sub_self, abs_zero]
    · change (0 : ℝ) ≤ 1 / 100
      norm_num
    · intro i j
      change entry X i j ^ 2 ≤ 0
      have : entry X i j = 0 := by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [entry, X]
      rw [this]; norm_num
    · change √(∑ _i : Fin 1, ∑ _j : Fin 1, (0 : ℝ)) ≤ 0
      simp
    · intro n
      rw [Subsingleton.elim n 0]
      exact pin0
    · intro n A hA
      have A0 : A = 0 := by
        have h1 : |A - 0| ≤ 0 := hA
        simpa using h1
      have d0 : X.delta_adj n = 0 := rfl
      have r0 : X.e_row n = 0 := rfl
      change √((X.delta_adj n + FLOOR + A) ^ 2 + (X.e_row n / X.mu) ^ 2) ≤ FLOOR
      rw [A0, d0, r0, zero_add, add_zero, zero_div, zero_pow two_ne_zero, add_zero, Real.sqrt_sq F0.le]
  · have pi4 := Real.pi_le_four
    have pi0 := Real.pi_pos
    have FF : FLOOR * FLOOR ≤ 1 / 10 ^ 20 := by unfold FLOOR; norm_num
    have FF0 : 0 ≤ FLOOR * FLOOR := mul_nonneg F0.le F0.le
    refine { eta := e1, i := ?_, ii := ?_, iii := ?_, U4 := zero_lt_one, inclusion := ?_, N5 := ?_ }
    · change 2 * K_N X * L1_w X * (1 / 100) < 1
      have := mul_le_mul KN L1 L0 (by norm_num)
      linarith
    · intro x hx
      rw [only x hx]
      change 4 * FLOOR * FLOOR * bracket X ≤ 1 / 100 * (1 / 100)
      have := mul_le_mul FF br br0 (by norm_num)
      linarith
    · intro x hx
      rw [only x hx]
      change 4 * m_bound X * FLOOR * FLOOR
        + 4 * P_half X * FLOOR * (X.x_star + 2 * L1_w X * FLOOR * (1 / 100) + 2 * beta X * FLOOR) ≤ 1 / 100 * (1 / 100)
      have x0 : X.x_star = 0 := rfl
      have eb : beta X = FLOOR := by simp [beta, X]
      have mb : m_bound X ≤ 12 := by
        have h1 : 0 ≤ 2 * P_half X * beta X :=
          mul_nonneg (mul_nonneg zero_le_two (P_half_nonneg req)) (beta_nonneg req)
        have h2 : 0 ≤ 2 * P_half X / K_N X :=
          div_nonneg (mul_nonneg zero_le_two (P_half_nonneg req)) (zero_le_one.trans KN1)
        have h3 := br
        unfold bracket at h3; linarith
      rw [x0, eb, eh, zero_add]
      have a1 := mul_le_mul_of_nonneg_right mb FF0
      have a2 : 2 * L1_w X * FLOOR * (1 / 100) + 2 * FLOOR * FLOOR ≤ FLOOR := by
        have h1 := mul_le_mul_of_nonneg_right L1 F0.le
        have h2 := mul_le_mul_of_nonneg_right Fs F0.le
        linarith
      have a3 : 0 ≤ 2 * L1_w X * FLOOR * (1 / 100) + 2 * FLOOR * FLOOR :=
        add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two L0) F0.le) (by norm_num))
          (mul_nonneg (mul_nonneg zero_le_two F0.le) F0.le)
      have a4 := mul_le_mul (mul_le_mul_of_nonneg_right pi4 F0.le) a2 a3 (mul_nonneg (by norm_num) F0.le)
      linarith
    · intro n x hx
      rw [only x hx]
      change offset X n + ell X n * (2 * FLOOR) ^ 2 + 2 * FLOOR * FLOOR ≤ |X.s n| * X.radius n
      have off : offset X n = FLOOR := by
        rw [Subsingleton.elim n 0]; simp [offset, linear_part, quadratic_part, X]
      have rhs : |X.s n| * X.radius n = 1 := by simp [X]
      have el : ell X n ≤ 2 := by
        refine (min_le_right _ _).trans ?_
        have z : X.zeta_L3_sup n = 0 := rfl
        have w : X.w0 = 1 / 2 := rfl
        rw [S3, z, w]; linarith
      have q : (2 * FLOOR) ^ 2 = 4 * (FLOOR * FLOOR) := by ring
      have a1 := mul_le_mul_of_nonneg_right el (sq_nonneg (2 * FLOOR))
      rw [off, rhs]
      linarith
    · intro x hx
      rw [only x hx]
      change 2 * FLOOR / √X.w0 + FLOOR < 1
      have h1 : 2 * FLOOR / √X.w0 ≤ 4 * FLOOR := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) shalf)]
        have := mul_le_mul_of_nonneg_left shalf (show 0 ≤ 4 * FLOOR by linarith)
        linarith
      linarith

end last_inequalities

end final

#print axioms final.upper_end.contract
#print axioms final.gather.contract
#print axioms final.pin_charge.contract
#print axioms final.last_inequalities.contract
#print axioms final.last_inequalities.floor_pays
