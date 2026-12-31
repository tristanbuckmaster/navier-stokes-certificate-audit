import Audit.Common.PackedStoredSums

/-!
# The stored losses of a packed front are finite

`elimination.packed_run.RunTests` (`Audit/Common/PackedRun.lean`) has one field that nobody supplied, `sur_le`: on the
rows of `R` the loss `sur` of the old model lies in `[0, 2^1000]`. Here it is proved, with `2^40` in place of `2^1000`
(the number of step 4 of `PackedFront.conclude` on `factor.md`). It follows from the other fields, that is from what the
program tests and from the sizes (`sur_bounds`).

1. **The residuals** of a row `x` of `R` are at most 40 in every word (`residual_le`). The entry that is assembled is at
   most 18 (the test of `amax`), the products that are taken off have moduli of sum at most 1 (the test of `q`), and
   the roundings are very small. All three are results of the old proof (`chunk_result`, `pre_ok`, `hist_bound`).
2. **The sums `r`** of the old model (`addRowSums`, `sumsRows`, `rPivot`, `rCard`, `rAll`), in
   `Audit/Common/PackedStoredSums.lean`. The square blocks, the pivot rows and the column sums never touch a row of
   `R`. So `r x` is the row sums of the residuals of one pass, on the card that owns `x`. Every addition is of numbers
   in `[0, N]` with `N` a whole number, and rounding does not pass a whole number. So no rounding errors are counted:
   `r x <= 20480 k` (`rCard_le`, `rAll_le`).
3. **`sur`** is then at most `2^40`.

Then: `RunDiag.toTests` and `RunDiag.toRun` (`RunTests` and `Run` without `sur_le`), `Given.of_diag` and `contract`
(`packed_supply.contract` with each packed front given without `stored` and without `sur_le`).

What is still assumed is what `RunCore` and `diag` say; the docstrings there name the suppliers. No line of the
program tests `forms`. The reports behind `exponents` and `diag` are not lost (`Assumptions.md`,
section 8, N27 (e)). The model is the program only under the point on the rows of a pass that stands in the header of `PackedFront.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Cells
open NSOrbit.Rnd2aDefs
open elimination.packed_front
open elimination.packed_run (RunCore RunTests)
open scoped BigOperators Classical

namespace elimination.packed_stored

/-! ## 6. `pending` is not below the exact loss, from the fields that are needed -/

/-- One part: the sum over its rows that lie at place `i` is the term of the row that `find?` gives. -/
private lemma one_part (S : StoredForm) (inc : ∀ r < S.m, ∀ s < r, S.place s < S.place r) (i : ℕ)
    (v : ℕ → ℝ) :
    (∑ r ∈ Finset.range S.m, if S.place r = i then v r else 0)
      = (((List.range S.m).find? fun r => S.place r = i).map v).getD 0 := by
  cases h : (List.range S.m).find? fun r => S.place r = i with
  | none =>
    refine Finset.sum_eq_zero fun r hr => if_neg fun c => ?_
    have := List.find?_eq_none.1 h r (List.mem_range.2 (Finset.mem_range.1 hr))
    simp [c] at this
  | some t =>
    have at_ : S.place t = i := by simpa using List.find?_some h
    have tm : t < S.m := List.mem_range.1 (List.mem_of_find?_eq_some h)
    rw [Finset.sum_eq_single t, if_pos at_]
    · rfl
    · intro s hs ne
      exact if_neg fun c => ne (NSOrbit.LapRnd123Ent.place_inj inc (Finset.mem_range.1 hs) tm (c.trans at_.symm))
    · exact fun c => absurd (Finset.mem_range.2 tm) c

private lemma exact_as_list (I : PackedInput) (forms : List StoredForm)
    (inc : ∀ S ∈ forms, ∀ r < S.m, ∀ s < r, S.place s < S.place r) (e : ℕ → ℤ) (i : ℕ) :
    pendingExact (forms.map FrontPart.form) e i =
      (((pendingForms { I with forms := forms }).filterMap fun S => S i).map
        fun t => t.1.val * (4 : ℝ) ^ (t.2 - e i)).sum := by
  induction forms with
  | nil => simp [pendingExact, pendingForms]
  | cons S l ih =>
    have ih' := ih fun T hT => inc T (List.mem_cons_of_mem _ hT)
    have head : pendingExact ((S :: l).map FrontPart.form) e i
        = (∑ r ∈ Finset.range S.m, if S.place r = i then (S.sur r).val * (4 : ℝ) ^ (S.expo r - e i) else 0)
          + pendingExact (l.map FrontPart.form) e i := rfl
    rw [head, ih', one_part S (inc S List.mem_cons_self) i]
    unfold pendingForms
    simp only [List.map_cons, List.filterMap_cons]
    cases h : (List.range S.m).find? fun r => S.place r = i with
    | none => simp
    | some r => simp

/-- **`pending` is at least the exact loss**, from the shape of the parts, `no_underflow` and the number of parts.
(`packed_front.pending_ge` says more, but asks all of `Run`, which contains `stored`.) -/
lemma exact_le_pending {M : ArithModel} {I : PackedInput} (parts : PartsOK I.cx I.n (I.forms.map FrontPart.form))
    (under : ∀ S ∈ I.forms, ∀ r < S.m, -304 ≤ S.expo r - I.e M (S.place r) ∨ (S.sur r).val ≤ 2 ^ (150 : ℤ))
    (few : I.forms.length ≤ 2 ^ 20) (e : ℕ → ℤ) (i : ℕ) (ei : e i = I.e M i)
    (fin : (pendingSurplus M I.forms e i).IsFin) :
    pendingExact (I.forms.map FrontPart.form) (I.e M) i ≤ (pendingSurplus M I.forms e i).val := by
  have shape : ∀ S ∈ I.forms, (∀ r < S.m, ∀ s < r, S.place s < S.place r) ∧
      (∀ r < S.m, ∃ x hx, S.sur r = .finite x hx ∧ 0 ≤ x) := fun S hS => by
    have h := parts (FrontPart.form S) (List.mem_map_of_mem hS)
    exact ⟨h.2.1, h.2.2.2.2⟩
  have at_ : ∀ S ∈ pendingForms I, ∀ t, S i = some t →
      ∃ T ∈ I.forms, ∃ r < T.m, T.place r = i ∧ t = (T.sur r, T.expo r) := by
    intro S hS t ht
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hS
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 ht
    exact ⟨T, hT, r, List.mem_range.1 (List.mem_of_find?_eq_some hr), by simpa using List.find?_some hr, rfl⟩
  rw [pending_eq] at fin ⊢
  have c := elimination.factor.pending_surplus.contract M (pendingForms I) e i
    (fun S hS t ht => by
      obtain ⟨T, hT, r, rm, -, rfl⟩ := at_ S hS t ht
      obtain ⟨x, hx, ex, x0⟩ := (shape T hT).2 r rm
      change NonNegOrInf (T.sur r)
      rw [ex]
      exact nonNegOrInf_of_fin trivial x0)
    (fun S hS t ht => by
      obtain ⟨T, hT, r, rm, pl, rfl⟩ := at_ S hS t ht
      have := under T hT r rm
      rw [pl, ← ei] at this
      exact this)
    (by rw [pendingForms, List.length_map]; exact few) fin
  have p0 : 0 ≤ (((pendingForms I).filterMap fun S => S i).map fun t => t.1.val * (4 : ℝ) ^ (t.2 - e i)).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    obtain ⟨S, hS, eq⟩ := List.mem_filterMap.1 ht
    obtain ⟨T, hT, r, rm, -, rfl⟩ := at_ S hS t eq
    obtain ⟨x, hx, ex, x0⟩ := (shape T hT).2 r rm
    refine mul_nonneg ?_ (zpow_nonneg (by norm_num) _)
    change 0 ≤ (T.sur r).val
    rw [ex]; exact x0
  have same : pendingExact (I.forms.map FrontPart.form) (I.e M) i
      = pendingExact (I.forms.map FrontPart.form) e i := by
    unfold pendingExact
    simp only [ei]
  rw [same, exact_as_list I I.forms (fun S hS => (shape S hS).1) e i]
  refine le_trans ?_ c.2.1
  exact le_mul_of_one_le_left p0 (le_add_of_nonneg_right (zpow_nonneg (by norm_num) _))

/-- The hypotheses of the old proof (`Ctx`) from `RunCore` and `no_underflow`. -/
lemma context {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site k m : ℕ}
    (h : RunCore M Lb I site k m)
    (under : ∀ S ∈ I.forms, ∀ r < S.m, -304 ≤ S.expo r - I.e M (S.place r) ∨ (S.sur r).val ≤ 2 ^ (150 : ℤ)) :
    NSOrbit.LapRnd123V0.Ctx M Lb I site := by
  have parts : PartsOK I.cx I.n (I.forms.map FrontPart.form) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, parts⟩ := h.require
    exact parts
  refine ⟨h.libs, h.require, h.reports, h.exponents, h.accepted, h.bits, h.forms, h.size, h.deltafin, h.delta0,
    h.delta1, fun i hi => ?_⟩
  have f := h.pendfin i hi
  dsimp only
  split_ifs at f ⊢ with c
  · have e : I.e1 M i = I.e M i := by
      unfold PackedInput.e PackedInput.e2
      rw [if_pos c, add_zero]
    exact ⟨f, exact_le_pending parts under h.forms (I.e1 M) i e f⟩
  · exact ⟨f, exact_le_pending parts under h.forms (I.e M) i rfl f⟩

/-! ## 7. The residuals of a row of `R` -/

open NSOrbit.LapRnd123V0 NSOrbit.LapRnd123Chunk NSOrbit.LapRnd123Hist in
/-- **Every word of a residual in a row of `R` is at most 40** (lines 847, 968, 1134-1135 through the old proof). -/
lemma residual_le {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site : ℕ}
    (C : Ctx M Lb I site) (x : ℕ) (kx : I.k ≤ x) (xn : x < I.n) (J : ℕ) (hJ : J < I.nChunks) (y : ℕ)
    (y1 : I.lo J ≤ y) (y2 : y < I.hi J) (c : ℕ) (hc : c < nParts I.cx) :
    (I.residual M Lb J x y c).IsFin ∧ |(I.residual M Lb J x y c).val| ≤ 40 := by
  have yk : y < I.k := lt_of_lt_of_le y2 (min_le_left _ _)
  have yx : y ≤ x := by omega
  have ne : x ≠ y := by omega
  have chunk : y / I.w = J := NSOrbit.LapRnd123Norm.chunk_of C hJ y1 y2
  obtain ⟨W, words, res, zs, hist, -, norms, len⟩ := chunk_result C x y yk yx xn
  rw [chunk] at res
  have v0 := v0_ok C x y yx xn
  have P := pre_ok C x y yx xn
  set V := (I.V0 M Lb).entry x y with hV
  have np : (nParts I.cx : ℝ) ≤ 2 := (np_pos I.cx).2
  have parts : ∑ d ∈ Finset.range (nParts I.cx), |(V d).1.val + (V d).2.val| ≤ 18 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun d hd => ?_)) (le_trans P.size (by linarith))
    rw [hV, v0.off d (Finset.mem_range.1 hd) (Or.inl ne)]
  have part : ∀ d < nParts I.cx, |(V d).1.val + (V d).2.val| ≤ 18 := fun d hd =>
    le_trans (Finset.single_le_sum (f := fun d => |(V d).1.val + (V d).2.val|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 hd)) parts
  have long : zs.length ≤ 2 ^ 22 := by
    have := (rounds_bounds C).2
    omega
  have bound := hist_bound I.cx V W zs hist (by omega) norms (fun _ => 18) fun d hd => by
    refine ⟨by norm_num, by norm_num, ?_, Or.inl (part d hd)⟩
    have := v0.words d hd
    rw [← hV] at this
    linarith
  have err : (zs.length : ℝ) * (2 * u ^ 2 * ∑ _d ∈ Finset.range (nParts I.cx), ((18 : ℝ) + 5)) ≤ 1 := by
    have a : (zs.length : ℝ) ≤ 2 ^ 22 := by exact_mod_cast long
    have b : ∑ _d ∈ Finset.range (nParts I.cx), ((18 : ℝ) + 5) ≤ 46 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    have small : (2 : ℝ) ^ 22 * (2 * u ^ 2 * 46) ≤ 1 := by
      unfold u
      norm_num
    refine le_trans (mul_le_mul a (mul_le_mul_of_nonneg_left b (by positivity)) ?_ (by positivity)) small
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by norm_num)
  have vn : ‖entryValue I.cx V‖ ≤ 18 := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) (le_trans (le_of_eq ?_) parts)
    cases hcx : I.cx with
    | false => simp [entryValue, nParts]
    | true => simp [entryValue, nParts, Finset.sum_range_succ]
  have zn : ‖zs.sum‖ ≤ 1 := by
    have := norm_multiset_sum_le (zs : Multiset ℂ)
    rw [Multiset.sum_coe, Multiset.map_coe, Multiset.sum_coe] at this
    exact le_trans this norms
  have wn : ‖entryValue I.cx W‖ ≤ 20 := by
    have a := norm_le_norm_add_norm_sub' (entryValue I.cx W) (entryValue I.cx V - zs.sum)
    have b := norm_sub_le (entryValue I.cx V) zs.sum
    linarith [bound.trans err]
  have sum : |(W c).1.val + (W c).2.val| ≤ 20 := by
    refine le_trans ?_ wn
    by_cases c0 : c = 0
    · rw [c0]
      exact Complex.abs_re_le_norm (entryValue I.cx W)
    · have c1 : c = 1 := by
        unfold nParts at hc
        split_ifs at hc <;> omega
      have cx : I.cx = true := by
        cases hcx : I.cx
        · rw [hcx] at hc; simp [nParts] at hc; omega
        · rfl
      have im : (entryValue I.cx W).im = (W 1).1.val + (W 1).2.val := by simp [entryValue, cx]
      rw [c1, ← im]
      exact Complex.abs_im_le_norm _
  obtain ⟨fin, -, lo⟩ := words c hc
  rw [← res c]
  refine ⟨fin, ?_⟩
  have hu := two_u
  have tri : |(W c).1.val| ≤ |(W c).1.val + (W c).2.val| + |(W c).2.val| := by
    have := abs_add_le ((W c).1.val + (W c).2.val) (-(W c).2.val)
    rwa [add_neg_cancel_right, abs_neg] at this
  have low : |(W c).2.val| ≤ 1 / 1000000 * |(W c).1.val| :=
    le_trans lo (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  linarith [abs_nonneg (W c).1.val]

/-! ## 8. The loss of a row of `R` -/

/-- **The loss `sur` of a row of `R` is at least 0 and at most `2^40`** (step 4 of `PackedFront.conclude`), from
`RunCore` and `no_underflow`. -/
theorem sur_bounds {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site k m : ℕ}
    (h : RunCore M Lb I site k m)
    (under : ∀ S ∈ I.forms, ∀ r < S.m, -304 ≤ S.expo r - I.e M (S.place r) ∨ (S.sur r).val ≤ 2 ^ (150 : ℤ))
    (i : Fin m) :
    (I.sur M Lb site (k + i)).IsFin ∧ 0 ≤ (I.sur M Lb site (k + i)).val ∧
      (I.sur M Lb site (k + i)).val ≤ 2 ^ (40 : ℤ) := by
  have C := context h under
  have S := C.sizes
  have kx : I.k ≤ k + (i : ℕ) := by have := h.pivots; omega
  have xn : k + (i : ℕ) < I.n := by have := i.isLt; have := h.order; omega
  have kn : I.k ≤ 2 ^ 21 := le_trans S.kn S.n
  have r : Le (I.rAll M Lb site (k + i)) (2 ^ 36) :=
    (rAll_le h.libs S C.rows.1 C.rows.2 site _ kx fun J hJ y y1 y2 c hc =>
      residual_le C _ kx xn J hJ y y1 y2 c hc).mono (by norm_num at kn ⊢; omega)
  have f51 : IsFloat64 (1 + (2 : ℝ) ^ (-51 : ℤ)) := by
    have e : (1 : ℝ) + 2 ^ (-51 : ℤ) = ((2 ^ 51 + 1 : ℤ) : ℝ) * 2 ^ (-51 : ℤ) := by push_cast; norm_num
    rw [e]
    exact NSOrbit.KitFloat.isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num)
  have c51 : Le (f64 (1 + (2 : ℝ) ^ (-51 : ℤ))) 2 := by
    have e : f64 (1 + (2 : ℝ) ^ (-51 : ℤ)) = .finite _ f51 := dif_pos f51
    rw [e]
    refine ⟨trivial, ?_, ?_⟩
    · change (0 : ℝ) ≤ 1 + 2 ^ (-51 : ℤ)
      positivity
    · change 1 + (2 : ℝ) ^ (-51 : ℤ) ≤ ((2 : ℕ) : ℝ)
      norm_num
  have c30 : Le sumFactor 2 := by
    have f := NSOrbit.LapRnd123Norm.isF_sumFactor
    have e : sumFactor = .finite _ f := dif_pos f
    rw [e]
    refine ⟨trivial, ?_, ?_⟩
    · change (0 : ℝ) ≤ 1 + 2 ^ (-30 : ℤ)
      positivity
    · change 1 + (2 : ℝ) ^ (-30 : ℤ) ≤ ((2 : ℕ) : ℝ)
      norm_num
  have ap : Le (I.apriori M) 1 := by
    obtain ⟨fin, val⟩ := NSOrbit.LapRnd123Main.apriori_spec C
    have np := (NSOrbit.LapRnd123V0.np_pos I.cx).2
    have nn : (I.n : ℝ) ≤ 2 ^ 21 := by exact_mod_cast S.n
    have rr : (I.rounds : ℝ) ≤ 1 + 2 ^ 21 := by
      exact_mod_cast (NSOrbit.LapRnd123Chunk.rounds_bounds C).2
    have ff : (I.forms.length : ℝ) ≤ 2 ^ 20 := by exact_mod_cast h.forms
    refine ⟨fin, ?_, ?_⟩
    · rw [val]
      unfold NSOrbit.LapRnd123Main.ap
      positivity
    · rw [val]
      unfold NSOrbit.LapRnd123Main.ap
      have sum : (I.rounds : ℝ) + (I.forms.length : ℝ) + 1 ≤ 2 ^ 23 := by
        have : (1 : ℝ) + 2 ^ 21 + 2 ^ 20 + 1 ≤ 2 ^ 23 := by norm_num
        linarith
      have small : (40 : ℝ) * 2 * 2 ^ 21 * 2 ^ 23 * u ^ 2 ≤ ((1 : ℕ) : ℝ) := by
        unfold u
        norm_num
      refine le_trans ?_ small
      gcongr
  have a := mul_rn_le M r c51 (by norm_num)
  have b := add_rn_le M a ap (by norm_num)
  have c := mul_rn_le M b c30 (by norm_num)
  refine ⟨c.1, c.2.1, c.2.2.trans ?_⟩
  norm_num

/-- **`Run` from `RunCore` and `no_underflow`**: the field `stored` follows. -/
theorem run_of_core {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site k m : ℕ}
    (h : RunCore M Lb I site k m)
    (under : ∀ S ∈ I.forms, ∀ r < S.m, -304 ≤ S.expo r - I.e M (S.place r) ∨ (S.sur r).val ≤ 2 ^ (150 : ℤ)) :
    Run M Lb I site k m := by
  have small : m < 2 ^ 30 := by have := h.size; have := h.order; omega
  refine ⟨h.pivots, h.order, h.libs, h.require, h.reports, h.exponents, h.accepted, h.bits, h.forms, h.size,
    h.deltafin, h.delta0, h.delta1, h.pendfin, under, fun i => ?_⟩
  obtain ⟨fin, s0, s1⟩ := sur_bounds h under i
  refine elimination.packed_run.stored_finite M I.cx small fin ?_
  rw [abs_of_nonneg s0]
  exact s1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-! ## 9. `RunTests` without `sur_le`, and `packed_supply.contract` -/

/-- `RunTests` without `sur_le`: what the program tests, and the sizes. -/
structure RunDiag (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site k m : ℕ) : Prop
    extends RunCore M Lb I site k m where
  /-- As `RunTests.diag`: test `elimination/kernels/factor.cu:202-205` on the diagonal of every loaded part, zero
  entries too. Supplier: a run without report. That no report is lost is shown by reading (`Assumptions.md`,
  section 8, N27 (e)). -/
  diag : ∀ S ∈ I.forms, ∀ r < S.m, -700 ≤ S.exponent (I.e M) r r

/-- **`sur_le` follows**: `RunDiag` gives `RunTests`. -/
theorem RunDiag.toTests {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site k m : ℕ}
    (h : RunDiag M Lb I site k m) : RunTests M Lb I site k m := by
  have under : ∀ S ∈ I.forms, ∀ r < S.m,
      -304 ≤ S.expo r - I.e M (S.place r) ∨ (S.sur r).val ≤ 2 ^ (150 : ℤ) := by
    intro S hS r hr
    have t := h.diag S hS r hr
    unfold StoredForm.exponent at t
    exact Or.inl (by omega)
  refine ⟨h.toRunCore, h.diag, fun i => ?_⟩
  obtain ⟨-, s0, s1⟩ := sur_bounds h.toRunCore under i
  exact ⟨s1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)), s0⟩

theorem RunDiag.toRun {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site k m : ℕ}
    (h : RunDiag M Lb I site k m) : Run M Lb I site k m :=
  h.toTests.toRun

open elimination.numeric in
/-- `packed_supply.Given` from what the program tests. -/
theorem Given.of_diag {M : ArithModel} {Lb : ArithLibsV5} {cx : Bool} {k m : ℕ} {δ : Float64Val}
    {W : eliminate_fronts.PackedData k m} {I : PackedInput} {site : ℕ} (cx_eq : I.cx = cx) (delta_eq : I.delta = δ)
    (data_eq : W = run_data M Lb I site k m) (tests : RunDiag M Lb I site k m) :
    elimination.packed_supply.Given M Lb cx k m δ W I site :=
  elimination.packed_supply.Given.of_tests cx_eq delta_eq data_eq tests.toTests

open elimination.numeric in
/-- As `packed_supply.TaskFacts`, but a packed front is given by `RunDiag`: no `stored`, no `sur_le`. -/
def TaskFacts (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) {κ : Kind} :
    eliminate_fronts.Task κ → List eliminate_fronts.Left → Prop
  | .none n rescale ids gather, kids => eliminate_fronts.Task.Facts M cx (.none n rescale ids gather) kids
  | .dense k m C rescale ids δ gather, kids =>
    eliminate_fronts.Task.Facts M cx (.dense k m C rescale ids δ gather) kids
  | .packed k m _ δ gather, kids =>
    ∃ I site, I.cx = cx ∧ I.delta = δ ∧ gather kids = run_data M Lb I site k m ∧ RunDiag M Lb I site k m

open elimination.numeric elimination.packed_supply in
/-- **`packed_supply.contract` without `stored` and `sur_le`.** The conclusions are those of that theorem. -/
theorem contract (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) {κ : Kind} (cx_eq : cx = true ↔ κ = .complex)
    (nF : ℕ) (children : ℕ → List ℕ) (task : ℕ → eliminate_fronts.Task κ) (some_front : 0 < nF)
    (earlier : ∀ f < nF, ∀ g ∈ children f, g < f)
    (once : ((List.range nF).flatMap children).Perm (List.range (nF - 1)))
    (x : ℕ → ℂ) (leaf : ℕ → ℝ) (done : ℕ → eliminate_fronts.Left)
    (out : done ∈ eliminate_fronts nF children (fun f kids => eliminate_fronts.turn M cx (task f) kids)
      eliminate_fronts.Left.empty)
    (facts : ∀ f < nF, TaskFacts M Lb cx (task f) ((children f).map done))
    (represents : ∀ f < nF, (task f).energy ((children f).map done) x
      = leaf f + ((children f).map fun g => (done g).value x).sum) :
    (∀ f < nF, (done f).Good) ∧
    (∑ f ∈ Finset.range nF, (done f).piv x) + (done (nF - 1)).value x
      ≤ (∑ f ∈ Finset.range nF, leaf f) + ∑ f ∈ Finset.range nF, (done f).neg x ∧
    ∀ f < nF, ∀ (k m : ℕ) (ids : Fin (k + m) → ℕ) (δ : Float64Val)
      (gather : List eliminate_fronts.Left → eliminate_fronts.PackedData k m), task f = .packed k m ids δ gather →
      ∀ (I : PackedInput) (site : ℕ),
      elimination.packed_supply.Given M Lb cx k m δ (gather ((children f).map done)) I site → Within I →
      (done f).cnt = I.nNeg := by
  refine elimination.packed_supply.contract M Lb cx cx_eq nF children task some_front earlier once x leaf done out
    (fun f hf => ?_) represents
  have h := facts f hf
  revert h
  cases task f with
  | none n rescale ids gather => exact id
  | dense k m C rescale ids δ gather => exact id
  | packed k m ids δ gather =>
    rintro ⟨I, site, a, b, c, d⟩
    exact ⟨I, site, Given.of_diag a b c d⟩

/-- The run `packed_run.witness` has `RunDiag`. -/
private lemma witness_diag (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) :
    RunDiag M Lb (elimination.packed_run.input false) 0 1 1 := by
  refine ⟨elimination.packed_run.core M Lb hO false, fun S hS r _ => ?_⟩
  have S' : S = elimination.packed_run.Sform := by
    simpa [elimination.packed_run.input, elimination.packed_run.forms] using hS
  subst S'
  unfold StoredForm.exponent
  rw [elimination.packed_run.e_0]
  change -700 ≤ (0 - 0) - 92 + (0 - 0 : ℤ)
  norm_num

/-- The hypotheses of `sur_bounds` and `RunDiag` can all be met. -/
example : ∃ (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site k m : ℕ), RunDiag M Lb I site k m ∧ 0 < m := by
  obtain ⟨M, Lb, hO⟩ := NSOrbit.outside_v5_witness
  exact ⟨M, Lb, elimination.packed_run.input false, 0, 1, 1, witness_diag M Lb hO, Nat.one_pos⟩

open elimination.numeric elimination.packed_supply in
/-- The hypotheses of `contract` can all be met with a packed front, and the loop can return (the front of the example
in `PackedSupply.lean`; its run is degenerate). -/
example : ∃ (M : ArithModel) (task : ℕ → eliminate_fronts.Task .real) (done : ℕ → eliminate_fronts.Left),
    done ∈ eliminate_fronts 1 (fun _ => []) (fun f kids => eliminate_fronts.turn M false (task f) kids)
      eliminate_fronts.Left.empty ∧
    ∀ x : ℕ → ℂ, (done 0).piv x + (done 0).value x ≤ (task 0).energy [] x + (done 0).neg x := by
  obtain ⟨M, Lb, hO⟩ := NSOrbit.outside_v5_witness
  set I := elimination.packed_run.input false with hI
  set W := run_data M Lb I 0 1 1 with hW
  have d : RunDiag M Lb I 0 1 1 := witness_diag M Lb hO
  have g : elimination.packed_supply.Given M Lb false 1 1 I.delta W I 0 := Given.of_diag rfl rfl rfl d
  obtain ⟨s, hs⟩ := g.exists_result (fun i => (i : ℕ))
  set t : eliminate_fronts.Task .real := .packed 1 1 (fun i => (i : ℕ)) I.delta (fun _ => W) with ht
  set done := Function.update (fun _ : ℕ => eliminate_fronts.Left.empty) 0 s with hdone
  have out : done ∈ eliminate_fronts 1 (fun _ => []) (fun _ kids => eliminate_fronts.turn M false t kids)
      eliminate_fronts.Left.empty := by
    unfold eliminate_fronts
    exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  refine ⟨M, fun _ => t, done, out, fun x => ?_⟩
  have c := elimination.packed_stored.contract M Lb false (κ := .real) (by simp) 1 (fun _ => []) (fun _ => t)
    Nat.one_pos (fun _ _ _ h => absurd h List.not_mem_nil) (by simp) x (fun _ => t.energy [] x) done out
    (fun _ _ => ⟨I, 0, rfl, rfl, rfl, d⟩) (fun _ _ => by simp)
  simpa using c.2.1

end elimination.packed_stored

/-! ## Axioms -/

#print axioms elimination.packed_stored.sur_bounds
#print axioms elimination.packed_stored.run_of_core
#print axioms elimination.packed_stored.RunDiag.toTests
#print axioms elimination.packed_stored.contract
