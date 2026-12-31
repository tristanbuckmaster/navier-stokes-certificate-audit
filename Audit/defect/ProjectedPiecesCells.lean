import Audit.defect.ProjectedPiecesContract

/-!
# `defect/projected.py`, `cell_pieces`: the radii, the parts of a ring and the sum of the areas

Page: `projected.md`, `cell_pieces`.

* `defect.projected.cell_pieces.radius_spec`: the held radius `RN(RN(L0 t)/RN(1-t))` is within `3.01u` of
  `L0 t/(1-t)`, and so is a `Shift` of `ring_pieces` (`3.1u`).
* `defect.projected.cell_pieces.parts`: the length of the cell in a ring is the sum of the lengths in its parts.
* `defect.projected.cell_pieces.parts_area`: the sum over the parts in conclusion 3, for the lengths only. Its
  hypothesis `each` is the bound of one part (conclusion 3 of `ring_pieces.contract`); the theorem only adds these
  bounds and replaces `L k` by `ℓ`, if no part is extremely thin. It is not joined to the program.
* `defect.projected.cell_pieces.row_length`: on a kept piece `hi - lo` and the length differ by at most
  `2e ≤ 2.02e-12 far`.

**Not proved:** conclusion 1 (the shape of `P`), conclusion 2 as one statement (it is `ring_pieces.touch_complete`
on the part which contains the point), and conclusion 3 for a function `g` as an integral in `dR dθ` (here: the
lengths). The loops over rings, parts and cells stay outside.
-/

open NSOrbit NSOrbit.KitFloat Common Real MeasureTheory

namespace defect.projected.cell_pieces

open Pieces

/-- The radius of a break, lines 135-136. -/
noncomputable def radius (M : ArithModel) (L0 t : Float64Val) : Float64Val :=
  M.div_rn (M.mul_rn L0 t) (M.sub_rn float64One t)

theorem radius_spec (M : ArithModel) {L0 t : Float64Val} (lf : L0.IsFin) (tf : t.IsFin) (l0 : 10 ≤ L0.val)
    (l1 : L0.val ≤ 100) (t0 : t.val = 0 ∨ 1 / 10 ^ 100 ≤ t.val) (t1 : t.val ≤ 1 - 1 / 10 ^ 20) :
    (radius M L0 t).IsFin ∧
      |(radius M L0 t).val - L0.val * t.val / (1 - t.val)| ≤ 301 / 100 * u * (L0.val * t.val / (1 - t.val)) ∧
      |L0.val * t.val / (1 - t.val) - (radius M L0 t).val| ≤ 31 / 10 * u * (radius M L0 t).val := by
  have hu := u_nonneg
  have hu1 := u_hi
  have t00 : 0 ≤ t.val := by
    rcases t0 with h | h
    · exact h.symm.le
    · exact le_trans (by positivity) h
  have t11 : t.val ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / 10 ^ 20 := by positivity
    linarith
  have d0 : 1 / 10 ^ 20 ≤ 1 - t.val := by linarith
  have dp : 0 < 1 - t.val := lt_of_lt_of_le (by positivity) d0
  have big : ∀ x : ℝ, 0 ≤ x → x ≤ 10 ^ 23 → (lit M x).IsFin ∧ (lit M x).val = M.rn x := fun x a b => by
    refine litv M ?_
    rw [abs_of_nonneg a]
    exact b.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have n0 : 0 ≤ L0.val * t.val := mul_nonneg (by linarith) t00
  have n1 : L0.val * t.val ≤ 100 := by
    have := mul_le_mul l1 t11 t00 (by norm_num : (0 : ℝ) ≤ 100)
    linarith
  have s1 := big _ n0 (n1.trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have s2 := big (1 - t.val) dp.le (le_trans (by linarith : 1 - t.val ≤ 10 ^ 0 ) (pow_le_pow_right₀ (by norm_num)
    (by norm_num)))
  have r2 := rn_two M (x := 1 - t.val) (le_trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num : 20 ≤ 250))) d0)
  have e1 : M.mul_rn L0 t = lit M (L0.val * t.val) := mul_lit M lf tf
  have e2 : M.sub_rn float64One t = lit M (1 - t.val) := by rw [sub_lit M isFin_float64One tf, val_float64One]
  have dlo : (1 : ℝ) / 10 ^ 21 ≤ M.rn (1 - t.val) := by
    refine le_trans ?_ r2.1
    have a : (1 : ℝ) / 10 ^ 20 * (1 / 2) ≤ (1 - t.val) * (1 - u) :=
      mul_le_mul d0 (by linarith) (by norm_num) dp.le
    exact le_trans (by norm_num) a
  have dpos : 0 < M.rn (1 - t.val) := lt_of_lt_of_le (by positivity) dlo
  have e3 : radius M L0 t = lit M (M.rn (L0.val * t.val) / M.rn (1 - t.val)) := by
    unfold radius
    rw [e1, e2, div_lit M s1.1 s2.1 (by rw [s2.2]; exact dpos.ne'), s1.2, s2.2]
  rcases t0 with z | tbig
  · have q : L0.val * t.val = 0 := by rw [z, mul_zero]
    have v : radius M L0 t = lit M 0 := by rw [e3, q, rn_zero, zero_div]
    have w := big 0 le_rfl (by positivity)
    rw [v, w.2, rn_zero, q, zero_div]
    refine ⟨w.1, by simp, by simp⟩
  have nlo : (1 : ℝ) / 10 ^ 99 ≤ L0.val * t.val := by
    have a : (10 : ℝ) * (1 / 10 ^ 100) ≤ L0.val * t.val := mul_le_mul l0 tbig (by positivity) (by linarith)
    refine le_trans (le_of_eq ?_) a
    rw [show (100 : ℕ) = 99 + 1 from rfl, pow_succ]
    field_simp
  have r1 := rn_two M (x := L0.val * t.val) (le_trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num : 99 ≤ 250))) nlo)
  set a := M.rn (L0.val * t.val) with ha
  set d := M.rn (1 - t.val) with hd
  set N := L0.val * t.val with hN
  set D := 1 - t.val with hD
  have Np : 0 < N := lt_of_lt_of_le (by positivity) nlo
  have a0 : 0 < a := lt_of_lt_of_le (mul_pos Np (by
    have k : (1112 : ℝ) / 10 ^ 19 < 1 := by norm_num
    linarith)) r1.1
  set Q := N / D with hQ
  have Qp : 0 < Q := div_pos Np dp
  -- the quotient of the two held numbers
  have qlo : Q * (1 - 2 * u) ≤ a / d := by
    rw [le_div_iff₀ dpos]
    have x : Q * (1 - 2 * u) * d ≤ Q * (1 - 2 * u) * (D * (1 + u)) := by
      refine mul_le_mul_of_nonneg_left r2.2 (mul_nonneg Qp.le ?_)
      have k : (2 : ℝ) * (1112 / 10 ^ 19) < 1 := by norm_num
      linarith
    refine x.trans (le_trans ?_ r1.1)
    have e : Q * (1 - 2 * u) * (D * (1 + u)) = N * ((1 - 2 * u) * (1 + u)) := by
      rw [hQ]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ Np.le
    linarith [mul_nonneg hu hu, show (1 - 2 * u) * (1 + u) = 1 - u - 2 * (u * u) by ring]
  have qhi : a / d ≤ Q * (1 + 2 * u + 3 * (u * u)) := by
    rw [div_le_iff₀ dpos]
    refine r1.2.trans ?_
    have x : Q * (1 + 2 * u + 3 * (u * u)) * (D * (1 - u)) ≤ Q * (1 + 2 * u + 3 * (u * u)) * d :=
      mul_le_mul_of_nonneg_left r2.1 (mul_nonneg Qp.le (add_nonneg (by linarith)
        (mul_nonneg (by norm_num) (mul_nonneg hu hu))))
    refine le_trans ?_ x
    have e : Q * (1 + 2 * u + 3 * (u * u)) * (D * (1 - u)) = N * ((1 + 2 * u + 3 * (u * u)) * (1 - u)) := by
      rw [hQ]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ Np.le
    have k : u * u * u ≤ u * u * (1 / 3) := mul_le_mul_of_nonneg_left (by
      have k' : (1112 : ℝ) / 10 ^ 19 ≤ 1 / 3 := by norm_num
      linarith) (mul_nonneg hu hu)
    linarith [show (1 + 2 * u + 3 * (u * u)) * (1 - u) = 1 + u + u * u - 3 * (u * u * u) by ring]
  have qlow : (1 : ℝ) / 10 ^ 100 ≤ a / d := by
    refine le_trans ?_ qlo
    have x : N ≤ Q := by
      rw [hQ, le_div_iff₀ dp]
      exact mul_le_of_le_one_right Np.le (by rw [hD]; linarith)
    have y : (1 : ℝ) / 10 ^ 99 * (1 / 2) ≤ Q * (1 - 2 * u) := by
      refine mul_le_mul (nlo.trans x) ?_ (by norm_num) Qp.le
      have k : (2 : ℝ) * (1112 / 10 ^ 19) ≤ 1 / 2 := by norm_num
      linarith
    refine le_trans ?_ y
    rw [show (100 : ℕ) = 99 + 1 from rfl, pow_succ]
    rw [div_mul_div_comm, one_mul]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left (by norm_num)
      (by positivity))
  have qup : a / d ≤ 10 ^ 24 := by
    refine qhi.trans ?_
    have x : Q ≤ 10 ^ 22 := by
      rw [hQ, div_le_iff₀ dp]
      refine n1.trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 22 * (1 / 10 ^ 20)) ?_)
      exact mul_le_mul_of_nonneg_left d0 (by positivity)
    have y : 1 + 2 * u + 3 * (u * u) ≤ 2 := by
      have k : u * u ≤ (1112 / 10 ^ 19) * (1112 / 10 ^ 19) := mul_le_mul hu1 hu1 hu (by positivity)
      have k' : (2 : ℝ) * (1112 / 10 ^ 19) + 3 * ((1112 / 10 ^ 19) * (1112 / 10 ^ 19)) ≤ 1 := by norm_num
      linarith
    refine (mul_le_mul x y (add_nonneg (by linarith) (mul_nonneg (by norm_num) (mul_nonneg hu hu)))
      (by positivity)).trans ?_
    norm_num
  have q0 : 0 ≤ a / d := le_trans (by positivity) qlow
  have s3 := litv M (x := a / d) (by
    rw [abs_of_nonneg q0]
    exact qup.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have r3 := rn_two M (x := a / d) (le_trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 250))) qlow)
  have small : u * u ≤ u * (1 / 10 ^ 6) := mul_le_mul_of_nonneg_left (by
    have k : (1112 : ℝ) / 10 ^ 19 ≤ 1 / 10 ^ 6 := by norm_num
    linarith) hu
  have lo : Q * (1 - 301 / 100 * u) ≤ M.rn (a / d) := by
    refine le_trans ?_ r3.1
    have x : Q * (1 - 2 * u) * (1 - u) ≤ a / d * (1 - u) := mul_le_mul_of_nonneg_right qlo (by
      have k : (1112 : ℝ) / 10 ^ 19 ≤ 1 := by norm_num
      linarith)
    refine le_trans ?_ x
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Qp.le
    linarith [mul_nonneg hu hu, show (1 - 2 * u) * (1 - u) = 1 - 3 * u + 2 * (u * u) by ring]
  have hi : M.rn (a / d) ≤ Q * (1 + 301 / 100 * u) := by
    refine r3.2.trans ?_
    have x : a / d * (1 + u) ≤ Q * (1 + 2 * u + 3 * (u * u)) * (1 + u) :=
      mul_le_mul_of_nonneg_right qhi (by linarith)
    refine x.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Qp.le
    have c : u * u * u ≤ u * u * 1 := mul_le_mul_of_nonneg_left (by
      have k : (1112 : ℝ) / 10 ^ 19 ≤ 1 := by norm_num
      linarith) (mul_nonneg hu hu)
    linarith [show (1 + 2 * u + 3 * (u * u)) * (1 + u) = 1 + 3 * u + 5 * (u * u) + 3 * (u * u * u) by ring]
  have v : (radius M L0 t).val = M.rn (a / d) := by rw [e3, s3.2]
  have main : |(radius M L0 t).val - Q| ≤ 301 / 100 * u * Q := by
    rw [v, abs_le]
    constructor
    · linarith [show Q * (1 - 301 / 100 * u) = Q - 301 / 100 * u * Q by ring]
    · linarith [show Q * (1 + 301 / 100 * u) = Q + 301 / 100 * u * Q by ring]
  refine ⟨by rw [e3]; exact s3.1, main, ?_⟩
  rw [abs_sub_comm]
  refine main.trans ?_
  have low : Q * (1 - 301 / 100 * u) ≤ (radius M L0 t).val := by rw [v]; exact lo
  have x := mul_le_mul_of_nonneg_left low (show 0 ≤ 31 / 10 * u from mul_nonneg (by norm_num) hu)
  refine le_trans ?_ x
  have y : 301 / 100 ≤ 31 / 10 * (1 - 301 / 100 * u) := by
    have k : (31 : ℝ) / 10 * (301 / 100) * (1112 / 10 ^ 19) ≤ 9 / 100 := by norm_num
    linarith
  have z := mul_le_mul_of_nonneg_left y (mul_nonneg hu Qp.le)
  linarith [show u * Q * (301 / 100) = 301 / 100 * u * Q by ring,
    show u * Q * (31 / 10 * (1 - 301 / 100 * u)) = 31 / 10 * u * (Q * (1 - 301 / 100 * u)) by ring]

/-! ### The parts of a ring -/

lemma len_split (B : Box) {a m : ℝ} {top : Option ℝ} (am : a ≤ m) (mt : ∀ t, top = some t → m ≤ t) (θ : ℝ) :
    len B a top θ = len B a (some m) θ + len B m top θ := by
  unfold len
  split_ifs
  swap
  · simp
  unfold LoX HiX
  simp only [Option.elim_some]
  set S := min (B.r1.val / Real.sin θ) (B.z1.val / Real.cos θ)
  set T := max (B.r0.val / Real.sin θ) (B.z0.val / Real.cos θ)
  have key : ∀ H : ℝ, (S ≤ m → H = S) → (m ≤ S → m ≤ H) →
      max (H - max a T) 0 = max (min m S - max a T) 0 + max (H - max m T) 0 := by
    intro H low high
    rcases le_total S m with c | c
    · have e1 := low c
      have e2 : min m S = S := min_eq_right c
      have e3 : max (S - max m T) 0 = 0 := max_eq_right (sub_nonpos.2 (c.trans (le_max_left _ _)))
      rw [e1, e2, e3, add_zero]
    · have e2 : min m S = m := min_eq_left c
      have mH := high c
      rw [e2]
      rcases le_total T m with d | d
      · have e3 : max m T = m := max_eq_left d
        have e4 : max a T ≤ m := max_le am d
        have x1 : 0 ≤ H - max a T := by linarith
        have x2 : 0 ≤ m - max a T := by linarith
        have x3 : 0 ≤ H - m := by linarith
        rw [e3, max_eq_left x1, max_eq_left x2, max_eq_left x3]
        ring
      · have e3 : max m T = T := max_eq_right d
        have e4 : max a T = T := max_eq_right (am.trans d)
        rw [e3, e4, max_eq_right (sub_nonpos.2 d), zero_add]
  cases h : top with
  | none => exact key S (fun _ => rfl) (fun c => c)
  | some t =>
    have mt' := mt t h
    exact key (min t S) (fun c => min_eq_right (c.trans mt')) (fun c => le_min mt' c)

/-- The outer limit of part `k` of `n + 1` parts: the next cut, and for the last one that of the ring. -/
def partTop (cut : ℕ → ℝ) (top : Option ℝ) (n k : ℕ) : Option ℝ := if k < n then some (cut (k + 1)) else top

/-- The parts of a ring fill it. The cuts are any numbers which increase. -/
theorem parts (B : Box) (cut : ℕ → ℝ) (top : Option ℝ) (n : ℕ) (up : ∀ k < n, cut k ≤ cut (k + 1))
    (last : ∀ t, top = some t → cut n ≤ t) (θ : ℝ) :
    len B (cut 0) top θ = ∑ k ∈ Finset.range (n + 1), len B (cut k) (partTop cut top n k) θ := by
  have mono : ∀ j k, j ≤ k → k ≤ n → cut j ≤ cut k := by
    intro j k jk
    induction jk with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun h => (ih (Nat.le_of_succ_le h)).trans (up _ (Nat.lt_of_succ_le h))
  have gen : ∀ j ≤ n, len B (cut 0) top θ =
      (∑ k ∈ Finset.range j, len B (cut k) (some (cut (k + 1))) θ) + len B (cut j) top θ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro h
      have jn : j < n := Nat.lt_of_succ_le h
      rw [ih jn.le, Finset.sum_range_succ, add_assoc,
        len_split B (up j jn) (fun t ht => (mono (j + 1) n h le_rfl).trans (last t ht)) θ]
  rw [gen n le_rfl, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    unfold partTop
    rw [if_pos (Finset.mem_range.1 hk)]
  · unfold partTop
    rw [if_neg (lt_irrefl n)]

/-- **Conclusion 3, the area.** `rows k` is the area of the rows of part `k`, `L k` and `E k` are `ellL` and `ellH` of
the part, `D k` the value of `drop` after it. The hypothesis `each` is conclusion 3 of `ring_pieces.contract` for the
part, `thin` is `Pieces.ellL_le_ellH`. -/
theorem parts_area {B : Box} (hB : BoxOk B) (cut : ℕ → ℝ) (top : Option ℝ) (n : ℕ)
    (up : ∀ k < n, cut k ≤ cut (k + 1)) (last : ∀ t, top = some t → cut n ≤ t) (p q : ℝ)
    (rows L E D : ℕ → ℝ) (ℓ Dmax : ℝ)
    (each : ∀ k < n + 1, (∫ θ in p..q, len B (cut k) (partTop cut top n k) θ) ≤
      rows k + (11141 / 10 ^ 17 * L k + 1127 / 100 * D k * E k))
    (thin : ∀ k < n + 1, L k ≤ E k * (1 + 7 / 10 ^ 9)) (E0 : ∀ k < n + 1, 0 ≤ E k) (El : ∀ k < n + 1, E k ≤ ℓ)
    (D0 : ∀ k < n + 1, 0 ≤ D k) (Dl : ∀ k < n + 1, D k ≤ Dmax) :
    (∫ θ in p..q, len B (cut 0) top θ) ≤
      (∑ k ∈ Finset.range (n + 1), rows k) + (n + 1) * (ℓ * (115 / 10 ^ 15 + 1127 / 100 * Dmax)) := by
  have split : (∫ θ in p..q, len B (cut 0) top θ) =
      ∑ k ∈ Finset.range (n + 1), ∫ θ in p..q, len B (cut k) (partTop cut top n k) θ := by
    rw [← intervalIntegral.integral_finsetSum fun k _ => len_int hB _ _ _ _]
    exact intervalIntegral.integral_congr fun θ _ => parts B cut top n up last θ
  have one : ∀ k ∈ Finset.range (n + 1), (∫ θ in p..q, len B (cut k) (partTop cut top n k) θ) ≤
      rows k + ℓ * (115 / 10 ^ 15 + 1127 / 100 * Dmax) := by
    intro k hk
    have kn := Finset.mem_range.1 hk
    refine (each k kn).trans (add_le_add le_rfl ?_)
    have e0 := E0 k kn
    have a : 11141 / 10 ^ 17 * L k ≤ 115 / 10 ^ 15 * E k := by
      refine (mul_le_mul_of_nonneg_left (thin k kn) (by norm_num)).trans ?_
      rw [show (11141 : ℝ) / 10 ^ 17 * (E k * (1 + 7 / 10 ^ 9)) = 11141 / 10 ^ 17 * (1 + 7 / 10 ^ 9) * E k by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) e0
    have b : D k * E k ≤ Dmax * ℓ := mul_le_mul (Dl k kn) (El k kn) e0 ((D0 k kn).trans (Dl k kn))
    have c : 115 / 10 ^ 15 * E k ≤ 115 / 10 ^ 15 * ℓ := mul_le_mul_of_nonneg_left (El k kn) (by norm_num)
    linarith [show ℓ * (115 / 10 ^ 15 + 1127 / 100 * Dmax) = 115 / 10 ^ 15 * ℓ + 1127 / 100 * (Dmax * ℓ) by ring,
      show 1127 / 100 * D k * E k = 1127 / 100 * (D k * E k) by ring]
  rw [split]
  refine (Finset.sum_le_sum one).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- On a kept piece the length between the two sides and the length of the cell differ by at most `2e`. The
hypotheses are conclusion 2 of `ring_pieces.contract`. -/
theorem row_length (B : Box) (i : ℝ) (o : Option ℝ) {θ lo hi : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ π / 2)
    (hlo : |lo - LoX B i θ| ≤ ring_pieces.e B) (hhi : |hi - HiX B o θ| ≤ ring_pieces.e B)
    (order : lo ≤ hi + ring_pieces.e B) :
    |(hi - lo) - len B i o θ| ≤ 2 * ring_pieces.e B ∧ 2 * ring_pieces.e B ≤ 202 / 10 ^ 14 * B.far := by
  have hu1 := u_hi
  have e0 : 0 ≤ ring_pieces.e B := by
    unfold ring_pieces.e
    exact mul_nonneg (far_nonneg B) (mul_nonneg (add_nonneg (by positivity) (mul_nonneg (by norm_num) u_nonneg))
      (by norm_num))
  constructor
  · have a := abs_le.1 hlo
    have b := abs_le.1 hhi
    unfold len
    rw [if_pos ⟨θ0, θ1⟩, abs_le]
    rcases le_total (HiX B o θ - LoX B i θ) 0 with c | c
    · rw [max_eq_right c]
      constructor <;> linarith
    · rw [max_eq_left c]
      constructor <;> linarith
  · unfold ring_pieces.e
    have k : 2 * ((1 / 10 ^ 12 + 16 * u) * (1001 / 1000)) ≤ 202 / 10 ^ 14 := by
      have k' : (2 : ℝ) * ((1 / 10 ^ 12 + 16 * (1112 / 10 ^ 19)) * (1001 / 1000)) ≤ 202 / 10 ^ 14 := by norm_num
      linarith
    have := mul_le_mul_of_nonneg_left k (far_nonneg B)
    linarith [show B.far * (2 * ((1 / 10 ^ 12 + 16 * u) * (1001 / 1000))) =
      2 * (B.far * ((1 / 10 ^ 12 + 16 * u) * (1001 / 1000))) by ring]

/-- The hypotheses of `radius_spec` and of `parts` can be met. -/
example : ∃ L0 t : Float64Val, L0.IsFin ∧ t.IsFin ∧ 10 ≤ L0.val ∧ L0.val ≤ 100 ∧
    (t.val = 0 ∨ 1 / 10 ^ 100 ≤ t.val) ∧ t.val ≤ 1 - 1 / 10 ^ 20 := by
  have M : ArithModel := Classical.choice arith_exists
  have ten := litv M (x := 10) (by
    rw [abs_of_nonneg (by norm_num)]
    exact le_self_pow₀ (by norm_num) (by norm_num))
  have tv : (lit M 10).val = 10 := by
    rw [ten.2]
    refine rn_of_isFloat64 M ?_
    have e : (10 : ℝ) = ((10 : ℤ) : ℝ) * (2 : ℝ) ^ (0 : ℤ) := by norm_num
    rw [e]
    exact ⟨⟨10, 0, by norm_num, by norm_num, rfl⟩, by
      refine le_trans ?_ (two_zpow_le_omegaMax (e := 4) (by norm_num))
      norm_num⟩
  refine ⟨lit M 10, float64Zero, ten.1, isFin_float64Zero, tv.ge, by rw [tv]; norm_num,
    Or.inl val_float64Zero, ?_⟩
  rw [val_float64Zero]
  have : (1 : ℝ) / 10 ^ 20 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  linarith

/-- The hypotheses of `parts_area` and of `row_length` can be met: the cell `[0,2] × [0,2]`, the ring `[0, ∞)` as one
part, the angles `[0, 1]`; and at the angle `1/2` the two sides of the cell itself. -/
example : ∃ B : Box, BoxOk B ∧ (∃ rows L E D : ℕ → ℝ,
      (∀ k < 0 + 1, (∫ θ in (0 : ℝ)..1, len B 0 (partTop (fun _ => (0 : ℝ)) none 0 k) θ) ≤
        rows k + (11141 / 10 ^ 17 * L k + 1127 / 100 * D k * E k)) ∧
      (∀ k < 0 + 1, L k ≤ E k * (1 + 7 / 10 ^ 9)) ∧ (∀ k < 0 + 1, 0 ≤ E k) ∧ (∀ k < 0 + 1, E k ≤ 0) ∧
      (∀ k < 0 + 1, 0 ≤ D k) ∧ (∀ k < 0 + 1, D k ≤ 0)) ∧
    ∃ θ lo hi : ℝ, 0 ≤ θ ∧ θ ≤ π / 2 ∧ |lo - LoX B 0 θ| ≤ ring_pieces.e B ∧
      |hi - HiX B none θ| ≤ ring_pieces.e B ∧ lo ≤ hi + ring_pieces.e B := by
  have z0 : float64Zero.val = 0 := val_float64Zero
  have two : float64Two.val = 2 := val_float64Two
  have rz : RadOk float64Zero := ⟨isFin_float64Zero, Or.inl z0, by rw [z0]; positivity⟩
  set B : Box := ⟨float64Zero, float64Two, float64Zero, float64Two⟩ with hBd
  have box : BoxOk B :=
    ⟨rz, rz, isFin_float64Two, isFin_float64Two,
      by show float64Zero.val + 6 / 5 ≤ float64Two.val; rw [z0, two]; norm_num,
      by show float64Zero.val + 6 / 5 ≤ float64Two.val; rw [z0, two]; norm_num,
      by show float64Two.val ≤ 60000; rw [two]; norm_num, by show float64Two.val ≤ 60000; rw [two]; norm_num⟩
  have pi3 := Real.pi_gt_three
  have e0 : 0 ≤ ring_pieces.e B := by
    unfold ring_pieces.e
    exact mul_nonneg (far_nonneg B) (mul_nonneg (add_nonneg (by positivity) (mul_nonneg (by norm_num) u_nonneg))
      (by norm_num))
  have lo0 : LoX B 0 (1 / 2) = 0 := by
    show max (0 : ℝ) (max (float64Zero.val / Real.sin (1 / 2)) (float64Zero.val / Real.cos (1 / 2))) = 0
    rw [z0]
    simp
  have hi0 : 0 ≤ HiX B none (1 / 2) := by
    have s0 : 0 ≤ Real.sin (1 / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
    have c0 : 0 ≤ Real.cos (1 / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    show 0 ≤ min (float64Two.val / Real.sin (1 / 2)) (float64Two.val / Real.cos (1 / 2))
    rw [two]
    exact le_min (div_nonneg zero_le_two s0) (div_nonneg zero_le_two c0)
  refine ⟨B, box, ⟨fun _ => ∫ θ in (0 : ℝ)..1, len B 0 none θ, fun _ => 0, fun _ => 0, fun _ => 0,
    ?_, fun _ _ => by simp, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl⟩,
    1 / 2, 0, HiX B none (1 / 2), by norm_num, by linarith, ?_, ?_, add_nonneg hi0 e0⟩
  · intro k _
    have t : partTop (fun _ => (0 : ℝ)) none 0 k = none := by
      unfold partTop
      rw [if_neg (Nat.not_lt_zero k)]
    rw [t]
    simp
  · rw [lo0, sub_zero, abs_zero]
    exact e0
  · rw [sub_self, abs_zero]
    exact e0

end defect.projected.cell_pieces
