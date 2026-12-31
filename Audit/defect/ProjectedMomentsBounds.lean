import Audit.defect.ProjectedMomentsNode

/-!
# `defect/projected.py`, `piece_moments`: the fit, the three components, products of bounded numbers

Page: `projected.md`, `piece_moments`, *Why*, steps 4, 6 and 7. `Ap x y B ε`: the held `x` is near `y`, `|y| ≤ B`, with the
error `(e^ε - 1) B`; a product adds the `ε` and one rounding.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd4a Common Real

namespace defect.projected.piece_moments

open Pieces Bound

/-! ### Products of bounded numbers -/

structure Ap (x : Float64Val) (y B ε : ℝ) : Prop where
  fin : x.IsFin
  size : |y| ≤ B
  err : |x.val - y| ≤ (exp ε - 1) * B
  ε0 : 0 ≤ ε

lemma Ap.B0 {x y B ε} (h : Ap x y B ε) : 0 ≤ B := (abs_nonneg _).trans h.size

lemma Ap.held {x y B ε} (h : Ap x y B ε) : |x.val| ≤ exp ε * B := by
  have := abs_sub_abs_le_abs_sub x.val y
  linarith [h.err, h.size]

lemma Ap.mono {x y B ε ε'} (h : Ap x y B ε) (e : ε ≤ ε') : Ap x y B ε' :=
  ⟨h.fin, h.size, h.err.trans (mul_le_mul_of_nonneg_right (by linarith [exp_le_exp.2 e]) h.B0), h.ε0.trans e⟩

lemma Ap.of_err {x y B ε} (f : x.IsFin) (s : |y| ≤ B) (e : |x.val - y| ≤ ε * B) (ε0 : 0 ≤ ε) : Ap x y B ε :=
  ⟨f, s, e.trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp ε]) ((abs_nonneg _).trans s)), ε0⟩

lemma Ap.exact {x : Float64Val} (f : x.IsFin) {B : ℝ} (s : |x.val| ≤ B) : Ap x x.val B 0 :=
  Ap.of_err f s (by simp) le_rfl

/-- One rounding of a number that is within `(e^ε - 1) B`. -/
lemma Ap.round (M : ArithModel) {z y B ε : ℝ} (s : |y| ≤ B) (e : |z - y| ≤ (exp ε - 1) * B) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1)
    (lo : 1 / 10 ^ 200 ≤ B) (hi : B ≤ 10 ^ 200) : Ap (lit M z) y B (ε + 101 / 100 * u) := by
  have hu := u_nonneg
  have B0 : 0 ≤ B := (abs_nonneg _).trans s
  have zs : |z| ≤ exp ε * B := by
    have := abs_sub_abs_le_abs_sub z y
    linarith
  have e3 : exp ε ≤ 3 := (exp_le_exp.2 ε1).trans (by linarith [exp_one_lt_d9])
  have a := litv M (x := z) (by
    refine zs.trans ((mul_le_mul e3 hi B0 (by norm_num)).trans ?_)
    rw [show (10 : ℝ) ^ 300 = 10 ^ 100 * 10 ^ 200 by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) (by positivity))
  have n := rn_near M z
  rw [← a.2] at n
  refine ⟨a.1, s, ?_, by linarith⟩
  have η : etaMin ≤ 1 / 100 * u * B := by
    refine eta_small'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left lo (by linarith)))
    rw [show (10 : ℝ) ^ 250 = 10 ^ 50 * 10 ^ 200 by rw [← pow_add], ← one_div_mul_one_div]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) (by positivity)
  have t := abs_sub_le (lit M z).val z y
  have uz := mul_le_mul_of_nonneg_left zs hu
  have E1 : 1 ≤ exp ε := one_le_exp ε0
  have k : exp ε * (1 + 101 / 100 * u) ≤ exp (ε + 101 / 100 * u) := by
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (101 / 100 * u)]) (exp_pos _).le
  have k2 := mul_le_mul_of_nonneg_right k B0
  have k3 := mul_le_mul_of_nonneg_right E1 (mul_nonneg hu B0)
  linarith

lemma prod_err {a b x y A B α β : ℝ} (ha : |a - x| ≤ (α - 1) * A) (hb : |b - y| ≤ (β - 1) * B) (hx : |x| ≤ A) (hy : |y| ≤ B)
    (β1 : 1 ≤ β) : |a * b - x * y| ≤ (α * β - 1) * (A * B) := by
  have B0 := (abs_nonneg _).trans hy
  have A0 := (abs_nonneg _).trans hx
  have hb' : |b| ≤ β * B := by have := abs_sub_abs_le_abs_sub b y; linarith
  rw [show a * b - x * y = (a - x) * b + x * (b - y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a0 := mul_le_mul ha hb' (abs_nonneg _) ((abs_nonneg _).trans ha)
  have a1 := mul_le_mul hx hb (abs_nonneg _) A0
  linarith

lemma Ap.mul (M : ArithModel) {a b : Float64Val} {x y A B α β : ℝ} (ha : Ap a x A α) (hb : Ap b y B β) (e1 : α + β ≤ 1)
    (lo : 1 / 10 ^ 200 ≤ A * B) (hi : A * B ≤ 10 ^ 200) :
    Ap (M.mul_rn a b) (x * y) (A * B) (α + β + 101 / 100 * u) := by
  rw [mul_lit M ha.fin hb.fin]
  refine Ap.round M ?_ ?_ (add_nonneg ha.ε0 hb.ε0) e1 lo hi
  · rw [abs_mul]; exact mul_le_mul ha.size hb.size (abs_nonneg _) ha.B0
  · rw [exp_add]; exact prod_err ha.err hb.err ha.size hb.size (one_le_exp hb.ε0)

/-- The held divisor `s` is `S > 0` up to `k` units. -/
lemma Ap.div (M : ArithModel) {a s : Float64Val} {x A α S k : ℝ} (ha : Ap a x A α) (sf : s.IsFin) (S0 : 0 < S)
    (hs : |s.val - S| ≤ k * S) (k0 : 0 ≤ k) (k1 : k ≤ 1 / 1000) (e1 : α + 1002 / 1000 * k ≤ 1)
    (lo : 1 / 10 ^ 200 ≤ A / S) (hi : A / S ≤ 10 ^ 200) :
    Ap (M.div_rn a s) (x / S) (A / S) (α + 1002 / 1000 * k + 101 / 100 * u) := by
  have b := abs_le.1 hs
  have kS := mul_le_mul_of_nonneg_right k1 S0.le
  have sp : 0 < s.val := by linarith
  rw [div_lit M ha.fin sf sp.ne']
  refine Ap.round M ?_ ?_ (add_nonneg ha.ε0 (by linarith)) e1 lo hi
  · rw [abs_div, abs_of_pos S0]; exact div_le_div_of_nonneg_right ha.size S0.le
  · rw [exp_add]
    have r : |S / s.val - 1| ≤ (exp (1002 / 1000 * k) - 1) * 1 := by
      rw [show S / s.val - 1 = (S - s.val) / s.val by field_simp, abs_div, abs_of_pos sp, abs_sub_comm, div_le_iff₀ sp]
      have h1 := add_one_le_exp (1002 / 1000 * k)
      refine hs.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (show 1002 / 1000 * k ≤ _ by linarith) sp.le))
      have h2 : (1 - 1 / 1000) * S ≤ s.val := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1002 / 1000 * k by linarith)
      have h4 := mul_nonneg k0 S0.le
      linarith
    have p := prod_err ha.err r ha.size (by simp) (one_le_exp (by linarith : 0 ≤ 1002 / 1000 * k))
    have e : a.val / s.val - x / S = (a.val * (S / s.val) - x * 1) / S := by field_simp
    rw [e, abs_div, abs_of_pos S0, div_le_iff₀ S0]
    refine p.trans (le_of_eq ?_)
    field_simp

/-! ### Complex numbers of the card -/

/-- A real array times a complex array, one entry: `3 u`, and `4 η` near 0 (L1). -/
def scaled (s : Float64Val) (z : CF) : Prog CF := Prog.any fun r =>
  CFin r → (s.IsFin ∧ CFin z) ∧ ‖cv r - (s.val : ℂ) * cv z‖ ≤ 3 * u * (|s.val| * ‖cv z‖) + 4 * etaMin

/-- A product of two complex arrays, one entry: `16 u`, and `4 η` near 0 (L1). -/
def product (a b : CF) : Prog CF := Prog.any fun r =>
  CFin r → (CFin a ∧ CFin b) ∧ ‖cv r - cv a * cv b‖ ≤ 16 * u * (‖cv a‖ * ‖cv b‖) + 4 * etaMin

noncomputable def cadd (M : ArithModel) (a b : CF) : CF := (M.add_rn a.1 b.1, M.add_rn a.2 b.2)

noncomputable def csub (M : ArithModel) (a b : CF) : CF := (M.sub_rn a.1 b.1, M.sub_rn a.2 b.2)

/-- `torch.exp` of the number `i φ`: `16 u`. -/
def cis (φ : Float64Val) : Prog CF := Prog.any fun r => φ.IsFin → CFin r ∧ ‖cv r - Complex.exp (Complex.I * φ.val)‖ ≤ 16 * u

private lemma parts (z : ℂ) {x y : ℝ} (hx : |z.re - x| ≤ u * |x| + etaMin) (hy : |z.im - y| ≤ u * |y| + etaMin) :
    ‖z - ⟨x, y⟩‖ ≤ 2 * u * ‖(⟨x, y⟩ : ℂ)‖ + 2 * etaMin := by
  have a := Complex.norm_le_abs_re_add_abs_im (z - ⟨x, y⟩)
  have b := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (⟨x, y⟩ : ℂ)) u_nonneg
  have c := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (⟨x, y⟩ : ℂ)) u_nonneg
  simp only [Complex.sub_re, Complex.sub_im] at a b c
  linarith

lemma cadd_step (M : ArithModel) {a b : CF} (f : CFin (cadd M a b)) :
    (CFin a ∧ CFin b) ∧ ‖cv (cadd M a b) - (cv a + cv b)‖ ≤ 2 * u * ‖cv a + cv b‖ + 2 * etaMin := by
  obtain ⟨f1, f2⟩ := f
  have a1 := add_rn_isFin_args M f1
  have a2 := add_rn_isFin_args M f2
  refine ⟨⟨⟨a1.1, a2.1⟩, ⟨a1.2, a2.2⟩⟩, ?_⟩
  exact parts (cv (cadd M a b)) (x := a.1.val + b.1.val) (y := a.2.val + b.2.val)
    (by change |(M.add_rn a.1 b.1).val - _| ≤ _; rw [add_rn_val M f1]; exact rn_near M _)
    (by change |(M.add_rn a.2 b.2).val - _| ≤ _; rw [add_rn_val M f2]; exact rn_near M _)

lemma csub_step (M : ArithModel) {a b : CF} (f : CFin (csub M a b)) :
    (CFin a ∧ CFin b) ∧ ‖cv (csub M a b) - (cv a - cv b)‖ ≤ 2 * u * ‖cv a - cv b‖ + 2 * etaMin := by
  obtain ⟨f1, f2⟩ := f
  have a1 := sub_rn_isFin_args M f1
  have a2 := sub_rn_isFin_args M f2
  refine ⟨⟨⟨a1.1, a2.1⟩, ⟨a1.2, a2.2⟩⟩, ?_⟩
  exact parts (cv (csub M a b)) (x := a.1.val - b.1.val) (y := a.2.val - b.2.val)
    (by change |(M.sub_rn a.1 b.1).val - _| ≤ _; rw [sub_rn_val M f1]; exact rn_near M _)
    (by change |(M.sub_rn a.2 b.2).val - _| ≤ _; rw [sub_rn_val M f2]; exact rn_near M _)

/-- A held real factor near `s`, `0 ≤ s ≤ 1`, on a held complex number near `a`. -/
private lemma scaled_near {s : Float64Val} {z r : CF} {x : ℝ} {a : ℂ} {A E k : ℝ} (hr : r ∈ scaled s z) (f : CFin r)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (k0 : 0 ≤ k) (k1 : k ≤ 1 / 1000) (hs : |s.val - x| ≤ k) (ha : ‖a‖ ≤ A)
    (hz : ‖cv z - a‖ ≤ E) :
    CFin z ∧ ‖cv r - (x : ℂ) * a‖ ≤ x * E + (k + 301 / 100 * u) * (A + E) + 4 * etaMin := by
  obtain ⟨⟨sf, zf⟩, e⟩ := hr f
  refine ⟨zf, ?_⟩
  have hu := u_nonneg
  have A0 := (norm_nonneg _).trans ha
  have E0 := (norm_nonneg _).trans hz
  have zs : ‖cv z‖ ≤ A + E := by have := norm_sub_norm_le (cv z) a; linarith
  have sb := abs_le.1 hs
  have sa : |s.val| ≤ 1001 / 1000 := abs_le.2 ⟨by linarith, by linarith⟩
  have d : (s.val : ℂ) * cv z - (x : ℂ) * a = ((s.val - x : ℝ) : ℂ) * cv z + (x : ℂ) * (cv z - a) := by push_cast; ring
  have t := norm_sub_le_norm_sub_add_norm_sub (cv r) ((s.val : ℂ) * cv z) ((x : ℂ) * a)
  have t2 := norm_add_le (((s.val - x : ℝ) : ℂ) * cv z) ((x : ℂ) * (cv z - a))
  rw [← d, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs, abs_of_nonneg x0] at t2
  have m1 := mul_le_mul hs zs (norm_nonneg _) k0
  have m2 := mul_le_mul_of_nonneg_left hz x0
  have m3 := mul_le_mul sa zs (norm_nonneg _) (by norm_num)
  have m4 := mul_le_mul_of_nonneg_left m3 (show 0 ≤ 3 * u by linarith)
  have m5 := mul_nonneg hu (add_nonneg A0 E0)
  linarith

/-- Lines 727-731, one component. `0`: `ρ`, `1`: `φ`, `2`: `z`. -/
noncomputable def component (M : ArithModel) (s c : Float64Val) (a : Fin 3 → CF) : Fin 3 → Prog CF
  | 0 => do
    let p ← scaled c (a 1)
    scaled s (cadd M (a 0) p)
  | 1 => scaled s (a 2)
  | 2 => do
    let p ← scaled c (a 0)
    let r ← scaled (M.mul_rn s s) (a 1)
    pure (csub M p r)

/-- The exact component without the factor `sin θ` of the area. -/
noncomputable def g (s c : ℝ) (a : Fin 3 → ℂ) : Fin 3 → ℂ
  | 0 => s * (a 0 + c * a 1)
  | 1 => s * a 2
  | 2 => c * a 0 - (s : ℂ) * s * a 1

/-- The sum of the moduli of the two factors in `g`. -/
noncomputable def gam (s c : ℝ) : Fin 3 → ℝ
  | 0 => s * (1 + c)
  | 1 => s
  | 2 => c + s * s

/-- *Step 6*: `s²(1+x) ≤ 32/27`, `s² ≤ 1`, `sx + s³ ≤ 1.155`. -/
lemma gam_size {s c : ℝ} (s0 : 0 ≤ s) (c0 : 0 ≤ c) (h : s ^ 2 + c ^ 2 = 1) (i : Fin 3) : s * gam s c i ≤ 11852 / 10000 := by
  have s1 : s ≤ 1 := by nlinarith
  have c1 : c ≤ 1 := by nlinarith
  fin_cases i
  · change s * (s * (1 + c)) ≤ _
    have e : s * (s * (1 + c)) = (1 - c) * (1 + c) ^ 2 := by linear_combination (1 + c) * h
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg (c - 1 / 3)) (show 0 ≤ c + 5 / 3 by linarith)]
  · change s * s ≤ _
    nlinarith
  · change s * (c + s * s) ≤ _
    have e : c + s * s = 5 / 4 - (c - 1 / 2) ^ 2 := by linear_combination h
    rw [e]
    -- `2 s v ≤ λ s² + v² / λ` with `λ = 1.28`
    nlinarith [sq_nonneg (128 / 100 * s - (5 / 4 - (c - 1 / 2) ^ 2)), sq_nonneg (c - 1 / 3), sq_nonneg (c ^ 2 - 1 / 9),
      sq_nonneg ((c - 1 / 2) ^ 2), mul_nonneg c0 (sq_nonneg (c - 1 / 3)), sq_nonneg (c * (c - 1 / 3)),
      mul_nonneg c0 (sub_nonneg.2 c1)]

lemma gam_two {s c : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 1) (i : Fin 3) : 0 ≤ gam s c i ∧ gam s c i ≤ 2 := by
  fin_cases i
  · exact ⟨mul_nonneg s0 (by linarith), by change s * (1 + c) ≤ 2; nlinarith⟩
  · exact ⟨s0, by change s ≤ 2; linarith⟩
  · exact ⟨by change 0 ≤ c + s * s; positivity, by change c + s * s ≤ 2; nlinarith⟩

lemma g_size {s c A : ℝ} (s0 : 0 ≤ s) (c0 : 0 ≤ c) {a : Fin 3 → ℂ} (ha : ∀ j, ‖a j‖ ≤ A) (i : Fin 3) :
    ‖g s c a i‖ ≤ gam s c i * A := by
  have ns : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, norm_of_nonneg s0]
  have nc : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, norm_of_nonneg c0]
  fin_cases i
  · change ‖(s : ℂ) * (a 0 + c * a 1)‖ ≤ s * (1 + c) * A
    rw [norm_mul, ns]
    have := norm_add_le (a 0) ((c : ℂ) * a 1)
    rw [norm_mul, nc] at this
    have h1 := mul_le_mul_of_nonneg_left (ha 1) c0
    have h2 := mul_le_mul_of_nonneg_left (show ‖a 0 + (c : ℂ) * a 1‖ ≤ (1 + c) * A by linarith [ha 0]) s0
    linarith
  · change ‖(s : ℂ) * a 2‖ ≤ s * A
    rw [norm_mul, ns]
    exact mul_le_mul_of_nonneg_left (ha 2) s0
  · change ‖(c : ℂ) * a 0 - (s : ℂ) * s * a 1‖ ≤ (c + s * s) * A
    have := norm_sub_le ((c : ℂ) * a 0) ((s : ℂ) * s * a 1)
    rw [norm_mul, norm_mul, norm_mul, ns, nc] at this
    have h1 := mul_le_mul_of_nonneg_left (ha 0) c0
    have h2 := mul_le_mul_of_nonneg_left (ha 1) (mul_nonneg s0 s0)
    linarith

/-- *Step 7*, the operations of lines 727-731. -/
lemma component_step (M : ArithModel) {sf cf : Float64Val} (hsf : sf.IsFin) {s c : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (c0 : 0 ≤ c)
    (c1 : c ≤ 1)
    (hs : |sf.val - s| ≤ 1131 / 100 * u) (hc : |cf.val - c| ≤ 1131 / 100 * u) {a' : Fin 3 → CF} {a : Fin 3 → ℂ} {A E : ℝ}
    (ha : ∀ j, ‖a j‖ ≤ A) (he : ∀ j, CFin (a' j) → ‖cv (a' j) - a j‖ ≤ E) {i : Fin 3} {r : CF}
    (hr : r ∈ component M sf cf a' i) (f : CFin r) :
    ‖cv r - g s c a i‖ ≤ gam s c i * E + 200 * u * (A + E) + 20 * etaMin := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have η0 := etaMin_nonneg
  have A0 := (norm_nonneg _).trans (ha 0)
  have k0 : (0 : ℝ) ≤ 1131 / 100 * u := by linarith
  have k1 : 1131 / 100 * u ≤ 1 / 1000 := by linarith
  have uη := mul_le_mul_of_nonneg_right us η0
  fin_cases i
  · obtain ⟨p, hp, h⟩ := Prog.mem_bind.1 hr
    obtain ⟨⟨-, qf⟩, -⟩ := h f
    obtain ⟨⟨a0f, pf⟩, e⟩ := cadd_step M qf
    obtain ⟨a1f, e1⟩ := scaled_near hp pf c0 c1 k0 k1 hc (ha 1) (he 1 (by
      exact (hp pf).1.2))
    have E0 := (norm_nonneg _).trans (he 0 a0f)
    have uAE := mul_nonneg hu (add_nonneg A0 E0)
    have cE := mul_nonneg c0 E0
    have cE1 := mul_le_mul_of_nonneg_right c1 E0
    -- the sum
    have d1 : ‖cv (a' 0) + cv p - (a 0 + c * a 1)‖ ≤ (1 + c) * E + 1433 / 100 * u * (A + E) + 4 * etaMin := by
      rw [show cv (a' 0) + cv p - (a 0 + c * a 1) = (cv (a' 0) - a 0) + (cv p - c * a 1) by ring]
      refine (norm_add_le _ _).trans ?_
      linarith [he 0 a0f]
    have sz : ‖a 0 + (c : ℂ) * a 1‖ ≤ 2 * A := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, norm_of_nonneg c0]
      have := mul_le_mul c1 (ha 1) (norm_nonneg _) zero_le_one
      linarith [ha 0]
    have uu := mul_le_mul_of_nonneg_right us uAE
    have sz2 : ‖cv (a' 0) + cv p‖ ≤ 201 / 100 * (A + E) + 4 * etaMin := by
      have := norm_sub_norm_le (cv (a' 0) + cv p) (a 0 + (c : ℂ) * a 1)
      have := mul_le_mul_of_nonneg_right us (add_nonneg A0 E0)
      linarith
    have d2 : ‖cv (cadd M (a' 0) p) - (a 0 + c * a 1)‖ ≤ (1 + c) * E + 1836 / 100 * u * (A + E) + 7 * etaMin := by
      have t := norm_sub_le_norm_sub_add_norm_sub (cv (cadd M (a' 0) p)) (cv (a' 0) + cv p) (a 0 + (c : ℂ) * a 1)
      have m := mul_le_mul_of_nonneg_left sz2 (show 0 ≤ 2 * u by linarith)
      linarith
    obtain ⟨-, e2⟩ := scaled_near h f s0 s1 k0 k1 hs sz d2
    refine e2.trans ?_
    change _ ≤ s * (1 + c) * E + _ + _
    have m1 := mul_le_mul_of_nonneg_right s1 (show 0 ≤ 1836 / 100 * u * (A + E) + 7 * etaMin by linarith)
    have uE := mul_nonneg hu E0
    have uA := mul_nonneg hu A0
    have ucE := mul_le_mul_of_nonneg_left cE1 hu
    linarith
  · obtain ⟨a2f, e⟩ := scaled_near hr f s0 s1 k0 k1 hs (ha 2) (he 2 (hr f).1.2)
    refine e.trans ?_
    have E0 := (norm_nonneg _).trans (he 2 a2f)
    have uAE := mul_nonneg hu (add_nonneg A0 E0)
    change _ ≤ s * E + _ + _
    linarith
  · obtain ⟨p, hp, h⟩ := Prog.mem_bind.1 hr
    obtain ⟨q, hq, h⟩ := Prog.mem_bind.1 h
    have h : r = csub M p q := h
    subst h
    obtain ⟨⟨pf, qf⟩, e⟩ := csub_step M f
    obtain ⟨a0f, e1⟩ := scaled_near hp pf c0 c1 k0 k1 hc (ha 0) (he 0 (hp pf).1.2)
    have ss : |(M.mul_rn sf sf).val - s * s| ≤ 24 * u := by
      have b := abs_le.1 hs
      have sz : |sf.val| ≤ 1001 / 1000 := abs_le.2 ⟨by linarith, by linarith⟩
      have p1 : |sf.val * sf.val - s * s| ≤ 2265 / 100 * u := by
        rw [show sf.val * sf.val - s * s = (sf.val - s) * (sf.val + s) by ring, abs_mul]
        have : |sf.val + s| ≤ 2001 / 1000 := (abs_add_le _ _).trans (by rw [abs_of_nonneg s0]; linarith)
        have := mul_le_mul hs this (abs_nonneg _) k0
        linarith
      have p2 : |sf.val * sf.val| ≤ 1003 / 1000 := by
        have := abs_sub_abs_le_abs_sub (sf.val * sf.val) (s * s)
        rw [abs_of_nonneg (mul_nonneg s0 s0)] at this
        have := mul_le_mul s1 s1 s0 zero_le_one
        linarith
      obtain ⟨-, r2⟩ := rnd M p2 (by norm_num) (le_trans (by norm_num : (1003 / 1000 : ℝ) ≤ 10 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      rw [mul_lit M hsf hsf]
      have := abs_sub_le (lit M (sf.val * sf.val)).val (sf.val * sf.val) (s * s)
      linarith
    obtain ⟨a1f, e2⟩ := scaled_near hq qf (mul_nonneg s0 s0) (mul_le_one₀ s1 s0 s1) (by linarith : 0 ≤ 24 * u) (by linarith)
      ss (ha 1) (he 1 (hq qf).1.2)
    have E0 := (norm_nonneg _).trans (he 0 a0f)
    have uAE := mul_nonneg hu (add_nonneg A0 E0)
    have ex : ‖(c : ℂ) * a 0 - (s : ℂ) * s * a 1‖ ≤ 2 * A := by
      have h := g_size s0 c0 ha 2
      have h2 := mul_le_mul_of_nonneg_right (gam_two s0 s1 c0 c1 2).2 A0
      exact h.trans h2
    have push : (((s * s : ℝ)) : ℂ) * a 1 = (s : ℂ) * s * a 1 := by push_cast; ring
    rw [push] at e2
    have d1 : ‖cv p - cv q - ((c : ℂ) * a 0 - (s : ℂ) * s * a 1)‖ ≤ (c + s * s) * E + 42 * u * (A + E) + 8 * etaMin := by
      rw [show cv p - cv q - ((c : ℂ) * a 0 - (s : ℂ) * s * a 1) = (cv p - c * a 0) - (cv q - (s : ℂ) * s * a 1) by ring]
      refine (norm_sub_le _ _).trans ?_
      linarith
    have gE := mul_le_mul_of_nonneg_right (gam_two s0 s1 c0 c1 2).2 E0
    change (c + s * s) * E ≤ 2 * E at gE
    have sz : ‖cv p - cv q‖ ≤ 201 / 100 * (A + E) + 8 * etaMin := by
      have := norm_sub_norm_le (cv p - cv q) ((c : ℂ) * a 0 - (s : ℂ) * s * a 1)
      have := mul_le_mul_of_nonneg_right us (add_nonneg A0 E0)
      linarith
    have m := mul_le_mul_of_nonneg_left sz (show 0 ≤ 2 * u by linarith)
    have t := norm_sub_le_norm_sub_add_norm_sub (cv (csub M p q)) (cv p - cv q) ((c : ℂ) * a 0 - (s : ℂ) * s * a 1)
    change ‖cv (csub M p q) - ((c : ℂ) * a 0 - (s : ℂ) * s * a 1)‖ ≤ (c + s * s) * E + _ + _
    linarith

/-! ### The fit -/

/-- Lines 716-718 at one node: first the sum over the degree in `x`, then over the degree in `t`. The products are real
(real and imaginary parts are columns); `npRow` is conclusion (P) of `batched_product` for the pair. -/
noncomputable def fit {m n : ℕ} (Pt : Fin m → Float64Val) (Px : Fin n → Float64Val) (C : Fin m → Fin n → CF) : Prog CF := do
  let X ← Prog.each fun a => npRow (n * u / (1 - n * u)) (4 * n * etaMin) Px (C a)
  npRow (m * u / (1 - m * u)) (4 * m * etaMin) Pt X

lemma gamma_small {K : ℕ} (hK : K ≤ 10 ^ 5) : 0 ≤ (K : ℝ) * u / (1 - K * u) ∧ (K : ℝ) * u / (1 - K * u) ≤ 101 / 100 * (K * u) := by
  have hu := u_nonneg
  have k0 : (0 : ℝ) ≤ (K : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
  have k1 : (K : ℝ) * u ≤ 1 / 1000 := by
    have h1 : (K : ℝ) ≤ 10 ^ 5 := by exact_mod_cast hK
    have := mul_le_mul h1 u_le hu (by positivity)
    linarith
  have d : (0 : ℝ) < 1 - K * u := by linarith
  refine ⟨div_nonneg k0 d.le, ?_⟩
  rw [div_le_iff₀ d]
  have := mul_le_mul_of_nonneg_left k1 k0
  linarith

lemma fit_step {m n : ℕ} (hm : m ≤ 61) (hn : n ≤ 61) {Pt : Fin m → Float64Val} {Px : Fin n → Float64Val}
    {C : Fin m → Fin n → CF} {pt : Fin m → ℝ} {px : Fin n → ℝ} {δt δx S : ℝ} (hpt : ∀ a, |pt a| ≤ 10067 / 10000)
    (hpx : ∀ b, |px b| ≤ 10067 / 10000) (ht : ∀ a, |(Pt a).val - pt a| ≤ δt) (hx : ∀ b, |(Px b).val - px b| ≤ δx)
    (δt0 : 0 ≤ δt) (δx0 : 0 ≤ δx) (δt1 : δt ≤ 1 / 10 ^ 5) (δx1 : δx ≤ 1 / 10 ^ 5)
    (hS : ∑ a, ∑ b, ‖cv (C a b)‖ ≤ S) {r : CF} (hr : r ∈ fit Pt Px C) (f : CFin r) :
    ‖cv r - ∑ a, ∑ b, cv (C a b) * (pt a : ℂ) * (px b : ℂ)‖ ≤
      10069 / 10000 * (δt + δx + 103 / 100 * ((m : ℝ) + n) * u) * S + 20000 * etaMin := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have η0 := etaMin_nonneg
  obtain ⟨X, hX, h⟩ := Prog.mem_bind.1 hr
  obtain ⟨Xf, e⟩ := h f
  have m61 : (m : ℝ) ≤ 61 := by exact_mod_cast hm
  have n61 : (n : ℝ) ≤ 61 := by exact_mod_cast hn
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have gm := gamma_small (K := m) (by omega)
  have gn := gamma_small (K := n) (by omega)
  set Γm := (m : ℝ) * u / (1 - m * u)
  set Γn := (n : ℝ) * u / (1 - n * u)
  have hPt : ∀ a, |(Pt a).val| ≤ 10068 / 10000 := fun a => by
    have := abs_sub_abs_le_abs_sub (Pt a).val (pt a); linarith [ht a, hpt a]
  have hPx : ∀ b, |(Px b).val| ≤ 10068 / 10000 := fun b => by
    have := abs_sub_abs_le_abs_sub (Px b).val (px b); linarith [hx b, hpx b]
  set c : Fin m → ℝ := fun a => ∑ b, ‖cv (C a b)‖ with hc
  have c0 : ∀ a, 0 ≤ c a := fun a => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have S0 : 0 ≤ S := (Finset.sum_nonneg fun a _ => c0 a).trans hS
  -- the inner sums
  have inner : ∀ a, ‖cv (X a) - ∑ b, cv (C a b) * (px b : ℂ)‖ ≤ (10068 / 10000 * Γn + δx) * c a + 4 * n * etaMin := by
    intro a
    have e1 := (hX a (Xf a).2).2
    have s1 : ∑ b, |(Px b).val| * ‖cv (C a b)‖ ≤ 10068 / 10000 * c a := by
      rw [hc, Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hPx b) (norm_nonneg _)
    have e2 : ‖∑ b, ((Px b).val : ℂ) * cv (C a b) - ∑ b, cv (C a b) * (px b : ℂ)‖ ≤ δx * c a := by
      rw [← Finset.sum_sub_distrib, hc, Finset.mul_sum]
      refine norm_sum_le_of_le _ fun b _ => ?_
      rw [show ((Px b).val : ℂ) * cv (C a b) - cv (C a b) * (px b : ℂ) = (((Px b).val - px b : ℝ) : ℂ) * cv (C a b) by
        push_cast; ring, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hx b) (norm_nonneg _)
    have t := norm_sub_le_norm_sub_add_norm_sub (cv (X a)) (∑ b, ((Px b).val : ℂ) * cv (C a b)) (∑ b, cv (C a b) * (px b : ℂ))
    have k := mul_le_mul_of_nonneg_left s1 gn.1
    linarith
  have inS : ∀ a, ‖∑ b, cv (C a b) * (px b : ℂ)‖ ≤ 10067 / 10000 * c a := by
    intro a
    rw [hc, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_mul, Complex.norm_real, mul_comm]
    exact mul_le_mul_of_nonneg_right (hpx b) (norm_nonneg _)
  have nu : (n : ℝ) * u ≤ 61 * (1 / 10 ^ 15) := mul_le_mul n61 us hu (by norm_num)
  have mu : (m : ℝ) * u ≤ 61 * (1 / 10 ^ 15) := mul_le_mul m61 us hu (by norm_num)
  have small : 10068 / 10000 * Γn + δx ≤ 2 / 10 ^ 5 := by linarith
  have Xs : ∀ a, ‖cv (X a)‖ ≤ 100673 / 100000 * c a + 4 * n * etaMin := by
    intro a
    have := norm_sub_norm_le (cv (X a)) (∑ b, cv (C a b) * (px b : ℂ))
    have := mul_le_mul_of_nonneg_right small (c0 a)
    linarith [inner a, inS a, c0 a]
  have cards : ∑ _a : Fin m, (4 * (n : ℝ) * etaMin) = m * (4 * n * etaMin) := by simp
  have mn : (m : ℝ) * n ≤ 61 * 61 := mul_le_mul m61 n61 n0 (by norm_num)
  have mnη := mul_le_mul_of_nonneg_right mn η0
  -- the outer sum
  have s2 : ∑ a, |(Pt a).val| * ‖cv (X a)‖ ≤ 101358 / 100000 * S + 15000 * etaMin := by
    have : ∀ a, |(Pt a).val| * ‖cv (X a)‖ ≤ 10068 / 10000 * (100673 / 100000 * c a + 4 * n * etaMin) := fun a =>
      mul_le_mul (hPt a) (Xs a) (norm_nonneg _) (by norm_num)
    refine (Finset.sum_le_sum fun a _ => this a).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, cards]
    linarith
  have e3 : ‖∑ a, ((Pt a).val : ℂ) * cv (X a) - ∑ a, ∑ b, cv (C a b) * (pt a : ℂ) * (px b : ℂ)‖ ≤
      (10068 / 10000 * (10068 / 10000 * Γn + δx) + 10067 / 10000 * δt) * S + 15000 * etaMin := by
    rw [← Finset.sum_sub_distrib]
    have pt1 : ∀ a, ‖((Pt a).val : ℂ) * cv (X a) - ∑ b, cv (C a b) * (pt a : ℂ) * (px b : ℂ)‖ ≤
        (10068 / 10000 * (10068 / 10000 * Γn + δx) + 10067 / 10000 * δt) * c a + 10068 / 10000 * (4 * n * etaMin) := by
      intro a
      have id : ((Pt a).val : ℂ) * cv (X a) - ∑ b, cv (C a b) * (pt a : ℂ) * (px b : ℂ) =
          ((Pt a).val : ℂ) * (cv (X a) - ∑ b, cv (C a b) * (px b : ℂ)) +
            (((Pt a).val - pt a : ℝ) : ℂ) * ∑ b, cv (C a b) * (px b : ℂ) := by
        rw [show ∑ b, cv (C a b) * (pt a : ℂ) * (px b : ℂ) = (pt a : ℂ) * ∑ b, cv (C a b) * (px b : ℂ) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring]
        push_cast; ring
      rw [id]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      have a1 := mul_le_mul (hPt a) (inner a) (norm_nonneg _) (by norm_num)
      have a2 := mul_le_mul (ht a) (inS a) (norm_nonneg _) δt0
      rw [norm_eq_abs, norm_eq_abs]
      linarith
    refine (norm_sum_le_of_le _ fun a _ => pt1 a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, cards]
    have k0 : 0 ≤ 10068 / 10000 * (10068 / 10000 * Γn + δx) + 10067 / 10000 * δt := by linarith [gn.1]
    have := mul_le_mul_of_nonneg_left hS k0
    linarith
  have t := norm_sub_le_norm_sub_add_norm_sub (cv r) (∑ a, ((Pt a).val : ℂ) * cv (X a))
    (∑ a, ∑ b, cv (C a b) * (pt a : ℂ) * (px b : ℂ))
  have k1 := mul_le_mul_of_nonneg_left s2 gm.1
  have g1 : Γm ≤ 1 / 100 := by linarith
  have k2 := mul_le_mul_of_nonneg_right g1 η0
  have k3 := mul_le_mul_of_nonneg_right gm.2 S0
  have k4 := mul_le_mul_of_nonneg_right gn.2 S0
  have k5 := mul_le_mul_of_nonneg_right m61 η0
  have z1 := mul_nonneg δt0 S0
  have z2 := mul_nonneg δx0 S0
  have z3 := mul_nonneg (mul_nonneg m0 hu) S0
  have z4 := mul_nonneg (mul_nonneg n0 hu) S0
  linarith

/-- *Step 4, Effect*: a held Legendre value, against the exact value at the exact argument. -/
lemma legendre_held (M : ArithModel) {ι : Type} {z : ι → Float64Val} {n : ℕ} (n1 : 1 ≤ n) (n60 : n ≤ 60)
    {out : ι → Fin (n + 1) → Float64Val} (h : out ∈ legendre M z n) (i : ι) (zf : (z i).IsFin) {y δ e : ℝ} (δ0 : 0 ≤ δ)
    (small : (n : ℝ) ^ 2 * (δ + e) ≤ 12 / 10 ^ 6) (hy : |y| ≤ 1 + δ) (he : |(z i).val - y| ≤ e) (k : Fin (n + 1)) :
    (out i k).IsFin ∧ |legendreExact y k| ≤ 10067 / 10000 ∧
      |(out i k).val - legendreExact y k| ≤ 57 / 10 * ((n : ℝ) * (n - 1)) * u + 10067 / 10000 * ((n : ℝ) * (n + 1) / 2) * e := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans he
  have hz : |(z i).val| ≤ 1 + (δ + e) := by
    have := abs_sub_abs_le_abs_sub (z i).val y
    linarith
  have hy' : |y| ≤ 1 + (δ + e) := by linarith
  have c := (legendre.contract M z n (δ + e) n1 n60 (by linarith) (legendre_room (by linarith) n1 small) h i).1 zf hz k
  have kn : k.val ≤ n := by have := k.isLt; omega
  have kn' : (k.val : ℝ) ≤ n := by exact_mod_cast kn
  have k0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  refine ⟨c.1, legendre_size (by linarith) small hy' kn, ?_⟩
  have mv := legendre_move (by linarith) small hz hy' kn
  have t := abs_sub_le (out i k).val (legendreExact (z i).val k) (legendreExact y k)
  have a1 : (k.val : ℝ) * (k.val - 1) ≤ n * (n - 1) := by nlinarith
  have a2 : (k.val : ℝ) * (k.val + 1) / 2 ≤ n * (n + 1) / 2 := by nlinarith
  have b1 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ 57 / 10 * u by have := u_nonneg; linarith)
  have b2 := mul_le_mul_of_nonneg_left he (show 0 ≤ 10067 / 10000 * ((k.val : ℝ) * (k.val + 1) / 2) by positivity)
  have b3 := mul_le_mul_of_nonneg_right a2 (show 0 ≤ 10067 / 10000 * e by positivity)
  have c2 := c.2.1
  norm_num at c2 ⊢
  linarith

end defect.projected.piece_moments
