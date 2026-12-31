import Audit.adjoint.AdjointBounds
import Audit.adjoint.AdjointBoundsCell

/-!
# `adjoint/adjoint_defect.py`: the inner function `hardy` of `cell_bounds` (lines 404-415)

Page: `adjoint_defect.md`, section `cell_bounds`: `hardy` and Why (e).

`cell_bounds.hardy.contract`: from modes `G_i` enclosed with radii `R_i`, coordinates with error `2 u`, held mode
weights and a held weight of the node, the returned number bounds the weighted sum of the squares of the exact
combinations. The proof is in `AdjointBoundsHardyProof.lean`.

Model. A complex tensor times a real one is one rounded product in each part (the imaginary part of the real factor
is 0). `1j * z` is exact. Complex sums and differences are rounded in each part. `sum` over keys and over nodes is a
sum in some order; the pieces over which the program cuts the nodes are one such order. `** 2` is one product.
Not in Lean: that the program's arrays hold the numbers as they are indexed here; the placement of the keys.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts

/-! ### Complex operations of the card -/

/-- The sum of two complex numbers: each part rounded. -/
noncomputable def cell_bounds.cadd (M : ArithModel) (a b : ComplexF) : ComplexF := (M.add_rn a.1 b.1, M.add_rn a.2 b.2)

/-- `-z`, exact. -/
def cell_bounds.cneg (z : ComplexF) : ComplexF := (z.1.neg, z.2.neg)

/-- `1j * z`, exact. -/
def cell_bounds.imul (z : ComplexF) : ComplexF := (z.2.neg, z.1)

/-- A real number times a complex one. -/
noncomputable def cell_bounds.rmul (M : ArithModel) (x : Float64Val) (z : ComplexF) : ComplexF :=
  (M.mul_rn x z.1, M.mul_rn x z.2)

/-! ### The program -/

/-- Lines 407-408: `cart` at one node and key: the parts `+`, `-`, `z`. -/
noncomputable def cell_bounds.cart (M : ArithModel) (x q : Float64Val) (G : Fin 3 → ComplexF) : Fin 3 → ComplexF
  | 0 => cell_bounds.cadd M (cell_bounds.cadd M (G 0) (cell_bounds.rmul M x (G 1))) (cell_bounds.imul (G 2))
  | 1 => cell_bounds.cadd M (cell_bounds.cadd M (G 0) (cell_bounds.rmul M x (G 1)))
      (cell_bounds.cneg (cell_bounds.imul (G 2)))
  | 2 => cell_bounds.cadd M (cell_bounds.rmul M x (G 0)) (cell_bounds.cneg (cell_bounds.rmul M q (G 1)))

/-- Lines 405-413 at one node and key: the three weighted squares. -/
noncomputable def cell_bounds.hardy_key (M : ArithModel) (x q : Float64Val) (G : Fin 3 → ComplexF)
    (R : Fin 3 → Float64Val) (pot : Bool) (P : Fin 3 → ComplexF) (Pr hw : Fin 3 → Float64Val) :
    Prog (Fin 3 → Float64Val) := do
  let sR ← Assume.torch.sum M R
  let mu ← Prog.each fun i => torch_modulus (G i)
  let sG ← Assume.torch.sum M mu
  let Rs := M.add_rn sR (M.mul_rn (lit M (16 * u)) sG)
  let muP ← Prog.each fun c => torch_modulus (P c)
  let cart := fun c => if pot then cell_bounds.cadd M (cell_bounds.cart M x q G c) (P c)
    else cell_bounds.cart M x q G c
  let Rc := fun c => if pot then M.add_rn Rs (M.add_rn (Pr c) (M.mul_rn (lit M (4 * u)) (muP c))) else Rs
  let m ← Prog.each fun c => torch_modulus (cart c)
  pure fun c =>
    let B := M.add_rn (M.mul_rn (m c) (lit M (1 + 8 * u))) (Rc c)
    M.mul_rn (M.mul_rn B B) (hw c)

/-- Lines 404-415. `weight` is `rs^2 * wts['remainder']` or `wts['sharp']`. -/
noncomputable def cell_bounds.hardy (M : ArithModel) {N K : ℕ} (x q : Fin N → Float64Val)
    (G : Fin 3 → Fin N → Fin K → ComplexF) (R : Fin 3 → Fin N → Fin K → Float64Val) (pot : Fin K → Bool)
    (P : Fin 3 → Fin N → Fin K → ComplexF) (Pr : Fin 3 → Fin N → Fin K → Float64Val) (hw : Fin 3 → Fin K → Float64Val)
    (weight : Fin N → Float64Val) : Prog Float64Val := do
  let t ← Prog.each fun n => Prog.each fun k => cell_bounds.hardy_key M (x n) (q n) (fun i => G i n k)
    (fun i => R i n k) (pot k) (fun i => P i n k) (fun i => Pr i n k) (fun c => hw c k)
  let cart ← Prog.each fun c => Prog.each fun n => Assume.torch.sum M fun k => t n k c
  Assume.torch.sum M fun n =>
    M.mul_rn (M.add_rn (M.mul_rn (q n) (M.add_rn (cart 0 n) (cart 1 n))) (cart 2 n)) (weight n)

/-! ### The exact quantity and the statement -/

/-- The exact combinations `C_+`, `C_-`, `C_z` of the modes `g`, plus the parts `p`. -/
noncomputable def cell_bounds.Cart (x q : ℝ) (g p : Fin 3 → ℂ) : Fin 3 → ℂ
  | 0 => g 0 + (x : ℂ) * g 1 + Complex.I * g 2 + p 0
  | 1 => g 0 + (x : ℂ) * g 1 - Complex.I * g 2 + p 1
  | 2 => (x : ℂ) * g 0 - (q : ℂ) * g 1 + p 2

/-- The weighted squares of one key: `q (h_+ |C_+|^2 + h_- |C_-|^2) + h_z |C_z|^2`. -/
noncomputable def cell_bounds.form (q : ℝ) (h : Fin 3 → ℝ) (C : Fin 3 → ℂ) : ℝ :=
  q * (h 0 * ‖C 0‖ ^ 2 + h 1 * ‖C 1‖ ^ 2) + h 2 * ‖C 2‖ ^ 2

/-- With at most `10^4` nodes and 80401 keys: coordinates `xe`, `qe` held with relative error `2 u`; exact modes `g`
within `(1+8u) R + 1000 eta` of the held ones; the exact parts `p` of the potentials in their balls; held mode weights
and held weights of the nodes that are not below the exact ones `h <= 8`, `W <= 1.02 10^88` by more than `u`, `5 u`.
Then the result bounds (`E ≲ S`) the sum over nodes and keys of the weight times the form of the exact modes. -/
def cell_bounds.hardy.Contract : Prop :=
  ∀ (M : ArithModel) (N K : ℕ) (x q : Fin N → Float64Val) (G : Fin 3 → Fin N → Fin K → ComplexF)
    (R : Fin 3 → Fin N → Fin K → Float64Val) (pot : Fin K → Bool) (P : Fin 3 → Fin N → Fin K → ComplexF)
    (Pr : Fin 3 → Fin N → Fin K → Float64Val) (hw : Fin 3 → Fin K → Float64Val) (weight : Fin N → Float64Val)
    (xe qe W : Fin N → ℝ) (g p : Fin 3 → Fin N → Fin K → ℂ) (h : Fin 3 → Fin K → ℝ),
    N ≤ 10 ^ 4 → K ≤ 80401 →
    (∀ n, (x n).IsFin ∧ |xe n| ≤ 1 ∧ |(x n).val - xe n| ≤ 2 * u * |xe n|) →
    (∀ n, (q n).IsFin ∧ 0 ≤ qe n ∧ qe n ≤ 1 ∧ |(q n).val - qe n| ≤ 2 * u * qe n) →
    (∀ i n k, NonNegOrInf (R i n k) ∧ ((G i n k).IsFin → (R i n k).IsFin →
      ‖g i n k - (G i n k).val‖ ≤ (1 + 8 * u) * (R i n k).val + 1000 * etaMin)) →
    (∀ c n k, pot k = true → NonNegOrInf (Pr c n k) ∧ ((P c n k).IsFin → (Pr c n k).IsFin →
      ‖p c n k - (P c n k).val‖ ≤ (Pr c n k).val)) →
    (∀ c k, NonNegOrInf (hw c k) ∧ 0 ≤ h c k ∧ h c k ≤ 8 ∧ ((hw c k).IsFin → (1 - u) * h c k ≤ (hw c k).val)) →
    (∀ n, 0 ≤ W n ∧ W n ≤ 102 / 100 * 10 ^ 88 ∧ NonNegOrInf (weight n) ∧
      ((weight n).IsFin → (1 - u) ^ 5 * W n ≤ (weight n).val)) →
    ∀ S ∈ cell_bounds.hardy M x q G R pot P Pr hw weight,
      cell_bounds.Below (∑ n, W n * ∑ k, cell_bounds.form (qe n) (fun c => h c k)
        (cell_bounds.Cart (xe n) (qe n) (fun i => g i n k) (fun c => if pot k then p c n k else 0))) S

/-! ### Small numbers -/

namespace cell_bounds

lemma eta_200 : etaMin ≤ 1 / 10 ^ 200 := by
  rw [etaMin_eq]
  exact two_neg_le (n := 1074) (by norm_num)

lemma eta_321 : etaMin ≤ 1 / 10 ^ 321 := by
  have t : (10 : ℝ) ^ 321 ≤ 2 ^ 1074 := by
    have h : ((10 : ℝ) ^ 3) ^ 107 ≤ (2 ^ 10) ^ 107 := pow_le_pow_left₀ (by positivity) (by norm_num) 107
    rw [← pow_mul, ← pow_mul] at h
    exact h.trans (pow_le_pow_right₀ one_le_two (by norm_num))
  rw [etaMin_eq, zpow_neg, show (1074 : ℤ) = ((1074 : ℕ) : ℤ) by norm_num, zpow_natCast, inv_eq_one_div]
  exact one_div_le_one_div_of_le (pow_pos (by norm_num) _) t

/-- The end of every column: a relative `10^-9` and a loss `10^101 eta` give "E ≲ S". -/
lemma below_of {E : ℝ} {S : Float64Val} (nn : NonNegOrInf S)
    (h : S.IsFin → E ≤ (1 + 10 ^ 6 * u) * S.val + 10 ^ 101 * etaMin) : cell_bounds.Below E S := by
  refine ⟨nn, fun f => ?_⟩
  have S0 : 0 ≤ S.val := nn.2 f
  have rel : (1 + 10 ^ 6 * u) ≤ (1 + 1 / 10 ^ 9 : ℝ) := by
    have := mul_le_mul_of_nonneg_left u_le (show (0 : ℝ) ≤ 10 ^ 6 by positivity)
    have t : (10 : ℝ) ^ 6 * (1 / 10 ^ 15) = 1 / 10 ^ 9 := by norm_num
    linarith only [this, t]
  have small : (10 : ℝ) ^ 101 * etaMin ≤ (1 / 10 ^ 110) ^ 2 := by
    have := mul_le_mul_of_nonneg_left eta_321 (show (0 : ℝ) ≤ 10 ^ 101 by positivity)
    have e : (10 : ℝ) ^ 101 * (1 / 10 ^ 321) = 1 / 10 ^ 220 := by
      rw [show (321 : ℕ) = 101 + 220 by norm_num, pow_add, one_div, one_div, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]
    rw [e] at this
    exact this.trans (le_of_eq (by rw [div_pow, one_pow, ← pow_mul]))
  have E1 : E ≤ (1 + 1 / 10 ^ 9) * S.val + (1 / 10 ^ 110) ^ 2 :=
    (h f).trans (add_le_add (mul_le_mul_of_nonneg_right rel S0) small)
  have a0 : 0 ≤ (1 + 1 / 10 ^ 9) * S.val := mul_nonneg (by norm_num) S0
  have b0 : (0 : ℝ) ≤ 1 / 10 ^ 110 := by positivity
  generalize (1 + 1 / 10 ^ 9) * S.val = A at E1 a0 ⊢
  generalize (1 : ℝ) / 10 ^ 110 = b at E1 b0 ⊢
  refine (Real.sqrt_le_sqrt E1).trans ?_
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) b0)]
  have e : (Real.sqrt A + b) ^ 2 = Real.sqrt A ^ 2 + 2 * Real.sqrt A * b + b ^ 2 := by ring
  rw [e, Real.sq_sqrt a0]
  linarith only [mul_nonneg (Real.sqrt_nonneg A) b0]

/-- From `x <= (1+25u) B + d` with `d <= 4000 eta`: the weighted square loses a relative amount and very little. -/
lemma square_le {x B d h : ℝ} (x0 : 0 ≤ x) (B0 : 0 ≤ B) (d0 : 0 ≤ d) (d4 : d ≤ 4000 * etaMin) (h0 : 0 ≤ h)
    (h8 : h ≤ 8) (le : x ≤ (1 + 25 * u) * B + d) :
    h * x ^ 2 ≤ (1 + u) * (1 + 25 * u) ^ 2 * (h * B ^ 2) + etaMin := by
  have un := u_nonneg
  have eta := etaMin_nonneg
  have upos : 0 < u := by unfold u; positivity
  set a := (1 + 25 * u) * B with ha
  have a0 : 0 ≤ a := mul_nonneg (by linarith only [un]) B0
  have sq : x ^ 2 ≤ (a + d) ^ 2 := pow_le_pow_left₀ x0 le 2
  have spl : (a + d) ^ 2 ≤ (1 + u) * a ^ 2 + (1 + 1 / u) * d ^ 2 := by
    have e : (1 + u) * a ^ 2 + (1 + 1 / u) * d ^ 2 - (a + d) ^ 2 = (u * a - d) ^ 2 / u := by
      field_simp
      ring
    have := div_nonneg (sq_nonneg (u * a - d)) un
    linarith only [e, this]
  have inv : 1 + 1 / u ≤ 2 ^ 54 := by
    have e : 1 / u = 2 ^ 53 := by unfold u; norm_num
    rw [e]; norm_num
  have tail : (8 : ℝ) * ((1 + 1 / u) * d ^ 2) ≤ etaMin := by
    have d2 : d ^ 2 ≤ (4000 * etaMin) ^ 2 := pow_le_pow_left₀ d0 d4 2
    have h1 := mul_le_mul inv d2 (sq_nonneg _) (by positivity)
    have h2 : 8 * (2 ^ 54 * (4000 * etaMin) ^ 2) = (8 * 2 ^ 54 * 4000 ^ 2 * etaMin) * etaMin := by ring
    have h3 : 8 * 2 ^ 54 * 4000 ^ 2 * etaMin ≤ (1 : ℝ) := by
      have := mul_le_mul_of_nonneg_left eta_200 (show (0 : ℝ) ≤ 8 * 2 ^ 54 * 4000 ^ 2 by positivity)
      exact this.trans (by norm_num)
    have h4 := mul_le_of_le_one_left eta h3
    linarith only [h1, h2, h4]
  have t0 : 0 ≤ (1 + 1 / u) * d ^ 2 :=
    mul_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one un)) (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left (sq.trans spl) h0
  have h2 := mul_le_mul_of_nonneg_right h8 t0
  have e : h * ((1 + u) * a ^ 2 + (1 + 1 / u) * d ^ 2) =
      (1 + u) * (1 + 25 * u) ^ 2 * (h * B ^ 2) + h * ((1 + 1 / u) * d ^ 2) := by rw [ha]; ring
  linarith only [h1, h2, e, tail]

/-! ### Rounding of complex operations -/

lemma norm_le_of_parts {z : ℂ} {a b : ℝ} (ha : |z.re| ≤ a) (hb : |z.im| ≤ b) : ‖z‖ ≤ ‖(⟨a, b⟩ : ℂ)‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_mk]
  refine Real.sqrt_le_sqrt ?_
  have a0 : 0 ≤ a := (abs_nonneg _).trans ha
  have b0 : 0 ≤ b := (abs_nonneg _).trans hb
  have h1 := mul_le_mul ha ha (abs_nonneg _) a0
  have h2 := mul_le_mul hb hb (abs_nonneg _) b0
  rw [abs_mul_abs_self] at h1 h2
  linarith only [h1, h2]

lemma norm_abs_parts (w : ℂ) : ‖(⟨|w.re|, |w.im|⟩ : ℂ)‖ = ‖w‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, abs_mul_abs_self, abs_mul_abs_self, Complex.normSq_apply]

/-- A vector whose parts are each within `u |w| + d` of the parts of `w`. -/
lemma norm_err {z w : ℂ} {d : ℝ} (d0 : 0 ≤ d) (re : |z.re - w.re| ≤ u * |w.re| + d)
    (im : |z.im - w.im| ≤ u * |w.im| + d) : ‖z - w‖ ≤ u * ‖w‖ + 2 * d := by
  have h := norm_le_of_parts (z := z - w) (a := u * |w.re| + d) (b := u * |w.im| + d)
    (by rwa [Complex.sub_re]) (by rwa [Complex.sub_im])
  refine h.trans ?_
  have spl : (⟨u * |w.re| + d, u * |w.im| + d⟩ : ℂ) = ((u : ℝ) : ℂ) * ⟨|w.re|, |w.im|⟩ + ⟨d, d⟩ := by
    rw [Complex.ext_iff]
    constructor <;> simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rw [spl]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_of_nonneg u_nonneg, norm_abs_parts]
  have h2 : ‖(⟨d, d⟩ : ℂ)‖ ≤ 2 * d := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    change |d| + |d| = 2 * d
    rw [abs_of_nonneg d0]; ring
  linarith only [h2]

lemma rmul_err (M : ArithModel) {x : Float64Val} {z : ComplexF} (f : (cell_bounds.rmul M x z).IsFin) :
    x.IsFin ∧ z.IsFin ∧ ‖(cell_bounds.rmul M x z).val - (x.val : ℂ) * z.val‖ ≤
      u * ‖(x.val : ℂ) * z.val‖ + etaMin := by
  obtain ⟨f1, f2⟩ := f
  obtain ⟨xf, z1⟩ := mul_rn_isFin_args M f1
  obtain ⟨-, z2⟩ := mul_rn_isFin_args M f2
  refine ⟨xf, ⟨z1, z2⟩, ?_⟩
  have re : ((x.val : ℂ) * z.val).re = x.val * z.1.val := by rw [Complex.re_ofReal_mul]; rfl
  have im : ((x.val : ℂ) * z.val).im = x.val * z.2.val := by rw [Complex.im_ofReal_mul]; rfl
  have h := norm_err (z := (cell_bounds.rmul M x z).val) (w := (x.val : ℂ) * z.val) (d := etaMin / 2)
    (div_nonneg etaMin_nonneg zero_le_two) (by
      rw [re]
      change |(M.mul_rn x z.1).val - x.val * z.1.val| ≤ _
      rw [mul_rn_val M f1]; exact abs_rn_sub_le M _) (by
      rw [im]
      change |(M.mul_rn x z.2).val - x.val * z.2.val| ≤ _
      rw [mul_rn_val M f2]; exact abs_rn_sub_le M _)
  linarith only [h]

lemma cadd_err (M : ArithModel) {a b : ComplexF} (f : (cell_bounds.cadd M a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ ‖(cell_bounds.cadd M a b).val - (a.val + b.val)‖ ≤ u * ‖a.val + b.val‖ := by
  obtain ⟨f1, f2⟩ := f
  obtain ⟨a1, b1⟩ := add_rn_isFin_args M f1
  obtain ⟨a2, b2⟩ := add_rn_isFin_args M f2
  refine ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ?_⟩
  have h := norm_err (z := (cell_bounds.cadd M a b).val) (w := a.val + b.val) (d := 0) le_rfl (by
      change |(M.add_rn a.1 b.1).val - (a.1.val + b.1.val)| ≤ u * |a.1.val + b.1.val| + 0
      rw [add_rn_val M f1, add_zero]
      exact rn_add_err M (isFloat64Unbounded_val a1) (isFloat64Unbounded_val b1)) (by
      change |(M.add_rn a.2 b.2).val - (a.2.val + b.2.val)| ≤ u * |a.2.val + b.2.val| + 0
      rw [add_rn_val M f2, add_zero]
      exact rn_add_err M (isFloat64Unbounded_val a2) (isFloat64Unbounded_val b2))
  linarith only [h]

/-- A rounded complex sum of two terms that carry errors of their own. -/
lemma cadd_two (M : ArithModel) {a b : ComplexF} {A B : ℂ} {ea eb : ℝ} (f : (cell_bounds.cadd M a b).IsFin)
    (ha : ‖a.val - A‖ ≤ ea) (hb : ‖b.val - B‖ ≤ eb) :
    ‖(cell_bounds.cadd M a b).val - (A + B)‖ ≤ u * (‖A‖ + ‖B‖ + ea + eb) + (ea + eb) := by
  obtain ⟨-, -, h⟩ := cadd_err M f
  have s : ‖a.val + b.val - (A + B)‖ ≤ ea + eb := by
    have e : a.val + b.val - (A + B) = (a.val - A) + (b.val - B) := by ring
    rw [e]; exact (norm_add_le _ _).trans (add_le_add ha hb)
  have t : ‖a.val + b.val‖ ≤ ‖A‖ + ‖B‖ + ea + eb := by
    have h1 := norm_le_norm_add_norm_sub' (a.val + b.val) (A + B)
    have h2 := norm_add_le A B
    linarith only [h1, h2, s]
  have tri := norm_sub_le_norm_sub_add_norm_sub (cell_bounds.cadd M a b).val (a.val + b.val) (A + B)
  have := mul_le_mul_of_nonneg_left t u_nonneg
  linarith only [tri, h, this, s]

lemma cneg_val (z : ComplexF) : (cell_bounds.cneg z).val = -z.val := by
  rw [Complex.ext_iff]; exact ⟨val_neg _, val_neg _⟩

lemma cneg_fin {z : ComplexF} (f : (cell_bounds.cneg z).IsFin) : z.IsFin :=
  ⟨isFin_neg_iff.1 f.1, isFin_neg_iff.1 f.2⟩

lemma imul_val (z : ComplexF) : (cell_bounds.imul z).val = Complex.I * z.val := by
  rw [Complex.ext_iff]
  constructor
  · rw [Complex.I_mul_re]; exact val_neg _
  · rw [Complex.I_mul_im]; rfl

lemma imul_fin {z : ComplexF} (f : (cell_bounds.imul z).IsFin) : z.IsFin := ⟨f.2, isFin_neg_iff.1 f.1⟩

/-- The modulus of the card, as far as it is used here. -/
lemma modulus_facts {z : ComplexF} {m : Float64Val} (h : m ∈ torch_modulus z) (f : m.IsFin) :
    z.IsFin ∧ 0 ≤ m.val ∧ ‖z.val‖ ≤ (1 + 6 * u) * m.val + 3 * etaMin ∧ (1 - 6 * u) * ‖z.val‖ - 3 * etaMin ≤ m.val := by
  obtain ⟨zf, -, big, small⟩ := h.2 f
  have m0 : 0 ≤ m.val := h.1.2 f
  have un := u_nonneg
  have uu : u ≤ 1 / 100 := u_le.trans (by norm_num)
  have eta := etaMin_nonneg
  have z0 := norm_nonneg z.val
  refine ⟨zf, m0, ?_⟩
  rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) ‖z.val‖ with c | c
  · have h1 := (abs_le.1 (big c)).1
    have low : (1 - 5 * u - 4 * u ^ 2) * ‖z.val‖ ≤ m.val := by linarith only [h1]
    have low6 : (1 - 6 * u) * ‖z.val‖ ≤ (1 - 5 * u - 4 * u ^ 2) * ‖z.val‖ := by
      refine mul_le_mul_of_nonneg_right ?_ z0
      nlinarith only [mul_nonneg un (show (0 : ℝ) ≤ 1 - 4 * u by linarith only [uu])]
    refine ⟨?_, by linarith only [low, low6, eta]⟩
    have k : (0 : ℝ) ≤ 1 + 6 * u := by linarith only [un]
    have h2 := mul_le_mul_of_nonneg_left low k
    have one : 1 ≤ (1 + 6 * u) * (1 - 5 * u - 4 * u ^ 2) := by
      have k1 := mul_nonneg un (show (0 : ℝ) ≤ 1 - 34 * u - 24 * u ^ 2 by nlinarith only [un, uu])
      nlinarith only [k1]
    have h3 := le_mul_of_one_le_left z0 one
    rw [mul_assoc] at h3
    linarith only [h2, h3, eta]
  · have h1 := abs_le.1 (small c)
    have p := mul_nonneg un m0
    have p' := mul_nonneg un z0
    exact ⟨by linarith only [h1.1, p], by linarith only [h1.1, h1.2, p']⟩

/-! ### `cart` -/

/-- The held `x G` is within `u (1+2u) |G| + eta` of the product with the held `x`, `|x| <= 1 + 2u`. -/
lemma rmul_low (M : ArithModel) {x : Float64Val} {z : ComplexF} (f : (cell_bounds.rmul M x z).IsFin)
    (x1 : |x.val| ≤ 1 + 2 * u) : ‖(x.val : ℂ) * z.val‖ ≤ (1 + 2 * u) * ‖z.val‖ ∧
      ‖(cell_bounds.rmul M x z).val - (x.val : ℂ) * z.val‖ ≤ u * ((1 + 2 * u) * ‖z.val‖) + etaMin := by
  have h1 : ‖(x.val : ℂ) * z.val‖ ≤ (1 + 2 * u) * ‖z.val‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right x1 (norm_nonneg _)
  refine ⟨h1, (rmul_err M f).2.2.trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_left h1 u_nonneg) le_rfl

/-- The three components of `cart` with finite value: the inputs are finite, and the error against the combination with
the exact coordinates is at most `8 u s + 3 eta`, `s` the sum of the three moduli. -/
lemma cart_err (M : ArithModel) {x q : Float64Val} {G : Fin 3 → ComplexF} {xe qe : ℝ} (xf : x.IsFin)
    (x1 : |xe| ≤ 1) (xx : |x.val - xe| ≤ 2 * u * |xe|) (q0 : 0 ≤ qe) (q1 : qe ≤ 1) (qq : |q.val - qe| ≤ 2 * u * qe)
    (c : Fin 3) (f : (cell_bounds.cart M x q G c).IsFin) :
    ‖(cell_bounds.cart M x q G c).val - cell_bounds.Cart xe qe (fun i => (G i).val) 0 c‖ ≤
      8 * u * (‖(G 0).val‖ + ‖(G 1).val‖ + ‖(G 2).val‖) + 3 * etaMin := by
  have un := u_nonneg
  have uu : u ≤ 1 / 100 := u_le.trans (by norm_num)
  have eta := etaMin_nonneg
  have n0 := norm_nonneg (G 0).val
  have n1 := norm_nonneg (G 1).val
  have n2 := norm_nonneg (G 2).val
  have x2 : |x.val - xe| ≤ 2 * u := xx.trans (mul_le_of_le_one_right (by linarith only [un]) x1)
  have qq2 : |q.val - qe| ≤ 2 * u := qq.trans (mul_le_of_le_one_right (by linarith only [un]) q1)
  have xh : |x.val| ≤ 1 + 2 * u := by
    have := abs_sub_abs_le_abs_sub x.val xe
    linarith only [this, x1, x2]
  have qh : |q.val| ≤ 1 + 2 * u := by
    have := abs_sub_abs_le_abs_sub q.val qe
    rw [abs_of_nonneg q0] at this
    linarith only [this, q1, qq2]
  -- errors from the held coordinates
  have dx : ∀ z : ℂ, ‖((x.val : ℂ) - (xe : ℂ)) * z‖ ≤ 2 * u * ‖z‖ := fun z => by
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right x2 (norm_nonneg _)
  have dq : ∀ z : ℂ, ‖((q.val : ℂ) - (qe : ℂ)) * z‖ ≤ 2 * u * ‖z‖ := fun z => by
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right qq2 (norm_nonneg _)
  -- the head `G0 + x G1`
  have head : (cell_bounds.cadd M (G 0) (cell_bounds.rmul M x (G 1))).IsFin →
      ‖(cell_bounds.cadd M (G 0) (cell_bounds.rmul M x (G 1))).val - ((G 0).val + (x.val : ℂ) * (G 1).val)‖ ≤
        3 * u * (‖(G 0).val‖ + ‖(G 1).val‖) + 2 * etaMin := by
    intro hf
    obtain ⟨-, rf, -⟩ := cadd_err M hf
    obtain ⟨l1, l2⟩ := rmul_low M rf xh
    have h := cadd_two M hf (A := (G 0).val) (ea := 0) (by rw [sub_self, norm_zero]) l2
    refine h.trans ?_
    have h3 : u * (‖(G 0).val‖ + ‖(x.val : ℂ) * (G 1).val‖ + 0 + (u * ((1 + 2 * u) * ‖(G 1).val‖) + etaMin)) ≤
        u * (‖(G 0).val‖ + 11 / 10 * ‖(G 1).val‖ + etaMin) := by
      refine mul_le_mul_of_nonneg_left ?_ un
      have k : u * ((1 + 2 * u) * ‖(G 1).val‖) + (1 + 2 * u) * ‖(G 1).val‖ ≤ 11 / 10 * ‖(G 1).val‖ := by
        have c2 : (1 + u) * (1 + 2 * u) ≤ 11 / 10 := by
          nlinarith only [un, uu, mul_le_mul_of_nonneg_left uu un]
        have := mul_le_mul_of_nonneg_right c2 n1
        linarith only [this]
      linarith only [k, l1]
    have h4 : u * ((1 + 2 * u) * ‖(G 1).val‖) ≤ 11 / 10 * u * ‖(G 1).val‖ := by
      have c2 : (1 + 2 * u) ≤ 11 / 10 := by linarith only [uu]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c2 n1) un
      linarith only [this]
    have h5 : u * etaMin ≤ etaMin := mul_le_of_le_one_left eta (by linarith only [uu])
    have p0 := mul_nonneg un n0
    have p1 := mul_nonneg un n1
    linarith only [h3, h4, h5, p0, p1, eta]
  have hn : ‖(G 0).val + (x.val : ℂ) * (G 1).val‖ ≤ ‖(G 0).val‖ + (1 + 2 * u) * ‖(G 1).val‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right xh n1
  -- the parts `+` and `-`
  have pm : ∀ (t : ComplexF) (T : ℂ), t.val = T → ‖T‖ = ‖(G 2).val‖ →
      (cell_bounds.cadd M (cell_bounds.cadd M (G 0) (cell_bounds.rmul M x (G 1))) t).IsFin →
      ‖(cell_bounds.cadd M (cell_bounds.cadd M (G 0) (cell_bounds.rmul M x (G 1))) t).val -
          ((G 0).val + (xe : ℂ) * (G 1).val + T)‖ ≤
        8 * u * (‖(G 0).val‖ + ‖(G 1).val‖ + ‖(G 2).val‖) + 3 * etaMin := by
    intro t T tv tn hf
    obtain ⟨hh, -, -⟩ := cadd_err M hf
    have h := cadd_two M hf (B := T) (eb := 0) (head hh) (by rw [tv, sub_self, norm_zero])
    have coord : ‖((G 0).val + (x.val : ℂ) * (G 1).val + T) - ((G 0).val + (xe : ℂ) * (G 1).val + T)‖ ≤
        2 * u * ‖(G 1).val‖ := by
      have e : ((G 0).val + (x.val : ℂ) * (G 1).val + T) - ((G 0).val + (xe : ℂ) * (G 1).val + T) =
          ((x.val : ℂ) - (xe : ℂ)) * (G 1).val := by ring
      rw [e]; exact dx _
    have tri := norm_sub_le_norm_sub_add_norm_sub
      (cell_bounds.cadd M (cell_bounds.cadd M (G 0) (cell_bounds.rmul M x (G 1))) t).val
      ((G 0).val + (x.val : ℂ) * (G 1).val + T) ((G 0).val + (xe : ℂ) * (G 1).val + T)
    rw [tn] at h
    have inner : u * (‖(G 0).val + (x.val : ℂ) * (G 1).val‖ + ‖(G 2).val‖ +
          (3 * u * (‖(G 0).val‖ + ‖(G 1).val‖) + 2 * etaMin) + 0) ≤
        u * (2 * ‖(G 0).val‖ + 2 * ‖(G 1).val‖ + ‖(G 2).val‖ + 2 * etaMin) := by
      refine mul_le_mul_of_nonneg_left ?_ un
      have c3 : 3 * u * (‖(G 0).val‖ + ‖(G 1).val‖) + 2 * u * ‖(G 1).val‖ ≤ ‖(G 0).val‖ + ‖(G 1).val‖ := by
        have a := mul_le_mul_of_nonneg_right (show 3 * u ≤ 1 by linarith only [uu]) n0
        have b := mul_le_mul_of_nonneg_right (show 5 * u ≤ 1 by linarith only [uu]) n1
        linarith only [a, b]
      linarith only [c3, hn]
    have h5 : u * etaMin ≤ etaMin / 4 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 4 by linarith only [uu]) eta
      linarith only [this]
    have p0 := mul_nonneg un n0
    have p1 := mul_nonneg un n1
    have p2 := mul_nonneg un n2
    linarith only [tri, h, coord, inner, h5, p0, p1, p2, eta]
  have eI : ‖Complex.I * (G 2).val‖ = ‖(G 2).val‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  match c, f with
  | 0, f =>
    have h := pm (cell_bounds.imul (G 2)) (Complex.I * (G 2).val) (imul_val _) eI f
    have e : cell_bounds.Cart xe qe (fun i => (G i).val) 0 0 =
        (G 0).val + (xe : ℂ) * (G 1).val + Complex.I * (G 2).val := by
      change (G 0).val + (xe : ℂ) * (G 1).val + Complex.I * (G 2).val + 0 = _
      rw [add_zero]
    rw [e]; exact h
  | 1, f =>
    have h := pm (cell_bounds.cneg (cell_bounds.imul (G 2))) (-(Complex.I * (G 2).val))
      (by rw [cneg_val, imul_val]) (by rw [norm_neg, eI]) f
    have e : cell_bounds.Cart xe qe (fun i => (G i).val) 0 1 =
        (G 0).val + (xe : ℂ) * (G 1).val + -(Complex.I * (G 2).val) := by
      change (G 0).val + (xe : ℂ) * (G 1).val - Complex.I * (G 2).val + 0 = _
      rw [add_zero, sub_eq_add_neg]
    rw [e]; exact h
  | 2, f =>
    have hf : (cell_bounds.cadd M (cell_bounds.rmul M x (G 0))
        (cell_bounds.cneg (cell_bounds.rmul M q (G 1)))).IsFin := f
    obtain ⟨f0, fn, -⟩ := cadd_err M hf
    have f1 := cneg_fin fn
    obtain ⟨l1, l2⟩ := rmul_low M f0 xh
    obtain ⟨m1, m2⟩ := rmul_low M f1 qh
    have h := cadd_two M hf (A := (x.val : ℂ) * (G 0).val) (B := -((q.val : ℂ) * (G 1).val)) l2
      (eb := u * ((1 + 2 * u) * ‖(G 1).val‖) + etaMin) (by
        rw [cneg_val, neg_sub_neg, norm_sub_rev]; exact m2)
    rw [norm_neg] at h
    have coord : ‖((x.val : ℂ) * (G 0).val + -((q.val : ℂ) * (G 1).val)) -
        ((xe : ℂ) * (G 0).val - (qe : ℂ) * (G 1).val)‖ ≤ 2 * u * ‖(G 0).val‖ + 2 * u * ‖(G 1).val‖ := by
      have e : ((x.val : ℂ) * (G 0).val + -((q.val : ℂ) * (G 1).val)) -
          ((xe : ℂ) * (G 0).val - (qe : ℂ) * (G 1).val) =
          ((x.val : ℂ) - (xe : ℂ)) * (G 0).val - ((q.val : ℂ) - (qe : ℂ)) * (G 1).val := by ring
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add (dx _) (dq _))
    have e : cell_bounds.Cart xe qe (fun i => (G i).val) 0 2 =
        (xe : ℂ) * (G 0).val - (qe : ℂ) * (G 1).val := by
      change (xe : ℂ) * (G 0).val - (qe : ℂ) * (G 1).val + 0 = _
      rw [add_zero]
    rw [e]
    have tri := norm_sub_le_norm_sub_add_norm_sub
      (cell_bounds.cadd M (cell_bounds.rmul M x (G 0)) (cell_bounds.cneg (cell_bounds.rmul M q (G 1)))).val
      ((x.val : ℂ) * (G 0).val + -((q.val : ℂ) * (G 1).val))
      ((xe : ℂ) * (G 0).val - (qe : ℂ) * (G 1).val)
    show ‖(cell_bounds.cadd M (cell_bounds.rmul M x (G 0)) (cell_bounds.cneg (cell_bounds.rmul M q (G 1)))).val -
        ((xe : ℂ) * (G 0).val - (qe : ℂ) * (G 1).val)‖ ≤
      8 * u * (‖(G 0).val‖ + ‖(G 1).val‖ + ‖(G 2).val‖) + 3 * etaMin
    -- the sizes
    have k : ∀ t : ℝ, 0 ≤ t → (1 + 2 * u) * t + u * ((1 + 2 * u) * t) ≤ 2 * t ∧
        u * ((1 + 2 * u) * t) ≤ 2 * u * t := by
      intro t t0
      have c2 : (1 + 2 * u) + u * (1 + 2 * u) ≤ 2 := by nlinarith only [un, uu, mul_le_mul_of_nonneg_left uu un]
      have a := mul_le_mul_of_nonneg_right c2 t0
      have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 2 by linarith only [uu]) t0) un
      exact ⟨by linarith only [a], by linarith only [b]⟩
    obtain ⟨k0, k0'⟩ := k _ n0
    obtain ⟨k1, k1'⟩ := k _ n1
    have inner : u * (‖(x.val : ℂ) * (G 0).val‖ + ‖(q.val : ℂ) * (G 1).val‖ +
          (u * ((1 + 2 * u) * ‖(G 0).val‖) + etaMin) + (u * ((1 + 2 * u) * ‖(G 1).val‖) + etaMin)) ≤
        u * (2 * ‖(G 0).val‖ + 2 * ‖(G 1).val‖ + 2 * etaMin) := by
      refine mul_le_mul_of_nonneg_left ?_ un
      linarith only [l1, m1, k0, k1]
    have h5 : u * etaMin ≤ etaMin / 4 := by
      have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 4 by linarith only [uu]) eta
      linarith only [this]
    have p0 := mul_nonneg un n0
    have p1 := mul_nonneg un n1
    have p2 := mul_nonneg un n2
    linarith only [tri, h, coord, inner, h5, k0', k1', p0, p1, p2, eta]

/-- The exact combination is linear in the modes. -/
lemma Cart_diff (xe qe : ℝ) (x1 : |xe| ≤ 1) (q0 : 0 ≤ qe) (q1 : qe ≤ 1) (g G p : Fin 3 → ℂ) (c : Fin 3) :
    ‖cell_bounds.Cart xe qe g p c - p c - cell_bounds.Cart xe qe G 0 c‖ ≤
      ‖g 0 - G 0‖ + ‖g 1 - G 1‖ + ‖g 2 - G 2‖ := by
  have n0 := norm_nonneg (g 0 - G 0)
  have n1 := norm_nonneg (g 1 - G 1)
  have n2 := norm_nonneg (g 2 - G 2)
  have X : ∀ z : ℂ, ‖(xe : ℂ) * z‖ ≤ ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) x1
  have Q : ∀ z : ℂ, ‖(qe : ℂ) * z‖ ≤ ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg q0]
    exact mul_le_of_le_one_left (norm_nonneg _) q1
  have I : ‖Complex.I * (g 2 - G 2)‖ = ‖g 2 - G 2‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  match c with
  | 0 =>
    have e : cell_bounds.Cart xe qe g p 0 - p 0 - cell_bounds.Cart xe qe G 0 0 =
        (g 0 - G 0) + (xe : ℂ) * (g 1 - G 1) + Complex.I * (g 2 - G 2) := by
      change g 0 + (xe : ℂ) * g 1 + Complex.I * g 2 + p 0 - p 0 -
        (G 0 + (xe : ℂ) * G 1 + Complex.I * G 2 + 0) = _
      ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    linarith only [X (g 1 - G 1), I]
  | 1 =>
    have e : cell_bounds.Cart xe qe g p 1 - p 1 - cell_bounds.Cart xe qe G 0 1 =
        (g 0 - G 0) + (xe : ℂ) * (g 1 - G 1) + -(Complex.I * (g 2 - G 2)) := by
      change g 0 + (xe : ℂ) * g 1 - Complex.I * g 2 + p 1 - p 1 -
        (G 0 + (xe : ℂ) * G 1 - Complex.I * G 2 + 0) = _
      ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_neg]
    linarith only [X (g 1 - G 1), I]
  | 2 =>
    have e : cell_bounds.Cart xe qe g p 2 - p 2 - cell_bounds.Cart xe qe G 0 2 =
        (xe : ℂ) * (g 0 - G 0) - (qe : ℂ) * (g 1 - G 1) := by
      change (xe : ℂ) * g 0 - (qe : ℂ) * g 1 + p 2 - p 2 - ((xe : ℂ) * G 0 - (qe : ℂ) * G 1 + 0) = _
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith only [X (g 0 - G 0), Q (g 1 - G 1), n2]

end cell_bounds

end adjoint.adjoint_defect
