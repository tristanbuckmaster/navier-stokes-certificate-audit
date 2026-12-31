import Audit.holds.EnclosuresErrorsRunParts
import Audit.holds.EnclosuresErrorsQuad

/-!
# `holds/enclosures.py`: the contract of `HoldErrors._quadrature`

`contract : run.Contract` (the statement is in `EnclosuresErrorsRunDefs.lean`). It uses `jac.contract`,
`core.contract`, `e2.contract`, `tail.chain_contract`, `combination.contract` and `gram.contract`.
Over many cells: `tail.chain_cells` for `tail`, `gram_append` with `gram.contract` for `gram`.

Outside Lean: the samples (lines 671-743), the change of variables from the cell to the pieces (page, item 1), and
Minkowski's inequality over the cells is in `PartFields.lean` (the statement on combinations here is for one call).
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.covers (pyMax)

namespace holds.enclosures

namespace HoldErrors._quadrature

open HoldErrors.cell_errors (Piece Good)

/-! ## The exact weight -/

/-- `quadratic (coef line q)` is `J*` of the page. -/
lemma quad_coef (line : Float64Val × Float64Val × Float64Val) (q : Piece) (x : ℝ) :
    quadratic (coef line q) x = (line.1.val + line.2.1.val * x)
      * (if q.row.kind = 1 then (q.row.a.val + q.row.b.val) / 2 + (q.row.b.val - q.row.a.val) / 2 * x
          else line.2.2.val)
      * ((q.row.b.val - q.row.a.val) * (q.d.val - q.c.val) / 4) := by
  unfold quadratic coef
  split_ifs <;> simp <;> ring

/-- Item 1 of the page for one piece. -/
lemma dominates (M : ArithModel) {n : ℕ} (P : Fin n → Piece) (lin : Fin n → Float64Val × Float64Val × Float64Val)
    (hlin : lin ∈ HoldErrors.weights_of_pieces M (fun p => (P p).row)) (p : Fin n) (good : Good (P p))
    (ok : PieceOk (P p).row) (s : ℝ) (s0 : -1 ≤ s) (s1 : s ≤ 1) :
    let v := ((P p).row.a.val + (P p).row.b.val) / 2 + ((P p).row.b.val - (P p).row.a.val) / 2 * s
    0 ≤ quadratic (coef (lin p) (P p)) s ∧
    ∀ y ∈ Set.uIcc (side (P p).row.lo v) (side (P p).row.hi v),
      (if (P p).row.kind = 1 then v else y) * max (side (P p).row.hi v - side (P p).row.lo v) 0
        * (((P p).row.b.val - (P p).row.a.val) * ((P p).d.val - (P p).c.val) / 4)
        ≤ quadratic (coef (lin p) (P p)) s := by
  intro v
  obtain ⟨-, -, -, -, w⟩ := HoldErrors.weights_of_pieces.contract M (fun p => (P p).row) lin hlin p ok
  obtain ⟨hg, hT⟩ := w s s0 s1
  obtain ⟨-, -, -, -, -, T0, -⟩ := line_facts M (fun p => (P p).row) lin hlin p ok
  have ab := good.ab
  have cd := good.cd
  have a0 : 0 ≤ (P p).row.a.val := ok.a_nonneg
  have hh : 0 ≤ ((P p).row.b.val - (P p).row.a.val) * ((P p).d.val - (P p).c.val) / 4 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have v0 : 0 ≤ v := by
    have h1 := mul_nonneg (show (0 : ℝ) ≤ ((P p).row.b.val - (P p).row.a.val) / 2 by linarith)
      (show (0 : ℝ) ≤ 1 + s by linarith)
    unfold v
    linear_combination a0 + h1
  have g0 : 0 ≤ max (side (P p).row.hi v - side (P p).row.lo v) 0 := le_max_right _ _
  have L0 : 0 ≤ (lin p).1.val + (lin p).2.1.val * s := g0.trans hg
  rw [quad_coef]
  refine ⟨mul_nonneg (mul_nonneg L0 ?_) hh, fun y hy => mul_le_mul_of_nonneg_right ?_ hh⟩
  · split_ifs
    · exact v0
    · exact T0
  · split_ifs with hk
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hg v0
    · rw [mul_comm ((lin p).1.val + (lin p).2.1.val * s)]
      exact (mul_le_mul_of_nonneg_right (hT y hy) g0).trans (mul_le_mul_of_nonneg_left hg T0)

/-! ## The combination of the holds -/

lemma comb_norm {mc H : ℕ} (c : Fin H → ℝ) (v : EuclideanSpace ℂ (Fin mc × Fin H)) :
    ‖comb c v‖ ≤ Real.sqrt (∑ h, c h ^ 2) * ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (Finset.sum_nonneg fun h _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : (comb c v) i = ∑ h, c h • v (i, h) := rfl
  have h1 : ‖(comb c v) i‖ ≤ Real.sqrt (∑ h, c h ^ 2) * Real.sqrt (∑ h, ‖v (i, h)‖ ^ 2) := by
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun h => |c h|) (fun h => ‖v (i, h)‖)
    simp only [sq_abs] at cs
    refine le_trans (Finset.sum_le_sum fun h _ => ?_) cs
    rw [norm_smul, Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun h _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun h _ => sq_nonneg _)]

lemma comb_poly {mc H : ℕ} (c : Fin H → ℝ) (cf : Fin 19 → Fin 19 → EuclideanSpace ℂ (Fin mc × Fin H)) (s t : ℝ) :
    comb c (poly cf s t) = poly (fun i j => comb c (cf i j)) s t := by
  simp [poly, map_sum, map_smul]

/-- The two parts of the samples of one field and component, with the coefficients and the root. -/
lemma comb_parts {mc H : ℕ} (c : Fin H → ℝ) (D : Fin mc → Fin H → ComplexF) (w : ℝ) :
    ∑ i, ∑ r : Fin 2, (∑ h, c h * ((part (D i h) r).val * w)) ^ 2 = w ^ 2 * ‖comb c (vec D)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (comb c (vec D)) i = ∑ h, c h • ComplexF.val (D i h) := rfl
  have er : (∑ h, c h • ComplexF.val (D i h)).re = ∑ h, c h * (D i h).1.val := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [Complex.smul_re, smul_eq_mul]; rfl
  have ei : (∑ h, c h • ComplexF.val (D i h)).im = ∑ h, c h * (D i h).2.val := by
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [Complex.smul_im, smul_eq_mul]; rfl
  have m : ∀ f : Fin H → ℝ, ∑ h, c h * (f h * w) = (∑ h, c h * f h) * w := fun f => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun h _ => by ring
  have p0 : ∀ h, part (D i h) 0 = (D i h).1 := fun h => rfl
  have p1 : ∀ h, part (D i h) 1 = (D i h).2 := fun h => rfl
  rw [e, Complex.sq_norm, Complex.normSq_apply, er, ei, Fin.sum_univ_two]
  simp only [p0, p1, m]
  ring

/-- The exact step for one piece: from the bound of the integral to the two parts that `combination` adds. -/
lemma comb_step {k I A B X W N r e s : ℝ} (k0 : 0 ≤ k) (N0 : 0 ≤ N) (e0 : 0 ≤ e) (s0 : 0 ≤ s) (I0 : 0 ≤ I)
    (hI : I ≤ (Real.sqrt A + (2 * (N * e) + N * s) * Real.sqrt B) ^ 2) (hA : k * A ≤ X) (hB : k * B ≤ W)
    (hr : 2 * e + s ≤ r) : k * I ≤ (Real.sqrt X + N * r * Real.sqrt W) ^ 2 := by
  refine (mul_le_mul_of_nonneg_left hI k0).trans ?_
  have t0 : 0 ≤ 2 * (N * e) + N * s := by positivity
  have r0 : 0 ≤ r := le_trans (by positivity) hr
  conv_lhs => rw [← Real.sq_sqrt k0, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg t0 (Real.sqrt_nonneg _)))) ?_ 2
  have a : Real.sqrt k * Real.sqrt A ≤ Real.sqrt X := by
    rw [← Real.sqrt_mul k0]; exact Real.sqrt_le_sqrt hA
  have b : Real.sqrt k * Real.sqrt B ≤ Real.sqrt W := by
    rw [← Real.sqrt_mul k0]; exact Real.sqrt_le_sqrt hB
  have n : 2 * (N * e) + N * s ≤ N * r := by
    have := mul_le_mul_of_nonneg_left hr N0
    linear_combination this
  have p := mul_le_mul n b (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (mul_nonneg N0 r0)
  rw [mul_add]
  refine add_le_add a (le_of_eq_of_le ?_ p)
  ring

/-- `omega^2` pays `4 pi mult` and the exact weight (page, item 7). -/
lemma omega_bound (M : ArithModel) {J mu : Float64Val} (Jf : J.IsFin) (J0 : 0 ≤ J.val) (J1 : J.val ≤ 10 ^ 12)
    (Jz : J.val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ J.val) (mf : mu.IsFin) {m jj : ℝ} (m1 : 1 ≤ m) (m2 : m ≤ 2)
    (ml : 4 * Real.pi * m ≤ mu.val) (mh : mu.val ≤ 4 * Real.pi * m * (1 + 2 / 10 ^ 15))
    (hj : (1 + 98 / 10 ^ 12) * jj ≤ J.val) : 4 * Real.pi * m * jj ≤ (M.sqrt_rn (M.mul_rn J mu)).val ^ 2 := by
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_d2
  have pm : 12 ≤ 4 * Real.pi * m := by
    have := mul_le_mul_of_nonneg_left m1 (show (0 : ℝ) ≤ 4 * Real.pi by positivity)
    linarith
  have mu26 : mu.val ≤ 26 := by
    refine mh.trans ?_
    have h1 : 4 * Real.pi * m ≤ 4 * (315 / 100) * 2 :=
      mul_le_mul (by linarith) m2 (by linarith) (by norm_num)
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by norm_num)
  have mu0 : 0 ≤ mu.val := le_trans (by linarith) ml
  rcases Jz with z | big
  · have : jj ≤ 0 := by
      rw [z] at hj
      exact le_of_mul_le_mul_left (by rw [mul_zero]; exact hj) (by positivity)
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) this).trans (sq_nonneg _)
  have hp : J.val * mu.val ≤ ((26 * 10 ^ 12 : ℕ) : ℝ) := by
    refine (mul_le_mul J1 mu26 mu0 (by positivity)).trans (le_of_eq (by push_cast; ring))
  have z := mul_box M Jf mf (26 * 10 ^ 12) (mul_nonneg J0 mu0) hp (by norm_num)
  have big2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ J.val * mu.val := by
    have := mul_le_mul big (show (1 : ℝ) ≤ mu.val by linarith) zero_le_one J0
    rwa [mul_one] at this
  have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ J.val * mu.val :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) big2
  have zv := mul_rn_val M z.1
  have zge : (1 - u) * (J.val * mu.val) ≤ (M.mul_rn J mu).val := by
    rw [zv]; exact rn_ge_of_normal M n1
  set y := M.mul_rn J mu with hy
  have half : (1 : ℝ) / 2 ≤ 1 - u := by unfold u; norm_num
  have ybig : (2 : ℝ) ^ (-1002 : ℤ) ≤ y.val := by
    have e : (2 : ℝ) ^ (-1002 : ℤ) ≤ 1 / 2 * (2 : ℝ) ^ (-1000 : ℤ) := by
      rw [show (-1000 : ℤ) = 2 + (-1002) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-1002 : ℤ) := zpow_nonneg (by norm_num) _
      have h4 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
      rw [h4]
      linarith only [h0]
    refine e.trans (le_trans ?_ zge)
    exact mul_le_mul half big2 (zpow_nonneg (by norm_num) _) one_sub_u_nonneg
  have y0 : 0 ≤ y.val := le_trans (zpow_nonneg (by norm_num) _) ybig
  have sbig : (2 : ℝ) ^ (-501 : ℤ) ≤ Real.sqrt y.val := by
    have h := Real.sqrt_le_sqrt ybig
    have e : (2 : ℝ) ^ (-1002 : ℤ) = ((2 : ℝ) ^ (-501 : ℤ)) ^ 2 := by
      rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rwa [e, Real.sqrt_sq (zpow_nonneg (by norm_num) _)] at h
  have sle : Real.sqrt y.val ≤ ((10 ^ 8 : ℕ) : ℝ) := by
    have h1 : y.val ≤ (((10 ^ 8 : ℕ) : ℝ)) ^ 2 := z.2.2.trans (by norm_num)
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h2
  have r := rn_box M (10 ^ 8) (Real.sqrt_nonneg _) sle (by norm_num)
  have e := sqrt_rn_finite M z.1 y0
  have rf : (roundRNVal M.rn M.rn_mem (Real.sqrt y.val)).IsFin := (roundRNVal_isFin_iff M).2 r.1
  have wv : (M.sqrt_rn y).val = M.rn (Real.sqrt y.val) := by rw [e, roundRNVal_val M rf]
  have wge : (1 - u) * Real.sqrt y.val ≤ (M.sqrt_rn y).val := by
    rw [wv]
    exact rn_ge_of_normal M (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) sbig)
  have hu := one_sub_u_nonneg
  have sq1 := pow_le_pow_left₀ (mul_nonneg hu (Real.sqrt_nonneg _)) wge 2
  rw [mul_pow, Real.sq_sqrt y0] at sq1
  refine le_trans ?_ sq1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left zge (sq_nonneg _))
  have c : (1 : ℝ) ≤ (1 - u) ^ 3 * (1 + 98 / 10 ^ 12) := by unfold u; norm_num
  rcases le_total jj 0 with j0 | j0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) j0).trans
      (mul_nonneg (sq_nonneg _) (mul_nonneg hu (mul_nonneg J0 mu0)))
  have h1 : (4 * Real.pi * m) * ((1 + 98 / 10 ^ 12) * jj) ≤ mu.val * J.val :=
    mul_le_mul ml hj (mul_nonneg (by positivity) j0) mu0
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hu 3)
  have h3 := le_mul_of_one_le_left (mul_nonneg (show (0 : ℝ) ≤ 4 * Real.pi * m by linarith) j0) c
  linear_combination h3 + h2

/-! ## The theorem -/

/-- Item 3: the held weights of all pieces and nodes. -/
lemma weight_facts (M : ArithModel) {n K : ℕ} (P : Fin n → Piece) (x w : Fin K → ℝ) (s wts : Fin K → Float64Val)
    (lin : Fin n → Float64Val × Float64Val × Float64Val)
    (hlin : lin ∈ HoldErrors.weights_of_pieces M (fun p => (P p).row))
    (piece : ∀ p, Good (P p) ∧ PieceOk (P p).row ∧ 0 ≤ (P p).c.val ∧ (P p).d.val ≤ 1) (gauss : GaussFacts x w)
    (node : ∀ a, (s a).IsFin ∧ |(s a).val - x a| ≤ 21 / 10 ^ 16)
    (weight : ∀ a, (wts a).IsFin ∧ |(wts a).val - w a| ≤ 21 / 10 ^ 16)
    (quiet : ∀ p v, ∀ o ∈ jac_ops M (lin p) (P p) (s (finProdFinEquiv.symm v).1) (wts (finProdFinEquiv.symm v).1)
      (wts (finProdFinEquiv.symm v).2), Monitor.small o.1 o.2 = false) (p : Fin n) (v : Fin (K * K)) :
    let J := weightAt M lin P s wts p v
    J.IsFin ∧ (1 + 98 / 10 ^ 12) * (quadratic (coef (lin p) (P p)) (x (finProdFinEquiv.symm v).1)
        * w (finProdFinEquiv.symm v).1 * w (finProdFinEquiv.symm v).2) ≤ J.val ∧ J.val ≤ 10 ^ 12 ∧
      0 ≤ J.val ∧ (J.val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ J.val) := by
  intro J
  set v1 := (finProdFinEquiv.symm v).1 with h1
  set v2 := (finProdFinEquiv.symm v).2 with h2
  obtain ⟨good, ok, c0, d1⟩ := piece p
  obtain ⟨Af, Bf, Tf, hBA, A1, T0, T1⟩ := line_facts M (fun p => (P p).row) lin hlin p ok
  have a0 : 0 ≤ (P p).row.a.val := ok.a_nonneg
  have t : (21 : ℝ) / 10 ^ 16 ≤ 1 / 1000 := by norm_num
  have sv : |(s v1).val| ≤ 1 := by
    have h3 := abs_le.1 ((node v1).2.trans t)
    have h4 := abs_le.1 (gauss.node v1)
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have wb : ∀ a, 0 ≤ (wts a).val ∧ (wts a).val ≤ 1 := fun a => by
    have h3 := abs_le.1 ((weight a).2.trans t)
    have h4 := gauss.low a
    have h5 := gauss.high a
    constructor <;> linarith [h3.1, h3.2]
  have box := jac_box M (lin p) (P p) (s v1) (wts v1) (wts v2) Af Bf Tf hBA A1 T0 T1 good a0 c0 d1 (node v1).1 sv
    (weight v1).1 (weight v2).1 (wb v1).1 (wb v1).2 (wb v2).1 (wb v2).2
  have low := jac.contract M (lin p) (P p) (s v1) (wts v1) (wts v2) (x v1) (w v1) (w v2) Af Bf Tf hBA T0 T1 good a0
    (node v1).1 (node v1).2 (gauss.node v1) (weight v1).1 (weight v2).1 (weight v1).2 (weight v2).2 (gauss.low v1)
    (gauss.low v2) (quiet p v) box.1
  refine ⟨box.1, ?_, box.2.2, box.2.1, jac_zero_or_big M _ _ _ _ _ (quiet p v) box.1 box.2.1⟩
  refine le_of_eq_of_le ?_ low
  rw [quad_coef]; ring

theorem contract : run.Contract := by
  intro M X n nm nq H K mc P s wts Dh rem mu err2 tail0 gram0 bl x w m D cf eps sig A htail hperm lin hlin out hout
    quiet J
  have hw := fun p v => weight_facts M P x w s wts lin hlin A.piece A.gauss A.node A.weight quiet.weights p v
  have dom := fun p (s' : ℝ) (s0 : -1 ≤ s') (s1 : s' ≤ 1) =>
    dominates M P lin hlin p (A.piece p).1 (A.piece p).2.1 s' s0 s1
  have xin : ∀ a, -1 ≤ x a ∧ x a ≤ 1 := fun a => by
    have h := abs_le.1 (A.gauss.node a)
    constructor <;> linarith [h.1, h.2]
  have w0 : ∀ a, 0 ≤ w a := fun a => le_trans (by norm_num) (A.gauss.low a)
  set jj : Fin n → Fin (K * K) → ℝ := fun p v => quadratic (coef (lin p) (P p)) (x (finProdFinEquiv.symm v).1)
    * w (finProdFinEquiv.symm v).1 * w (finProdFinEquiv.symm v).2 with hjj
  have jj0 : ∀ p v, 0 ≤ jj p v := fun p v =>
    mul_nonneg (mul_nonneg (dom p _ (xin _).1 (xin _).2).1 (w0 _)) (w0 _)
  have hjJ : ∀ p v, (1 + 98 / 10 ^ 12) * jj p v ≤ (J p v).val := fun p v => (hw p v).2.1
  have jjle : ∀ p v, jj p v ≤ (J p v).val := fun p v =>
    (le_mul_of_one_le_left (jj0 p v) (by norm_num)).trans (hjJ p v)
  have Jnni : ∀ p v, NonNegOrInf (J p v) := fun p v => nonNegOrInf_of_fin (hw p v).1 (hw p v).2.2.2.1
  -- the run
  unfold runAt at hout
  dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨res, hres, hout⟩ := hout
  rw [Prog.mem_bind] at hout
  obtain ⟨bnd, hbnd, hout⟩ := hout
  rw [Prog.mem_bind] at hout
  obtain ⟨gs, -, hout⟩ := hout
  rw [Prog.mem_bind] at hout
  obtain ⟨W, hW, hout⟩ := hout
  rw [Prog.mem_bind] at hout
  obtain ⟨tl, htl, hout⟩ := hout
  rw [Prog.mem_bind] at hout
  obtain ⟨g, hg, hout⟩ := hout
  rw [Prog.mem_pure] at hout
  subst hout
  rw [Prog.mem_each] at hres hbnd hW htl
  have hres' : ∀ a κ p, res a κ p ∈ piece_sum M (Dh p a κ) (J p) (rem p a κ) := fun a κ p => by
    have h1 := hres a
    rw [Prog.mem_each] at h1
    have h2 := h1 κ
    rw [Prog.mem_each] at h2
    exact h2 p
  refine ⟨dom, fun p v => ⟨(hw p v).1, (hw p v).2.1, (hw p v).2.2.1⟩, fun a κ hf => ?_, ⟨rfl, rfl⟩, ?_, ?_,
    ?_, ?_⟩
  · -- conclusion 1
    have h1 := hbnd a
    rw [Prog.mem_each] at h1
    exact e2.contract M n (mc κ) H K x w (fun p => coef (lin p) (P p)) (fun p => D p a κ) (fun p => cf p a κ)
      (fun p => Dh p a κ) J (fun p => rem p a κ) (fun p => eps p a κ) (fun p => sig p a κ) (res a κ) A.n_le
      (A.mc_le κ) A.H_le A.K_le A.gauss.rule (fun p s' s0 s1 => (dom p s' s0 s1).1) (fun p => A.cont p a κ)
      (fun p => A.eps0 p a κ) (fun p => A.sig0 p a κ) (fun p => A.cut p a κ) (fun p => A.sample p a κ)
      (fun p => A.rem_spec p a κ) (fun p => A.zero p a κ) Jnni (fun p v _ => ⟨jjle p v, (hw p v).2.2.1⟩) (hres' a κ)
      (bnd a κ) (h1 κ) hf
  · -- `tail`
    intro κ hf
    have rn : ∀ p a, NonNegOrInf (rem p a κ) := fun p a => nonNegOrInf_of_fin (A.rem_spec p a κ).1 (A.rem_spec p a κ).2.1
    have Wn : ∀ p, NonNegOrInf (W p) := fun p => (torch.sum_lower M (hW p) (Jnni p)).1
    have mu0 : ∀ a, 0 ≤ (mu a).val := fun a => le_trans (by positivity) (A.mu_spec a).2.1
    have mn : ∀ a, NonNegOrInf (mu a) := fun a => nonNegOrInf_of_fin (A.mu_spec a).1 (mu0 a)
    obtain ⟨of', Wf, bound, zb⟩ := tail_split M (tail0 κ) (fun p a => rem p a κ) W mu (htail κ) rn Wn mn
      (fun p a => quiet.tail p a κ) (tl κ) (htl κ) hf
    refine ⟨of', le_trans (add_le_add le_rfl ?_) bound, zb⟩
    have hu := one_sub_u_nonneg
    rw [show n * nm + 5 + K * K = (n * nm + 5) + K * K by omega, pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu _)
    unfold tailExact
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have low := ((torch.sum_lower M (hW p) (Jnni p)).2 (Wf p a)).2
    have S0 : 0 ≤ ∑ v, (J p v).val := Finset.sum_nonneg fun v _ => (hw p v).2.2.2.1
    have h1 : (1 - u) ^ (K * K) * (∑ v, (J p v).val) ≤ (W p).val :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu one_sub_u_le_one (Nat.sub_le _ _)) S0) low
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (sq_nonneg (rem p a κ).val)) (mu0 a)
    refine le_of_eq_of_le ?_ h2
    ring
  · -- the combination of the holds
    intro c
    set N := Real.sqrt (∑ h, c h ^ 2) with hN
    have N0 : 0 ≤ N := Real.sqrt_nonneg _
    let E := Fin n × Fin nm × Fin nq
    let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
    let I : E → ℝ := fun t => 4 * Real.pi * (m t.2.1 : ℝ) *
      ∫ s' in (-1 : ℝ)..1, ∫ t' in (-1 : ℝ)..1,
        quadratic (coef (lin t.1) (P t.1)) s' * ‖comb c (D t.1 t.2.1 t.2.2 s' t')‖ ^ 2
    let Xf : E → ℝ := fun t => ∑ v, (omega M J mu t.1 v t.2.1).val ^ 2 * ‖comb c (vec (Dh t.1 t.2.1 t.2.2 v))‖ ^ 2
    let Wf : E → ℝ := fun t => (mu t.2.1).val * ∑ v, (J t.1 v).val
    let rf : E → ℝ := fun t => (rem t.1 t.2.1 t.2.2).val
    have mu0 : ∀ a, 0 ≤ (mu a).val := fun a => le_trans (by positivity) (A.mu_spec a).2.1
    have X0 : ∀ t, 0 ≤ Xf t := fun t => Finset.sum_nonneg fun v _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have W0 : ∀ t, 0 ≤ Wf t := fun t => mul_nonneg (mu0 _) (Finset.sum_nonneg fun v _ => (hw _ v).2.2.2.1)
    have r0 : ∀ t, 0 ≤ rf t := fun t => (A.rem_spec _ _ _).2.1
    have step : ∀ t, I t ≤ (Real.sqrt (Xf t) + N * rf t * Real.sqrt (Wf t)) ^ 2 := by
      rintro ⟨p, a, κ⟩
      have cont : Continuous (fun y : ℝ × ℝ => comb c (D p a κ y.1 y.2)) :=
        (comb c).continuous_of_finiteDimensional.comp (A.cont p a κ)
      have core := core.contract (EuclideanSpace ℂ (Fin (mc κ))) K x w (coef (lin p) (P p))
        (fun s' t' => comb c (D p a κ s' t')) (fun i j => comb c (cf p a κ i j))
        (fun a' b' => comb c (vec (Dh p a κ (finProdFinEquiv (a', b')))))
        (fun a' b' => jj p (finProdFinEquiv (a', b'))) (N * eps p a κ) (N * sig p a κ) A.gauss.rule
        (fun s' s0 s1 => (dom p s' s0 s1).1) cont (mul_nonneg N0 (A.eps0 p a κ)) (mul_nonneg N0 (A.sig0 p a κ))
        (fun s' t' s0 s1 t0 t1 => by
          rw [← comb_poly, ← map_sub]
          exact (comb_norm _ _).trans (mul_le_mul_of_nonneg_left (A.cut p a κ s' t' s0 s1 t0 t1) N0))
        (fun a' b' => by
          rw [← map_sub]
          refine (comb_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ N0)
          simpa only [Equiv.symm_apply_apply] using A.sample p a κ (finProdFinEquiv (a', b')))
        (fun a' b' => ⟨jj0 p _, le_of_eq (by simp only [hjj, Equiv.symm_apply_apply])⟩)
      have re : ∀ f : Fin (K * K) → ℝ, ∑ a', ∑ b', f (finProdFinEquiv (a', b')) = ∑ v, f v := fun f => by
        rw [← finProdFinEquiv.sum_comp f, Fintype.sum_prod_type]
      rw [re (fun v => jj p v * ‖comb c (vec (Dh p a κ v))‖ ^ 2), re (fun v => jj p v)] at core
      have I0 : 0 ≤ ∫ s' in (-1 : ℝ)..1, ∫ t' in (-1 : ℝ)..1,
          quadratic (coef (lin p) (P p)) s' * ‖comb c (D p a κ s' t')‖ ^ 2 := by
        refine intervalIntegral.integral_nonneg (by norm_num) fun s' hs => ?_
        refine intervalIntegral.integral_nonneg (by norm_num) fun t' _ => ?_
        exact mul_nonneg (dom p s' hs.1 hs.2).1 (sq_nonneg _)
      have k0 : 0 ≤ 4 * Real.pi * (m a : ℝ) := by positivity
      have om : ∀ v, 4 * Real.pi * (m a : ℝ) * jj p v ≤ (omega M J mu p v a).val ^ 2 := fun v =>
        omega_bound M (hw p v).1 (hw p v).2.2.2.1 (hw p v).2.2.1 (hw p v).2.2.2.2 (A.mu_spec a).1
          (by exact_mod_cast (A.mult a).1) (by exact_mod_cast (A.mult a).2) (A.mu_spec a).2.1 (A.mu_spec a).2.2 (hjJ p v)
      refine comb_step k0 N0 (A.eps0 p a κ) (A.sig0 p a κ) I0 core ?_ ?_ (A.rem_spec p a κ).2.2
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (om v) (sq_nonneg _)
      · show _ ≤ (mu a).val * ∑ v, (J p v).val
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun v _ => mul_le_mul (A.mu_spec a).2.1 (jjle p v) (jj0 p v) (mu0 a)
    have main := combination.contract (Fintype.card E) H (fun k => I (e k)) (fun k => Xf (e k)) (fun k => Wf (e k))
      (fun k => rf (e k)) c (fun k => X0 _) (fun k => W0 _) (fun k => r0 _) (fun k => step _)
    rw [e.sum_comp I, e.sum_comp Xf, e.sum_comp (fun t => rf t ^ 2 * Wf t)] at main
    have triple : ∀ f : E → ℝ, ∑ t, f t = ∑ p, ∑ a, ∑ κ, f (p, a, κ) := fun f => by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun p _ => Fintype.sum_prod_type _
    have eI : ∑ t, I t = 4 * Real.pi * ∑ p, ∑ a, ∑ κ, (m a : ℝ) *
        ∫ s' in (-1 : ℝ)..1, ∫ t' in (-1 : ℝ)..1,
          quadratic (coef (lin p) (P p)) s' * ‖comb c (D p a κ s' t')‖ ^ 2 := by
      rw [triple, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun κ _ => mul_assoc _ _ _
    have eW : ∑ t, rf t ^ 2 * Wf t = ∑ κ, tailExact J rem mu κ := by
      rw [triple]
      unfold tailExact
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun κ _ => ?_
      show _ = (rem p a κ).val ^ 2 * ((mu a).val * ∑ v, (J p v).val)
      ring
    have eX : ∑ i, ∑ j, c i * c j * gramExact M Dh J mu bl i j = ∑ t, Xf t := by
      unfold gramExact
      rw [quad_list (fun b : List (Fin n) => Fin b.length × Rest nm K mc) c
        (fun b i col => exactY M Dh J mu (b.get col.1) i col.2) bl]
      have per : ∀ b : List (Fin n), ∑ col : Fin b.length × Rest nm K mc,
          (∑ i, c i * exactY M Dh J mu (b.get col.1) i col.2) ^ 2
          = (b.map fun p => ∑ r : Rest nm K mc, (∑ i, c i * exactY M Dh J mu p i r) ^ 2).sum := fun b => by
        rw [Fintype.sum_prod_type]
        exact sum_get (fun p => ∑ r : Rest nm K mc, (∑ i, c i * exactY M Dh J mu p i r) ^ 2) b
      simp only [per]
      rw [blocks_sum bl hperm, triple]
      refine Finset.sum_congr rfl fun p _ => ?_
      have inner : ∀ v a, ∑ sg : (Σ κ : Fin nq, Fin (mc κ)), ∑ r : Fin 2,
          (∑ i, c i * exactY M Dh J mu p i (v, a, sg, r)) ^ 2
          = ∑ κ, (omega M J mu p v a).val ^ 2 * ‖comb c (vec (Dh p a κ v))‖ ^ 2 := fun v a => by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun κ _ => ?_
        exact comb_parts c (Dh p a κ v) (omega M J mu p v a).val
      rw [Fintype.sum_prod_type]
      have split : ∀ v, ∑ y : Fin nm × (Σ κ : Fin nq, Fin (mc κ)) × Fin 2,
          (∑ i, c i * exactY M Dh J mu p i (v, y)) ^ 2
          = ∑ a, ∑ κ, (omega M J mu p v a).val ^ 2 * ‖comb c (vec (Dh p a κ v))‖ ^ 2 := fun v => by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
        exact inner v a
      simp only [split]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    rw [eI, eW, ← eX] at main
    exact main
  · -- `gram`, family `b`
    intro hX
    subst hX
    simpa [Prog.mem_pure] using hg
  · -- `gram`, family `X`
    intro hX h0 hfin n1 n2 hlen hN hu
    subst hX
    subst h0
    rw [if_pos rfl] at hg
    have fins : ∀ i, ∀ b ∈ bl.map (block M Dh J mu), ∀ col, (b.2 i col).IsFin := fun i =>
      (gram_fin M i _ _ _ hg (hfin i i)).2
    let yb : (b : List (Fin n)) → Fin H → Fin (block M Dh J mu b).1 → ℝ := fun b i col =>
      let c := (Fintype.equivFin (Fin b.length × Rest nm K mc)).symm col
      exactY M Dh J mu (b.get c.1) i c.2
    let Y := liftY (block M Dh J mu) yb bl
    have herr : ∀ (b : Fin (bl.map (block M Dh J mu)).length) i col,
        |(((bl.map (block M Dh J mu)).get b).2 i col).val - Y b i col| ≤ u * |Y b i col| + etaMin / 2 := by
      refine liftY_forall (block M Dh J mu) yb
        (fun N held ex => ∀ i col, |(held i col).val - ex i col| ≤ u * |ex i col| + etaMin / 2) bl
        (fun b hb i col => ?_)
      have f := fins i _ (List.mem_map_of_mem hb) col
      set c := (Fintype.equivFin (Fin b.length × Rest nm K mc)).symm col with hc
      have hv : ((block M Dh J mu b).2 i col).val = M.rn (yb b i col) := mul_rn_val M f
      rw [hv]
      exact abs_rn_sub_le M _
    have lines : GramLines n1 n2 (fun i j => ∑ b, ∑ col, Y b i col * Y b j col) g :=
      gram.contract M H n1 n2 (bl.map (block M Dh J mu)) Y A.H_le (by rw [List.length_map]; exact hlen)
        (fun b hb => by
          obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
          exact hN b' hb') hu herr g hg hfin
    have eG : (fun i j => ∑ b, ∑ col, Y b i col * Y b j col) = gramExact M Dh J mu bl := by
      funext i j
      refine (liftY_sum (block M Dh J mu) yb (fun N ex => ∑ col, ex i col * ex j col) bl).trans ?_
      unfold gramExact
      congr 1
      refine List.map_congr_left fun b _ => ?_
      exact (Fintype.equivFin (Fin b.length × Rest nm K mc)).symm.sum_comp
        (fun c => exactY M Dh J mu (b.get c.1) i c.2 * exactY M Dh J mu (b.get c.1) j c.2)
    rw [eG] at lines
    exact lines

end HoldErrors._quadrature

end holds.enclosures

#print axioms holds.enclosures.HoldErrors._quadrature.contract
