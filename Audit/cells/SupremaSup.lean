import Audit.cells.suprema

/-!
# `cells/suprema.py`: `sup` and `sup_complex`

Page: `suprema.md`, sections `CellSuprema.sup` and `CellSuprema.sup_complex`. The definitions of the two functions
stand in `suprema.lean`, the proofs of the two contracts in `SupremaSupProofs.lean`. The products of balls are those of
`NodeCalls`, so also the call of the program (`NodeCalls.backend`).

The contracts speak of a returned number: no test of the run failed.

What the statements take from others, as visible hypotheses:
* `TableEncloses`: the table of the roots of unity (`BallBackend.table`; it has a theorem,
  `BallBackend.table.contract` in `arith/backends.lean`, but no theorem gets `TableEncloses` from it);
* `SupObject`: what `__init__` leaves. `SupObject.of_init` gets it from a run of `__init__`;
* a size, in one of two forms (`sup.Contract` only). Either every part of every coefficient is at most half of the
  largest double, so that the doubling of line 242 is finite; no line tests this. Or the two matrices of
  `values_at_nodes` have at most 2,000,000 columns (`SmallProducts`); no line tests this either. In the second case
  Lean proves that the coefficients are finite, from conclusion 3 of `mm`. The page argues the same without a size; for
  longer products the contract of `mm` does not say that a finite radius needs a finite right factor.

Outside Lean: `constants`, `legendre_at_chebyshev_zeros`, and that the arrays of the program hold the entries in the
order in which `values_at_nodes` and `nodeValues` write them.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open arith.kernels.balls arith.kernels.exact_arith cells.kernels.sampled_bound
open scoped Matrix

namespace cells.suprema

/-! ### What the two contracts assume -/

/-- What `sup` and `sup_complex` take from `__init__` and from the labels. `φ a`, `ψ b` are the bases in the local
variables. All of it follows from a run of `__init__` (`SupObject.of_init`). -/
structure SupObject {K : ℕ} (d os : ℕ) (H : Fin K → ℤ × ℤ) (Lr : BallMat .real (os * (d + 2)) (d + 3))
    (Lz : BallMat .real (os * (d + 2)) (d + 1)) (F0 : Float64Val) (φ : Fin (d + 3) → Polynomial ℝ)
    (ψ : Fin (d + 1) → Polynomial ℝ) : Prop where
  os2 : 2 ≤ os
  inj : Function.Injective H
  deg_r : ∀ a, (φ a).natDegree ≤ d + 2
  deg_z : ∀ b, (ψ b).natDegree ≤ d
  in_r : ∀ i a, (Lr i a).Encloses (((φ a).eval (chebyshevZero (os * (d + 2)) i.val) : ℝ) : ℂ)
  in_z : ∀ j b, (Lz j b).Encloses (((ψ b).eval (chebyshevZero (os * (d + 2)) j.val) : ℝ) : ℂ)
  fin : F0.IsFin
  ge : sampleFactor (d + 2) d (labelMax fun h => (H h).1) (labelMax fun h => (H h).2) (os * (d + 2))
    (angleCount os (labelMax fun h => (H h).1)) (angleCount os (labelMax fun h => (H h).2)) ≤ F0.val
  le : F0.val ≤ 16

/-- Both parts are finite. -/
def FinC (z : ComplexF) : Prop := z.1.IsFin ∧ z.2.IsFin

/-- Both parts are finite and can be doubled. -/
def Doubles (z : ComplexF) : Prop :=
  (z.1.IsFin ∧ |z.1.val| ≤ omegaMax / 2) ∧ (z.2.IsFin ∧ |z.2.val| ≤ omegaMax / 2)

/-- The right factors of the two products of `values_at_nodes` (`K` labels, at most 9 components) have at most
2,000,000 columns. -/
def SmallProducts (d os K : ℕ) : Prop := os * (d + 2) * (K * 9) ≤ 2000000 ∧ K * 9 * (d + 1) ≤ 2000000

/-- The coefficients of the component `c` as complex numbers. -/
noncomputable def coefficient {K nc D E : ℕ} (C : Fin K → Fin nc → Fin D → Fin E → ComplexF) (c : ℕ) :
    Fin K → Fin D → Fin E → ℂ :=
  fun h a b => if hc : c < nc then ComplexF.val (C h ⟨c, hc⟩ a b) else 0

/-- The basis of an interval in its local variable is a polynomial of degree at most `a`. -/
theorem onBasis_poly (s t : ℝ) (st : s ≠ t) (a : ℕ) : ∃ p : Polynomial ℝ, p.natDegree ≤ a ∧
    ∀ x, p.eval x = Cells.onBasis s t a (s + (t - s) * (x + 1) / 2) := by
  refine ⟨Polynomial.C (Real.sqrt ((2 * a + 1) / (t - s))) *
    ((Polynomial.shiftedLegendre a).map (algebraMap ℤ ℝ)).comp
      (Polynomial.C (1 / 2) - Polynomial.C (1 / 2) * Polynomial.X), ?_, fun x => ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
    have h1 : ((Polynomial.shiftedLegendre a).map (algebraMap ℤ ℝ)).natDegree ≤ a :=
      (Polynomial.natDegree_map_le).trans (Polynomial.natDegree_shiftedLegendre a).le
    have h2 : (Polynomial.C (1 / 2 : ℝ) - Polynomial.C (1 / 2) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    exact (Nat.mul_le_mul h1 h2).trans (by omega)
  · have d : t - s ≠ 0 := sub_ne_zero.2 (Ne.symm st)
    have e : (2 * (s + (t - s) * (x + 1) / 2) - s - t) / (t - s) = x := by
      field_simp
      ring
    unfold Cells.onBasis Cells.legendre
    rw [e, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    congr 2
    simp
    ring

/-! ### From `__init__` -/

/-- What a run of `__init__` leaves is such an object, with the largest `|n|` and `|l|` of the labels as `n1`, `n2`
(as the program takes them). The polynomials `φ`, `ψ` are the basis functions of the box in the local variables: at
`x` they have the values of the functions number `a` and `b` at the point of the box that belongs to `x`. -/
theorem SupObject.of_init (M : ArithModel) {legendre : LegendreCall} {table : ℝ → Prog RealBall}
    (legendre_encloses : LegendreEncloses legendre) (table_contains : TableContains table) {B : Cells.Box}
    (valid : B.Valid) {ι : Type} {G : ι → Fin 3 → Float64Val} {d os K : ℕ} {H : Fin K → ℤ × ℤ}
    (inj : Function.Injective H) {out : InitStep d os}
    (ran : out ∈ CellSuprema.__init__ M legendre table B G d os (labelMax fun h => (H h).1)
      (labelMax fun h => (H h).2)) :
    ∃ φ ψ, SupObject d os H out.legendre_r out.legendre_z out.sampling_factor φ ψ ∧
      (∀ a x, (φ a).eval x =
        Cells.onBasis B.r1.val B.r2.val a.val (B.r1.val + (B.r2.val - B.r1.val) * (x + 1) / 2)) ∧
      ∀ b x, (ψ b).eval x =
        Cells.onBasis B.z1.val B.z2.val b.val (B.z1.val + (B.z2.val - B.z1.val) * (x + 1) / 2) := by
  have os2 : 2 ≤ os := by
    rw [CellSuprema.__init___def] at ran
    simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at ran
    obtain ⟨-, h, -⟩ := ran
    exact h
  obtain ⟨-, -, ⟨fin, ge, le⟩, er, ez⟩ :=
    CellSuprema.__init__.contract M legendre_encloses table_contains ran
  have hr : B.r1.val ≠ B.r2.val := ne_of_lt valid.2.2.2.2.2.1
  have hz : B.z1.val ≠ B.z2.val := ne_of_lt valid.2.2.2.2.2.2
  choose φ dφ eφ using fun a : Fin (d + 3) => onBasis_poly _ _ hr a.val
  choose ψ dψ eψ using fun b : Fin (d + 1) => onBasis_poly _ _ hz b.val
  refine ⟨φ, ψ, ⟨os2, inj, fun a => (dφ a).trans (by omega), fun b => (dψ b).trans (by omega), fun i a => ?_,
    fun j b => ?_, fin, ?_, le⟩, eφ, eψ⟩
  · refine ⟨?_, Complex.ofReal_im _⟩
    rw [Complex.ofReal_re, eφ]
    exact er i a
  · refine ⟨?_, Complex.ofReal_im _⟩
    rw [Complex.ofReal_re, eψ]
    exact ez j b
  · unfold sampleFactor angleCount
    push_cast at ge ⊢
    exact ge

/-- The hypotheses of the two contracts can hold together: what a run of `__init__` leaves, with the label `(0, 0)`.
The coefficient 0 satisfies both forms of the size. -/
example (M : ArithModel) : ∃ (table : (N : ℕ) → TableCall (Fin N × Fin 2)) (Lr : BallMat .real (2 * (0 + 2)) (0 + 3))
    (Lz : BallMat .real (2 * (0 + 2)) (0 + 1)) (F0 : Float64Val) (φ : Fin (0 + 3) → Polynomial ℝ)
    (ψ : Fin (0 + 1) → Polynomial ℝ),
    (∀ N, TableEncloses (table N)) ∧ SupObject (K := 1) 0 2 (fun _ => (0, 0)) Lr Lz F0 φ ψ ∧
    Doubles (float64Zero, float64Zero) ∧ SmallProducts 0 2 1 := by
  obtain ⟨legendre, tab, B, out, le, tc, valid, ran⟩ := CellSuprema.__init__.exists_example M
  have l0 : (labelMax fun _ : Fin 1 => (0 : ℤ)) = 0 := by simp [labelMax]
  have ran' : out ∈ CellSuprema.__init__ M legendre tab B (fun _ : Unit => fun _ => float64Zero) 0 2
      (labelMax fun _ : Fin 1 => (0 : ℤ)) (labelMax fun _ : Fin 1 => (0 : ℤ)) := by
    rw [l0]; exact ran
  obtain ⟨φ, ψ, obj, -⟩ := SupObject.of_init M le tc valid (H := fun _ : Fin 1 => ((0 : ℤ), (0 : ℤ)))
    (fun a b _ => Subsingleton.elim a b) ran'
  have half : (0 : ℝ) ≤ omegaMax / 2 := by linarith only [two_le_omegaMax]
  have z : |float64Zero.val| ≤ omegaMax / 2 := by
    change |(0 : ℝ)| ≤ omegaMax / 2
    rw [abs_zero]; exact half
  exact ⟨fun _ _ => Prog.any fun _ => False, _, _, _, φ, ψ, fun _ _ _ h => h.elim, obj,
    ⟨⟨trivial, z⟩, ⟨trivial, z⟩⟩, by unfold SmallProducts; omega⟩

/-! ### Small facts for the two proofs -/

lemma sampleFactor_facts {m1 m2 k1 k2 N N1 N2 : ℕ} (h1 : m1 < N) (h2 : m2 < N) (h3 : 2 * k1 < N1)
    (h4 : 2 * k2 < N2) :
    1 ≤ sampleFactor m1 m2 k1 k2 N N1 N2 ∧ sampleFactor m1 m2 k1 0 N N1 1 ≤ sampleFactor m1 m2 k1 k2 N N1 N2 := by
  have pos : ∀ {a b : ℝ}, 0 ≤ a → 2 * a < b → 0 < Real.cos (Real.pi * a / b) := by
    intro a b a0 ab
    have b0 : 0 < b := by linarith
    apply Real.cos_pos_of_mem_Ioo
    have h0 : 0 ≤ Real.pi * a / b := by have := Real.pi_pos; positivity
    refine ⟨by linarith [Real.pi_pos], ?_⟩
    rw [div_lt_iff₀ b0]
    have := mul_lt_mul_of_pos_left ab Real.pi_pos
    linarith
  have c1 := pos (a := (m1 : ℝ)) (b := 2 * (N : ℝ)) (Nat.cast_nonneg _)
    (by exact_mod_cast (show 2 * m1 < 2 * N by omega))
  have c2 := pos (a := (m2 : ℝ)) (b := 2 * (N : ℝ)) (Nat.cast_nonneg _)
    (by exact_mod_cast (show 2 * m2 < 2 * N by omega))
  have c3 := pos (a := (k1 : ℝ)) (b := (N1 : ℝ)) (Nat.cast_nonneg _) (by exact_mod_cast h3)
  have c4 := pos (a := (k2 : ℝ)) (b := (N2 : ℝ)) (Nat.cast_nonneg _) (by exact_mod_cast h4)
  unfold sampleFactor
  have le1 := fun t => Real.cos_le_one t
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (mul_pos (mul_pos (mul_pos c1 c2) c3) c4), one_mul]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (le1 _) c2.le (le1 _)) c3.le (le1 _)) c4.le (le1 _)
  · simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
    exact one_div_le_one_div_of_le (mul_pos (mul_pos (mul_pos c1 c2) c3) c4)
      (mul_le_of_le_one_right (mul_pos (mul_pos c1 c2) c3).le (le1 _))

lemma zero_of_not_nonzero {z : ComplexF} (h : ¬ nonzero z) : ComplexF.val z = 0 := by
  unfold nonzero at h
  rw [not_not] at h
  obtain ⟨-, e1, -, e2⟩ := h
  apply Complex.ext <;> simp [ComplexF.val, e1, e2]

lemma fin_of_zero {z : ComplexF} (h : ¬ nonzero z) : FinC z := by
  unfold nonzero at h
  rw [not_not] at h
  exact ⟨h.1, h.2.2.1⟩

lemma val_conj {a b : ComplexF} (h : conjugates a b) :
    ComplexF.val a = (starRingEnd ℂ) (ComplexF.val b) := by
  obtain ⟨⟨e1, -⟩, e2, -⟩ := h
  apply Complex.ext <;> simp [ComplexF.val, e1, e2, val_neg]

lemma fin_conj {a b : ComplexF} (h : conjugates a b) (f : FinC a) : FinC b := by
  obtain ⟨⟨e1, -⟩, e2, -⟩ := h
  refine ⟨by rw [← e1]; exact f.1, ?_⟩
  have t := f.2
  rw [e2] at t
  exact isFin_neg_iff.1 t

lemma weight_cases (a : ℤ × ℤ) : weight a = 1 ∨ weight a = 2 := by
  unfold weight
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma weight_lit (M : ArithModel) (a : ℤ × ℤ) :
    (lit M (weight a)).IsFin ∧ (lit M (weight a)).val = weight a := by
  have w12 := weight_cases a
  have small : ∀ x : ℝ, x ≤ 2 → x ≤ omegaMax := fun x h => h.trans two_le_omegaMax
  obtain ⟨f, v⟩ := lit_val M (x := weight a) (by
    rcases w12 with h | h <;> rw [h]
    · rw [abs_one]; exact small _ one_le_two
    · rw [abs_two]; exact small _ le_rfl)
  refine ⟨f, ?_⟩
  rw [v]
  rcases w12 with h | h <;> rw [h]
  · exact rn_of_unbounded M ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact rn_of_unbounded M ⟨2, 0, by norm_num, by norm_num, by norm_num⟩

lemma weight_unbounded (a : ℤ × ℤ) {x : Float64Val} (hx : x.IsFin) :
    IsFloat64Unbounded (weight a * x.val) := by
  rcases weight_cases a with h | h <;> rw [h]
  · rw [one_mul]
    exact isFloat64Unbounded_val hx
  · obtain ⟨m, e, hm', he, eq⟩ := isFloat64Unbounded_val hx
    exact ⟨m, e + 1, hm', by omega, by rw [eq, zpow_add₀ (two_ne_zero), zpow_one]; ring⟩

lemma weight_fin (M : ArithModel) (a : ℤ × ℤ) {z : ComplexF} (m : Doubles z) :
    FinC (timesReal M (weight a) z) := by
  obtain ⟨lf, lv⟩ := weight_lit M a
  have prod : ∀ x : Float64Val, x.IsFin → |x.val| ≤ omegaMax / 2 → (M.mul_rn (lit M (weight a)) x).IsFin := by
    intro x hx small
    have big : |weight a * x.val| ≤ omegaMax := by
      rw [abs_mul]
      have w2 : |weight a| ≤ 2 := by
        rcases weight_cases a with h | h <;> rw [h] <;> norm_num
      have := mul_le_mul w2 small (abs_nonneg _) zero_le_two
      linarith only [this]
    rw [mul_rn_of_exact M lf hx (by rw [lv]; exact ⟨weight_unbounded a hx, big⟩)]
    trivial
  exact ⟨prod z.1 m.1.1 m.1.2, prod z.2 m.2.1 m.2.2⟩

lemma weight_val (M : ArithModel) (a : ℤ × ℤ) {z : ComplexF} (fz : FinC z)
    (f : FinC (timesReal M (weight a) z)) :
    ComplexF.val (timesReal M (weight a) z) = (weight a : ℂ) * ComplexF.val z := by
  obtain ⟨-, lw⟩ := weight_lit M a
  have prod : ∀ x : Float64Val, x.IsFin → (M.mul_rn (lit M (weight a)) x).IsFin →
      (M.mul_rn (lit M (weight a)) x).val = weight a * x.val := by
    intro x hx hm
    rw [mul_rn_val M hm, lw]
    exact rn_of_unbounded M (weight_unbounded a hx)
  apply Complex.ext
  · change (M.mul_rn (lit M (weight a)) z.1).val = ((weight a : ℂ) * ComplexF.val z).re
    rw [prod z.1 fz.1 f.1, Complex.re_ofReal_mul]
    rfl
  · change (M.mul_rn (lit M (weight a)) z.2).val = ((weight a : ℂ) * ComplexF.val z).im
    rw [prod z.2 fz.2 f.2, Complex.im_ofReal_mul]
    rfl

lemma shape_nc_le (s : Shape) : s.nc ≤ 9 := by cases s <;> simp [Shape.nc]

lemma root_pair (N1 N2 a b : ℕ) (n l : ℤ) :
    root N1 (n * a) * root N2 (l * b) =
      Complex.exp (((((n : ℝ) * (2 * Real.pi * a / N1) + (l : ℝ) * (2 * Real.pi * b / N2) : ℝ)) : ℂ) *
        Complex.I) := by
  unfold root
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### The arrays that `sampled_bound` gets -/

variable [NodeCalls]

/-- The low words of the array. -/
noncomputable def nodeLow {N nh nc : ℕ} (W : Fin N → Fin N → Fin nh → Fin nc → BallOf .complex)
    (x h c : ℕ) : ComplexF := ((nodeBall W x h c).lo, (nodeBall W x h c).ilo)

/-- The balls of `nodeValues` enclose what the balls of `values_at_nodes` enclose. -/
lemma node_balls {N nh : ℕ} (shape : Shape) (cplx : Bool)
    (W : Fin N → Fin N → Fin nh → Fin shape.nc → BallOf .complex) (lab : Fin nh → ℤ × ℤ) (N1 N2 : ℕ) (N0 : 0 < N)
    (Vx : ℕ → ℕ → ℕ → ℂ)
    (enc : ∀ (x h c : ℕ) (h1 : x % N < N) (h2 : x / N < N) (hh : h < nh) (hc : c < shape.nc),
      EnclosesC (W ⟨x % N, h1⟩ ⟨x / N, h2⟩ ⟨h, hh⟩ ⟨c, hc⟩) (Vx x h c)) :
    ∀ x < (nodeValues shape cplx W lab N1 N2).n_points, ∀ h < (nodeValues shape cplx W lab N1 N2).n_harm,
      ∀ c < (nodeValues shape cplx W lab N1 N2).shape.nc,
      EnclosesC ⟨((nodeValues shape cplx W lab N1 N2).mid
          (x * (nodeValues shape cplx W lab N1 N2).n_harm * (nodeValues shape cplx W lab N1 N2).shape.nc +
            (h * (nodeValues shape cplx W lab N1 N2).shape.nc + c))).1, (nodeLow W x h c).1,
        ((nodeValues shape cplx W lab N1 N2).mid
          (x * (nodeValues shape cplx W lab N1 N2).n_harm * (nodeValues shape cplx W lab N1 N2).shape.nc +
            (h * (nodeValues shape cplx W lab N1 N2).shape.nc + c))).2, (nodeLow W x h c).2,
        (nodeValues shape cplx W lab N1 N2).rad x h c⟩ (Vx x h c) := by
  intro x hx h hh c hc
  change x < N * N at hx
  change h < nh at hh
  change c < shape.nc at hc
  obtain ⟨e1, e2, e3⟩ := flat_index (x := x) hh hc
  have mid : (nodeValues shape cplx W lab N1 N2).mid (x * nh * shape.nc + (h * shape.nc + c)) =
      ((nodeBall W x h c).hi, (nodeBall W x h c).ihi) := by
    change ((nodeBall W ((x * nh * shape.nc + (h * shape.nc + c)) / (nh * shape.nc))
      ((x * nh * shape.nc + (h * shape.nc + c)) % (nh * shape.nc) / shape.nc)
      ((x * nh * shape.nc + (h * shape.nc + c)) % (nh * shape.nc) % shape.nc)).hi,
      (nodeBall W ((x * nh * shape.nc + (h * shape.nc + c)) / (nh * shape.nc))
      ((x * nh * shape.nc + (h * shape.nc + c)) % (nh * shape.nc) / shape.nc)
      ((x * nh * shape.nc + (h * shape.nc + c)) % (nh * shape.nc) % shape.nc)).ihi) = _
    rw [e1, e2, e3]
  change EnclosesC ⟨((nodeValues shape cplx W lab N1 N2).mid (x * nh * shape.nc + (h * shape.nc + c))).1,
    (nodeBall W x h c).lo, ((nodeValues shape cplx W lab N1 N2).mid (x * nh * shape.nc + (h * shape.nc + c))).2,
    (nodeBall W x h c).ilo, (nodeBall W x h c).rad⟩ (Vx x h c)
  rw [mid]
  change EnclosesC (nodeBall W x h c) (Vx x h c)
  have h1 : x % N < N := Nat.mod_lt _ N0
  have h2 : x / N < N := Nat.div_lt_of_lt_mul hx
  have p : x % N < N ∧ x / N < N ∧ h < nh ∧ c < shape.nc := ⟨h1, h2, hh, hc⟩
  have nb : nodeBall W x h c = W ⟨x % N, h1⟩ ⟨x / N, h2⟩ ⟨h, hh⟩ ⟨c, hc⟩ := dif_pos p
  exact (congrArg (fun b : ComplexBall => EnclosesC b (Vx x h c)) nb).mpr (enc x h c h1 h2 hh hc)

/-- Finite radii of the array are finite radii of all balls of `values_at_nodes`. -/
lemma node_radii {N nh nc : ℕ} (W : Fin N → Fin N → Fin nh → Fin nc → BallOf .complex)
    (radf : ∀ x < N * N, ∀ h < nh, ∀ c < nc, (nodeBall W x h c).rad.IsFin) : ∀ i j h c, (W i j h c).rad.IsFin := by
  intro i j h c
  obtain ⟨q1, q2, q3⟩ := node_index i.isLt j.isLt
  have t := radf (j.val * N + i.val) q1 h.val h.isLt c.val c.isLt
  have p : (j.val * N + i.val) % N < N ∧ (j.val * N + i.val) / N < N ∧ h.val < nh ∧ c.val < nc :=
    ⟨by rw [q2]; exact i.isLt, by rw [q3]; exact j.isLt, h.isLt, c.isLt⟩
  have ei : (⟨(j.val * N + i.val) % N, p.1⟩ : Fin N) = i := Fin.ext q2
  have ej : (⟨(j.val * N + i.val) / N, p.2.1⟩ : Fin N) = j := Fin.ext q3
  have nb : nodeBall W (j.val * N + i.val) h.val c.val = W i j h c :=
    (dif_pos p).trans (congr_arg₂ (fun a b => W a b h c) ei ej)
  exact (congrArg (fun b : ComplexBall => b.rad.IsFin) nb).mp t

/-- `sup`, conclusions 1 and 2 of the page, "all coefficients 0", all coefficients are finite, and the field is real.
`F c` is the component `c` of the field at the local point `(x, y)` of the cell and the angles. The bounds of norms
hold also for complex vectors. The fault word is 0 in every returned run (line 249, in the definition). -/
def CellSuprema.sup.Contract : Prop :=
  ∀ (M : ArithModel) (table : (N : ℕ) → TableCall (Fin N × Fin 2)) (d os K D : ℕ)
    (Lr : BallMat .real (os * (d + 2)) (d + 3)) (Lz : BallMat .real (os * (d + 2)) (d + 1)) (F0 : Float64Val)
    (H : Fin K → ℤ × ℤ) (shape : Shape) (hD : D ≤ d + 3)
    (C : Fin K → Fin shape.nc → Fin D → Fin (d + 1) → ComplexF) (φ : Fin (d + 3) → Polynomial ℝ)
    (ψ : Fin (d + 1) → Polynomial ℝ),
    (∀ N, TableEncloses (table N)) → SupObject d os H Lr Lz F0 φ ψ →
    ((∀ h c a b, Doubles (C h c a b)) ∨ SmallProducts d os K) →
    ∀ s ∈ CellSuprema.sup M table Lr Lz F0 H shape hD C,
      s.IsFin ∧ (∀ h c a b, FinC (C h c a b)) ∧
      ((∀ h c a b, ¬ nonzero (C h c a b)) → s.val = 0) ∧
      (shape ≠ .symmetric → s.val = 0 ∨ 1 / 10 ^ 90 ≤ s.val) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ α β : ℝ,
        let F : ℕ → ℂ := fun c => fieldAt H (fun a => φ (Fin.castLE hD a)) ψ (coefficient C c) x y α β
        (∀ c, (F c).im = 0) ∧
        (shape = .vector → Real.sqrt (∑ c : Fin 3, ‖F c.val‖ ^ 2) ≤ s.val) ∧
        (shape = .matrix → ∀ v : Fin 3 → ℂ,
          Real.sqrt (∑ r : Fin 3, ‖∑ t : Fin 3, F (3 * r.val + t.val) * v t‖ ^ 2) ≤
            s.val * Real.sqrt (∑ t, ‖v t‖ ^ 2)) ∧
        (shape = .symmetric → ∀ v : Fin 3 → ℝ, ∑ r, v r ^ 2 = 1 →
          ∑ r : Fin 3, ∑ t : Fin 3, v r * (F (3 * r.val + t.val)).re * v t ≤ s.val)

/-- `sup_complex`: the bound for the labels with `l` and, by the conjugate pairs, for those with `-l`. The mirror and
conjugate hypotheses are those of the page (the field is real); the function itself does not test them. The bound
needs nothing of the size of the coefficients. A coefficient that is not finite counts as 0 in `coefficient`, so the
bound says nothing about it; with `SmallProducts` there is none for `l` and `-l`. -/
def CellSuprema.sup_complex.Contract : Prop :=
  ∀ (M : ArithModel) (table : (N : ℕ) → TableCall (Fin N × Fin 2)) (d os K : ℕ)
    (Lr : BallMat .real (os * (d + 2)) (d + 3)) (Lz : BallMat .real (os * (d + 2)) (d + 1)) (F0 : Float64Val)
    (H : Fin K → ℤ × ℤ) (shape : Shape) (C : Fin K → Fin shape.nc → Fin (d + 1) → Fin (d + 1) → ComplexF) (l : ℤ)
    (φ : Fin (d + 3) → Polynomial ℝ) (ψ : Fin (d + 1) → Polynomial ℝ),
    (∀ N, TableEncloses (table N)) → SupObject d os H Lr Lz F0 φ ψ →
    (∀ i, ∃ j, H j = -H i) → (∀ i j, H j = -H i → ∀ c a b, conjugates (C j c a b) (C i c a b)) →
    shape ≠ .symmetric →
    ∀ s ∈ CellSuprema.sup_complex M table Lr Lz F0 H shape C l,
      s.IsFin ∧ (s.val = 0 ∨ 1 / 10 ^ 90 ≤ s.val) ∧
      ((∀ h, (H h).2 = l → ∀ c a b, ¬ nonzero (C h c a b)) → s.val = 0) ∧
      (SmallProducts d os K → ∀ h, (H h).2 = l ∨ (H h).2 = -l → ∀ c a b, FinC (C h c a b)) ∧
      ∀ l' : ℤ, l' = l ∨ l' = -l →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ α : ℝ,
        let F : ℕ → ℂ := fun c => fieldAt (fun h => ((H h).1, 0)) (fun a => φ (Fin.castLE (by omega) a)) ψ
          (fun h a b => if (H h).2 = l' then coefficient C c h a b else 0) x y α 0
        (shape = .vector → Real.sqrt (∑ c : Fin 3, ‖F c.val‖ ^ 2) ≤ s.val) ∧
        (shape = .matrix → ∀ v : Fin 3 → ℂ,
          Real.sqrt (∑ r : Fin 3, ‖∑ t : Fin 3, F (3 * r.val + t.val) * v t‖ ^ 2) ≤
            s.val * Real.sqrt (∑ t, ‖v t‖ ^ 2))

/-- The field of zeros has a result, the number 0. No run through the kernel is shown here. -/
theorem CellSuprema.sup.exists_result_zero (M : ArithModel) (table : (N : ℕ) → TableCall (Fin N × Fin 2))
    {d os K D : ℕ} (Lr : BallMat .real (os * (d + 2)) (d + 3)) (Lz : BallMat .real (os * (d + 2)) (d + 1))
    (F0 : Float64Val) (H : Fin K → ℤ × ℤ) (shape : Shape) (hD : D ≤ d + 3) :
    float64Zero ∈ CellSuprema.sup M table Lr Lz F0 H shape hD (fun _ _ _ _ => (float64Zero, float64Zero)) := by
  have z : ∀ (_ : Fin K) (_ : Fin shape.nc) (_ : Fin D) (_ : Fin (d + 1)),
      ¬ nonzero ((float64Zero, float64Zero) : ComplexF) :=
    fun _ _ _ _ h => h ⟨trivial, rfl, trivial, rfl⟩
  unfold CellSuprema.sup
  rw [if_pos z, Prog.mem_pure]

/-- The same for `sup_complex`. -/
theorem CellSuprema.sup_complex.exists_result_zero (M : ArithModel) (table : (N : ℕ) → TableCall (Fin N × Fin 2))
    {d os K : ℕ} (Lr : BallMat .real (os * (d + 2)) (d + 3)) (Lz : BallMat .real (os * (d + 2)) (d + 1))
    (F0 : Float64Val) (H : Fin K → ℤ × ℤ) (shape : Shape) (l : ℤ) :
    float64Zero ∈ CellSuprema.sup_complex M table Lr Lz F0 H shape (fun _ _ _ _ => (float64Zero, float64Zero)) l := by
  have z : ¬ nonzero ((float64Zero, float64Zero) : ComplexF) := fun h => h ⟨trivial, rfl, trivial, rfl⟩
  unfold CellSuprema.sup_complex
  rw [if_pos (fun _ _ _ _ _ => z), Prog.mem_pure]

/-- The hypotheses of `sup_complex.Contract` on the labels and the coefficients hold together: the label `(0, 0)` is its
own mirror, the coefficient 0 is its own conjugate, and the shape is not the symmetric one. -/
example : (-((0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ))) ∧
    conjugates ((float64Zero, float64Zero) : ComplexF) (float64Zero, float64Zero) ∧ Shape.vector ≠ Shape.symmetric := by
  have nn : float64Zero ≠ .nan := fun h => by cases h
  have neg : float64Zero = float64Zero.neg := by simp [float64Zero, Float64Val.neg]
  exact ⟨by simp, ⟨⟨rfl, nn⟩, ⟨neg, nn⟩⟩, fun h => by cases h⟩

/-- `values_at_nodes` has a run without a fault, for tables and coefficients of every size. Under `NodeCalls.Total`,
which `NodeCalls.anyResult` meets; for the backend object `Total` is not proved. -/
theorem CellSuprema.values_at_nodes.exists_result [NodeCalls.Total] {N D0 nz D nh nc : ℕ} (Lr : BallMat .real N D0)
    (Lz : BallMat .real N nz) (hD : D ≤ D0) (X : Fin nh → Fin nc → Fin D → Fin nz → ComplexF) :
    ∃ out ∈ CellSuprema.values_at_nodes Lr Lz hD X, out.fault = false := by
  obtain ⟨r1, h1⟩ := values_at_nodes.mm.exists_result (fun i a => Lr i (Fin.castLE hD a))
    (fun a (col : Fin (nh * nc * nz)) =>
      BallOf.point (k := .complex) (X (finProdFinEquiv.symm (finProdFinEquiv.symm col).1).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm col).1).2 a (finProdFinEquiv.symm col).2))
  obtain ⟨r2, h2⟩ := values_at_nodes.mm.exists_result Lz
    (fun b (col : Fin (N * (nh * nc))) =>
      r1 (finProdFinEquiv.symm col).1 (finProdFinEquiv ((finProdFinEquiv.symm col).2, b)))
  refine ⟨⟨fun i j h c => r2 j (finProdFinEquiv (i, finProdFinEquiv (h, c))), false⟩, ?_, rfl⟩
  unfold CellSuprema.values_at_nodes
  simp only [Prog.mem_bind, Prog.mem_pure]
  exact ⟨(r1, false), h1, (r2, false), h2, rfl⟩

/-- The hypotheses of `values_at_nodes.Contract` on a table hold together: the table of zeros. -/
example : ∃ (Lr : BallMat .real 1 1) (p : Fin 1 → Fin 1 → ℝ), ∀ i a, (Lr i a).Encloses (p i a : ℂ) := by
  refine ⟨fun _ _ => BallOf.point (k := .real) float64Zero, fun _ _ => 0, fun _ _ => ?_⟩
  have h := BallOf.point_encloses (k := .real) float64Zero
  have e : NumOf.val (k := .real) float64Zero = ((0 : ℝ) : ℂ) := by
    simp [NumOf.val, float64Zero, Float64Val.val]
  rwa [e] at h

end cells.suprema

#print axioms cells.suprema.onBasis_poly
#print axioms cells.suprema.SupObject.of_init
#print axioms cells.suprema.CellSuprema.sup.exists_result_zero
#print axioms cells.suprema.CellSuprema.sup_complex.exists_result_zero
#print axioms cells.suprema.CellSuprema.values_at_nodes.exists_result
#print axioms cells.suprema.CellSuprema.values_at_nodes.contract
#print axioms cells.suprema.CellSuprema.__init__.contract
#print axioms cells.suprema.sampled_bound.contract
