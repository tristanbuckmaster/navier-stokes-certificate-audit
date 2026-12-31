import Audit.cells.FrequencyForm

/-!
# Proof of `FrequencyForm.__init__.Contract` (statement in `FrequencyForm.lean`)

The loop over the modes: after the modes of a list, the lower triangle of `F` encloses `F0` minus the terms of these
modes, and `C1`, `C2` enclose the sums of their terms. Then the inequality of the form, by completion of the square
mode by mode, and the pieces of a coupled cell.
-/

open NSOrbit NSOrbit.KitFloat Common Assume arith.backends arith.kernels.balls
open scoped Matrix ComplexOrder

namespace cells.elimination

open private hermLower_encloses from Audit.cells.elimination

/-! ### Forms -/

private lemma iq_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    Cells.qf (A + B) x = Cells.qf A x + Cells.qf B x := by
  simp [Cells.qf, Matrix.add_mulVec, dotProduct_add]

private lemma iq_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    Cells.qf (A - B) x = Cells.qf A x - Cells.qf B x := by
  simp [Cells.qf, Matrix.sub_mulVec, dotProduct_sub]

private lemma iq_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    Cells.qf ((c : ℂ) • A) x = c * Cells.qf A x := by
  simp [Cells.qf, Matrix.smul_mulVec, dotProduct_smul]

private lemma iq_sum {n : ℕ} {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    Cells.qf (∑ i ∈ s, A i) x = ∑ i ∈ s, Cells.qf (A i) x := by
  simp [Cells.qf, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

private lemma iq_pull {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℂ) (W : Matrix (Fin m) (Fin m) ℂ) (x : Fin n → ℂ) :
    Cells.qf (B * W * Bᴴ) x = Cells.qf W (Bᴴ *ᵥ x) := by
  unfold Cells.qf
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose]

private lemma iq_gram {m n : ℕ} (Z : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    Cells.qf (Zᴴ * Z) x = ∑ i, ‖(Z *ᵥ x) i‖ ^ 2 := by
  have h : star x ⬝ᵥ ((Zᴴ * Z) *ᵥ x) = star (Z *ᵥ x) ⬝ᵥ (Z *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  unfold Cells.qf
  rw [h, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, ← starRingEnd_apply, Complex.conj_mul']
  norm_cast

private lemma norm_add_sq_real_mul (a b : ℂ) (ω : ℝ) :
    ‖a + (ω : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ω * (star b * a).re + ω ^ 2 * ‖b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-! ### The matrix `E` of the rows of a mode -/

private lemma atRows_conjTranspose {nu τ : ℕ} (t : Fin τ → Fin nu) : (atRows t)ᴴ = (atRows t)ᵀ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, atRows, Matrix.of_apply]
  split_ifs <;> simp

private lemma atRows_transpose_mulVec {nu τ : ℕ} (t : Fin τ → Fin nu) (v : Fin nu → ℂ) :
    (atRows t)ᵀ *ᵥ v = fun a => v (t a) := by
  funext a
  simp [Matrix.mulVec, dotProduct, atRows]

private lemma atRows_dot {nu τ : ℕ} (t : Fin τ → Fin nu) (u : Fin nu → ℂ) (v : Fin τ → ℂ) :
    star u ⬝ᵥ (atRows t *ᵥ v) = star (fun a => u (t a)) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec]
  refine congrArg (· ⬝ᵥ v) (funext fun a => ?_)
  simp [Matrix.vecMul, dotProduct, atRows]

/-- `E_a X E_bᵀ` at the places of the two lists, and 0 elsewhere. -/
private lemma placed_in {m n p q : ℕ} {a : Fin p → Fin m} {b : Fin q → Fin n} (ha : Function.Injective a)
    (hb : Function.Injective b) (X : Matrix (Fin p) (Fin q) ℂ) (i : Fin p) (j : Fin q) :
    (atRows a * X * (atRows b)ᵀ) (a i) (b j) = X i j := by
  simp [Matrix.mul_apply, atRows, ha.eq_iff, hb.eq_iff]

private lemma placed_out {m n p q : ℕ} (a : Fin p → Fin m) (b : Fin q → Fin n) (X : Matrix (Fin p) (Fin q) ℂ)
    (i : Fin m) (j : Fin n) (h : i ∉ Set.range a ∨ j ∉ Set.range b) : (atRows a * X * (atRows b)ᵀ) i j = 0 := by
  rcases h with h | h
  · have : ∀ k, i ≠ a k := fun k e => h ⟨k, e.symm⟩
    simp [Matrix.mul_apply, atRows, this]
  · have : ∀ k, j ≠ b k := fun k e => h ⟨k, e.symm⟩
    simp [Matrix.mul_apply, atRows, this]

/-- `scatter` of `Common` is the matrix put at the places `a`, `b`. -/
private lemma scatter_atRows {m n p q : ℕ} (a : Fin p → Fin m) (b : Fin q → Fin n)
    (X : Matrix (Fin p) (Fin q) ℂ) : Cells.scatter a b X = atRows a * X * (atRows b)ᵀ := by
  have e1 : (Cells.sel a)ᴴ = atRows a := by
    ext i j
    simp [Cells.sel, atRows, Matrix.one_apply, eq_comm, apply_ite (star : ℂ → ℂ)]
  have e2 : Cells.sel b = (atRows b)ᵀ := by
    ext i j
    simp [Cells.sel, atRows, Matrix.one_apply, eq_comm]
  unfold Cells.scatter
  rw [e1, e2]

/-- One call of `accumulate` on enclosures of whole matrices. -/
private lemma acc_full (M : ArithModel) (keepLow : Bool) {m n p q : ℕ} {T : BallMat .complex m n}
    {a : Fin p → Fin m} {b : Fin q → Fin n} {X : BallMat .complex p q} {f : ℚ} {out : BallMat .complex m n × Bool}
    (h : out ∈ BallBackend.accumulate M keepLow (k := .complex) T a b X f) (no : out.2 = false)
    (ha : Function.Injective a) (hb : Function.Injective b) {T0 : Matrix (Fin m) (Fin n) ℂ}
    {X0 : Matrix (Fin p) (Fin q) ℂ} (hT : EnclosesMat (k := .complex) T T0) (hX : EnclosesMat (k := .complex) X X0) :
    EnclosesMat (k := .complex) out.1 (T0 + (f : ℂ) • (atRows a * X0 * (atRows b)ᵀ)) := by
  rw [← scatter_atRows]
  exact (BallBackend.accumulate.contract M keepLow T a b X f h no ha hb).2 T0 X0 hT hX

/-! ### The panel loop of lines 369-371 -/

private lemma panels_lower (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) (keepLow : Bool)
    {N r q : ℕ} {Z : BallMat .complex r q} {ii : Fin q → Fin N} (mono : StrictMono ii)
    {c : ℚ} {F F' : BallMat .complex N N}
    (out : (F', false) ∈ FrequencyForm.__init__.panels M ar dispatch smw keepLow Z ii c F)
    {Z0 : Matrix (Fin r) (Fin q) ℂ} (hZ : EnclosesMat (k := .complex) Z Z0)
    {T0 : Matrix (Fin N) (Fin N) ℂ} (hF : ∀ i j, j ≤ i → (F i j).Encloses (T0 i j)) :
    ∀ i j, j ≤ i → (F' i j).Encloses ((T0 + (c : ℂ) • (atRows ii * (Z0ᴴ * Z0) * (atRows ii)ᵀ)) i j) := by
  intro i j hji
  have inj := mono.injective
  have value : (T0 + (c : ℂ) • (atRows ii * (Z0ᴴ * Z0) * (atRows ii)ᵀ)) i j =
      T0 i j + (c : ℂ) * (atRows ii * (Z0ᴴ * Z0) * (atRows ii)ᵀ) i j := by
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [value]
  -- the places of a panel
  have inj_col : ∀ k : ℕ, Function.Injective (fun a : Fin (q - k * 4096) =>
      ii ⟨k * 4096 + a.val, by have := a.isLt; omega⟩) := by
    intro k x y e
    have := congrArg Fin.val (inj e)
    exact Fin.ext (by simpa using this)
  have inj_first : ∀ k : ℕ, Function.Injective (fun a : Fin (min 4096 (q - k * 4096)) =>
      ii ⟨k * 4096 + (Fin.castLE (min_le_right 4096 (q - k * 4096)) a).val, by
        have h1 := a.isLt
        have h2 := min_le_right 4096 (q - k * 4096)
        simp only [Fin.val_castLE]; omega⟩) := by
    intro k x y e
    have := congrArg Fin.val (inj e)
    exact Fin.ext (by simpa using this)
  by_cases hr : i ∈ Set.range ii ∧ j ∈ Set.range ii
  swap
  · have z : (atRows ii * (Z0ᴴ * Z0) * (atRows ii)ᵀ) i j = 0 :=
      placed_out _ _ _ _ _ (not_and_or.1 hr)
    rw [z, mul_zero, add_zero]
    have key := Prog.foldlM_inv (σ := BallMat .complex N N × Bool) (α := ℕ)
      (I := fun _ s => s.2 = false → s.1 i j = F i j)
      (List.range ((q + 4095) / 4096)) (F, false) (F', false) (fun l₁ k l₂ t t' split inv step nofault => ?_)
      (fun _ => rfl) out
    · rw [show F' i j = F i j from key rfl]
      exact hF i j hji
    · simp only [Prog.mem_bind, Prog.mem_pure] at step
      obtain ⟨⟨P, p⟩, -, ⟨U, u'⟩, hU, rfl⟩ := step
      simp only [Bool.or_eq_false_iff] at nofault
      obtain ⟨⟨n0, -⟩, n2⟩ := nofault
      have same := (BallBackend.accumulate.contract_place M keepLow _ _ _ _ _ hU n2 (inj_col k) (inj_first k)).1 i j (by
        rcases not_and_or.1 hr with h | h
        · exact Or.inl fun ⟨x, e⟩ => h ⟨_, e⟩
        · exact Or.inr fun ⟨x, e⟩ => h ⟨_, e⟩)
      exact same.trans (inv n0)
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hr
  have ba : b ≤ a := mono.le_iff_le.1 hji
  rw [placed_in inj inj]
  set k0 := b.val / 4096 with hk0
  have k1 : k0 * 4096 ≤ b.val := Nat.div_mul_le_self _ _
  have k2 : b.val < k0 * 4096 + 4096 := Nat.lt_div_mul_add (by norm_num)
  have mem : k0 < (q + 4095) / 4096 := by
    have := b.isLt
    omega
  have key := Prog.foldlM_inv (σ := BallMat .complex N N × Bool) (α := ℕ)
    (I := fun l s => s.2 = false → (k0 ∉ l → s.1 (ii a) (ii b) = F (ii a) (ii b)) ∧
      (k0 ∈ l → (s.1 (ii a) (ii b)).Encloses (T0 (ii a) (ii b) + (c : ℂ) * (Z0ᴴ * Z0) a b)))
    (List.range ((q + 4095) / 4096)) (F, false) (F', false) (fun l₁ k l₂ t t' split inv step nofault => ?_)
    (fun _ => ⟨fun _ => rfl, fun h => by cases h⟩) out
  · exact (key rfl).2 (List.mem_range.2 mem)
  · simp only [Prog.mem_bind, Prog.mem_pure] at step
    obtain ⟨⟨P, p⟩, hP, ⟨U, u'⟩, hU, rfl⟩ := step
    simp only [Bool.or_eq_false_iff] at nofault
    obtain ⟨⟨n0, n1⟩, n2⟩ := nofault
    obtain ⟨a0, a1⟩ := inv n0
    have nd : (l₁ ++ k :: l₂).Nodup := split ▸ List.nodup_range
    have knew : k ∉ l₁ := fun h => (List.nodup_append.1 nd).2.2 k h k List.mem_cons_self rfl
    have U_spec := BallBackend.accumulate.contract_place M keepLow _ _ _ _ _ hU n2 (inj_col k) (inj_first k)
    dsimp only
    by_cases hk : k = k0
    · subst hk
      have c1 : b.val - k0 * 4096 < min 4096 (q - k0 * 4096) := by have := b.isLt; omega
      have c2 : a.val - k0 * 4096 < q - k0 * 4096 := by
        have := a.isLt
        have : b.val ≤ a.val := ba
        omega
      have ea : (⟨k0 * 4096 + (a.val - k0 * 4096), by have := a.isLt; omega⟩ : Fin q) = a :=
        Fin.ext (by have : b.val ≤ a.val := ba; dsimp only; omega)
      have eb : (⟨k0 * 4096 + (b.val - k0 * 4096), by have := b.isLt; omega⟩ : Fin q) = b :=
        Fin.ext (by dsimp only; omega)
      have X := fun eX eY => (BallBackend.hm.contract M ar fits dispatch smw _ _ hP n1 (Matrix.of fun x y => Z0 x ⟨k0 * 4096 + y.val, by have := y.isLt; omega⟩)
        (Matrix.of fun x y => Z0 x ⟨k0 * 4096 + y.val, by
          have h1 := y.isLt
          have h2 := min_le_right 4096 (q - k0 * 4096)
          omega⟩) eX eY).1
      replace X := X (fun x y => hZ _ _) (fun x y => hZ _ _)
      have x := X ⟨a.val - k0 * 4096, c2⟩ ⟨b.val - k0 * 4096, c1⟩
      have v : ((Matrix.of fun x (y : Fin (q - k0 * 4096)) => Z0 x ⟨k0 * 4096 + y.val, by
            have := y.isLt; omega⟩)ᴴ * (Matrix.of fun x (y : Fin (min 4096 (q - k0 * 4096))) =>
            Z0 x ⟨k0 * 4096 + y.val, by
              have h1 := y.isLt
              have h2 := min_le_right 4096 (q - k0 * 4096)
              omega⟩)) ⟨a.val - k0 * 4096, c2⟩ ⟨b.val - k0 * 4096, c1⟩ = (Z0ᴴ * Z0) a b := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, ea, eb]
      rw [v] at x
      have add := (U_spec.2.2.1 ⟨a.val - k0 * 4096, c2⟩ ⟨b.val - k0 * 4096, c1⟩ _ x).1
      simp only [Fin.val_castLE, Fin.castLE_mk, ea, eb] at add
      refine ⟨fun h => absurd (List.mem_append_right _ List.mem_cons_self) h, fun _ => ?_⟩
      have start : (t.1 (ii a) (ii b)).Encloses (T0 (ii a) (ii b)) := by
        rw [a0 knew]
        exact hF _ _ hji
      exact add _ start
    · have out_of : ii b ∉ Set.range (fun y : Fin (min 4096 (q - k * 4096)) =>
          ii ⟨k * 4096 + (Fin.castLE (min_le_right 4096 (q - k * 4096)) y).val, by
            have h1 := y.isLt
            have h2 := min_le_right 4096 (q - k * 4096)
            simp only [Fin.val_castLE]; omega⟩) := by
        rintro ⟨y, hy⟩
        have e : k * 4096 + y.val = b.val := congrArg Fin.val (inj hy)
        have h1 : y.val < 4096 := lt_of_lt_of_le y.isLt (min_le_left _ _)
        have lo : k * 4096 ≤ b.val := by
          rw [← e]
          exact Nat.le_add_right _ _
        have hi : b.val < (k + 1) * 4096 := by
          rw [← e, Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add_left h1 _
        exact hk (Nat.div_eq_of_lt_le lo hi).symm
      have same : U (ii a) (ii b) = t.1 (ii a) (ii b) := U_spec.1 (ii a) (ii b) (Or.inr out_of)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact same.trans (a0 fun m => h (List.mem_append_left _ m))
      · rcases List.mem_append.1 h with h | h
        · rw [same]; exact a1 h
        · exact absurd (List.mem_singleton.1 h).symm hk

/-! ### One mode -/

/-- The three terms of one mode. -/
private noncomputable def term_F {N b : ℕ} (G : Matrix (Fin b) (Fin N) ℂ) (L : Matrix (Fin b) (Fin b) ℂ) (f : ℝ) :
    Matrix (Fin N) (Fin N) ℂ := (f : ℂ) • ((L * G)ᴴ * (L * G))

private noncomputable def term_C1 {N nu b τ κ : ℕ} (t : Fin τ → Fin nu) (x : Fin κ → Fin N)
    (G : Matrix (Fin b) (Fin N) ℂ) (V1 : Matrix (Fin τ) (Fin b) ℂ) (V2 : Matrix (Fin τ) (Fin κ) ℂ)
    (L : Matrix (Fin b) (Fin b) ℂ) (f : ℝ) : Matrix (Fin nu) (Fin N) ℂ :=
  atRows t * (V2 * (atRows x)ᵀ - (f : ℂ) • ((L * V1ᴴ)ᴴ * (L * G)))

private noncomputable def term_C2 {nu b τ : ℕ} (t : Fin τ → Fin nu) (V1 : Matrix (Fin τ) (Fin b) ℂ)
    (L : Matrix (Fin b) (Fin b) ℂ) (f : ℝ) : Matrix (Fin nu) (Fin nu) ℂ :=
  atRows t * ((f : ℂ) • ((L * V1ᴴ)ᴴ * (L * V1ᴴ))) * (atRows t)ᵀ

/-- What `inverse_factor` gives for one mode: `H` is positive definite and `-f |L g|² ≤ y* H y + 2 Re y* g`. -/
private def Good {b : ℕ} (H L : Matrix (Fin b) (Fin b) ℂ) (f : ℝ) : Prop :=
  H.PosDef ∧ 1 ≤ f ∧ ∀ y g : Fin b → ℂ, -(f * ∑ i, ‖(L *ᵥ g) i‖ ^ 2) ≤ Cells.qf H y + 2 * (star y ⬝ᵥ g).re

private lemma mode_spec (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits ar) (dispatch : Bool) (smw : ℕ) (keepLow : Bool) {N nu : ℕ}
    (m : FrequencyForm.Mode N nu) (order : m.b ≤ 2 ^ 20)
    (mono : StrictMono m.ii) (it : Function.Injective m.t) (ix : Function.Injective m.x)
    {H : Matrix (Fin m.b) (Fin m.b) ℂ} {G : Matrix (Fin m.b) (Fin N) ℂ} {V1 : Matrix (Fin m.τ) (Fin m.b) ℂ}
    {V2 : Matrix (Fin m.τ) (Fin m.κ) ℂ} (hH : H.IsHermitian) (eH : ∀ i j, j ≤ i → (m.H i j).Encloses (H i j))
    (eG : EnclosesMat (k := .complex) m.G G) (zero : ∀ i j, j ∉ Set.range m.ii → G i j = 0)
    (eY1 : EnclosesMat (k := .complex) m.Y1 V1) (eY2 : EnclosesMat (k := .complex) m.Y2 V2)
    {s s' : FrequencyForm.State N nu} (step : s' ∈ FrequencyForm.__init__.mode M ar dispatch smw keepLow m s) (no : s'.fault = false) :
    s.fault = false ∧ ∃ (L : Matrix (Fin m.b) (Fin m.b) ℂ) (f : ℝ), Good H L f ∧
      ∀ (TF : Matrix (Fin N) (Fin N) ℂ) (T1 : Matrix (Fin nu) (Fin N) ℂ) (T2 : Matrix (Fin nu) (Fin nu) ℂ),
        (∀ i j, j ≤ i → (s.F i j).Encloses (TF i j)) → EnclosesMat (k := .complex) s.C1 T1 →
        EnclosesMat (k := .complex) s.C2 T2 →
        (∀ i j, j ≤ i → (s'.F i j).Encloses ((TF - term_F G L f) i j)) ∧
        EnclosesMat (k := .complex) s'.C1 (T1 + term_C1 m.t m.x G V1 V2 L f) ∧
        EnclosesMat (k := .complex) s'.C2 (T2 + term_C2 m.t V1 L f) := by
  unfold FrequencyForm.__init__.mode at step
  simp only [Prog.mem_bind, Prog.mem_pure] at step
  obtain ⟨⟨L, eps, f0⟩, hL, ⟨Z0, k0⟩, hZ0, ⟨Z1, k1⟩, hZ1, ⟨F, k2⟩, hF, ⟨P10, k3⟩, h10, ⟨C1a, k4⟩, hC1a,
    ⟨C1b, k5⟩, hC1b, ⟨P11, k6⟩, h11, ⟨C2, k7⟩, hC2, rfl⟩ := step
  simp only [Bool.or_eq_false_iff] at no
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨n, n0⟩, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩ := no
  refine ⟨n, ?_⟩
  obtain ⟨c1, c2, c3⟩ := inverse_factor.contract (nb := 1) M ar fits dispatch smw
    (stacked := false) (short_product_batch := mm_each M ar dispatch smw)
    (fun h => by cases h) (H := fun _ => hermLower m.H) (X := fun _ => H)
    (fun _ => hermLower_encloses hH eH) (fun _ => hH) order hL n0
  have lt1 : (eps 0).lt float64One := by
    obtain ⟨f, l⟩ := c2 rfl 0
    cases e : eps 0 with
    | finite x hx =>
      rw [e] at l
      exact show x < 1 from lt_trans l (by norm_num)
    | _ => rw [e] at f; exact f.elim
  obtain ⟨-, ⟨-, e0, e1⟩, -, pd, bound⟩ := c3 0 lt1
  set e := (eps 0).val with he
  set Lx := exactMat (L 0) with hLx
  set f : ℝ := 1 / (1 - e) with hf
  have f1 : 1 ≤ f := by
    rw [hf, le_div_iff₀ (by linarith)]
    linarith
  set fq : ℚ := 1 / (1 - ratOf (eps 0)) with hfq
  have fc : (fq : ℂ) = (f : ℂ) := by
    have : (fq : ℝ) = f := by
      rw [hfq, hf, he]
      push_cast [ratOf_val]
      rfl
    rw [← Complex.ofReal_ratCast, this]
  refine ⟨Lx, f, ⟨pd, f1, fun y g => ?_⟩, fun TF T1 T2 sF s1 s2 => ?_⟩
  · have q := (Common.quadratic_completion m.b H (-g) pd).1 y
    have b := (bound (-g)).2
    have s1 : (star y ⬝ᵥ (-g)).re = -(star y ⬝ᵥ g).re := by simp
    have s2 : (∑ i, ‖(Lx *ᵥ (-g)) i‖ ^ 2) = ∑ i, ‖(Lx *ᵥ g) i‖ ^ 2 := by
      simp [Matrix.mulVec_neg]
    rw [s1] at q
    rw [s2] at b
    have d : (∑ i, ‖(Lx *ᵥ g) i‖ ^ 2) / (1 - e) = f * ∑ i, ‖(Lx *ᵥ g) i‖ ^ 2 := by
      rw [hf]; ring
    rw [d] at b
    unfold Cells.qf
    linarith
  · have LE : EnclosesMat (k := .complex) (L 0) Lx := fun i j => (c1 0 i j).2
    set Gc : Matrix (Fin m.b) (Fin m.q) ℂ := G.submatrix id m.ii with hGc
    have eZ0 : EnclosesMat (k := .complex) Z0 (Lx * Gc) :=
      (BallBackend.mm.contract M ar fits dispatch smw _ _ hZ0 n1 Lx Gc LE fun i a => eG _ _).1
    have eZ1 : EnclosesMat (k := .complex) Z1 (Lx * V1ᴴ) :=
      (BallBackend.mm.contract M ar fits dispatch smw _ _ hZ1 n2 Lx V1ᴴ LE
        ((BallBackend.adjoint.contract (k := .complex) _).1 _ eY1)).1
    have back : Gc * (atRows m.ii)ᵀ = G := by
      ext i j
      by_cases hj : j ∈ Set.range m.ii
      · obtain ⟨a, rfl⟩ := hj
        simp [Matrix.mul_apply, hGc, atRows, mono.injective.eq_iff]
      · have : ∀ k, j ≠ m.ii k := fun k e => hj ⟨k, e.symm⟩
        rw [zero i j hj]
        simp [Matrix.mul_apply, atRows, this]
    have backH : atRows m.ii * Gcᴴ = Gᴴ := by
      have h := congrArg Matrix.conjTranspose back
      rwa [Matrix.conjTranspose_mul, ← atRows_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
    have whole : atRows m.ii * ((Lx * Gc)ᴴ * (Lx * Gc)) * (atRows m.ii)ᵀ = (Lx * G)ᴴ * (Lx * G) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc atRows m.ii * (Gcᴴ * Lxᴴ * (Lx * Gc)) * (atRows m.ii)ᵀ
          = (atRows m.ii * Gcᴴ) * Lxᴴ * Lx * (Gc * (atRows m.ii)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = Gᴴ * Lxᴴ * (Lx * G) := by rw [backH, back]; simp only [Matrix.mul_assoc]
    refine ⟨?_, ?_, ?_⟩
    · subst n3
      have h := panels_lower M ar fits dispatch smw keepLow mono hF eZ0 sF
      have eq : TF + ((-fq : ℚ) : ℂ) • (atRows m.ii * ((Lx * Gc)ᴴ * (Lx * Gc)) * (atRows m.ii)ᵀ) =
          TF - term_F G Lx f := by
        rw [whole]
        unfold term_F
        rw [Rat.cast_neg, fc, neg_smul, ← sub_eq_add_neg]
      rw [eq] at h
      exact h
    · have e10 := (BallBackend.hm.contract M ar fits dispatch smw _ _ h10 n4 _ _ eZ1 eZ0).1
      have a := acc_full M keepLow hC1a n5 it mono.injective s1 e10
      have b := acc_full M keepLow hC1b n6 it ix a eY2
      have eq : T1 + ((-fq : ℚ) : ℂ) • (atRows m.t * ((Lx * V1ᴴ)ᴴ * (Lx * Gc)) * (atRows m.ii)ᵀ) +
          ((1 : ℚ) : ℂ) • (atRows m.t * V2 * (atRows m.x)ᵀ) = T1 + term_C1 m.t m.x G V1 V2 Lx f := by
        have w : atRows m.t * ((Lx * V1ᴴ)ᴴ * (Lx * Gc)) * (atRows m.ii)ᵀ =
            atRows m.t * ((Lx * V1ᴴ)ᴴ * (Lx * G)) := by
          simp only [Matrix.mul_assoc]
          rw [back]
        rw [w]
        unfold term_C1
        rw [Rat.cast_neg, Rat.cast_one, fc, one_smul, neg_smul, Matrix.mul_sub, Matrix.mul_smul,
          ← Matrix.mul_assoc (atRows m.t) V2]
        abel
      rw [eq] at b
      exact b
    · have e11 := (BallBackend.hm.contract M ar fits dispatch smw _ _ h11 n7 _ _ eZ1 eZ1).1
      have a := acc_full M keepLow hC2 n8 it it s2 e11
      have eq : T2 + (fq : ℂ) • (atRows m.t * ((Lx * V1ᴴ)ᴴ * (Lx * V1ᴴ)) * (atRows m.t)ᵀ) =
          T2 + term_C2 m.t V1 Lx f := by
        unfold term_C2
        rw [fc, Matrix.mul_smul, Matrix.smul_mul]
      rw [eq] at a
      exact a

/-! ### The function -/

theorem FrequencyForm.__init__.contract : FrequencyForm.__init__.Contract := by
  intro M Lb hO clampNaN hL6 frexpExp hFrexp hL11 ar fits dispatch smw keepLow n nu nm size m mo F F0 H G V1 V2 order mono it ix hmo F0h eF Hh eH
    eG zero eY1 eY2 s out fault
  -- the loop
  have inv : ∀ (l : List (Fin nm)) (start s : FrequencyForm.State (n + nu) nu)
      (TF : Matrix (Fin (n + nu)) (Fin (n + nu)) ℂ) (T1 : Matrix (Fin nu) (Fin (n + nu)) ℂ)
      (T2 : Matrix (Fin nu) (Fin nu) ℂ), l.Nodup →
      s ∈ l.foldlM (fun s p => FrequencyForm.__init__.mode M ar dispatch smw keepLow (m p) s) start → s.fault = false →
      (∀ i j, j ≤ i → (start.F i j).Encloses (TF i j)) → EnclosesMat (k := .complex) start.C1 T1 →
      EnclosesMat (k := .complex) start.C2 T2 →
      start.fault = false ∧ ∃ (L : ∀ p, Matrix (Fin (m p).b) (Fin (m p).b) ℂ) (f : Fin nm → ℝ),
        (∀ p ∈ l, Good (H p) (L p) (f p)) ∧
        (∀ i j, j ≤ i → (s.F i j).Encloses ((TF - (l.map fun p => term_F (G p) (L p) (f p)).sum) i j)) ∧
        EnclosesMat (k := .complex) s.C1
          (T1 + (l.map fun p => term_C1 (m p).t (m p).x (G p) (V1 p) (V2 p) (L p) (f p)).sum) ∧
        EnclosesMat (k := .complex) s.C2 (T2 + (l.map fun p => term_C2 (m p).t (V1 p) (L p) (f p)).sum) := by
    intro l
    induction l with
    | nil =>
      intro start s TF T1 T2 _ hs no sF s1 s2
      have e : s = start := hs
      subst e
      exact ⟨no, fun p => 0, fun _ => 1, fun p hp => (List.not_mem_nil hp).elim, by simpa using sF, by simpa using s1,
        by simpa using s2⟩
    | cons p l ih =>
      intro start s TF T1 T2 nd hs no sF s1 s2
      obtain ⟨pl, nd'⟩ := List.nodup_cons.1 nd
      rw [List.foldlM_cons] at hs
      simp only [Prog.mem_bind] at hs
      obtain ⟨mid, hmid, rest⟩ := hs
      -- the mode `p` first: its mark is off since that of the rest is
      have midfault : mid.fault = false := by
        have key : ∀ (l : List (Fin nm)) (a b : FrequencyForm.State (n + nu) nu),
            b ∈ l.foldlM (fun s p => FrequencyForm.__init__.mode M ar dispatch smw keepLow (m p) s) a → b.fault = false →
            a.fault = false := by
          intro l
          induction l with
          | nil => intro a b h no; have e : b = a := h; exact e ▸ no
          | cons p l ih =>
            intro a b h no
            rw [List.foldlM_cons] at h
            simp only [Prog.mem_bind] at h
            obtain ⟨c, hc, h⟩ := h
            have cf := ih c b h no
            exact (mode_spec M ar fits dispatch smw keepLow (m p) (order p) (mono p) (it p) (ix p) (Hh p) (eH p) (eG p) (zero p) (eY1 p)
              (eY2 p) hc cf).1
        exact key l mid s rest no
      obtain ⟨startf, Lp, fp, good, next⟩ := mode_spec M ar fits dispatch smw keepLow (m p) (order p) (mono p) (it p) (ix p) (Hh p) (eH p) (eG p)
        (zero p) (eY1 p) (eY2 p) hmid midfault
      obtain ⟨mF, m1, m2⟩ := next TF T1 T2 sF s1 s2
      obtain ⟨-, L, f, goods, rF, r1, r2⟩ := ih mid s _ _ _ nd' rest no mF m1 m2
      refine ⟨startf, Function.update L p Lp, Function.update f p fp, fun q hq => ?_, ?_⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · simpa using good
        · have ne : q ≠ p := fun e => pl (e ▸ hq)
          rw [Function.update_of_ne ne, Function.update_of_ne ne]
          exact goods q hq
      · have same : ∀ {α : Type} (g : ∀ q, Matrix (Fin (m q).b) (Fin (m q).b) ℂ → ℝ → α),
            (l.map fun q => g q (Function.update L p Lp q) (Function.update f p fp q)) =
              l.map fun q => g q (L q) (f q) := by
          intro α g
          refine List.map_congr_left fun q hq => ?_
          have ne : q ≠ p := fun e => pl (e ▸ hq)
          rw [Function.update_of_ne ne, Function.update_of_ne ne]
        simp only [List.map_cons, List.sum_cons, Function.update_self]
        rw [same fun q L f => term_F (G q) L f, same fun q L f => term_C1 (m q).t (m q).x (G q) (V1 q) (V2 q) L f,
          same fun q L f => term_C2 (m q).t (V1 q) L f, ← sub_sub, ← add_assoc, ← add_assoc]
        exact ⟨rF, r1, r2⟩
  have zeros : ∀ {a b : ℕ}, EnclosesMat (k := .complex)
      (fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero) : BallMat .complex a b) 0 := by
    intro a b i j
    have h := BallOf.point_encloses (k := .complex) (float64Zero, float64Zero)
    have v : NumOf.val (k := .complex) (float64Zero, float64Zero) = (0 : Matrix (Fin a) (Fin b) ℂ) i j := by
      apply Complex.ext <;> simp [NumOf.val, ComplexF.val, float64Zero, Float64Val.val]
    rw [v] at h
    exact h
  obtain ⟨-, L, f, good, sF, s1, s2⟩ := inv (List.finRange nm) _ s F0 0 0 (List.nodup_finRange _) out fault eF
    zeros zeros
  have good' : ∀ p, Good (H p) (L p) (f p) := fun p => good p (List.mem_finRange p)
  have lsum : ∀ {α : Type} [AddCommMonoid α] (g : Fin nm → α), ((List.finRange nm).map g).sum = ∑ p, g p := by
    intro α _ g
    rw [Fin.sum_univ_def]
  have eFz : F0 - ((List.finRange nm).map fun p => term_F (G p) (L p) (f p)).sum = Fz F0 G L f := by
    rw [lsum]; rfl
  have eC1 : (0 : Matrix (Fin nu) (Fin (n + nu)) ℂ) +
      ((List.finRange nm).map fun p => term_C1 (m p).t (m p).x (G p) (V1 p) (V2 p) (L p) (f p)).sum =
      C1x m G V1 V2 L f := by
    rw [lsum, zero_add]; rfl
  have eC2 : (0 : Matrix (Fin nu) (Fin nu) ℂ) +
      ((List.finRange nm).map fun p => term_C2 (m p).t (V1 p) (L p) (f p)).sum = C2x m V1 L f := by
    rw [lsum, zero_add]; rfl
  rw [eFz] at sF
  rw [eC1] at s1
  rw [eC2] at s2
  have Fzh : (Fz F0 G L f).IsHermitian := by
    refine F0h.sub ?_
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_smul, (Matrix.isHermitian_conjTranspose_mul_self _).eq]
    exact congrArg (· • _) (Complex.conj_ofReal _)
  refine ⟨fun p => (good' p).1, L, f, fun p => (good' p).2.1, ?_, sF, s1, s2, fun i j ne => ?_,
    fun P hP => ?_⟩
  · -- the inequality
    intro ω w y
    set u' : Fin nu → ℂ := fun i => w (Fin.natAdd n i) with hu
    set Ou : Fin nu → ℂ := fun i => (ω (mo i) : ℂ) * w (Fin.natAdd n i) with hOu
    have diag : ∀ v : Fin nu → ℂ, star u' ⬝ᵥ (Matrix.diagonal (fun i => (ω (mo i) : ℂ)) *ᵥ v) = star Ou ⬝ᵥ v := by
      intro v
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hu, hOu, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    have rows : ∀ p, (fun a => Ou ((m p).t a)) = (ω p : ℂ) • fun a => u' ((m p).t a) := by
      intro p
      funext a
      simp only [hOu, hu, hmo p a, Pi.smul_apply, smul_eq_mul]
    have F1 : Cells.qf (Fz F0 G L f) w = Cells.qf F0 w - ∑ p, f p * ∑ i, ‖((L p * G p) *ᵥ w) i‖ ^ 2 := by
      unfold Fz
      rw [iq_sub, iq_sum]
      exact congrArg _ (Finset.sum_congr rfl fun p _ => by rw [iq_smul, iq_gram])
    have F2 : (star Ou ⬝ᵥ (C1x m G V1 V2 L f *ᵥ w)).re = ∑ p, ω p *
        ((star (fun a => u' ((m p).t a)) ⬝ᵥ (V2 p *ᵥ fun a => w ((m p).x a))).re -
          f p * (star ((L p * (V1 p)ᴴ) *ᵥ fun a => u' ((m p).t a)) ⬝ᵥ ((L p * G p) *ᵥ w)).re) := by
      unfold C1x
      rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have pull : star (fun a => u' ((m p).t a)) ⬝ᵥ (((L p * (V1 p)ᴴ)ᴴ * (L p * G p)) *ᵥ w) =
          star ((L p * (V1 p)ᴴ) *ᵥ fun a => u' ((m p).t a)) ⬝ᵥ ((L p * G p) *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
      rw [← Matrix.mulVec_mulVec, atRows_dot, rows p, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        atRows_transpose_mulVec, Matrix.smul_mulVec, star_smul, smul_dotProduct, dotProduct_sub, dotProduct_smul,
        pull]
      simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.sub_re]
    have F3 : Cells.qf (C2x m V1 L f) Ou = ∑ p, f p * ((ω p) ^ 2 *
        ∑ i, ‖((L p * (V1 p)ᴴ) *ᵥ fun a => u' ((m p).t a)) i‖ ^ 2) := by
      unfold C2x
      rw [iq_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← atRows_conjTranspose, iq_pull, atRows_conjTranspose, atRows_transpose_mulVec, rows p, iq_smul, iq_gram,
        Matrix.mulVec_smul]
      refine congrArg _ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [diag, F1, F2, F3]
    have per : ∀ p, -(f p * ∑ i, ‖((L p * G p) *ᵥ w) i‖ ^ 2) + 2 * (ω p *
          ((star (fun a => u' ((m p).t a)) ⬝ᵥ (V2 p *ᵥ fun a => w ((m p).x a))).re -
            f p * (star ((L p * (V1 p)ᴴ) *ᵥ fun a => u' ((m p).t a)) ⬝ᵥ ((L p * G p) *ᵥ w)).re))
        - f p * ((ω p) ^ 2 * ∑ i, ‖((L p * (V1 p)ᴴ) *ᵥ fun a => u' ((m p).t a)) i‖ ^ 2)
        ≤ Cells.qf (H p) (y p) + 2 * (star (y p) ⬝ᵥ (G p *ᵥ w)).re
          + 2 * ω p * (star (fun a => u' ((m p).t a)) ⬝ᵥ
              (V1 p *ᵥ y p + V2 p *ᵥ fun a => w ((m p).x a))).re := by
      intro p
      set up : Fin (m p).τ → ℂ := fun a => u' ((m p).t a) with hup
      set g : Fin (m p).b → ℂ := G p *ᵥ w + (ω p : ℂ) • ((V1 p)ᴴ *ᵥ up) with hg
      have h := (good' p).2.2 (y p) g
      have Lg : L p *ᵥ g = (L p * G p) *ᵥ w + (ω p : ℂ) • ((L p * (V1 p)ᴴ) *ᵥ up) := by
        rw [hg, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      set α := (L p * G p) *ᵥ w with hα
      set β := (L p * (V1 p)ᴴ) *ᵥ up with hβ
      have sq : ∑ i, ‖(L p *ᵥ g) i‖ ^ 2 = (∑ i, ‖α i‖ ^ 2) + 2 * ω p * (star β ⬝ᵥ α).re +
          (ω p) ^ 2 * ∑ i, ‖β i‖ ^ 2 := by
        rw [Lg, dotProduct, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply] using
            norm_add_sq_real_mul (α i) (β i) (ω p)
      have cross : (star (y p) ⬝ᵥ ((V1 p)ᴴ *ᵥ up)).re = (star up ⬝ᵥ (V1 p *ᵥ y p)).re := by
        have e : star up ⬝ᵥ (V1 p *ᵥ y p) = star (star (y p) ⬝ᵥ ((V1 p)ᴴ *ᵥ up)) := by
          rw [Matrix.star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
        rw [e, Complex.star_def, Complex.conj_re]
      have gy : (star (y p) ⬝ᵥ g).re = (star (y p) ⬝ᵥ (G p *ᵥ w)).re + ω p * (star up ⬝ᵥ (V1 p *ᵥ y p)).re := by
        rw [hg, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, cross]
      rw [sq, gy] at h
      rw [dotProduct_add, Complex.add_re]
      linear_combination h
    have total := Finset.sum_le_sum (s := Finset.univ) fun p _ => per p
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at total ⊢
    linarith
  · -- no entry between two modes
    unfold C2x
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun p _ => placed_out _ _ _ _ _ ?_
    by_cases hi : i ∈ Set.range (m p).t
    · refine Or.inr fun hj => ne ?_
      obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      rw [hmo, hmo]
    · exact Or.inl hi
  · -- the pieces of a coupled cell
    unfold FrequencyForm.__init__.coupled at hP
    simp only [Prog.mem_bind, Prog.mem_pure] at hP
    obtain ⟨weights, -, B, hB, rfl⟩ := hP
    have low : ∀ i j : Fin n, j ≤ i → (s.F (Fin.castAdd nu i) (Fin.castAdd nu j)).Encloses
        ((Fz F0 G L f).submatrix (Fin.castAdd nu) (Fin.castAdd nu) i j) := fun i j h =>
      sF _ _ (by rw [Fin.le_def]; simpa using h)
    have lowu : ∀ i j : Fin nu, j ≤ i → (s.F (Fin.natAdd n i) (Fin.natAdd n j)).Encloses
        ((Fz F0 G L f).submatrix (Fin.natAdd n) (Fin.natAdd n) i j) := fun i j h =>
      sF _ _ (by rw [Fin.le_def]; simpa using h)
    have eCu : EnclosesMat (k := .complex) (fun i j => s.C1 i (Fin.natAdd n j))
        ((C1x m G V1 V2 L f).submatrix id (Fin.natAdd n)) := fun _ _ => s1 _ _
    refine ⟨fun fin => ?_, fun i j => sF _ _ ?_, hermLower_encloses (Fzh.submatrix _) lowu, fun _ _ => s1 _ _, eCu,
      (BallBackend.adjoint.contract (k := .complex) _).1 _ eCu, s2⟩
    · have c := arith.front.form_below_ball.contract M Lb hO clampNaN hL6 frexpExp hFrexp hL11 (k := .complex)
        (n := n) (by omega) _ 0 weights B hB fin
      exact ⟨fun i => ⟨(c.1 i).1, (c.1 i).2.1⟩, (c.2.2 _ (Fzh.submatrix _) low).1⟩
    · rw [Fin.le_def]
      have := i.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      omega

/-- **Conclusion 2**, the part `C_2 >= 0`, for any factors with `f >= 0`. -/
theorem FrequencyForm.__init__.C2_posSemidef {N nu nm : ℕ} (m : Fin nm → FrequencyForm.Mode N nu)
    (V1 : ∀ p, Matrix (Fin (m p).τ) (Fin (m p).b) ℂ) (L : ∀ p, Matrix (Fin (m p).b) (Fin (m p).b) ℂ)
    (f : Fin nm → ℝ) (hf : ∀ p, 0 ≤ f p) : (C2x m V1 L f).PosSemidef := by
  unfold C2x
  refine Matrix.posSemidef_sum _ fun p _ => ?_
  rw [← atRows_conjTranspose]
  exact ((Matrix.posSemidef_conjTranspose_mul_self _).smul
    (Complex.zero_le_real.2 (hf p))).mul_mul_conjTranspose_same _

end cells.elimination

#print axioms cells.elimination.FrequencyForm.__init__.contract
#print axioms cells.elimination.FrequencyForm.__init__.C2_posSemidef
