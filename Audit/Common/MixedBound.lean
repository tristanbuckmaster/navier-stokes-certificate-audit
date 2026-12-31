import Audit.weights.functions

/-!
# `_mixed_bound` and the first ring

* `MixedBound.mixed_bound.contract`: `weights/functions.py`, `_mixed_bound` (lines 146-153): a finite result bounds
  `|d_t d_x P|` on the closed cell. It is the entry `(1,1)` of `_derivative_hulls` with another output (the modulus of
  the complex pair). `_derivative_hulls.contract` with order 2 cannot be used here: it asks for positive gaps of the
  second differences and degrees at least 2, which `_mixed_bound` does not have.
* `MixedBound.first_ring_zero`, `first_ring_deriv`: with a constant first row of coefficients `P_x(0, x) = 0`, and
  `P_x` has the derivative `P_tx` in `t`. These are `Px_zero`, `Px_deriv` of `decaying_enclosure.contract`. The step
  that puts them into that theorem is not here.
-/

open NSOrbit NSOrbit.KitFloat Common bounds.bernstein weights.functions

namespace MixedBound

/-! ## `_mixed_bound` -/

/-- One entry of an array of `differenced_coefficients`: stored double, exact, or the output of a difference. -/
def Entry (a : Extended) (e : Float64Val) (c : ℝ) : Prop :=
  NonNegOrInf e ∧ (e.IsFin → a.isFin = true ∧
    ((IsFloat64 a.val ∧ a.val = c) ∨
      ((a.val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ |a.val|) ∧ |a.val - c| ≤ (1 - 8000 * u) * e.val)))

private lemma Entry.near {a : Extended} {e : Float64Val} {c : ℝ} (h : Entry a e c) :
    e.IsFin → a.isFin = true ∧ |a.val - c| ≤ e.val := by
  intro he
  have e0 : 0 ≤ e.val := h.1.2 he
  obtain ⟨af, h'⟩ := h.2 he
  refine ⟨af, ?_⟩
  rcases h' with ⟨_, h1⟩ | ⟨_, h1⟩
  · rw [h1, sub_self, abs_zero]; exact e0
  · exact h1.trans (mul_le_of_le_one_left e0 (by linarith [u_nonneg]))

private lemma degF_facts (M : ArithModel) {n : ℕ} (hn : n ≤ 12) :
    (degF M n).IsFin ∧ (degF M n).val = (n : ℝ) := by
  have h12 : (n : ℝ) ≤ 12 := by exact_mod_cast hn
  have nu : IsFloat64Unbounded (n : ℝ) := by
    have e : (n : ℝ) = ((n : ℤ) : ℝ) := by simp
    rw [e]
    exact isFloat64Unbounded_int (by rw [Nat.abs_cast]; omega)
  have big : (12 : ℝ) ≤ omegaMax := by
    have h1 : (2 : ℝ) ^ (4 : ℤ) ≤ omegaMax := by
      unfold omegaMax
      have q : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (4 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) := by
        have a1 : (2 : ℝ) ^ (4 : ℤ) ≤ (2 : ℝ) ^ (971 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
        have a2 : (2 : ℝ) ^ (972 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
        have a3 : (2 : ℝ) ^ (972 : ℤ) = (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) := by
          rw [show (972 : ℤ) = 1 + 971 by norm_num, zpow_add₀ (two_ne_zero), zpow_one, two_mul]
        generalize (2 : ℝ) ^ (1024 : ℤ) = Z at a2 ⊢
        generalize (2 : ℝ) ^ (972 : ℤ) = Y at a2 a3
        generalize (2 : ℝ) ^ (971 : ℤ) = P at a1 a3 ⊢
        generalize (2 : ℝ) ^ (4 : ℤ) = Q at a1 ⊢
        linarith
      exact le_sub_iff_add_le'.2 q
    exact le_trans (by norm_num) h1
  have h := lit_val M (x := (n : ℝ)) (by rw [Nat.abs_cast]; exact le_trans h12 big)
  exact ⟨h.1, h.2.trans (rn_of_unbounded M nu)⟩

/-- One difference, from the contract of `differenced_coefficients`. -/
private lemma entry_step (M : ArithModel) {a0 a1 : Extended} {e0 e1 k0 k1 : Float64Val} {c0 c1 q0 q1 : ℝ} {d : ℕ}
    {run : differenced_coefficients.Run} (h0 : Entry a0 e0 c0) (h1 : Entry a1 e1 c1)
    (k0f : k0.IsFin) (k0v : k0.val = q0) (k1f : k1.IsFin) (k1v : k1.val = q1) (gap : q0 < q1) (gap2 : q1 - q0 ≤ 2)
    (d1 : 1 ≤ d) (d12 : d ≤ 12) (call : run ∈ differenced_coefficients M a0 a1 e0 e1 k0 k1 (degF M d))
    (quiet : (run.D.isFin = true →
        (run.first.val * (differenced_coefficients.factor M k0 k1 (degF M d)).val = 0 → run.D.val = 0) ∧
        (run.first.val * (differenced_coefficients.factor M k0 k1 (degF M d)).val ≠ 0 →
          (2 : ℝ) ^ (-1000 : ℤ) ≤ |run.D.val|)) ∧
      Monitor.small ((M.add_rn e1 e0).val * (differenced_coefficients.factor M k0 k1 (degF M d)).val)
        (M.mul_rn (M.add_rn e1 e0) (differenced_coefficients.factor M k0 k1 (degF M d))) = false ∧
      Monitor.small ((lit M ((2 : ℝ) ^ (-51 : ℤ))).val * run.absD.val)
        (M.mul_rn (lit M ((2 : ℝ) ^ (-51 : ℤ))) run.absD) = false) :
    Entry run.D run.E ((d : ℝ) * ((c1 - c0) / (q1 - q0))) := by
  have df := degF_facts M d12
  have h := differenced_coefficients.contract M a0 a1 e0 e1 k0 k1 (degF M d) c0 c1 h0.1 h1.1 h0.near h1.near
    k0f k1f (by rw [k0v, k1v]; exact gap) (by rw [k0v, k1v]; exact gap2) df.1
    (by rw [df.2]; exact_mod_cast d1) call quiet.1 quiet.2.1 quiet.2.2
  refine ⟨h.1, fun hE => ?_⟩
  obtain ⟨Df, _, _, small, bound⟩ := h.2 hE
  refine ⟨Df, Or.inr ⟨small, ?_⟩⟩
  rw [df.2, k0v, k1v, mul_div_assoc] at bound
  exact bound

/-- Lines 127-128 (and 152): the double `a'` and its bound `e'`. -/
private lemma entry_double (M : ArithModel) {a : Extended} {e re ab : Float64Val} {c : ℝ} (h : Entry a e c)
    (hre : re ∈ longToDouble M a) (hab : ab ∈ longAbsToDouble M a)
    (quiet : Monitor.small ((ULP M).val * ab.val) (M.mul_rn (ULP M) ab) = false) :
    NonNegOrInf (M.add_rn e (M.mul_rn (ULP M) ab)) ∧
      (re.IsFin → (M.add_rn e (M.mul_rn (ULP M) ab)).IsFin →
        |re.val - c| ≤ (M.add_rn e (M.mul_rn (ULP M) ab)).val) := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have U := lit_zpow M (e := -52) (by norm_num) (by norm_num)
  have U2 : (2 : ℝ) ^ (-52 : ℤ) = 2 * u := by unfold u; norm_num
  have Unn : NonNegOrInf (ULP M) := nonNegOrInf_lit M (zpow_nonneg zero_le_two _)
  have nn := nonNegOrInf_add_rn M h.1 (nonNegOrInf_mul_rn M Unn (longAbsToDouble_nonNeg M hab))
  refine ⟨nn, fun _ Ef => ?_⟩
  have parts := add_rn_isFin_args M Ef
  have ef := parts.1
  have Tf := parts.2
  have abf := (mul_rn_isFin_args M Tf).2
  obtain ⟨af, h'⟩ := h.2 ef
  have e0 : 0 ≤ e.val := h.1.2 ef
  have E0 := nn.2 Ef
  have reval : re = roundRNVal M.rn M.rn_mem a.val := hre.1 af
  have refin : re.IsFin := by
    have abval := hab.1 af
    rw [abval, roundRNVal_isFin_iff] at abf
    rw [reval, roundRNVal_isFin_iff]
    rcases le_total 0 a.val with h0 | h0
    · rwa [abs_of_nonneg h0] at abf
    · rw [abs_of_nonpos h0, rn_neg, abs_neg] at abf
      exact abf
  have rev' : re.val = M.rn a.val := by
    rw [reval] at refin ⊢
    exact roundRNVal_val M refin
  rcases h' with ⟨fl, hc⟩ | ⟨small, bound⟩
  · rw [rev', rn_of_isFloat64 M fl, hc, sub_self, abs_zero]; exact E0
  have abv : ab.val = M.rn |a.val| := by
    have abval := hab.1 af
    rw [abval] at abf ⊢
    exact roundRNVal_val M abf
  have n22 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have errd : |M.rn a.val - a.val| ≤ u * |a.val| := by
    rcases small with h0 | h0
    · rw [h0, rn_zero, sub_self, abs_zero, mul_zero]
    · exact rn_rel_err_of_ge M (le_trans n22 h0)
  have ablow : (1 - u) * |a.val| ≤ ab.val := by
    rw [abv]
    rcases small with h0 | h0
    · rw [h0, abs_zero, rn_zero, mul_zero]
    · exact rn_ge_of_normal M (le_trans n22 h0)
  have ab0 := (longAbsToDouble_nonNeg M hab).2 abf
  have Tq := quiet_mul M quiet Tf
  have Tlow : (1 - u) * (2 * u * ab.val) ≤ (M.mul_rn (ULP M) ab).val := by
    have k := (abs_le.1 Tq.1).1
    have Uv : (ULP M).val = 2 * u := U.2.trans U2
    rw [Uv, abs_of_nonneg (mul_nonneg (by linarith) ab0)] at k
    linarith
  set T := (M.mul_rn (ULP M) ab).val with hT
  have T0 : 0 ≤ T := le_trans (mul_nonneg one_sub_u_nonneg (mul_nonneg (by linarith) ab0)) Tlow
  have Elow : (1 - u) * (e.val + T) ≤ (M.add_rn e (M.mul_rn (ULP M) ab)).val :=
    one_sub_mul_le_add_rn M Ef (add_nonneg e0 T0)
  have T2 : (1 - 3 * u) * (2 * u * |a.val|) ≤ T := by
    have h1 : (1 - u) * (2 * u * ((1 - u) * |a.val|)) ≤ (1 - u) * (2 * u * ab.val) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ablow (by linarith)) one_sub_u_nonneg
    have h2 : 1 - 3 * u ≤ (1 - u) * (1 - u) := by nlinarith [mul_nonneg hu0 hu0]
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 * u * |a.val| from
      mul_nonneg (by linarith) (abs_nonneg _))
    have e3 : (1 - u) * (1 - u) * (2 * u * |a.val|) = (1 - u) * (2 * u * ((1 - u) * |a.val|)) := by ring
    linarith
  have tri : |re.val - c| ≤ |M.rn a.val - a.val| + |a.val - c| := by rw [rev']; exact abs_sub_le _ _ _
  have ua : 0 ≤ u * |a.val| := mul_nonneg hu0 (abs_nonneg _)
  have h4 : u * |a.val| ≤ (1 - u) * T := by
    have h5 := mul_le_mul_of_nonneg_left T2 one_sub_u_nonneg
    have h6 : 1 ≤ 2 * ((1 - u) * (1 - 3 * u)) := by nlinarith [mul_nonneg hu0 hu0]
    have h7 := mul_le_mul_of_nonneg_right h6 ua
    have e3 : 2 * ((1 - u) * (1 - 3 * u)) * (u * |a.val|) = (1 - u) * ((1 - 3 * u) * (2 * u * |a.val|)) := by ring
    linarith
  have h8 : (1 - 8000 * u) * e.val ≤ (1 - u) * e.val := mul_le_mul_of_nonneg_right (by linarith) e0
  have e4 : (1 - u) * (e.val + T) = (1 - u) * e.val + (1 - u) * T := by ring
  linarith

/-- All that one call of `_mixed_bound` makes: the differences in `t`, then in `x`, the two doubles of each entry and
the hull. -/
structure MixedRun {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) where
  dt : ℕ → ℕ → differenced_coefficients.Run
  dx : ℕ → ℕ → differenced_coefficients.Run
  re : ℕ → ℕ → Float64Val
  absA : ℕ → ℕ → Float64Val
  hull : bernstein_hull.Run (T.deriv 1) (X.deriv 1)

/-- The first argument of `bernstein_hull`. -/
def mixedA {nct ncx : ℕ} {T : Axis nct} {X : Axis ncx} (run : MixedRun T X) (r l : ℕ) : ComplexF :=
  (run.re r l, float64Zero)

/-- The second. -/
noncomputable def mixedE (M : ArithModel) {nct ncx : ℕ} {T : Axis nct} {X : Axis ncx} (run : MixedRun T X)
    (r l : ℕ) : Float64Val := M.add_rn (run.dx r l).E (M.mul_rn (ULP M) (run.absA r l))

/-- The steps of `_mixed_bound`, lines 149-152. -/
structure MixedIsRun (M : ArithModel) {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (FT FX : ℕ → Float64Val)
    (C : ℕ → ℕ → Float64Val) (rev : Bool) (run : MixedRun T X) : Prop where
  dt : ∀ r l, run.dt r l ∈ differenced_coefficients M ⟨(sided rev X.size C r l).val, true⟩
    ⟨(sided rev X.size C (r + 1) l).val, true⟩ float64Zero float64Zero (FT (r + 1)) (FT (r + T.d + 1))
    (degF M T.d)
  dx : ∀ r l, run.dx r l ∈ differenced_coefficients M (run.dt r l).D (run.dt r (l + 1)).D (run.dt r l).E
    (run.dt r (l + 1)).E (FX (l + 1)) (FX (l + X.d + 1)) (degF M X.d)
  re : ∀ r l, run.re r l ∈ longToDouble M (run.dx r l).D
  absA : ∀ r l, run.absA r l ∈ longAbsToDouble M (run.dx r l).D
  hull : run.hull ∈ bernstein_hull M (T.deriv 1) (X.deriv 1) (mixedA run) (mixedE M run)

/-- The conditions of one call of `differenced_coefficients` that the range monitor gives. -/
def DiffQuiet (M : ArithModel) (run : differenced_coefficients.Run) (e0 e1 k0 k1 deg : Float64Val) : Prop :=
  (run.D.isFin = true →
      (run.first.val * (differenced_coefficients.factor M k0 k1 deg).val = 0 → run.D.val = 0) ∧
      (run.first.val * (differenced_coefficients.factor M k0 k1 deg).val ≠ 0 →
        (2 : ℝ) ^ (-1000 : ℤ) ≤ |run.D.val|)) ∧
    Monitor.small ((M.add_rn e1 e0).val * (differenced_coefficients.factor M k0 k1 deg).val)
      (M.mul_rn (M.add_rn e1 e0) (differenced_coefficients.factor M k0 k1 deg)) = false ∧
    Monitor.small ((lit M ((2 : ℝ) ^ (-51 : ℤ))).val * run.absD.val)
      (M.mul_rn (lit M ((2 : ℝ) ^ (-51 : ℤ))) run.absD) = false

/-- What the monitors guarantee when nothing was counted. -/
structure MixedQuiet (M : ArithModel) {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (FT FX : ℕ → Float64Val)
    (run : MixedRun T X) : Prop where
  dt : ∀ r < T.size - 1, ∀ l < X.size,
    DiffQuiet M (run.dt r l) float64Zero float64Zero (FT (r + 1)) (FT (r + T.d + 1)) (degF M T.d)
  dx : ∀ r < T.size - 1, ∀ l < X.size - 1,
    DiffQuiet M (run.dx r l) (run.dt r l).E (run.dt r (l + 1)).E (FX (l + 1)) (FX (l + X.d + 1)) (degF M X.d)
  ulp : ∀ r < T.size - 1, ∀ l < X.size - 1,
    Monitor.small ((ULP M).val * (run.absA r l).val) (M.mul_rn (ULP M) (run.absA r l)) = false
  hull : ∃ (modulus : ComplexF → ℝ) (nonneg : ∀ z, 0 ≤ modulus z),
    (∀ z : ComplexF, z.IsFin → z.2.val = 0 → modulus z = |z.1.val|) ∧
      bernstein_hull.Quiet M (T.deriv 1) (X.deriv 1) (mixedA run) (mixedE M run) run.hull modulus nonneg

private lemma eq_float64Zero {x : Float64Val} (f : x.IsFin) (v : x.val = 0) : x = float64Zero := by
  cases x with
  | finite y hy =>
    change y = 0 at v
    subst v
    rfl
  | posInf => exact f.elim
  | negInf => exact f.elim
  | nan => exact f.elim

/-- **`_mixed_bound`.** `v` is the number of the cell `(c, n)`: `upper()` of the pair of the hull. It is never `-inf`;
if it is finite, it bounds `|d_x d_t P|` on the closed cell, where `P` is the polynomial of the cell. -/
theorem mixed_bound.contract (M : ArithModel) {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx)
    (FT FX : ℕ → Float64Val) (C : ℕ → ℕ → Float64Val) (rev : Bool)
    (degT : T.d ≤ 12) (degX : X.d ≤ 12) (orderT : 1 ≤ T.d) (orderX : 1 ≤ X.d)
    (knotT : ∀ m, (FT m).IsFin ∧ (FT m).val = (T.k m : ℝ)) (knotX : ∀ m, (FX m).IsFin ∧ (FX m).val = (X.k m : ℝ))
    (C_fin : ∀ r < T.size, ∀ l < X.size, (sided rev X.size C r l).IsFin)
    (gapT : ∀ r < T.size - 1, T.k (r + 1) < T.k (r + T.d + 1) ∧ T.k (r + T.d + 1) - T.k (r + 1) ≤ 2)
    (gapX : ∀ l < X.size - 1, X.k (l + 1) < X.k (l + X.d + 1) ∧ X.k (l + X.d + 1) - X.k (l + 1) ≤ 2)
    (dataT : ∀ c, BezierData T.k T.nk T.d (T.mu c) (T.a c) (T.b c))
    (dataX : ∀ n, BezierData X.k X.nk X.d (X.mu n) (X.a n) (X.b n))
    (sizeT : ∀ c, ∀ i ≤ 1, ∀ j ≤ T.d - i, ∀ r ≤ T.d - i,
      (exactWeight (T.deriv i).k (T.d - i) (T.mu c - i) (T.a c) (T.b c) j r).num < 2 ^ 1022 ∧
        ((exactWeight (T.deriv i).k (T.d - i) (T.mu c - i) (T.a c) (T.b c) j r).den : ℤ) < 2 ^ 1022)
    (sizeX : ∀ n, ∀ i ≤ 1, ∀ j ≤ X.d - i, ∀ r ≤ X.d - i,
      (exactWeight (X.deriv i).k (X.d - i) (X.mu n - i) (X.a n) (X.b n) j r).num < 2 ^ 1022 ∧
        ((exactWeight (X.deriv i).k (X.d - i) (X.mu n - i) (X.a n) (X.b n) j r).den : ℤ) < 2 ^ 1022)
    {run : MixedRun T X} (call : MixedIsRun M T X FT FX C rev run) (quiet : MixedQuiet M T X FT FX run)
    (c : Fin nct) (n : Fin ncx) {v : Float64Val}
    (upper : v ∈ MidRad.upper M (k := .complex)
      (bernstein_hull.mid M run.hull c n, bernstein_hull.rad M run.hull c n)) :
    v ≠ .negInf ∧ (v.IsFin → ∀ t x : ℝ, (T.a c : ℝ) ≤ t → t ≤ T.b c → (X.a n : ℝ) ≤ x → x ≤ X.b n →
      |iteratedDeriv 1 (fun y => iteratedDeriv 1
        (fun s => cellPoly T X (fun r l => (sided rev X.size C r l).val) c n s y) t) x| ≤ v.val) := by
  set f : ℕ → ℕ → ℝ := fun r l => (sided rev X.size C r l).val with hf
  have sizeTd : (T.deriv 1).size = T.size - 1 := by
    have h1 := (dataT c).high
    have h2 := (dataT c).low
    change T.nk - 2 * 1 - (T.d - 1) - 1 = T.nk - T.d - 1 - 1
    omega
  have sizeXd : (X.deriv 1).size = X.size - 1 := by
    have h1 := (dataX n).high
    have h2 := (dataX n).low
    change X.nk - 2 * 1 - (X.d - 1) - 1 = X.nk - X.d - 1 - 1
    omega
  have base : ∀ r < T.size, ∀ l < X.size,
      Entry ⟨(sided rev X.size C r l).val, true⟩ float64Zero (f r l) := by
    intro r hr l hl
    have fin := C_fin r hr l hl
    exact ⟨nonNegOrInf_zero, fun _ => ⟨rfl, Or.inl ⟨isFloat64_val fin, rfl⟩⟩⟩
  have entT : ∀ r < T.size - 1, ∀ l < X.size, Entry (run.dt r l).D (run.dt r l).E (diffT T f r l) := by
    intro r hr l hl
    have g := gapT r hr
    exact entry_step M (d := T.d) (q0 := (T.k (r + 1) : ℝ)) (q1 := (T.k (r + T.d + 1) : ℝ))
      (base r (by omega) l hl) (base (r + 1) (by omega) l hl) (knotT _).1 (knotT _).2 (knotT _).1 (knotT _).2
      (by exact_mod_cast g.1) (by exact_mod_cast g.2) orderT degT (call.dt r l) (quiet.dt r hr l hl)
  have entX : ∀ r < T.size - 1, ∀ l < X.size - 1,
      Entry (run.dx r l).D (run.dx r l).E (diffX X (diffT T f) r l) := by
    intro r hr l hl
    have g := gapX l hl
    exact entry_step M (d := X.d) (q0 := (X.k (l + 1) : ℝ)) (q1 := (X.k (l + X.d + 1) : ℝ))
      (entT r hr l (by omega)) (entT r hr (l + 1) (by omega)) (knotX _).1 (knotX _).2 (knotX _).1 (knotX _).2
      (by exact_mod_cast g.1) (by exact_mod_cast g.2) orderX degX (call.dx r l) (quiet.dx r hr l hl)
  have dbl : ∀ r < (T.deriv 1).size, ∀ l < (X.deriv 1).size,
      NonNegOrInf (mixedE M run r l) ∧ ((mixedA run r l).1.IsFin → (mixedE M run r l).IsFin →
        |(mixedA run r l).1.val - diffX X (diffT T f) r l| ≤ (mixedE M run r l).val) := by
    intro r hr l hl
    rw [sizeTd] at hr
    rw [sizeXd] at hl
    exact entry_double M (entX r hr l hl) (call.re r l) (call.absA r l) (quiet.ulp r hr l hl)
  have dT : ∀ i ≤ 1, ∀ c, BezierData (T.deriv i).k (T.deriv i).nk (T.deriv i).d ((T.deriv i).mu c)
      ((T.deriv i).a c) ((T.deriv i).b c) := fun i hi c => (dataT c).deriv (by omega) (sizeT c i hi)
  have dX : ∀ j ≤ 1, ∀ n, BezierData (X.deriv j).k (X.deriv j).nk (X.deriv j).d ((X.deriv j).mu n)
      ((X.deriv j).a n) ((X.deriv j).b n) := fun j hj n => (dataX n).deriv (by omega) (sizeX n j hj)
  obtain ⟨modulus, nonneg, modulus_real, hq⟩ := quiet.hull
  have H := bernstein_hull.contract M (T.deriv 1) (X.deriv 1) (mixedA run) (mixedE M run)
    (diffX X (diffT T f)) (show T.d - 1 ≤ 12 by omega) (show X.d - 1 ≤ 12 by omega) (dT 1 le_rfl) (dX 1 le_rfl)
    (fun r hr l hl => (dbl r hr l hl).1) (fun _ _ _ _ => rfl) (fun r hr l hl => (dbl r hr l hl).2)
    call.hull modulus nonneg modulus_real hq c n
  have imz : (bernstein_hull.mid M run.hull c n).2 = float64Zero := eq_float64Zero H.2.1 H.2.2.1
  have deriv : ∀ t x : ℝ, iteratedDeriv 1 (fun y => iteratedDeriv 1 (fun s => cellPoly T X f c n s y) t) x
      = cellPoly (T.deriv 1) (X.deriv 1) (diffX X (diffT T f)) c n t x := fun t x =>
    iteratedDeriv_cellPoly T X f c n (p := 1) (q := 1) orderT orderX (fun k hk => dT k hk c)
      (fun k hk => dX k hk n) t x
  have enc : ∀ t x : ℝ, (T.a c : ℝ) ≤ t → t ≤ T.b c → (X.a n : ℝ) ≤ x → x ≤ X.b n →
      _root_.MidRad.Encloses (k := .complex)
        (bernstein_hull.mid M run.hull c n, bernstein_hull.rad M run.hull c n)
        ((cellPoly (T.deriv 1) (X.deriv 1) (diffX X (diffT T f)) c n t x : ℝ) : ℂ) := by
    intro t x t1 t2 x1 x2
    refine ⟨H.1, fun h => (by cases h), fun rf => ?_⟩
    have mf := H.2.2.2.1 rf
    refine ⟨⟨mf, H.2.1⟩, ?_⟩
    obtain ⟨S, S0, _, _, _, _, _, poly⟩ := H.2.2.2.2 mf rf
    have h := (poly t x t1 t2 x1 x2).2
    have r0 : 0 ≤ (bernstein_hull.rad M run.hull c n).val := H.1.2 rf
    have res : 0 ≤ (2 : ℝ) ^ (-45 : ℤ) * (|(bernstein_hull.mid M run.hull c n).1.val|
        + (bernstein_hull.rad M run.hull c n).val) :=
      mul_nonneg (zpow_nonneg zero_le_two _) (add_nonneg (abs_nonneg _) r0)
    have e : ComplexF.val (bernstein_hull.mid M run.hull c n)
        = (((bernstein_hull.mid M run.hull c n).1.val : ℝ) : ℂ) := by
      refine Complex.ext rfl ?_
      exact H.2.2.1
    change ‖((cellPoly (T.deriv 1) (X.deriv 1) (diffX X (diffT T f)) c n t x : ℝ) : ℂ)
      - ComplexF.val (bernstein_hull.mid M run.hull c n)‖ ≤ (bernstein_hull.rad M run.hull c n).val
    rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have up : ∀ z : ℂ, _root_.MidRad.Encloses (k := .complex)
      (bernstein_hull.mid M run.hull c n, bernstein_hull.rad M run.hull c n) z →
      v ≠ .negInf ∧ (v.IsFin → ‖z‖ ≤ v.val) := by
    intro z hz
    have h := MidRad.upper.contract M (k := .complex)
      (bernstein_hull.mid M run.hull c n, bernstein_hull.rad M run.hull c n) z hz (fun _ => imz) upper
    exact ⟨h.1, fun vf => (h.2 vf).2.2.2.2.1⟩
  have a_in : (T.a c : ℝ) ≤ T.a c ∧ (T.a c : ℝ) ≤ T.b c ∧ (X.a n : ℝ) ≤ X.a n ∧ (X.a n : ℝ) ≤ X.b n :=
    ⟨le_rfl, (dataT c).cell.2.2.1.le, le_rfl, (dataX n).cell.2.2.1.le⟩
  refine ⟨(up _ (enc _ _ a_in.1 a_in.2.1 a_in.2.2.1 a_in.2.2.2)).1, fun vf t x t1 t2 x1 x2 => ?_⟩
  have h := (up _ (enc t x t1 t2 x1 x2)).2 vf
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  rw [deriv]
  exact h

/-! ## The first ring: `P_x(0, x) = 0` -/

private lemma level_zero_support (k : ℕ → ℝ) (d mu : ℕ) (g : ℕ → ℂ) (args : ℕ → ℝ) : ∀ l i, l ≤ i → i ≤ d →
    (∀ j, i - l ≤ j → j ≤ i → g (mu - d + j) = 0) → Blossom.blossomLevel k d mu g args l i = 0 := by
  intro l
  induction l with
  | zero => intro i _ _ h; exact h i (by omega) le_rfl
  | succ l ih =>
    intro i li id h
    have a := ih (i - 1) (by omega) (by omega) (fun j h1 h2 => h j (by omega) (by omega))
    have b := ih i (by omega) id (fun j h1 h2 => h j (by omega) h2)
    simp only [Blossom.blossomLevel]
    rw [a, b, mul_zero, mul_zero, add_zero]

/-- With `k 0 = ... = k d = 0` and all arguments 0 the recursion takes the first coefficient. -/
private lemma level_clamped {k : ℕ → ℝ} {d : ℕ} {g : ℕ → ℂ} (zero : ∀ i ≤ d, k i = 0) : ∀ l i, l ≤ i → i ≤ d →
    Blossom.blossomLevel k d d g (fun _ => 0) l i = g (i - l) := by
  intro l
  induction l with
  | zero =>
    intro i _ _
    simp [Blossom.blossomLevel]
  | succ l ih =>
    intro i li id
    have a := ih (i - 1) (by omega) (by omega)
    have b := ih i (by omega) id
    have lo : k (d - d + i) = 0 := by
      rw [Nat.sub_self, Nat.zero_add]; exact zero i id
    simp only [Blossom.blossomLevel]
    rw [a, b, lo]
    simp only [sub_self, zero_div, sub_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero]
    congr 1
    omega

/-- **`Px_zero`.** The mesh starts at 0 with a knot vector clamped there, and the first row of coefficients is constant
(`_check_spline`, conclusion 6): then `P_x(0, x) = 0` on the first cell. -/
theorem first_ring_zero {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (f : ℕ → ℕ → ℝ) (c : Fin nct) (n : Fin ncx)
    (dataT : BezierData T.k T.nk T.d (T.mu c) (T.a c) (T.b c))
    (dataX : BezierData X.k X.nk X.d (X.mu n) (X.a n) (X.b n))
    (dataX' : BezierData (X.deriv 1).k (X.deriv 1).nk (X.deriv 1).d ((X.deriv 1).mu n) ((X.deriv 1).a n)
      ((X.deriv 1).b n))
    (hd : 1 ≤ X.d) (a0 : T.a c = 0) (k0 : T.k 0 = 0) (clamped : 0 < T.k (T.d + 1))
    (first : ∀ l < X.size, f 0 l = f 0 0) (x : ℝ) :
    cellPoly T (X.deriv 1) (diffX X f) c n 0 x = 0 := by
  have mud : T.mu c = T.d := by
    have low := dataT.low
    by_contra h
    have h1 : T.k (T.d + 1) ≤ T.k (T.mu c) := dataT.mono (by omega)
    have h2 := dataT.left
    rw [a0] at h2
    exact absurd (lt_of_lt_of_le clamped (h1.trans h2)) (lt_irrefl 0)
  have zero : ∀ i ≤ T.d, realKnots T.k i = 0 := by
    intro i hi
    have h1 : T.k 0 ≤ T.k i := dataT.mono (Nat.zero_le _)
    have h2 : T.k i ≤ T.k (T.mu c) := dataT.mono (by omega)
    have h3 := dataT.left
    rw [a0] at h3
    have h : T.k i = 0 := le_antisymm (h2.trans h3) (by rwa [k0] at h1)
    unfold realKnots
    rw [h, Rat.cast_zero]
  have key : (cellPoly T (X.deriv 1) (diffX X f) c n 0 x : ℂ) = 0 := by
    rw [cellPoly_poly T (X.deriv 1) (diffX X f) c n dataT dataX' 0 x]
    unfold Blossom.poly Blossom.blossom
    rw [mud, level_clamped zero T.d T.d le_rfl le_rfl, Nat.sub_self]
    refine level_zero_support _ _ _ _ _ _ _ le_rfl le_rfl fun j _ hj => ?_
    have low := dataX.low
    have high := dataX.high
    have hj' : j ≤ X.d - 1 := hj
    change ((diffX X f 0 (X.mu n - 1 - (X.d - 1) + j) : ℝ) : ℂ) = 0
    have l1 : X.mu n - 1 - (X.d - 1) + j + 1 < X.size := by
      unfold Axis.size; omega
    have z : diffX X f 0 (X.mu n - 1 - (X.d - 1) + j) = 0 := by
      unfold diffX
      have z0 := first (X.mu n - 1 - (X.d - 1) + j) (by omega)
      rw [first _ l1, z0, sub_self, zero_div, mul_zero]
    rw [z, Complex.ofReal_zero]
  exact_mod_cast key

/-- **`Px_deriv`.** `P_x(., x)` has the derivative `P_tx`, the polynomial of the mixed differences. -/
theorem first_ring_deriv {nct ncx : ℕ} (T : Axis nct) (X : Axis ncx) (f : ℕ → ℕ → ℝ) (c : Fin nct) (n : Fin ncx)
    (dataT : BezierData T.k T.nk T.d (T.mu c) (T.a c) (T.b c))
    (dataT' : BezierData (T.deriv 1).k (T.deriv 1).nk (T.deriv 1).d ((T.deriv 1).mu c) ((T.deriv 1).a c)
      ((T.deriv 1).b c))
    (dataX' : BezierData (X.deriv 1).k (X.deriv 1).nk (X.deriv 1).d ((X.deriv 1).mu n) ((X.deriv 1).a n)
      ((X.deriv 1).b n))
    (hd : 1 ≤ T.d) (t x : ℝ) :
    HasDerivAt (fun s => cellPoly T (X.deriv 1) (diffX X f) c n s x)
      (cellPoly (T.deriv 1) (X.deriv 1) (diffX X (diffT T f)) c n t x) t := by
  have h := hasDerivAt_cellPoly_t T (X.deriv 1) (diffX X f) c n dataT dataX' dataT' hd t x
  have e : diffT T (diffX X f) = diffX X (diffT T f) := by
    funext r l
    unfold diffT diffX
    ring
  rwa [e] at h

end MixedBound

#print axioms MixedBound.mixed_bound.contract
#print axioms MixedBound.first_ring_zero
#print axioms MixedBound.first_ring_deriv
