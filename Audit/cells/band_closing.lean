import Audit.Common.Matrix
import Audit.arith.backends

/-!
# `cells/band_closing.py`: the closing matrix and its factor

Page: `band_closing.md`. So far `_largest_line_sum` and `closing_factor`.

`M` is the rounded arithmetic, `k` the type of the entries, real or complex. `S`, `dispatch`, `smw` are the one backend
object `ar` of the program (`Audit/arith/backends.lean`). `closing_factor` calls its `mm` and `evaluate` as the program
does. The proof of `closing_factor.contract` uses only the contracts of the functions that it calls, and assumes
`BackendFits S`: the tables of moduli of the object fit (only the long way of `mm` reads them; supplier: the maker of
`ar`, `ModuliPlan.__init__`, `device_struct`). The model of the short way of `mm` is that of the switch value
`summation = 'two_pass'` (the default; the certified caller, `cells/block_leaves.py:276`, does not set it).
`closing_factor.exists_result` shows that for order 1 the model has a run that passes the test `eps < 10^-6` with the
mark off, for every backend object. `closing_factor.contract` assumes `fault = false`, which speaks of the call.
`FaultWord.mark_of_pass` leads from the test of the fault word to it.
-/

open NSOrbit NSOrbit.KitFloat Common Assume arith.backends
open scoped Matrix ComplexOrder

namespace cells.band_closing

variable {k : Kind} {n : ℕ}

/-! ### `_largest_line_sum` -/

/-- Every row sum and every column sum of `|V i j|` is at most `b`. -/
def LineSumsLe (V : Matrix (Fin n) (Fin n) ℂ) (b : ℝ) : Prop :=
  (∀ i, ∑ j, ‖V i j‖ ≤ b) ∧ ∀ j, ∑ i, ‖V i j‖ ≤ b

/-- Line 35, one entry: the rounded sum of the sizes of the two parts, or the size of a real number. -/
noncomputable def magnitude (M : ArithModel) : {k : Kind} → NumOf k → Float64Val
  | .complex, h => M.add_rn (Float64Val.abs h.1) (Float64Val.abs h.2)
  | .real, h => Float64Val.abs h

/-- `_largest_line_sum`, lines 31-37. -/
noncomputable irreducible_def _largest_line_sum (M : ArithModel) (E : BallMat k n n) : Prog Float64Val := do
  let up := lit M (1 + 2 ^ (-50 : ℤ))
  let bound := fun i j => M.mul_rn (M.add_rn (M.mul_rn (magnitude M (E i j).hi) up) (E i j).rad) up
  let columns ← Prog.each fun j => torch.sum M fun i => bound i j
  let largest_column ← torch.max columns
  let rows ← Prog.each fun i => torch.sum M fun j => bound i j
  let largest_row ← torch.max rows
  torch.maximum largest_column largest_row

/-- With at least one row there is a result. -/
theorem _largest_line_sum.exists_result (M : ArithModel) (hn : 0 < n) (E : BallMat k n n) :
    ∃ r, r ∈ _largest_line_sum M E := by
  rw [_largest_line_sum_def]
  exact Prog.exists_bind (Prog.exists_each fun _ => torch.exists_sum M _) fun _ _ =>
    Prog.exists_bind (torch.exists_max hn _) fun _ _ =>
    Prog.exists_bind (Prog.exists_each fun _ => torch.exists_sum M _) fun _ _ =>
    Prog.exists_bind (torch.exists_max hn _) fun _ _ => torch.exists_maximum _ _

private lemma magnitude_spec (M : ArithModel) : {k : Kind} → (h : NumOf k) → NonNegOrInf (magnitude M h) ∧
    ((magnitude M h).IsFin → h.IsFin ∧ (1 - u) * h.size ≤ (magnitude M h).val ∧
      ((magnitude M h).val < 2 ^ (-1022 : ℤ) → (magnitude M h).val = h.size))
  | .real, h => ⟨nonNegOrInf_abs _, fun hf => ⟨isFin_abs_iff.1 hf, by
      exact (mul_le_of_le_one_left (abs_nonneg _) one_sub_u_le_one).trans (val_abs _).ge, fun _ => val_abs _⟩⟩
  | .complex, h => by
    refine ⟨nonNegOrInf_add_rn M (nonNegOrInf_abs _) (nonNegOrInf_abs _), fun hf => ?_⟩
    have h1 := add_rn_isFin_args M hf
    refine ⟨⟨isFin_abs_iff.1 h1.1, isFin_abs_iff.1 h1.2⟩, ?_, fun small => ?_⟩
    · have := one_sub_mul_le_add_rn M hf (by rw [val_abs, val_abs]; positivity)
      rwa [val_abs, val_abs] at this
    · have := add_rn_small M hf (by rw [val_abs]; positivity) (by rw [val_abs]; positivity) small
      rwa [val_abs, val_abs] at this

private lemma up_spec (M : ArithModel) :
    (lit M (1 + 2 ^ (-50 : ℤ))).IsFin ∧ 1 ≤ (lit M (1 + 2 ^ (-50 : ℤ))).val := by
  obtain ⟨h1, h2⟩ := lit_val M (x := 1 + 2 ^ (-50 : ℤ)) (by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax)
  exact ⟨h1, h2 ▸ le_rn_of_le M isFloat64Unbounded_one (le_add_of_nonneg_right (by positivity))⟩

/-- A product with a factor `≥ 1` is not below the number itself, also when it is rounded. -/
private lemma le_mul_up (M : ArithModel) {x p : Float64Val} (hx : NonNegOrInf x) (hp : 1 ≤ p.val)
    (hf : (M.mul_rn x p).IsFin) : x.val ≤ (M.mul_rn x p).val := by
  have fx := (mul_rn_isFin_args M hf).1
  rw [mul_rn_val M hf]
  exact le_rn_of_le M (isFloat64Unbounded_val fx) (le_mul_of_one_le_right (hx.2 fx) hp)

/-- One entry: the stored bound `b` against the exact entry `v`. -/
private lemma entry (M : ArithModel) {e : BallOf k} {v : ℂ} (he : e.Encloses v) {b : Float64Val}
    (hb : b = M.mul_rn (M.add_rn (M.mul_rn (magnitude M e.hi) (lit M (1 + 2 ^ (-50 : ℤ)))) e.rad)
      (lit M (1 + 2 ^ (-50 : ℤ)))) :
    NonNegOrInf b ∧ (b.IsFin → (e.hi.IsFin ∧ e.rad.IsFin) ∧ (1 - u) ^ 2 * ‖v‖ ≤ (1 + 2 * u) * b.val ∧
      (b.val < 2 ^ (-1022 : ℤ) → ‖v‖ ≤ b.val)) := by
  subst hb
  obtain ⟨up1, up2⟩ := up_spec M
  set p := lit M (1 + 2 ^ (-50 : ℤ))
  have hp : NonNegOrInf p := nonNegOrInf_of_fin up1 (by linarith)
  obtain ⟨n1, hs⟩ := magnitude_spec M e.hi
  have n2 := nonNegOrInf_mul_rn M n1 hp
  have n3 := nonNegOrInf_add_rn M n2 he.rad_nonneg
  refine ⟨nonNegOrInf_mul_rn M n3 hp, fun h => ?_⟩
  have f3 := (mul_rn_isFin_args M h).1
  obtain ⟨f2, fr⟩ := add_rn_isFin_args M f3
  have f1 := (mul_rn_isFin_args M f2).1
  obtain ⟨fh, s1, s2⟩ := hs f1
  have r0 := he.rad_nonneg.2 fr
  have l2 := le_mul_up M n1 up2 f2
  have l3 := one_sub_mul_le_add_rn M f3 (add_nonneg (n2.2 f2) r0)
  have l4 := le_mul_up M n3 up2 h
  obtain ⟨v1, v2⟩ := he.norm_le fh fr
  have m0 := e.hi.size_nonneg
  have hu := u_nonneg
  refine ⟨⟨fh, fr⟩, ?_, fun small => ?_⟩
  · have a1 : (1 - u) ^ 2 * (e.hi.size + e.rad.val) ≤
        (M.mul_rn (M.add_rn (M.mul_rn (magnitude M e.hi) p) e.rad) p).val := by
      refine le_trans ?_ (le_trans l3 l4)
      calc (1 - u) ^ 2 * (e.hi.size + e.rad.val) = (1 - u) * ((1 - u) * e.hi.size + (1 - u) * e.rad.val) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (le_trans s1 l2) (mul_le_of_le_one_left r0 one_sub_u_le_one))
          one_sub_u_nonneg
    calc (1 - u) ^ 2 * ‖v‖ ≤ (1 - u) ^ 2 * ((1 + 2 * u) * (e.hi.size + e.rad.val)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (one_sub_u_pow_nonneg 2)
      _ = (1 + 2 * u) * ((1 - u) ^ 2 * (e.hi.size + e.rad.val)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a1 (by linarith)
  · have e3 := add_rn_small M f3 (n2.2 f2) r0 (lt_of_le_of_lt l4 small)
    have e1 := s2 (by linarith)
    refine le_trans (v2 (by linarith)) ?_
    linarith

/-- One line: the computed sum `q` of the bounds against the exact sum. -/
private lemma line (M : ArithModel) (order : n ≤ 2 ^ 20) {x : Fin n → Float64Val} {v : Fin n → ℝ} {q : Float64Val}
    (hq : q ∈ torch.sum M x) (hx : ∀ j, NonNegOrInf (x j) ∧ ((x j).IsFin →
      (1 - u) ^ 2 * v j ≤ (1 + 2 * u) * (x j).val ∧ ((x j).val < 2 ^ (-1022 : ℤ) → v j ≤ (x j).val))) :
    NonNegOrInf q ∧ (q.IsFin → (∀ j, (x j).IsFin) ∧ ∑ j, v j ≤ (1 + 2 ^ (-32 : ℤ)) * q.val ∧
      (q.val < 2 ^ (-1022 : ℤ) → ∑ j, v j ≤ q.val)) := by
  obtain ⟨h1, h2⟩ := torch.sum_lower M hq fun j => (hx j).1
  refine ⟨h1, fun hf => ?_⟩
  obtain ⟨h3, h4⟩ := h2 hf
  have hu := u_nonneg
  refine ⟨h3, ?_, fun small => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using mul_nonneg (by positivity) (h1.2 hf)
    have cst : 1 + 2 * u ≤ (1 + 2 ^ (-32 : ℤ)) * (1 - u) ^ (n + 1) := by
      have c1 := bernoulli_one_sub_u (n + 1)
      have c2 : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ 20 + 1 := by exact_mod_cast Nat.add_le_add_right order 1
      have c3 : 1 - (2 ^ 20 + 1) * u ≤ (1 - u) ^ (n + 1) :=
        le_trans (by have := mul_le_mul_of_nonneg_right c2 hu; linarith) c1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left c3 (by positivity))
      rw [u_eq]; norm_num
    have e : (1 - u) ^ (n + 1) = (1 - u) ^ (n - 1) * (1 - u) ^ 2 := by rw [← pow_add]; congr 1; omega
    have h5 : (1 - u) ^ 2 * ∑ j, v j ≤ (1 + 2 * u) * ∑ j, (x j).val := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => ((hx j).2 (h3 j)).1
    refine le_of_mul_le_mul_left ?_ (one_sub_u_pow_pos (n + 1))
    calc (1 - u) ^ (n + 1) * ∑ j, v j = (1 - u) ^ (n - 1) * ((1 - u) ^ 2 * ∑ j, v j) := by rw [e, mul_assoc]
      _ ≤ (1 - u) ^ (n - 1) * ((1 + 2 * u) * ∑ j, (x j).val) := mul_le_mul_of_nonneg_left h5 (one_sub_u_pow_nonneg _)
      _ = (1 + 2 * u) * ((1 - u) ^ (n - 1) * ∑ j, (x j).val) := by ring
      _ ≤ (1 + 2 * u) * q.val := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ ≤ (1 + 2 ^ (-32 : ℤ)) * (1 - u) ^ (n + 1) * q.val := mul_le_mul_of_nonneg_right cst (h1.2 hf)
      _ = _ := by ring
  · have e := torch.sum_small M hq (fun j => (hx j).1) hf small
    rw [← e]
    refine Finset.sum_le_sum fun j _ => ((hx j).2 (h3 j)).2 (lt_of_le_of_lt ?_ small)
    rw [← e]
    exact Finset.single_le_sum (f := fun j => (x j).val) (fun i _ => (hx i).1.2 (h3 i)) (Finset.mem_univ j)

/-- The largest of numbers that are never below 0. -/
private lemma max_spec {m : ℕ} {x : Fin m → Float64Val} {q : Float64Val} (hq : q ∈ torch.max x)
    (hx : ∀ i, NonNegOrInf (x i)) : NonNegOrInf q ∧ (q.IsFin → ∀ i, (x i).IsFin ∧ (x i).val ≤ q.val) := by
  obtain ⟨⟨i, rfl⟩, h⟩ := hq
  refine ⟨hx i, fun hf j => ?_⟩
  rcases h with h | h
  · rw [h] at hf; exact hf.elim
  · have h1 := h j
    have h2 := hx j
    revert h1 h2 hf
    rcases x i with ⟨a, ha⟩ | _ | _ | _ <;> rcases x j with ⟨b, hb⟩ | _ | _ | _ <;>
      simp +contextual [Float64Val.le, Float64Val.IsFin, Float64Val.val, NonNegOrInf]

/-- The ball matrix `E`, of order at most `2^20`, encloses `V`; `r` is a returned number.
1. `r` is `≥ 0`, or `+∞`, or not a number.
2. If `r` is finite, then so are all high words and radii of `E`, and all line sums of `|V|` are at most `(1 + 2^-32) r`.
3. If `r < 2^-1022`, they are at most `r`. -/
theorem _largest_line_sum.contract (M : ArithModel) {E : BallMat k n n} {V : Matrix (Fin n) (Fin n) ℂ}
    (E_encloses : EnclosesMat E V) (order : n ≤ 2 ^ 20) {r : Float64Val} (out : r ∈ _largest_line_sum M E) :
    NonNegOrInf r ∧
    (r.IsFin → (∀ i j, (E i j).hi.IsFin ∧ (E i j).rad.IsFin) ∧ LineSumsLe V ((1 + 2 ^ (-32 : ℤ)) * r.val)) ∧
    (r.IsFin → r.val < 2 ^ (-1022 : ℤ) → LineSumsLe V r.val) := by
  rw [_largest_line_sum_def] at out
  simp only [Prog.mem_bind, Prog.mem_each] at out
  obtain ⟨cols, hcols, c, hc, rows, hrows, w, hw, hr⟩ := out
  have ent := fun i j => entry M (E_encloses i j) rfl
  have col := fun j => line M order (v := fun i => ‖V i j‖) (hcols j)
    fun i => ⟨(ent i j).1, fun h => ((ent i j).2 h).2⟩
  have row := fun i => line M order (v := fun j => ‖V i j‖) (hrows i)
    fun j => ⟨(ent i j).1, fun h => ((ent i j).2 h).2⟩
  obtain ⟨c0, c1⟩ := max_spec hc fun j => (col j).1
  obtain ⟨w0, w1⟩ := max_spec hw fun i => (row i).1
  obtain ⟨r0, r1⟩ := max_spec hr (by intro i; fin_cases i <;> [exact c0; exact w0])
  have cf : r.IsFin → c.IsFin ∧ c.val ≤ r.val := fun h => r1 h 0
  have wf : r.IsFin → w.IsFin ∧ w.val ≤ r.val := fun h => r1 h 1
  have up : ∀ {a b : ℝ}, a ≤ b → (1 + (2 : ℝ) ^ (-32 : ℤ)) * a ≤ (1 + 2 ^ (-32 : ℤ)) * b :=
    fun h => mul_le_mul_of_nonneg_left h (by positivity)
  refine ⟨r0, fun h => ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, fun h small => ⟨fun i => ?_, fun j => ?_⟩⟩
  · exact ((ent i j).2 (((row i).2 (w1 (wf h).1 i).1).1 j)).1
  · obtain ⟨a, b⟩ := w1 (wf h).1 i
    exact ((row i).2 a).2.1.trans (up (b.trans (wf h).2))
  · obtain ⟨a, b⟩ := c1 (cf h).1 j
    exact ((col j).2 a).2.1.trans (up (b.trans (cf h).2))
  · obtain ⟨a, b⟩ := w1 (wf h).1 i
    have b' := b.trans (wf h).2
    exact (((row i).2 a).2.2 (b'.trans_lt small)).trans b'
  · obtain ⟨a, b⟩ := c1 (cf h).1 j
    have b' := b.trans (cf h).2
    exact (((col j).2 a).2.2 (b'.trans_lt small)).trans b'

/-- One entry, the exact number 0: the result can be 0. -/
private lemma _largest_line_sum.zero_mem (M : ArithModel) (E : BallMat .complex 1 1)
    (hE : ∀ i j, E i j = .point (float64Zero, float64Zero)) : float64Zero ∈ _largest_line_sum M E := by
  have b0 : M.mul_rn (M.add_rn (M.mul_rn (magnitude M (BallOf.point (k := .complex) (float64Zero, float64Zero)).hi)
      (lit M (1 + 2 ^ (-50 : ℤ)))) (BallOf.point (k := .complex) (float64Zero, float64Zero)).rad)
      (lit M (1 + 2 ^ (-50 : ℤ))) = float64Zero := by
    have abs0 : float64Zero.abs = float64Zero := eq_of_isFin_val trivial trivial (by rw [val_abs]; simp [val_float64Zero])
    change M.mul_rn (M.add_rn (M.mul_rn (M.add_rn float64Zero.abs float64Zero.abs) _) float64Zero) _ = _
    rw [abs0, add_rn_zero_zero, mul_rn_zero_left M (up_spec M).1, add_rn_zero_zero, mul_rn_zero_left M (up_spec M).1]
  have s0 : ∀ x : Fin 1 → Float64Val, x 0 = float64Zero → float64Zero ∈ torch.sum M x := fun x hx =>
    Or.inl ⟨.leaf float64Zero, by simp [OutsideFactsV2.SumTree.leafVals, hx], rfl⟩
  have m0 : ∀ {m : ℕ} (x : Fin (m + 1) → Float64Val), (∀ i, x i = float64Zero) → float64Zero ∈ torch.max x :=
    fun x hx => ⟨⟨0, (hx 0).symm⟩, Or.inr fun i => by rw [hx i]; exact le_rfl⟩
  rw [_largest_line_sum_def]
  simp only [Prog.mem_bind, Prog.mem_each]
  refine ⟨fun _ => float64Zero, fun j => s0 _ ?_, _, m0 _ fun _ => rfl, fun _ => float64Zero, fun i => s0 _ ?_, _,
    m0 _ fun _ => rfl, m0 _ fun i => by fin_cases i <;> rfl⟩
  · rw [hE]; exact b0
  · rw [hE]; exact b0

/-- The three assumptions of `_largest_line_sum.contract` can hold together: order 1, `E` the point 0, `V = 0`, `r = 0`. -/
theorem _largest_line_sum.exists_example (M : ArithModel) :
    ∃ (E : BallMat .complex 1 1) (V : Matrix (Fin 1) (Fin 1) ℂ) (r : Float64Val),
      EnclosesMat E V ∧ 1 ≤ 2 ^ 20 ∧ r ∈ _largest_line_sum M E :=
  ⟨fun _ _ => .point (float64Zero, float64Zero), fun _ _ => NumOf.val (k := .complex) (float64Zero, float64Zero),
    float64Zero, fun _ _ => BallOf.point_encloses _, by norm_num, _largest_line_sum.zero_mem M _ fun _ _ => rfl⟩

/-! ### `closing_factor` -/

/-- `closing_factor`, lines 40-52, with ball arithmetic. (Lines 45-46 are for plain doubles; there nothing is claimed.)
`S`, `dispatch`, `smw` are the one object `ar` (a `BallBackend`) of the call; `ar.mm` is used twice and `ar.evaluate`
once, on the difference. Returns the factor as a ball matrix, `eps`, and the mark: `true` if one of the two products set
a bit in the fault word. If the test in line 51 fails, there is no result. -/
noncomputable irreducible_def closing_factor (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool)
    (smw : ℕ) (G : BallMat k n n) : Prog (BallMat k n n × Float64Val × Bool) := do
  let g := BallBackend.mid G
  let C ← torch.cholesky g
  let L ← torch.solve_triangular C
  let L := BallBackend.data L
  let (Q, fault₁) ← BallBackend.mm M S dispatch smw G (BallBackend.adjoint L)
  let (P, fault₂) ← BallBackend.mm M S dispatch smw L Q
  let E ← BallBackend.evaluate M true P (BallBackend.data (eye n))
  let r ← _largest_line_sum M E
  let eps := M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))
  Prog.require (eps.lt (lit M (1 / 10 ^ 6)))
  return (L, eps, fault₁ || fault₂)

/-- How the caller supplies the first two assumptions of `closing_factor.contract`. `G` is made from a stored array `a`.
`X` is the matrix `a.exact` of the stored numbers, in which a part that is not finite counts as 0. Then `G` encloses `X`
in every case. If all stored numbers are finite, the entries at `(i, j)` and `(j, i)` have the same real part and opposite
imaginary parts; this is what `_closing_matrix` supplies. Then `X` is Hermitian. For parts that are not finite nothing
is assumed, because PyTorch can then make one of the two entries "not a number" and not the other. -/
theorem closing_factor.inputs_of_mirror {a : Arr .complex n n}
    (mirror : (∀ i j, (a i j).IsFin) → ∀ i j, a j i = ((a i j).1, (a i j).2.neg)) :
    EnclosesMat (BallBackend.data a) a.exact ∧
    ((∀ i j, (BallBackend.data a i j).hi.IsFin) → a.exact.IsHermitian) := by
  obtain ⟨d1, d2, -⟩ := BallBackend.data.contract a
  refine ⟨d2, fun fin => ?_⟩
  have fa : ∀ i j, (a i j).IsFin := fun i j => by
    have := fin i j
    rwa [d1, BallOf.hi_point] at this
  ext i j
  rw [Matrix.conjTranspose_apply]
  change star (NumOf.val (a j i)) = NumOf.val (a i j)
  rw [mirror fa i j]
  apply Complex.ext <;> simp [NumOf.val, ComplexF.val, val_neg]

/-- The number `eps`: a passed test makes it and `r` finite, and it covers the loss in `_largest_line_sum`. -/
private lemma eps_spec (M : ArithModel) {r : Float64Val} (r0 : NonNegOrInf r)
    (test : (M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))).lt (lit M (1 / 10 ^ 6))) :
    r.IsFin ∧ (M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))).IsFin ∧ 0 ≤ (M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))).val ∧
    (M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))).val < 1 / 10 ^ 6 ∧
    (2 ^ (-1022 : ℤ) ≤ r.val → (1 + 2 ^ (-32 : ℤ)) * r.val ≤ (M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))).val) ∧
    r.val ≤ (M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))).val := by
  obtain ⟨f6, v6⟩ := lit_val M (x := 1 / 10 ^ 6) (by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax)
  obtain ⟨f30, v30⟩ := lit_val M (x := 1 + 2 ^ (-30 : ℤ)) (by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax)
  rw [rn_of_isFloat64 M isFloat64_sumFactor] at v30
  have e0 := nonNegOrInf_mul_rn M r0 (nonNegOrInf_of_fin f30 (by rw [v30]; positivity))
  have le := le_mul_up M (p := lit M (1 + 2 ^ (-30 : ℤ))) r0 (by rw [v30]; exact le_add_of_nonneg_right (by positivity))
  have val := mul_rn_val M (a := r) (b := lit M (1 + 2 ^ (-30 : ℤ)))
  have args := mul_rn_isFin_args M (a := r) (b := lit M (1 + 2 ^ (-30 : ℤ)))
  set eps := M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))
  obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin f6
  rw [ey] at test v6
  have hfin : eps.IsFin := by
    revert test e0
    rcases eps with ⟨x, hx⟩ | _ | _ | _ <;> simp [Float64Val.lt, NonNegOrInf, Float64Val.IsFin]
  obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin hfin
  have lt : eps.val < 1 / 10 ^ 6 := by
    -- `eps` is a double below the double nearest to `10^-6`; rounding keeps the order
    by_contra hge
    have h1 := le_trans (rn_mono M (not_lt.1 hge)) (rn_of_unbounded M (isFloat64Unbounded_val hfin)).le
    rw [ex] at test h1
    change x < y at test
    change y = _ at v6
    rw [← v6] at h1
    exact absurd test (not_lt.2 h1)
  refine ⟨(args hfin).1, hfin, e0.2 hfin, lt, fun large => ?_, le hfin⟩
  have r00 := r0.2 (args hfin).1
  rw [val hfin, v30]
  refine le_trans ?_ (rn_ge_of_normal M (le_trans large
    (le_mul_of_one_le_right r00 (le_add_of_nonneg_right (by positivity)))))
  have : (1 : ℝ) + 2 ^ (-32 : ℤ) ≤ (1 - u) * (1 + 2 ^ (-30 : ℤ)) := by rw [u_eq]; norm_num
  calc _ ≤ ((1 - u) * (1 + 2 ^ (-30 : ℤ))) * r.val := mul_le_mul_of_nonneg_right this r00
    _ = _ := by ring

/-- The ball matrix `G`, of order at most `2^20`, encloses the matrix `X`. If all high words of `G` are finite, then `X`
is Hermitian; otherwise nothing more is assumed of `X` (conclusion 3 shows that this case does not occur). The backend
object `S` has tables that fit (`BackendFits`; supplier: the maker of `ar`, for the certified call
`cells/block_leaves.py:276` with the default of 100 bits, and `ModuliPlan.__init__`, `device_struct`; only the long way
of `mm` reads them). If the call returns
`(L, eps)` and no bit of the fault word was set during the call, then:
1. `L` has low words and radii 0 and finite entries, so it is one exact matrix `(mid L).exact`;
2. `eps` is finite and `0 ≤ eps < 10^-6`;
3. all stored numbers of `G` are finite;
4. `X` is positive definite;
5. `z* X⁻¹ z ≤ |L z|² / (1 - eps)` for every vector `z`. -/
theorem closing_factor.contract (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) {G : BallMat k n n}
    {X : Matrix (Fin n) (Fin n) ℂ} (G_encloses : EnclosesMat G X)
    (X_hermitian : (∀ i j, (G i j).hi.IsFin) → X.IsHermitian) (order : n ≤ 2 ^ 20) {L : BallMat k n n}
    {eps : Float64Val} {fault : Bool} (out : (L, eps, fault) ∈ closing_factor M S dispatch smw G)
    (no_fault : fault = false) :
    (L = BallBackend.data (BallBackend.mid L) ∧ ∀ i j, (BallBackend.mid L i j).IsFin) ∧
    (eps.IsFin ∧ 0 ≤ eps.val ∧ eps.val < 1 / 10 ^ 6) ∧
    (∀ i j, (G i j).hi.IsFin ∧ (G i j).lo.IsFin ∧ (G i j).rad.IsFin) ∧
    X.PosDef ∧
    ∀ z : Fin n → ℂ, (star z ⬝ᵥ X⁻¹ *ᵥ z).re ≤
      (∑ i, ‖((BallBackend.mid L).exact *ᵥ z) i‖ ^ 2) / (1 - eps.val) := by
  rw [closing_factor_def] at out
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure, Prod.mk.injEq] at out
  obtain ⟨-, -, a, -, ⟨Q, f₁⟩, hQ, ⟨P, f₂⟩, hP, E, hE, r, hr, -, test, rfl, rfl, rfl⟩ := out
  obtain ⟨rfl, rfl⟩ : f₁ = false ∧ f₂ = false := by simpa using no_fault
  -- the contracts of the called functions
  obtain ⟨d1, d2, -⟩ := BallBackend.data.contract a
  obtain ⟨a1, -⟩ := BallBackend.adjoint.contract (BallBackend.data a)
  obtain ⟨g1, g2, -⟩ := BallBackend.mm.contract M S fits dispatch smw _ _ hQ rfl _ _ G_encloses (a1 _ d2)
  obtain ⟨p1, p2, -⟩ := BallBackend.mm.contract M S fits dispatch smw _ _ hP rfl _ _ d2 g1
  obtain ⟨ev1, e2⟩ := BallBackend.evaluate.contract M true hE
  have E_encloses := ev1 _ _ p1 (BallBackend.data.contract (eye n)).2.1
  rw [if_pos rfl] at E_encloses
  have hmid : BallBackend.mid (BallBackend.data a) = a := by
    funext i j; rw [BallBackend.mid.contract, d1, BallOf.hi_point]
  obtain ⟨r0, r1, r2⟩ := _largest_line_sum.contract M E_encloses order hr
  obtain ⟨fr, feps, eps0, eps1, big, small⟩ := eps_spec M r0 test
  -- finite radii of `E`, so finite radii of the products, so finite factors
  obtain ⟨fE, sums⟩ := r1 fr
  have fP := fun i j => (e2 i j (fE i j).2).1
  have left := fun i s => (p2 i i (fP i i)).1 s
  have right := fun s j => (p2 j j (fP j j)).2 (Or.inr (le_trans order (by norm_num))) s
  have fL : ∀ i j, (a i j).IsFin := fun i j => by
    have := (left i j).1
    rwa [d1, BallOf.hi_point] at this
  have fG : ∀ i j, (G i j).hi.IsFin ∧ (G i j).rad.IsFin := fun i j => (g2 i i (right i i).2).1 j
  -- every row sum of `L X L* - 1` is at most `eps`
  have rows : ∀ i, ∑ j, ‖(Arr.exact a * X * (Arr.exact a)ᴴ - 1) i j‖ ≤
      (M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))).val := fun i => by
    rw [Matrix.mul_assoc, ← eye_exact n]
    rcases le_or_gt (2 ^ (-1022 : ℤ)) r.val with h | h
    · exact (sums.1 i).trans (big h)
    · exact ((r2 fr h).1 i).trans small
  rw [hmid]
  exact ⟨⟨rfl, fL⟩, ⟨feps, eps0, eps1⟩,
    fun i j => ⟨(fG i j).1, (G_encloses i j).lo_isFin (fG i j).1 (fG i j).2, (fG i j).2⟩,
    inverse_bound_of_line_sum n X (Arr.exact a) _ (X_hermitian fun i j => (fG i j).1) rows eps0 (eps1.trans (by norm_num))⟩

/-! ### A run that passes the test: order 1

The test `eps < 10^-6` needs a bound of the radii from above, which no contract of the products gives. For order 1 the
radii are computed here from the model of the kernel `tile_product`: the sizes `m`, `r` of the first pass and
`entry_radius`. The words of the midpoints are not computed; the enclosure bounds them. -/

section OneByOne

open arith.MatrixCalls arith.kernels.short_products arith.kernels.balls

/-- A finite number between 0 and `c`. -/
private def Upto (x : Float64Val) (c : ℝ) : Prop := x.IsFin ∧ 0 ≤ x.val ∧ x.val ≤ c

/-- A finite number of size at most `c`. -/
private def Within (x : Float64Val) (c : ℝ) : Prop := x.IsFin ∧ |x.val| ≤ c

private lemma ru_upto (M : ArithModel) {x : ℝ} {e : ℤ} (h0 : 0 ≤ x) (h : x ≤ 2 ^ e) (e0 : -1074 ≤ e)
    (e1 : e ≤ 1023) : Upto (roundRUVal M.ru M.ru_mem x) (2 ^ e) := by
  have h1 : M.ru x ≤ 2 ^ e := ru_le_of_le M (isFloat64Unbounded_zpow e0) h
  have h2 := ru_nonneg M h0
  have h3 : |M.ru x| ≤ omegaMax := by
    rw [abs_of_nonneg h2]
    exact h1.trans ((le_abs_self _).trans (isFloat64_zpow e0 e1).2)
  unfold roundRUVal
  rw [dif_pos h3]
  exact ⟨trivial, h2, h1⟩

private lemma add_ru_upto (M : ArithModel) {a b : Float64Val} {α β : ℝ} {e : ℤ} (ha : Upto a α) (hb : Upto b β)
    (h : α + β ≤ 2 ^ e) (e0 : -1074 ≤ e) (e1 : e ≤ 1023) : Upto (M.add_ru a b) (2 ^ e) := by
  rw [add_ru_finite M ha.1 hb.1]
  exact ru_upto M (add_nonneg ha.2.1 hb.2.1) ((add_le_add ha.2.2 hb.2.2).trans h) e0 e1

private lemma fma_ru_upto (M : ArithModel) {a b c : Float64Val} {α β γ : ℝ} {e : ℤ} (ha : Upto a α) (hb : Upto b β)
    (hc : Upto c γ) (h : α * β + γ ≤ 2 ^ e) (e0 : -1074 ≤ e) (e1 : e ≤ 1023) : Upto (M.fma_ru a b c) (2 ^ e) := by
  rw [fma_ru_finite M ha.1 hb.1 hc.1]
  exact ru_upto M (add_nonneg (mul_nonneg ha.2.1 hb.2.1) hc.2.1)
    ((add_le_add (mul_le_mul ha.2.2 hb.2.2 hb.2.1 (ha.2.1.trans ha.2.2)) hc.2.2).trans h) e0 e1

private lemma rn_within (M : ArithModel) {x : ℝ} {e : ℤ} (h : |x| ≤ 2 ^ e) (e0 : -1074 ≤ e) (e1 : e ≤ 1023) :
    Within (roundRNVal M.rn M.rn_mem x) (2 ^ e) := by
  have b := abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow e0) h
  have f : (roundRNVal M.rn M.rn_mem x).IsFin :=
    (roundRNVal_isFin_iff M).2 (b.trans ((le_abs_self _).trans (isFloat64_zpow e0 e1).2))
  exact ⟨f, by rw [roundRNVal_val M f]; exact b⟩

private lemma add_rn_within (M : ArithModel) {a b : Float64Val} {α β : ℝ} {e : ℤ} (ha : Within a α) (hb : Within b β)
    (h : α + β ≤ 2 ^ e) (e0 : -1074 ≤ e) (e1 : e ≤ 1023) : Within (M.add_rn a b) (2 ^ e) := by
  rw [add_rn_finite M ha.1 hb.1]
  exact rn_within M ((abs_add_le _ _).trans ((add_le_add ha.2 hb.2).trans h)) e0 e1

private lemma sub_rn_within (M : ArithModel) {a b : Float64Val} {α β : ℝ} {e : ℤ} (ha : Within a α) (hb : Within b β)
    (h : α + β ≤ 2 ^ e) (e0 : -1074 ≤ e) (e1 : e ≤ 1023) : Within (M.sub_rn a b) (2 ^ e) := by
  rw [sub_rn_finite M ha.1 hb.1]
  exact rn_within M ((abs_sub _ _).trans ((add_le_add ha.2 hb.2).trans h)) e0 e1

private lemma mul_rn_within (M : ArithModel) {a b : Float64Val} {α β : ℝ} {e : ℤ} (ha : Within a α) (hb : Within b β)
    (h : α * β ≤ 2 ^ e) (e0 : -1074 ≤ e) (e1 : e ≤ 1023) : Within (M.mul_rn a b) (2 ^ e) := by
  rw [mul_rn_finite M ha.1 hb.1]
  refine rn_within M ?_ e0 e1
  rw [abs_mul]
  exact (mul_le_mul ha.2 hb.2 (abs_nonneg _) ((abs_nonneg _).trans ha.2)).trans h

/-- The radius of `short_product` for one entry and one term: `a`, `b` are the two factors, with `|hi| + |ihi|` at most
1 and 4, `a` of radius 0 and `b` of radius at most `2^e`. -/
private lemma one_by_one (M : ArithModel) (A B : BallMat .complex 1 1) (a_rs a_ks : ℤ) (normal : Prop)
    {out : BallMat (Kind.join .complex .complex) 1 1 × Bool}
    (h : out ∈ short_product M .complex .complex 1 1 1 (flat A) (flat B) a_rs a_ks false normal)
    {X Y : Matrix (Fin 1) (Fin 1) ℂ} (hX : EnclosesMat A X) (hY : EnclosesMat B Y) (a b x : ComplexBall)
    (ea : (A 0 0 : ComplexBall) = a)
    (eb : (B 0 0 : ComplexBall) = b) (ex : (out.1 0 0 : ComplexBall) = x) (a0 : a.rad = float64Zero) (ah : a.hi.IsFin)
    (ai : a.ihi.IsFin) (a1 : |a.hi.val| + |a.ihi.val| ≤ 1) (bh : b.hi.IsFin) (bi : b.ihi.IsFin)
    (b4 : |b.hi.val| + |b.ihi.val| ≤ 4) {e : ℤ} (e0 : -96 ≤ e) (e1 : e ≤ 0) (br : Upto b.rad (2 ^ e)) :
    Upto x.rad (2 ^ (e + 4)) ∧ x.hi.IsFin ∧ x.ihi.IsFin := by
  unfold short_product at h
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_any, Prog.mem_pure] at h
  obtain ⟨-, -, after, hafter, mark, -, rfl⟩ := h
  set before := twoBlocks (isC .complex) (isC .complex) (flat A) (flat B) (1 * 1) (1 * 1) with hbefore
  unfold shortKernels at hafter
  rw [if_neg (by omega)] at hafter
  unfold twoPass at hafter
  simp only [Prog.mem_bind, Prog.mem_require] at hafter
  obtain ⟨-, -, hl⟩ := hafter
  set T := tileCall .complex .complex 1 1 1 a_rs a_ks false with hT
  have small : T.depth < 64 := show 1 < 64 by norm_num
  rw [if_pos (Or.inr small)] at hl
  have nrow : T.nrow = 1 := by rw [hT]; rfl
  have ncol : T.ncol = 1 := by rw [hT]; rfl
  have kdepth : T.depth = 1 := by rw [hT]; rfl
  have gx : (T.nrow + 15) / 16 = 1 := by rw [nrow]
  have gy : (T.ncol + 63) / 64 = 1 := by rw [ncol]
  rw [gx, gy] at hl
  unfold launch at hl
  simp only [Prog.mem_bind, Prog.mem_each] at hl
  obtain ⟨writes, hw, hr⟩ := hl
  -- the two factors in the memory
  have fa : flat A 0 = a := by rw [← ea]; exact flat_at A 0 0
  have fb : flat B 0 = b := by rw [← eb]; exact flat_at B 0 0
  have row : T.a_row 0 0 + ((0 : ℕ) : ℤ) * T.a_ks = ((0 : ℕ) : ℤ) := by simp [TileCall.a_row, hT, tileCall]
  have col : T.b_col 0 0 + ((0 : ℕ) : ℤ) * T.b_ks = ((0 : ℕ) : ℤ) := by simp [TileCall.b_col, hT, tileCall]
  have factors : T.Factors 1 before (fun _ _ _ => X 0 0) fun _ _ _ => Y 0 0 := by
    refine ⟨fun z hz i (hi : i < 1) k (hk : k < 1) => ?_, fun z hz j (hj : j < 1) k (hk : k < 1) => ?_⟩
    · obtain rfl : z = 0 := by omega
      obtain rfl : i = 0 := by omega
      obtain rfl : k = 0 := by omega
      rw [row]
      exact StoredLow.of_stored (stored_block (k := .complex) (twoBlocks_left _ _ _ _ _ _)
        (show 0 < 1 * 1 by norm_num) (flat_at A 0 0) (hX 0 0))
    · obtain rfl : z = 0 := by omega
      obtain rfl : j = 0 := by omega
      obtain rfl : k = 0 := by omega
      rw [col]
      exact StoredLow.of_stored (stored_block (k := .complex) (twoBlocks_right _ _ _ _ _ _)
        (show 0 < 1 * 1 by norm_num) (flat_at B 0 0) (hY 0 0))
  obtain ⟨ball, hwr, hres, -⟩ := (tile_product.contract M T (Or.inl rfl) (z := 0) (count := 1) Nat.one_pos
    (show 1 < 2 ^ 20 by norm_num) factors (hw (0, 0))).1
  have owns : T.Owns whole_form 0 0 0 0 := ⟨show 0 < 1 by norm_num, show 0 < 1 by norm_num, rfl, rfl⟩
  have only : ∀ i j, T.Owns whole_form 0 0 i j → i = 0 ∧ j = 0 := fun i j o => by
    have h1 : i < 1 := o.1
    have h2 : j < 1 := o.2.1
    omega
  have res := hres 0 0 owns
  unfold TileCall.EntryResult at res
  have p0 : T.place 0 0 0 = 0 := by simp [TileCall.place]
  have mem : ∀ w, w ∈ writes (0, 0) ↔ w ∈ storeAs T.cx T.out 0 (ball 0 0) := fun w => by
    rw [hwr w]
    constructor
    · rintro ⟨i, j, o, m⟩
      obtain ⟨rfl, rfl⟩ := only i j o
      rwa [p0] at m
    · exact fun m => ⟨0, 0, owns, by rwa [p0]⟩
  -- the addresses of one ball are different
  have fn : ∀ w ∈ storeAs T.cx T.out 0 (ball 0 0), ∀ v ∈ storeAs T.cx T.out 0 (ball 0 0), w.1 = v.1 → w.2 = v.2 := by
    have c : T.cx = true := rfl
    have o : T.out = outArr 10 1 := by
      rw [hT]
      show outArr (5 * ((1 * 1 : ℕ) : ℤ) + 5 * ((1 * 1 : ℕ) : ℤ)) (1 * 1) = outArr 10 1
      norm_num
    intro w hw' v hv' same
    rw [c, o] at hw' hv'
    simp only [storeAs, if_true, (store_ball_C.contract _ _ _).1, List.mem_cons, List.not_mem_nil, or_false, outArr]
      at hw' hv'
    rcases hw' with rfl | rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; simp only at same; omega)
  have stored : ∀ w ∈ storeAs T.cx T.out 0 (ball 0 0), after w.1 = w.2 := by
    intro w hw'
    obtain ⟨found, -, h2⟩ := hr
    rcases h2 w.1 with ⟨t, m⟩ | ⟨-, nw⟩
    · obtain rfl : t = (0, 0) := Subsingleton.elim (α := Fin 1 × Fin 1) _ _
      exact fn (w.1, after w.1) ((mem _).1 m) w hw' rfl
    · exact absurd ((mem w).2 hw') (nw (0, 0) w.2)
  have loaded : load_as_complex true after T.out.toRead 0 = ball 0 0 := by
    rw [(load_as_complex.contract _ _ _ _).1, if_pos rfl]
    exact (store_ball_C.contract T.out 0 (ball 0 0)).2 after stored
  have ex' : x = ball 0 0 := by
    rw [← ex, ← loaded]
    rfl
  -- the radius is that of the first pass
  set t := thread_ball M T whole_form 0 0 0 before 0 0 0 0 with ht
  have same : (ball 0 0).rad = t.rad := by
    have h0 := hw (0, 0)
    change writes (0, 0) ∈ tile_product M T whole_form 0 0 0 before at h0
    unfold tile_product at h0
    have nosplit : whole_form.split_k = false := rfl
    simp only [nosplit, Bool.false_eq_true, if_false, Prog.mem_pure] at h0
    have item : (T.place 0 0 0, t) ∈ block_items T whole_form 0 0 0 (List.range 4)
        (thread_ball M T whole_form 0 0 0 before) :=
      (mem_block_items _ _ _ _ _ _ _ _).2 ⟨0, List.mem_range.2 (by norm_num), 0, by norm_num, 0,
        show 0 < 4 by norm_num, 0, show 0 < 2 by norm_num, show 0 < 1 by norm_num, show 0 < 1 by norm_num, rfl⟩
    have m1 : (T.out.rad + 0, t.rad) ∈ writes (0, 0) := by
      rw [h0]
      refine (mem_block_writes _ _ _ _).2 ⟨_, item, ?_⟩
      rw [p0]
      exact (mem_store_words _ _ _ _ _).2 (Or.inl rfl)
    exact fn (T.out.rad + 0, (ball 0 0).rad) ((mem_store_words _ _ _ _ _).2 (Or.inl rfl)) _ ((mem _).1 m1) rfl
  -- the values that the first pass reads
  have mems : before 0 = a.hi ∧ before 1 = a.ihi ∧ before 4 = a.rad ∧ before 5 = b.hi ∧ before 6 = b.ihi ∧
      before 9 = b.rad := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hbefore, twoBlocks, word, isC, fa, fb]
  obtain ⟨m0, m1, m4, m5, m6, m9⟩ := mems
  have la : load_size M T.ca before T.a (0 + ((0 : ℕ) : ℤ) * T.a_ks) = (M.add_ru a.hi.abs a.ihi.abs, a.rad) := by
    have c : T.ca = true := rfl
    have o : T.a = inArr 0 1 := rfl
    simp [load_size, c, o, inArr, readOr0, m0, m1, m4]
  have lb : load_size M T.cb before T.b (0 + ((0 : ℕ) : ℤ) * T.b_ks) = (M.add_ru b.hi.abs b.ihi.abs, b.rad) := by
    have c : T.cb = true := rfl
    have o : T.b = inArr 5 1 := by
      rw [hT]
      show inArr (5 * ((1 * 1 : ℕ) : ℤ)) (1 * 1) = inArr 5 1
      norm_num
    simp [load_size, c, o, inArr, readOr0, m5, m6, m9]
  set am := M.add_ru a.hi.abs a.ihi.abs with ham
  set bm := M.add_ru b.hi.abs b.ihi.abs with hbm
  set m := M.fma_ru am bm float64Zero with hm
  set r := M.fma_ru (mid_bound M am) b.rad
    (M.fma_ru a.rad (M.add_ru (mid_bound M bm) b.rad) float64Zero) with hr'
  have trad : t.rad = entry_radius M m r (grid_exponent_uncapped m) (grid_sigma (grid_exponent_uncapped m))
      (grid_error_factor M true true 1) := by
    have pa : a_at T 0 (row0 whole_form 0 0) 0 = 0 := by simp [a_at, row0, whole_form, hT, tileCall]
    have pb : b_at T 0 (col0 whole_form 0 0) 0 = 0 := by simp [b_at, col0, whole_form, hT, tileCall]
    have kk : List.range' (k_begin whole_form T.depth 0) (k_end whole_form T.depth 0 - k_begin whole_form T.depth 0)
        = [0] := by rw [kdepth]; rfl
    have s : size_pass M T before 0 0 (List.range' (k_begin whole_form T.depth 0)
        (k_end whole_form T.depth 0 - k_begin whole_form T.depth 0)) = (m, r) := by
      rw [kk]
      unfold size_pass
      rw [List.foldl_cons, List.foldl_nil]
      unfold size_step
      simp only [la, lb]
      rfl
    rw [ht]
    unfold thread_ball part_ball
    rw [pa, pb]
    simp only [s]
    rfl
  -- bounds
  have zero : Upto float64Zero 0 := ⟨trivial, val_float64Zero.ge, val_float64Zero.le⟩
  have abs_upto : ∀ y : Float64Val, y.IsFin → Upto y.abs |y.val| := fun y f =>
    ⟨isFin_abs_iff.2 f, by rw [val_abs]; exact abs_nonneg _, (val_abs y).le⟩
  have uam : Upto am (2 ^ (0 : ℤ)) :=
    add_ru_upto M (abs_upto _ ah) (abs_upto _ ai) (by simpa using a1) (by norm_num) (by norm_num)
  have ubm : Upto bm (2 ^ (2 : ℤ)) :=
    add_ru_upto M (abs_upto _ bh) (abs_upto _ bi) (b4.trans (by norm_num)) (by norm_num) (by norm_num)
  have um : Upto m (2 ^ (2 : ℤ)) := fma_ru_upto M uam ubm zero (by norm_num) (by norm_num) (by norm_num)
  have p52 : Upto float64Pow2Neg52 (2 ^ (-52 : ℤ)) := ⟨trivial, zpow_nonneg (by norm_num) _, le_rfl⟩
  have uma : Upto (mid_bound M am) (2 ^ (1 : ℤ)) := by
    rw [mid_bound_def]
    exact fma_ru_upto M uam p52 uam (by norm_num) (by norm_num) (by norm_num)
  have umb : Upto (mid_bound M bm) (2 ^ (3 : ℤ)) := by
    rw [mid_bound_def]
    exact fma_ru_upto M ubm p52 ubm (by norm_num) (by norm_num) (by norm_num)
  have pe : (2 : ℝ) ^ (-96 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ one_le_two e0
  have pe1 : (2 : ℝ) ^ e ≤ 1 := by simpa using zpow_le_zpow_right₀ (one_le_two (α := ℝ)) e1
  have pk : ∀ k : ℤ, (2 : ℝ) ^ (e + k) = 2 ^ e * 2 ^ k := fun k => zpow_add₀ two_ne_zero _ _
  have ubb : Upto (M.add_ru (mid_bound M bm) b.rad) (2 ^ (4 : ℤ)) :=
    add_ru_upto M umb br (by norm_num; linarith) (by norm_num) (by norm_num)
  have ar0 : Upto a.rad 0 := by rw [a0]; exact zero
  have uin : Upto (M.fma_ru a.rad (M.add_ru (mid_bound M bm) b.rad) float64Zero) (2 ^ (-1074 : ℤ)) :=
    fma_ru_upto M ar0 ubb zero (by rw [zero_mul, zero_add]; exact zpow_nonneg (by norm_num) _) (by norm_num)
      (by norm_num)
  have ur : Upto r (2 ^ (e + 2)) := by
    refine fma_ru_upto M uma br uin ?_ (by omega) (by omega)
    have t1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-96 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    have t2 : (0 : ℝ) ≤ 2 ^ e := zpow_nonneg (by norm_num) _
    rw [pk 2, zpow_one, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
    linarith
  have m4' : m.val ≤ 4 := um.2.2.trans (by norm_num)
  have unc : grid_exponent_uncapped m ≤ 1027 := by
    have field : float64ExpField |m.val| ≤ 1025 := by
      rw [abs_of_nonneg um.2.1]
      unfold float64ExpField
      split_ifs with tiny
      · norm_num
      · have pos : 0 < m.val := lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) _) (not_lt.1 tiny)
        have l := Int.log_mono_right (b := 2) pos (show m.val ≤ ((2 : ℕ) : ℝ) ^ (2 : ℤ) by norm_num; exact m4')
        rw [Int.log_zpow (R := ℝ) (show 1 < 2 by norm_num)] at l
        omega
    have key : ∀ y : Float64Val, y.IsFin → float64ExpField |y.val| ≤ 1025 → grid_exponent_uncapped y ≤ 1027 := by
      intro y f le
      obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin f
      change max (float64ExpField |v| + 2) 173 ≤ 1027
      change float64ExpField |v| ≤ 1025 at le
      omega
    exact key m um.1 field
  have unc1 : 1 ≤ grid_exponent_uncapped m :=
    le_trans (by norm_num) (le_max_right _ (173 : ℤ))
  have usig : Upto (grid_sigma (grid_exponent_uncapped m)) (2 ^ (4 : ℤ)) := by
    obtain ⟨f, v⟩ := grid_sigma.result unc1
    refine ⟨f, ?_, ?_⟩
    · rw [v]; exact zpow_nonneg (by norm_num) _
    · rw [v]; exact zpow_le_zpow_right₀ one_le_two (by omega)
  have uc : Upto (grid_error_factor M true true 1) (2 ^ (-98 : ℤ)) := by
    obtain ⟨f, v⟩ := grid_error_factor.result M true true (n := 1) (by norm_num)
    refine ⟨f, ?_, ?_⟩
    · rw [v]; positivity
    · rw [v]; norm_num
  have p1000 : Upto float64Pow2Neg1000 (2 ^ (-1000 : ℤ)) := ⟨trivial, zpow_nonneg (by norm_num) _, le_rfl⟩
  have t0 : (0 : ℝ) ≤ 2 ^ e := zpow_nonneg (by norm_num) _
  have last : ∀ s : Float64Val, Upto s (2 ^ (4 : ℤ)) →
      Upto (M.add_ru (M.fma_ru s (grid_error_factor M true true 1) r) float64Pow2Neg1000) (2 ^ (e + 4)) := by
    intro s us
    have t1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-96 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    have t2 : (2 : ℝ) ^ (4 : ℤ) * 2 ^ (-98 : ℤ) = 4 * 2 ^ (-96 : ℤ) := by norm_num
    have l : (2 : ℝ) ^ (e + 3) + 2 ^ (-1000 : ℤ) ≤ 2 ^ (e + 4) := by
      rw [pk 3, pk 4, show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num, show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num]
      linarith
    refine add_ru_upto M (α := 2 ^ (e + 3)) ?_ p1000 l (by omega) (by omega)
    refine fma_ru_upto M us uc ur ?_ (by omega) (by omega)
    rw [t2, pk 2, pk 3, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num, show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
    linarith
  have z4 : Upto float64Zero (2 ^ (4 : ℤ)) :=
    ⟨trivial, val_float64Zero.ge, val_float64Zero.le.trans (zpow_nonneg (by norm_num) _)⟩
  have urad : Upto t.rad (2 ^ (e + 4)) := by
    rw [trad]
    unfold entry_radius
    split_ifs with z big zm
    · exact ⟨trivial, val_float64Zero.ge, val_float64Zero.le.trans (zpow_nonneg (by norm_num) _)⟩
    · omega
    · exact last _ z4
    · exact last _ usig
  have fr : (ball 0 0).rad.IsFin := by rw [same]; exact urad.1
  obtain ⟨w1, w2, -⟩ := res.words fr
  rw [ex', same]
  exact ⟨urad, w1, w2⟩

/-- An enclosing complex ball with finite words: its high words against the number and the radius. -/
private lemma hi_le {x : ComplexBall} {z : ℂ} (h : EnclosesC x z) (hr : x.rad.IsFin) (hh : x.hi.IsFin)
    (hi : x.ihi.IsFin) : |x.hi.val| ≤ 2 * (|z.re| + x.rad.val) ∧ |x.ihi.val| ≤ 2 * (|z.im| + x.rad.val) ∧
    x.lo.IsFin ∧ |x.lo.val| ≤ |x.hi.val| := by
  obtain ⟨f1, -, l1, l2, d⟩ := h.finite hr hh hi
  have u2 : 2 * u ≤ 1 / 2 := by rw [u_eq]; norm_num
  have part : ∀ {p q s : ℝ}, |q| ≤ 2 * u * |p| → |s - (p + q)| ≤ x.rad.val → |p| ≤ 2 * (|s| + x.rad.val) ∧
      |q| ≤ |p| := by
    intro p q s lq ds
    have q2 : |q| ≤ 1 / 2 * |p| := lq.trans (mul_le_mul_of_nonneg_right u2 (abs_nonneg _))
    have t1 : |p + q| ≤ |s| + x.rad.val := by
      have t := abs_sub_abs_le_abs_sub (p + q) s
      rw [abs_sub_comm] at t
      linarith
    have t2 : |p| - |q| ≤ |p + q| := by
      have t := abs_sub_abs_le_abs_sub p (-q)
      rwa [abs_neg, sub_neg_eq_add] at t
    exact ⟨by linarith, q2.trans (by linarith [abs_nonneg p])⟩
  have re := (Complex.abs_re_le_norm _).trans d
  have im := (Complex.abs_im_le_norm _).trans d
  rw [Complex.sub_re] at re
  rw [Complex.sub_im] at im
  exact ⟨(part l1 re).1, (part l2 im).1, f1, (part l1 re).2⟩

/-- One row and one column: the bound of the one entry is a result. -/
private lemma one_mem (M : ArithModel) {k : Kind} (E : BallMat k 1 1) {b : Float64Val}
    (hb : M.mul_rn (M.add_rn (M.mul_rn (magnitude M (E 0 0).hi) (lit M (1 + 2 ^ (-50 : ℤ)))) (E 0 0).rad)
      (lit M (1 + 2 ^ (-50 : ℤ))) = b) (fin : b.IsFin) : b ∈ _largest_line_sum M E := by
  have s0 : ∀ x : Fin 1 → Float64Val, x 0 = b → b ∈ torch.sum M x := fun x hx =>
    Or.inl ⟨.leaf b, by simp [OutsideFactsV2.SumTree.leafVals, hx], rfl⟩
  have refl : Float64Val.le b b := by
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fin
    show v ≤ v
    exact le_rfl
  have m0 : ∀ {m : ℕ} (x : Fin (m + 1) → Float64Val), (∀ i, x i = b) → b ∈ torch.max x :=
    fun x hx => ⟨⟨0, (hx 0).symm⟩, Or.inr fun i => by rw [hx i]; exact refl⟩
  have e : ∀ i j : Fin 1, M.mul_rn (M.add_rn (M.mul_rn (magnitude M (E i j).hi) (lit M (1 + 2 ^ (-50 : ℤ)))) (E i j).rad)
      (lit M (1 + 2 ^ (-50 : ℤ))) = b := fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact hb
  rw [_largest_line_sum_def]
  simp only [Prog.mem_bind, Prog.mem_each]
  exact ⟨fun _ => b, fun j => s0 _ (e 0 j), _, m0 _ fun _ => rfl, fun _ => b, fun i => s0 _ (e i 0), _,
    m0 _ fun _ => rfl, m0 _ fun i => by fin_cases i <;> rfl⟩

/-- The assumptions of `closing_factor.contract` can hold together, and the test can pass without a fault:
order 1, `G` the point 1, `X = 1`; with every backend object (the order is 1, so the short way is taken and no table is
read). This is a run of the model. The model leaves the mark open where a factor fails the test of the low words. The
factors `L` have low words 0; that the second product's right factor passes the test is conclusion 3 of `tile_product`
(by reading, the statement does not need it). -/
theorem closing_factor.exists_result (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool)
    (smw : ℕ) :
    ∃ (G L : BallMat .complex 1 1) (X : Matrix (Fin 1) (Fin 1) ℂ) (eps : Float64Val),
      EnclosesMat G X ∧ X.IsHermitian ∧ (L, eps, false) ∈ closing_factor M S dispatch smw G := by
  let one : Arr .complex 1 1 := fun _ _ => (float64One, float64Zero)
  have one_val : ∀ i j, (one i j).val = 1 := fun _ _ => Complex.ext rfl rfl
  obtain ⟨d1, d2, -⟩ := BallBackend.data.contract one
  have neg0 : float64Zero.neg = float64Zero :=
    eq_of_isFin_val trivial trivial (by rw [val_neg]; simp [val_float64Zero])
  have adj : BallBackend.adjoint (BallBackend.data one) = BallBackend.data one := by
    funext i j
    rw [BallBackend.adjoint_def, d1, d1]
    change (⟨float64One, float64Zero, float64Zero.neg, float64Zero.neg, float64Zero⟩ : ComplexBall) = _
    rw [neg0]; rfl
  set L : BallMat .complex 1 1 := BallBackend.data one with hL
  set p : ComplexBall := ⟨float64One, float64Zero, float64Zero, float64Zero, float64Zero⟩ with hp
  have eL : (L 0 0 : ComplexBall) = p := by rw [d1]; rfl
  have v1 : float64One.val = 1 := by simp [float64One, Float64Val.val]
  have p1 : |p.hi.val| + |p.ihi.val| ≤ 1 := by
    show |float64One.val| + |float64Zero.val| ≤ 1
    rw [v1, val_float64Zero]; norm_num
  -- `Q = G L^H`
  obtain ⟨Q, hQ⟩ : ∃ Q, (Q, false) ∈ BallBackend.mm M S dispatch smw L L :=
    exists_mm M dispatch smw _ L L (Or.inl (by simp [isC])) (fun h => absurd h (by omega))
  have cQ := (mm.contract M dispatch smw _ L L (Or.inl (by simp [isC])) hQ rfl _ _ d2 d2).1
  have sQ : (Q, false) ∈ short_product M .complex .complex 1 1 1 (flat L) (flat L) 1 1 false
      (Normalised L ∧ Normalised L) := by
    have h := hQ
    unfold BallBackend.mm mm at h
    rwa [if_pos (show mm_short .complex .complex dispatch smw 1 1 1 from Or.inl (by simp [isC]))] at h
  set q : ComplexBall := Q 0 0 with hq
  obtain ⟨qr, qh, qi⟩ := one_by_one M L L 1 1 _ sQ d2 d2 p p q eL eL hq.symm rfl trivial trivial p1 trivial trivial
    (p1.trans (by norm_num)) (e := -96) le_rfl (by norm_num)
    ⟨trivial, val_float64Zero.ge, val_float64Zero.le.trans (zpow_nonneg (by norm_num) _)⟩
  have one00 : (one.exact * one.exact) 0 0 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    show (one 0 0).val * (one 0 0).val = 1
    rw [one_val 0 0, mul_one]
  have qe : EnclosesC q 1 := by
    have h := cQ 0 0
    rw [one00] at h
    exact h
  obtain ⟨qh2, qi2, -⟩ := hi_le qe qr.1 qh qi
  rw [Complex.one_re, abs_one] at qh2
  rw [Complex.one_im, abs_zero] at qi2
  have q5 : q.rad.val ≤ 1 / 4 := qr.2.2.trans (by norm_num)
  have q4 : |q.hi.val| + |q.ihi.val| ≤ 4 := by linarith
  -- `P = L Q`
  obtain ⟨P, hP⟩ : ∃ P, (P, false) ∈ BallBackend.mm M S dispatch smw L Q :=
    exists_mm M dispatch smw _ L Q (Or.inl (by simp [isC, Kind.join])) (fun h => absurd h (by omega))
  have cP := (mm.contract M dispatch smw _ L Q (Or.inl (by simp [isC, Kind.join])) hP rfl _ _ d2 cQ).1
  have sP : (P, false) ∈ short_product M .complex .complex 1 1 1 (flat L) (flat (k := .complex) Q) 1 1 false
      (Normalised L ∧ Normalised Q) := by
    have h := hP
    unfold BallBackend.mm mm at h
    rwa [if_pos (show mm_short .complex (Kind.join .complex .complex) dispatch smw 1 1 1 from
      Or.inl (by simp [isC, Kind.join]))] at h
  set pr : ComplexBall := P 0 0 with hpr
  obtain ⟨rr, rh, ri⟩ := one_by_one M L Q 1 1 _ sP d2 cQ p q pr eL hq.symm hpr.symm rfl trivial trivial p1 qh qi q4
    (e := -96 + 4) (by norm_num) (by norm_num) qr
  have pone : (one.exact * (one.exact * one.exact)) 0 0 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, one00, mul_one]
    exact one_val 0 0
  have pe : EnclosesC pr 1 := by
    have h := cP 0 0
    rw [pone] at h
    exact h
  obtain ⟨ph2, pi2, pl, pll⟩ := hi_le pe rr.1 rh ri
  rw [Complex.one_re, abs_one] at ph2
  -- `E = P - 1`
  obtain ⟨n, hn⟩ : ∃ n : RealBall, n = ball_neg_R (BallBackend.data (eye 1) 0 0) := ⟨_, rfl⟩
  have en : (BallBackend.data (eye 1) 0 0 : RealBall) = ⟨float64One, float64Zero, float64Zero⟩ := by
    rw [(BallBackend.data.contract (eye 1)).1, show eye 1 0 0 = float64One from if_pos rfl]; rfl
  have nw : n.hi = float64One.neg ∧ n.lo = float64Zero ∧ n.rad = float64Zero := by
    have c := (ball_neg_R.contract (BallBackend.data (eye 1) 0 0)).1
    rw [← hn, en] at c
    exact ⟨c.1, c.2.1.trans neg0, c.2.2⟩
  set E : BallMat .complex 1 1 := fun _ _ => ball_add_CR M pr n with hE
  have evE : E ∈ BallBackend.evaluate M true P (BallBackend.data (eye 1)) := by
    intro i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine ⟨false, ?_⟩
    show ball_add_CR M pr n = _
    rw [hn]
    rfl
  have eE := (BallBackend.evaluate.contract M true evE).1 _ _ cP (BallBackend.data.contract (eye 1)).2.1 0 0
  rw [if_pos rfl, Matrix.sub_apply, pone, eye_exact, Matrix.one_apply_eq, sub_self] at eE
  change EnclosesC (ball_add_CR M pr n) 0 at eE
  set d : ComplexBall := ball_add_CR M pr n with hd
  have nf : n.hi.IsFin := by rw [nw.1]; exact isFin_neg_iff.2 trivial
  have nv : |n.hi.val| = 1 := by rw [nw.1, val_neg, abs_neg, v1, abs_one]
  have di : d.ihi = pr.ihi := (ball_add_CR.contract M pr n).2.2.2.2.2.1
  have r5 : pr.rad.val ≤ 1 / 4 := rr.2.2.trans (by norm_num)
  have drad : Upto d.rad (2 ^ (-87 : ℤ)) := by
    have e : d.rad = M.fma_ru (M.add_ru pr.hi.abs (mag_R n)) float64Pow2Neg104 (M.add_ru pr.rad n.rad) := by
      rw [hd, ball_add_CR_def]
    have a1 : Upto pr.hi.abs 4 := ⟨isFin_abs_iff.2 rh, by rw [val_abs]; exact abs_nonneg _, by
      rw [val_abs]; linarith⟩
    have a2 : Upto (mag_R n) 1 := by
      rw [mag_R_def]
      exact ⟨isFin_abs_iff.2 nf, by rw [val_abs]; exact abs_nonneg _, by rw [val_abs, nv]⟩
    have s1 : Upto (M.add_ru pr.hi.abs (mag_R n)) (2 ^ (3 : ℤ)) :=
      add_ru_upto M a1 a2 (by norm_num) (by norm_num) (by norm_num)
    have s2 : Upto (M.add_ru pr.rad n.rad) (2 ^ (-88 : ℤ)) := by
      rw [nw.2.2]
      refine add_ru_upto M (β := 0) rr ⟨trivial, val_float64Zero.ge, val_float64Zero.le⟩ ?_ (by norm_num) (by norm_num)
      norm_num
    have c104 : Upto float64Pow2Neg104 (2 ^ (-104 : ℤ)) := ⟨trivial, zpow_nonneg (by norm_num) _, le_rfl⟩
    rw [e]
    exact fma_ru_upto M s1 c104 s2 (by norm_num) (by norm_num) (by norm_num)
  have dhf : d.hi.IsFin := by
    have e : d.hi = (pair_sum M pr.hi pr.lo n.hi n.lo).1 := by rw [hd, ball_add_CR_def]
    have w1 : Within pr.hi 4 := ⟨rh, by linarith⟩
    have w2 : Within pr.lo 4 := ⟨pl, pll.trans w1.2⟩
    have w3 : Within n.hi 1 := ⟨nf, nv.le⟩
    have w4 : Within n.lo 0 := by rw [nw.2.1]; exact ⟨trivial, by rw [val_float64Zero, abs_zero]⟩
    have s : Within (M.add_rn pr.hi n.hi) (2 ^ (3 : ℤ)) :=
      add_rn_within M w1 w3 (by norm_num) (by norm_num) (by norm_num)
    have bv : Within (M.sub_rn (M.add_rn pr.hi n.hi) pr.hi) (2 ^ (4 : ℤ)) :=
      sub_rn_within M s w1 (by norm_num) (by norm_num) (by norm_num)
    have av : Within (M.sub_rn (M.add_rn pr.hi n.hi) (M.sub_rn (M.add_rn pr.hi n.hi) pr.hi)) (2 ^ (5 : ℤ)) :=
      sub_rn_within M s bv (by norm_num) (by norm_num) (by norm_num)
    have da := sub_rn_within M w1 av (e := 6) (by norm_num) (by norm_num) (by norm_num)
    have db := sub_rn_within M w3 bv (e := 6) (by norm_num) (by norm_num) (by norm_num)
    have er := add_rn_within M da db (e := 7) (by norm_num) (by norm_num) (by norm_num)
    have ls := add_rn_within M w2 w4 (e := 3) (by norm_num) (by norm_num) (by norm_num)
    have v := add_rn_within M er ls (e := 8) (by norm_num) (by norm_num) (by norm_num)
    have res := add_rn_within M s v (e := 9) (by norm_num) (by norm_num) (by norm_num)
    rw [e, pair_sum_eq_old]
    exact res.1
  have dif : d.ihi.IsFin := by rw [di]; exact ri
  obtain ⟨dh2, di2, -⟩ := hi_le eE drad.1 dhf dif
  rw [Complex.zero_re, abs_zero, zero_add] at dh2
  rw [Complex.zero_im, abs_zero, zero_add] at di2
  -- the line sum and the test
  set up := lit M (1 + 2 ^ (-50 : ℤ)) with hup
  have wup : Within up (2 ^ (1 : ℤ)) :=
    rn_within M (by rw [abs_of_nonneg (by positivity)]; norm_num) (by norm_num) (by norm_num)
  have t87 : 2 * (2 : ℝ) ^ (-87 : ℤ) = 2 ^ (-86 : ℤ) := by norm_num
  have wa : Within d.hi.abs (2 ^ (-86 : ℤ)) :=
    ⟨isFin_abs_iff.2 dhf, by rw [val_abs, abs_abs]; linarith [drad.2.2]⟩
  have wb : Within d.ihi.abs (2 ^ (-86 : ℤ)) :=
    ⟨isFin_abs_iff.2 dif, by rw [val_abs, abs_abs]; linarith [drad.2.2]⟩
  have wd : Within d.rad (2 ^ (-87 : ℤ)) := ⟨drad.1, by rw [abs_of_nonneg drad.2.1]; exact drad.2.2⟩
  have mag := add_rn_within M wa wb (e := -85) (by norm_num) (by norm_num) (by norm_num)
  have s1 := mul_rn_within M mag wup (e := -84) (by norm_num) (by norm_num) (by norm_num)
  have s2 := add_rn_within M s1 wd (e := -83) (by norm_num) (by norm_num) (by norm_num)
  have s3 := mul_rn_within M s2 wup (e := -82) (by norm_num) (by norm_num) (by norm_num)
  set r := M.mul_rn (M.add_rn (M.mul_rn (M.add_rn d.hi.abs d.ihi.abs) up) d.rad) up with hr
  have rmem : r ∈ _largest_line_sum M E := one_mem M E rfl s3.1
  have w30 : Within (lit M (1 + 2 ^ (-30 : ℤ))) (2 ^ (1 : ℤ)) :=
    rn_within M (by rw [abs_of_nonneg (by positivity)]; norm_num) (by norm_num) (by norm_num)
  have s4 := mul_rn_within M s3 w30 (e := -81) (by norm_num) (by norm_num) (by norm_num)
  have test : (M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))).lt (lit M (1 / 10 ^ 6)) := by
    obtain ⟨f6, v6⟩ := lit_val M (x := 1 / 10 ^ 6) (by
      rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax)
    have low : (2 : ℝ) ^ (-20 : ℤ) ≤ M.rn (1 / 10 ^ 6) :=
      le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) (by norm_num)
    have lt : (M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ)))).val < (lit M (1 / 10 ^ 6)).val := by
      rw [v6]
      refine lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt s4.2 (lt_of_lt_of_le ?_ low))
      norm_num
    have key : ∀ y z : Float64Val, y.IsFin → z.IsFin → y.val < z.val → y.lt z := by
      intro y z fy fz h
      obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin fy
      obtain ⟨z, hz, rfl⟩ := exists_finite_of_isFin fz
      exact h
    exact key _ _ s4.1 f6 lt
  refine ⟨L, L, one.exact, M.mul_rn r (lit M (1 + 2 ^ (-30 : ℤ))), d2, ?_, ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply]
    change star (one j i).val = (one i j).val
    simp only [one_val, star_one]
  · rw [closing_factor_def]
    simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure, Prod.mk.injEq]
    refine ⟨one, trivial, one, trivial, (Q, false), ?_, (P, false), hP, E, evE, r, rmem, (), test, rfl, rfl, rfl⟩
    show (Q, false) ∈ BallBackend.mm M S dispatch smw L (BallBackend.adjoint L)
    rw [adj]
    exact hQ

end OneByOne

end cells.band_closing

#print axioms cells.band_closing._largest_line_sum.exists_result
#print axioms cells.band_closing._largest_line_sum.contract
#print axioms cells.band_closing._largest_line_sum.exists_example
#print axioms cells.band_closing.closing_factor.inputs_of_mirror
#print axioms cells.band_closing.closing_factor.contract
#print axioms cells.band_closing.closing_factor.exists_result
