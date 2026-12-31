import Audit.defect.defect
import Audit.orbit.box
import Audit.Common.BallExpr
import Audit.adjoint.second_model_sums
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# `adjoint/second_model.py`

Page: `second_model.md`. In Lean: `_upper_decimal`, `_cell`, and the two steps of `second_model_distance` that
calculate (lines 181-207 and 222-235). Outside Lean there: the two sweeps and the joining of their results
(lines 168-176, 209-216), and the mathematics that leads from the numbers to the norms (orthogonality in the azimuth,
`‖∇d‖ = ‖curl d‖`, the inequality between the three norms).

Used from other files: the library steps `upper_end`, `float_of`, `format17e` of `defect/defect.lean` (Arb and text),
`orbit.box.upper_end` with its contract, and the trees of ball operations of `Common/BallExpr.lean`.

Supporting theorems. RND-313 (`_upper_decimal`) is about the text with an added `1e-300`, which this function does not have.
RND-341 is about sums in `second_model_distance`; it says nothing about the balls of `_cell`. So neither is used.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.balls

namespace adjoint.second_model

/-! ## `_upper_decimal`, lines 152-154 -/

/-- `_upper_decimal`: the upper end of the ball as an exact number, rounded to a double, times the double `1 + 1e-14`,
written with 18 digits. The result is the value of the text; `none` for `inf` or `nan`. -/
noncomputable def _upper_decimal (M : ArithModel) (a : Arb) : Prog (Option ℚ) := do
  let y ← defect.defect.upper_end a
  let f ← defect.defect.float_of y
  defect.defect.format17e (M.mul_rn f (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14))))

theorem _upper_decimal.exists_result (M : ArithModel) (a : Arb) : ∃ r, r ∈ _upper_decimal M a := by
  have hy : ∃ y, y ∈ defect.defect.upper_end a :=
    ⟨a.mid + a.rad, le_rfl, le_add_of_nonneg_right (mul_nonneg (zpow_nonneg zero_le_two _) (abs_nonneg _))⟩
  exact Prog.exists_bind hy fun y _ => Prog.exists_bind (defect.defect.float_of.exists_result y) fun f _ =>
    defect.defect.format17e.exists_result _

/-- `_upper_decimal`. `U = mid + rad` is the upper end of the ball, assumed to be 0 or at least `2^-1022`. If the text is
a number `T`, then `T` is not below any number of the ball, and it is the text of a finite product with a finite float of
`U`. So a float or a product that is not finite gives no number (`inf` or `nan`). -/
theorem _upper_decimal.contract (M : ArithModel) (a : Arb)
    -- `second_model_distance` (:228-235): its section shows `U > 10^-200` in all eight calls (page `second_model.md`).
    (size : a.mid + a.rad = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ a.mid + a.rad)
    (r : Option ℚ) (out : r ∈ _upper_decimal M a) :
    ∀ T, r = some T → (∀ x, a.Contains x → x ≤ (T : ℝ)) ∧
      ∃ y f, y ∈ defect.defect.upper_end a ∧ f ∈ defect.defect.float_of y ∧ f.IsFin ∧
        (M.mul_rn f (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14)))).IsFin ∧
        r ∈ defect.defect.format17e (M.mul_rn f (M.add_rn (lit M 1) (lit M (1 / 10 ^ 14)))) := by
  intro T hT
  subst hT
  obtain ⟨y, hy, out⟩ := Prog.mem_bind.1 out
  obtain ⟨f, hf, out⟩ := Prog.mem_bind.1 out
  set c := M.add_rn (lit M 1) (lit M (1 / 10 ^ 14)) with hc
  set v := M.mul_rn f c with hv
  have vfin : v.IsFin := by
    by_contra h
    cases out.2 h
  obtain ⟨D, hD, err⟩ := out.1 vfin
  obtain rfl : T = D := Option.some.inj hD
  obtain ⟨ffin, cfin⟩ := mul_rn_isFin_args M vfin
  obtain ⟨ferr, fsign⟩ := hf ffin
  refine ⟨fun x hx => ?_, y, f, hy, hf, ffin, vfin, out⟩
  refine (Arb.Contains.le_upper hx).trans ?_
  set X := a.mid + a.rad with hX
  have X0 : 0 ≤ X := by
    rcases size with h | h
    · rw [h]
    · exact le_trans (zpow_nonneg zero_le_two _) h
  have hyX : X ≤ y := hy.1
  have y0 : 0 ≤ y := X0.trans hyX
  have f0 : 0 ≤ f.val := fsign y0
  have u0 := u_nonneg
  have big : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → |z| ≤ omegaMax := fun z z0 z1 => by
    rw [abs_of_nonneg z0]; exact z1.trans one_le_omegaMax
  have one := lit_val M (x := 1) (big _ zero_le_one le_rfl)
  have eps := lit_val M (x := 1 / 10 ^ 14) (big _ (by positivity) (by norm_num))
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 14 := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-50 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact h1.trans (by norm_num)
  have epslow : (1 - u) * (1 / 10 ^ 14) ≤ M.rn (1 / 10 ^ 14) := rn_ge_of_normal M normal
  have eps0 : 0 ≤ M.rn (1 / 10 ^ 14) := rn_nonneg M (by positivity)
  have cv : c.val = M.rn (1 + M.rn (1 / 10 ^ 14)) := by
    rw [hc, add_rn_val M (hc ▸ cfin), one.2, eps.2, rn_one]
  have clow : 1 + 89 * u ≤ c.val := by
    rw [cv]
    have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 + M.rn (1 / 10 ^ 14) :=
      le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ 0 by norm_num)) (by norm_num))
        (le_add_of_nonneg_right eps0)
    refine le_trans ?_ (rn_ge_of_normal M n1)
    have k : 1 + 89 * u ≤ (1 - u) * (1 + (1 - u) * (1 / 10 ^ 14)) := by rw [u_eq]; norm_num
    exact k.trans (mul_le_mul_of_nonneg_left (by linarith) one_sub_u_nonneg)
  have c0 : 0 ≤ c.val := le_trans (by positivity) clow
  have p0 : 0 ≤ f.val * c.val := mul_nonneg f0 c0
  have vv : v.val = M.rn (f.val * c.val) := mul_rn_val M vfin
  have v0 : 0 ≤ v.val := vv ▸ rn_nonneg M p0
  rw [abs_of_nonneg v0] at err
  have Tlow : (1 - 5 / 10 ^ 18) * v.val ≤ (T : ℝ) := by linarith [(abs_le.1 err).1]
  rcases size with h | h
  · rw [h]
    exact le_trans (mul_nonneg (by norm_num) v0) Tlow
  have yn : (2 : ℝ) ^ (-1022 : ℤ) ≤ y := h.trans hyX
  have hm : max (2 * u * |y|) etaMin = 2 * u * y := by
    rw [abs_of_nonneg y0]
    refine max_eq_left ?_
    have h1 : etaMin = 2 * u * (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [show (2 : ℝ) * u = 2 ^ (-52 : ℤ) by rw [u_eq]; norm_num, etaMin_eq,
        ← zpow_add₀ (two_ne_zero' ℝ)]
      norm_num
    rw [h1]; exact mul_le_mul_of_nonneg_left yn (by positivity)
  rw [hm] at ferr
  have fl : (1 - 2 * u) * y ≤ f.val := by linarith [(abs_le.1 ferr).1]
  have pl : (1 - 2 * u) * (1 + 89 * u) * y ≤ f.val * c.val := by
    have := mul_le_mul fl clow (by positivity) f0
    exact le_trans (le_of_eq (by ring)) this
  have k1 : (1 : ℝ) ≤ (1 - 2 * u) * (1 + 89 * u) := by rw [u_eq]; norm_num
  have pn : (2 : ℝ) ^ (-1022 : ℤ) ≤ f.val * c.val :=
    le_trans yn (le_trans (le_mul_of_one_le_left y0 k1) pl)
  have vl : (1 - u) * (f.val * c.val) ≤ v.val := vv ▸ rn_ge_of_normal M pn
  have k2 : (1 : ℝ) ≤ (1 - 5 / 10 ^ 18) * (1 - u) * ((1 - 2 * u) * (1 + 89 * u)) := by rw [u_eq]; norm_num
  calc X ≤ y := hyX
    _ ≤ (1 - 5 / 10 ^ 18) * (1 - u) * ((1 - 2 * u) * (1 + 89 * u)) * y := le_mul_of_one_le_left y0 k2
    _ = (1 - 5 / 10 ^ 18) * ((1 - u) * ((1 - 2 * u) * (1 + 89 * u) * y)) := by ring
    _ ≤ (1 - 5 / 10 ^ 18) * v.val :=
      mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left pl one_sub_u_nonneg) vl) (by norm_num)
    _ ≤ (T : ℝ) := Tlow

/-- The assumption of `_upper_decimal.contract` can hold: the ball `{0}`. -/
example : ∃ a : Arb, a.mid + a.rad = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ a.mid + a.rad :=
  ⟨⟨0, 0, le_rfl⟩, Or.inl (add_zero 0)⟩

/-! ## `_cell`, lines 110-145

`κ` are the keys, `γ` the cells. The two arrays of sums are one `table`: cell, group (0 for the group 3, 1 for the
group 15), key. -/

/-- One entry of `values` of `slot_values` in one block: the slot number, the columns of the piece with their keys
(`key_columns[start : start + width]`), and the balls of the slot at every node and column. -/
structure Piece (κ : Type) (nodes : ℕ) where
  slot : ℕ
  width : ℕ
  key : Fin width → κ
  ball : Fin nodes → Fin width → ComplexBall

/-- What one block of nodes gives: the number of its nodes, the balls of the weights `W`, of `q` and of `R`, and the
pieces in the order of the loop. -/
structure Block (κ : Type) where
  nodes : ℕ
  weight : Fin nodes → RealBall
  q : Fin nodes → RealBall
  r : Fin nodes → RealBall
  pieces : List (Piece κ nodes)

/-- The group of a slot: `f = 3` if `slot < 6`, else `f = 15`. -/
def group (slot : ℕ) : Fin 2 := if slot < 6 then 0 else 1

/-- The first slot of the group. -/
def first (slot : ℕ) : ℕ := if slot < 6 then 3 else 15

/-- `_square_program`, lines 69-77: the energy `(Re a)^2 + (Im a)^2` times `w`, and for `R^-2` times `(1/r)(1/r)`. -/
def square_program {ι : Type} (with_r : Bool) (a : BallArr .complex ι) (w r : BallArr .real ι) :
    BallExpr ι .real :=
  let A : BallExpr ι .complex := .leaf a
  let energy : BallExpr ι .real :=
    .mul (.add (.mul (.re A) (.re A)) (.mul (.im A) (.im A))) (.leaf w)
  if with_r then .mul energy (.mul (.inv (.leaf r)) (.inv (.leaf r))) else energy

/-- Line 136-137: the weight, times `q` for every slot but the first of its group. -/
noncomputable def weight_of {κ : Type} (M : ArithModel) (B : Block κ) (slot : ℕ) : Fin B.nodes → RealBall :=
  fun n => if first slot < slot then ball_mul_RR M (B.weight n) (B.q n) else B.weight n

/-- Line 142: the ball that the kernel computes at one node and one column of a piece. -/
noncomputable def term_ball {κ : Type} (M : ArithModel) (keepLow : Bool) (B : Block κ) (P : Piece κ B.nodes)
    (p : Fin B.nodes × Fin P.width) : RealBall :=
  (square_program (decide (P.slot < 6)) (fun p => P.ball p.1 p.2) (fun p => weight_of M B P.slot p.1)
    (fun p => B.r p.1)).eval M keepLow p

/-- One turn of the loop over the pieces, lines 130-143. Slots below 3 are skipped. The upper ends are summed over the
nodes, and `+=` adds the sum to the entry of each key of the piece. -/
noncomputable def _cell.step {κ γ : Type} [DecidableEq γ] (M : ArithModel) (keepLow : Bool) (cell : γ)
    (table : γ → Fin 2 → κ → Float64Val) (x : Σ B : Block κ, Piece κ B.nodes) :
    Prog (γ → Fin 2 → κ → Float64Val) :=
  if x.2.slot < 3 then pure table
  else do
    let s ← Prog.each fun col : Fin x.2.width =>
      Assume.torch.sum M fun n => orbit.box.upper_end M (term_ball M keepLow x.1 x.2 (n, col))
    pure (Function.update table cell (Function.update (table cell) (group x.2.slot)
      (Function.extend x.2.key (fun col => M.add_rn (table cell (group x.2.slot) (x.2.key col)) (s col))
        (table cell (group x.2.slot)))))

/-- The pieces of all blocks, in the order of the two loops. -/
def pieces_of {κ : Type} (blocks : List (Block κ)) : List (Σ B : Block κ, Piece κ B.nodes) :=
  blocks.flatMap fun B => B.pieces.map fun P => ⟨B, P⟩

/-- `_cell`, lines 110-145: the new state of `cell_sums`. A dry run leaves it as it is. The program calls `_cell` once
for each block of radial nodes of the cell (`orbit/box.py:918-922`), and each call runs the two loops for its block.
`blocks` is the list of these calls, so this is what all real calls for one cell do together. -/
noncomputable def _cell {κ γ : Type} [DecidableEq γ] (M : ArithModel) (keepLow dry : Bool) (cell : γ)
    (blocks : List (Block κ)) (table : γ → Fin 2 → κ → Float64Val) : Prog (γ → Fin 2 → κ → Float64Val) :=
  if dry then pure table else (pieces_of blocks).foldlM (_cell.step M keepLow cell) table

theorem _cell.exists_result {κ γ : Type} [DecidableEq γ] (M : ArithModel) (keepLow dry : Bool) (cell : γ)
    (blocks : List (Block κ)) (table : γ → Fin 2 → κ → Float64Val) :
    ∃ r, r ∈ _cell M keepLow dry cell blocks table := by
  unfold _cell
  split_ifs
  · exact Prog.exists_pure _
  generalize pieces_of blocks = L
  induction L generalizing table with
  | nil => exact Prog.exists_pure _
  | cons x L ih =>
    rw [List.foldlM_cons]
    refine Prog.exists_bind ?_ fun t _ => ih t
    unfold _cell.step
    split_ifs
    · exact Prog.exists_pure _
    exact Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun _ _ => Prog.exists_pure _

/-! ### The exact numbers -/

/-- The exact term of one node and one column: `W |c|^2`, times `q` for every slot but the first of its group, times
`R^-2` for the group 3. -/
noncomputable def term_exact (slot : ℕ) (W q R : ℝ) (c : ℂ) : ℝ :=
  ‖c‖ ^ 2 * (if first slot < slot then W * q else W) * (if slot < 6 then R⁻¹ * R⁻¹ else 1)

private lemma term_nonneg (slot : ℕ) {W q R : ℝ} (hW : 0 ≤ W) (hq : 0 ≤ q) (c : ℂ) : 0 ≤ term_exact slot W q R c := by
  unfold term_exact
  refine mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_
  · split_ifs
    exacts [mul_nonneg hW hq, hW]
  · split_ifs
    exacts [mul_self_nonneg _, zero_le_one]

/-- The kernel ball encloses the exact term. -/
private lemma term_encloses {κ : Type} (M : ArithModel) (keepLow : Bool) (B : Block κ) (P : Piece κ B.nodes)
    {W q R : Fin B.nodes → ℝ} {c : Fin B.nodes → Fin P.width → ℂ}
    (hW : ∀ n, Encloses (B.weight n) (W n)) (hq : ∀ n, Encloses (B.q n) (q n)) (hR : ∀ n, Encloses (B.r n) (R n))
    (hc : ∀ n col, EnclosesC (P.ball n col) (c n col)) (n : Fin B.nodes) (col : Fin P.width) :
    Encloses (term_ball M keepLow B P (n, col)) (term_exact P.slot (W n) (q n) (R n) (c n col)) := by
  set w : Fin B.nodes → ℝ := fun n => if first P.slot < P.slot then W n * q n else W n with hw
  have wenc : ∀ n, Encloses (weight_of M B P.slot n) (w n) := by
    intro n
    simp only [weight_of, hw]
    split_ifs
    · exact (ball_mul_RR.contract M (B.weight n) (B.q n)).1 _ _ (hW n) (hq n)
    · exact hW n
  have real : ∀ (f : Fin B.nodes × Fin P.width → ℝ) (A : BallArr .real (Fin B.nodes × Fin P.width)),
      (∀ p, Encloses (A p) (f p)) → A.Encloses fun p => (f p : ℂ) := fun f A h p =>
    ⟨by simpa using h p, by simp⟩
  have aenc : BallArr.Encloses (k := .complex) (fun p : Fin B.nodes × Fin P.width => P.ball p.1 p.2)
      (fun p => c p.1 p.2) := fun p => hc p.1 p.2
  have wL := real (fun p => w p.1) (fun p => weight_of M B P.slot p.1) fun p => wenc p.1
  have rL := real (fun p => R p.1) (fun p => B.r p.1) fun p => hR p.1
  set A : BallExpr (Fin B.nodes × Fin P.width) .complex := .leaf fun p => P.ball p.1 p.2 with hA
  set energy : BallExpr (Fin B.nodes × Fin P.width) .real :=
    .mul (.add (.mul (.re A) (.re A)) (.mul (.im A) (.im A))) (.leaf (k := .real) fun p => weight_of M B P.slot p.1) with he
  have eden : energy.Denotes fun p => ((‖c p.1 p.2‖ ^ 2 * w p.1 : ℝ) : ℂ) := by
    have re : (BallExpr.re A).Denotes fun p => ((c p.1 p.2).re : ℂ) := ⟨_, aenc, fun _ => rfl⟩
    have im : (BallExpr.im A).Denotes fun p => ((c p.1 p.2).im : ℂ) := ⟨_, aenc, fun _ => rfl⟩
    refine ⟨fun p => ((c p.1 p.2).re : ℂ) * (c p.1 p.2).re + ((c p.1 p.2).im : ℂ) * (c p.1 p.2).im,
      fun p => (w p.1 : ℂ), ⟨_, _, ⟨_, _, re, re, fun _ => rfl⟩, ⟨_, _, im, im, fun _ => rfl⟩, fun _ => rfl⟩, wL,
      fun p => ?_⟩
    dsimp only
    rw [Complex.sq_norm, Complex.normSq_apply]; push_cast; ring
  have eproper : energy.Proper := by simp [he, hA, BallExpr.Proper]
  unfold term_ball square_program
  by_cases h6 : P.slot < 6
  · simp only [h6, decide_true, ↓reduceIte]
    set full : BallExpr (Fin B.nodes × Fin P.width) .real :=
      .mul energy (.mul (.inv (.leaf fun p => B.r p.1)) (.inv (.leaf fun p => B.r p.1))) with hf
    have inv : (BallExpr.inv (.leaf fun p : Fin B.nodes × Fin P.width => B.r p.1)).Denotes
        fun p => (R p.1 : ℂ)⁻¹ := ⟨_, rL, fun _ => rfl⟩
    have fden : full.Denotes fun p => (term_exact P.slot (W p.1) (q p.1) (R p.1) (c p.1 p.2) : ℂ) := by
      refine ⟨_, fun p => (R p.1 : ℂ)⁻¹ * (R p.1 : ℂ)⁻¹, eden, ⟨_, _, inv, inv, fun _ => rfl⟩, fun p => ?_⟩
      simp only [term_exact, h6, if_true, hw]
      push_cast; ring
    have fproper : full.Proper := by simp [hf, eproper, BallExpr.Proper]
    have h := BallExpr.eval_encloses M keepLow full fproper fden (n, col)
    exact (by simpa using h.1)
  · simp only [h6, decide_false, Bool.false_eq_true, ↓reduceIte]
    have fden : energy.Denotes fun p => (term_exact P.slot (W p.1) (q p.1) (R p.1) (c p.1 p.2) : ℂ) := by
      have e : (fun p : Fin B.nodes × Fin P.width => (term_exact P.slot (W p.1) (q p.1) (R p.1) (c p.1 p.2) : ℂ)) =
          fun p => ((‖c p.1 p.2‖ ^ 2 * w p.1 : ℝ) : ℂ) := by
        funext p; simp only [term_exact, h6, if_false, mul_one, hw]
      rw [e]; exact eden
    have h := BallExpr.eval_encloses M keepLow energy eproper fden (n, col)
    exact (by simpa using h.1)

/-- The piece enters the entry of the group `g` and the key `k`. -/
def hit {κ : Type} (g : Fin 2) (k : κ) (x : Σ B : Block κ, Piece κ B.nodes) : Prop :=
  3 ≤ x.2.slot ∧ group x.2.slot = g ∧ ∃ col, x.2.key col = k

open scoped Classical in
/-- What the piece contributes to the exact sum of the group `g` and the key `k`: the terms of the column of `k`, over
all nodes of the block. -/
noncomputable def share {κ : Type} (t : (x : Σ B : Block κ, Piece κ B.nodes) → Fin x.1.nodes → Fin x.2.width → ℝ)
    (g : Fin 2) (k : κ) (x : Σ B : Block κ, Piece κ B.nodes) : ℝ :=
  if 3 ≤ x.2.slot ∧ group x.2.slot = g then
    Function.extend x.2.key (fun col => ∑ n, t x n col) (fun _ => 0) k
  else 0

open scoped Classical in
/-- The number of pieces of the list that enter the entry. -/
noncomputable def hits {κ : Type} (g : Fin 2) (k : κ) (L : List (Σ B : Block κ, Piece κ B.nodes)) : ℕ :=
  L.countP fun x => decide (hit g k x)

/-! ### The loop -/

/-- The facts about one piece that the loop needs: keys of the piece are different, the block is not too large, and
the upper ends are upper ends of the exact terms. -/
private structure Good (M : ArithModel) (keepLow : Bool) {κ : Type} (N : ℕ)
    (t : (x : Σ B : Block κ, Piece κ B.nodes) → Fin x.1.nodes → Fin x.2.width → ℝ)
    (x : Σ B : Block κ, Piece κ B.nodes) : Prop where
  inj : Function.Injective x.2.key
  size : x.1.nodes ≤ N
  t0 : ∀ n col, 0 ≤ t x n col
  up : 3 ≤ x.2.slot → ∀ n col, NonNegOrInf (orbit.box.upper_end M (term_ball M keepLow x.1 x.2 (n, col))) ∧
    ((orbit.box.upper_end M (term_ball M keepLow x.1 x.2 (n, col))).IsFin →
      t x n col ≤ (orbit.box.upper_end M (term_ball M keepLow x.1 x.2 (n, col))).val)

private lemma share_nonneg {M : ArithModel} {keepLow : Bool} {κ : Type} {N : ℕ}
    {t : (x : Σ B : Block κ, Piece κ B.nodes) → Fin x.1.nodes → Fin x.2.width → ℝ}
    {x : Σ B : Block κ, Piece κ B.nodes} (good : Good M keepLow N t x) (g : Fin 2) (k : κ) : 0 ≤ share t g k x := by
  unfold share
  split_ifs
  swap
  · exact le_rfl
  by_cases h : ∃ col, x.2.key col = k
  · obtain ⟨col, rfl⟩ := h
    rw [good.inj.extend_apply]
    exact Finset.sum_nonneg fun n _ => good.t0 n col
  · rw [Function.extend_apply' _ _ _ h]

private lemma share_of_not_hit {κ : Type}
    {t : (x : Σ B : Block κ, Piece κ B.nodes) → Fin x.1.nodes → Fin x.2.width → ℝ}
    {x : Σ B : Block κ, Piece κ B.nodes} {g : Fin 2} {k : κ} (h : ¬ hit g k x) : share t g k x = 0 := by
  unfold share
  split_ifs with c
  swap
  · rfl
  exact Function.extend_apply' _ _ _ fun e => h ⟨c.1, c.2, e⟩

/-- One turn: an entry that the piece does not enter is unchanged; one that it enters gets the sum added and loses at
most the factor `(1 - u)` for the addition and `(1 - u)^N` for the sum over the nodes. -/
private lemma step_spec {M : ArithModel} {keepLow : Bool} {κ γ : Type} [DecidableEq γ] {N : ℕ} {cell : γ}
    {t : (x : Σ B : Block κ, Piece κ B.nodes) → Fin x.1.nodes → Fin x.2.width → ℝ}
    {x : Σ B : Block κ, Piece κ B.nodes} (good : Good M keepLow N t x) {T T' : γ → Fin 2 → κ → Float64Val}
    (out : T' ∈ _cell.step M keepLow cell T x) (nn : ∀ g k, NonNegOrInf (T cell g k)) :
    (∀ c, c ≠ cell → T' c = T c) ∧ (∀ g k, ¬ hit g k x → T' cell g k = T cell g k) ∧
    (∀ g k, NonNegOrInf (T' cell g k)) ∧
    (∀ g k, hit g k x → (T' cell g k).IsFin → (T cell g k).IsFin ∧
      (1 - u) * (T cell g k).val + (1 - u) ^ (N + 1) * share t g k x ≤ (T' cell g k).val) := by
  unfold _cell.step at out
  split_ifs at out with skip
  · rw [Prog.mem_pure.1 out]
    have no : ∀ g k, ¬ hit g k x := fun g k h => absurd h.1 (not_le.2 skip)
    exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, nn, fun g k h => absurd h (no g k)⟩
  obtain ⟨s, hs, out⟩ := Prog.mem_bind.1 out
  rw [Prog.mem_pure.1 out]
  have three : 3 ≤ x.2.slot := not_lt.1 skip
  have sums : ∀ col, NonNegOrInf (s col) ∧ ((s col).IsFin → (1 - u) ^ N * ∑ n, t x n col ≤ (s col).val) := by
    intro col
    have h := Assume.torch.sum_lower M (hs col) fun n => (good.up three n col).1
    refine ⟨h.1, fun f => ?_⟩
    obtain ⟨terms, low⟩ := h.2 f
    have a : ∑ n, t x n col ≤ ∑ n, (orbit.box.upper_end M (term_ball M keepLow x.1 x.2 (n, col))).val :=
      Finset.sum_le_sum fun n _ => (good.up three n col).2 (terms n)
    have b := one_sub_u_pow_anti (show x.1.nodes - 1 ≤ N by have := good.size; omega)
    exact (mul_le_mul b a (Finset.sum_nonneg fun n _ => good.t0 n col)
      (pow_nonneg one_sub_u_nonneg _)).trans low
  set g₀ := group x.2.slot with hg₀
  set new := Function.extend x.2.key (fun col => M.add_rn (T cell g₀ (x.2.key col)) (s col)) (T cell g₀) with hnew
  have val : ∀ g k, Function.update T cell (Function.update (T cell) g₀ new) cell g k =
      if g = g₀ then new k else T cell g k := by
    intro g k
    rw [Function.update_self]
    by_cases h : g = g₀
    · subst h; rw [Function.update_self, if_pos rfl]
    · rw [Function.update_of_ne h, if_neg h]
  have at_key : ∀ col, new (x.2.key col) = M.add_rn (T cell g₀ (x.2.key col)) (s col) := fun col =>
    good.inj.extend_apply _ _ _
  have off : ∀ k, (¬ ∃ col, x.2.key col = k) → new k = T cell g₀ k := fun k h => Function.extend_apply' _ _ _ h
  refine ⟨fun c h => Function.update_of_ne h _ _, fun g k no => ?_, fun g k => ?_, fun g k yes fin => ?_⟩
  · rw [val]
    split_ifs with h
    swap
    · rfl
    subst h
    exact off k fun e => no ⟨three, hg₀.symm, e⟩
  · rw [val]
    split_ifs with h
    swap
    · exact nn g k
    by_cases e : ∃ col, x.2.key col = k
    · obtain ⟨col, rfl⟩ := e
      rw [at_key]
      exact nonNegOrInf_add_rn M (nn _ _) (sums col).1
    · rw [off k e]; exact nn _ _
  · obtain ⟨-, hg, col, rfl⟩ := yes
    have hg' : g = g₀ := hg.symm
    subst hg'
    rw [val, if_pos rfl, at_key] at fin ⊢
    obtain ⟨afin, sfin⟩ := add_rn_isFin_args M fin
    refine ⟨afin, ?_⟩
    have a0 := (nn g₀ (x.2.key col)).2 afin
    have s0 := (sums col).1.2 sfin
    have low := one_sub_mul_le_add_rn M fin (add_nonneg a0 s0)
    have sh : share t g₀ (x.2.key col) x = ∑ n, t x n col := by
      unfold share
      rw [if_pos ⟨three, hg₀.symm⟩, good.inj.extend_apply]
    rw [sh, pow_succ']
    have := mul_le_mul_of_nonneg_left ((sums col).2 sfin) one_sub_u_nonneg
    linarith

/-- The loop over a list of pieces. -/
private lemma loop_spec {M : ArithModel} {keepLow : Bool} {κ γ : Type} [DecidableEq γ] {N : ℕ} {cell : γ}
    {t : (x : Σ B : Block κ, Piece κ B.nodes) → Fin x.1.nodes → Fin x.2.width → ℝ}
    (L : List (Σ B : Block κ, Piece κ B.nodes)) (good : ∀ x ∈ L, Good M keepLow N t x)
    (T T' : γ → Fin 2 → κ → Float64Val) (out : T' ∈ L.foldlM (_cell.step M keepLow cell) T)
    (nn : ∀ g k, NonNegOrInf (T cell g k)) :
    (∀ c, c ≠ cell → T' c = T c) ∧ (∀ g k, (∀ x ∈ L, ¬ hit g k x) → T' cell g k = T cell g k) ∧
    (∀ g k, NonNegOrInf (T' cell g k) ∧ ((T' cell g k).IsFin → (T cell g k).IsFin ∧
      (1 - u) ^ hits g k L * (T cell g k).val + (1 - u) ^ (hits g k L + N) * (L.map (share t g k)).sum
        ≤ (T' cell g k).val)) := by
  induction L generalizing T with
  | nil =>
    rw [Prog.mem_pure.1 out]
    exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun g k => ⟨nn g k, fun f => ⟨f, by simp [hits]⟩⟩⟩
  | cons x L ih =>
    rw [List.foldlM_cons] at out
    obtain ⟨T1, h1, out⟩ := Prog.mem_bind.1 out
    have gx := good x List.mem_cons_self
    have gL : ∀ y ∈ L, Good M keepLow N t y := fun y hy => good y (List.mem_cons_of_mem _ hy)
    obtain ⟨s1, s2, s3, s4⟩ := step_spec gx h1 nn
    obtain ⟨i1, i2, i3⟩ := ih gL T1 out s3
    refine ⟨fun c h => (i1 c h).trans (s1 c h), fun g k no => ?_, fun g k => ⟨(i3 g k).1, fun f => ?_⟩⟩
    · exact (i2 g k fun y hy => no y (List.mem_cons_of_mem _ hy)).trans (s2 g k (no x List.mem_cons_self))
    obtain ⟨f1, low⟩ := (i3 g k).2 f
    have rest : 0 ≤ (L.map (share t g k)).sum := List.sum_nonneg fun a ha => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      exact share_nonneg (gL y hy) g k
    simp only [List.map_cons, List.sum_cons]
    by_cases h : hit g k x
    · have count : hits g k (x :: L) = hits g k L + 1 := by simp [hits, h]
      obtain ⟨f0, step⟩ := s4 g k h f1
      refine ⟨f0, ?_⟩
      rw [count]
      set m := hits g k L with hm
      have here := share_nonneg gx g k
      have a := mul_le_mul_of_nonneg_left step (pow_nonneg one_sub_u_nonneg m)
      have b := mul_le_mul_of_nonneg_right
        (one_sub_u_pow_anti (show m + N ≤ m + 1 + N by omega)) rest
      have e1 : (1 - u) ^ m * ((1 - u) * (T cell g k).val + (1 - u) ^ (N + 1) * share t g k x) =
          (1 - u) ^ (m + 1) * (T cell g k).val + (1 - u) ^ (m + 1 + N) * share t g k x := by
        rw [show m + 1 + N = m + (N + 1) by omega, pow_add (1 - u) m (N + 1), pow_succ (1 - u) m]
        ring
      rw [mul_add]
      linarith
    · have count : hits g k (x :: L) = hits g k L := by simp [hits, h]
      have same := s2 g k h
      rw [same] at f1 low
      refine ⟨f1, ?_⟩
      rw [count, share_of_not_hit h, zero_add]
      exact low

/-! ### The number of pieces that enter one entry -/

open scoped Classical in
/-- In one block at most three pieces enter an entry: one for each slot of the group. -/
private lemma block_hits {κ : Type} (B : Block κ) (g : Fin 2) (k : κ)
    (slots : ∀ P ∈ B.pieces, P.slot ∈ ([0, 1, 2, 3, 4, 5, 15, 16, 17] : List ℕ))
    (once : B.pieces.Pairwise fun P Q => P.slot = Q.slot → ∀ i j, P.key i ≠ Q.key j) :
    hits g k (B.pieces.map fun P => (⟨B, P⟩ : Σ B : Block κ, Piece κ B.nodes)) ≤ 3 := by
  unfold hits
  rw [List.countP_map, List.countP_eq_length_filter]
  suffices count : ∀ F : List (Piece κ B.nodes), F.Sublist B.pieces →
      (∀ P ∈ F, 3 ≤ P.slot ∧ group P.slot = g ∧ ∃ col, P.key col = k) → F.length ≤ 3 by
    refine count _ List.filter_sublist fun P hP => ?_
    have kept := (List.mem_filter.1 hP).2
    exact @of_decide_eq_true (hit g k (⟨B, P⟩ : Σ B : Block κ, Piece κ B.nodes)) _ kept
  intro F part mem
  have nodup : (F.map Piece.slot).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (once.sublist part)
    intro P Q hP hQ h e
    obtain ⟨-, -, i, hi⟩ := mem P hP
    obtain ⟨-, -, j, hj⟩ := mem Q hQ
    exact h e i j (hi.trans hj.symm)
  have sub : F.map Piece.slot ⊆ if g = 0 then [3, 4, 5] else [15, 16, 17] := by
    intro s hs
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hs
    obtain ⟨h3, hg, -⟩ := mem P hP
    have h := slots P (part.subset hP)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h <;> rw [h] at h3 hg ⊢ <;> first
      | omega
      | (rw [← hg]; simp [group])
  have := (nodup.subperm sub).length_le
  rw [List.length_map] at this
  refine this.trans ?_
  split_ifs <;> simp

private lemma hits_flat {κ : Type} (g : Fin 2) (k : κ) (blocks : List (Block κ))
    (h : ∀ B ∈ blocks, hits g k (B.pieces.map fun P => (⟨B, P⟩ : Σ B : Block κ, Piece κ B.nodes)) ≤ 3) :
    hits g k (pieces_of blocks) ≤ 3 * blocks.length := by
  induction blocks with
  | nil => simp [hits, pieces_of]
  | cons B l ih =>
    have e : hits g k (pieces_of (B :: l)) =
        hits g k (B.pieces.map fun P => (⟨B, P⟩ : Σ B : Block κ, Piece κ B.nodes)) + hits g k (pieces_of l) := by
      simp [hits, pieces_of, List.flatMap_cons, List.countP_append]
    have h1 := h B List.mem_cons_self
    have h2 := ih fun C hC => h C (List.mem_cons_of_mem _ hC)
    rw [e, List.length_cons]
    omega

/-- `10^6` rounded additions lose less than the factor `1 + 2e-10`. -/
private lemma many : (1 : ℝ) ≤ (1 + 2 / 10 ^ 10) * (1 - u) ^ (1000000 : ℕ) := by
  have b := bernoulli_one_sub_u 1000000
  have k : (1 : ℝ) ≤ (1 + 2 / 10 ^ 10) * (1 - ((1000000 : ℕ) : ℝ) * u) := by
    rw [u_eq]; push_cast; norm_num
  exact k.trans (mul_le_mul_of_nonneg_left b (by positivity))

/-! ### The contract -/

/-- `_cell`. Assumed for the blocks of the cell: all balls enclose their exact numbers `W ≥ 0`, `q ≥ 0`, `R` and the
slot values `c`; keys of a piece are different and no key is in two pieces of one slot; at most 504 blocks of at most
`504^2` nodes; `cell_sums` has no sum yet for this cell; and `I g k`, the integral of `G` of the group over the cell,
is at most the sum of the exact terms (the quadrature: the blocks cover each node once and `Σ W G ≥ ∫ G`).
Then: a dry run changes nothing; other cells are unchanged; every entry is `≥ 0`; a finite entry `e` has
`I g k ≤ (1 + 2e-10) e`; an entry of a key without a value keeps 0. -/
theorem _cell.contract {κ γ : Type} [DecidableEq γ] (M : ArithModel) (keepLow dry : Bool) (cell : γ)
    (blocks : List (Block κ)) (table table' : γ → Fin 2 → κ → Float64Val)
    (W q R : (B : Block κ) → Fin B.nodes → ℝ)
    (c : (B : Block κ) → (P : Piece κ B.nodes) → Fin B.nodes → Fin P.width → ℂ)
    (I : Fin 2 → κ → ℝ)
    -- `grid.weights`: the weight balls, `W > 0` (`orbit/cell_grid.py`).
    (W_nonneg : ∀ B ∈ blocks, ∀ n, 0 ≤ W B n) (hW : ∀ B ∈ blocks, ∀ n, Encloses (B.weight n) (W B n))
    -- `node_ball` (`orbit/cell_grid.py:208-249`): the balls of `q = 1 - x^2` and of `R`.
    (q_nonneg : ∀ B ∈ blocks, ∀ n, 0 ≤ q B n) (hq : ∀ B ∈ blocks, ∀ n, Encloses (B.q n) (q B n))
    (hR : ∀ B ∈ blocks, ∀ n, Encloses (B.r n) (R B n))
    -- `FusedKernel.run`, `slot_values`: the slot balls enclose `c_s`.
    (hc : ∀ B ∈ blocks, ∀ P ∈ B.pieces, 3 ≤ P.slot → ∀ n col, EnclosesC (P.ball n col) (c B P n col))
    -- `plan_families` with the kind 'RA' (`adjoint/second_model.py:98`): the slots of that kind are 0 to 5 and 15 to 17
    -- (`orbit/defect_program.py:176-180, 207-208`).
    (slots : ∀ B ∈ blocks, ∀ P ∈ B.pieces, P.slot ∈ ([0, 1, 2, 3, 4, 5, 15, 16, 17] : List ℕ))
    -- `slot_values` (`orbit/box.py:80-89`), one batch for each type (`orbit/defect_program.py:318-347`): the keys of a
    -- piece are different, no key in two pieces of one slot.
    (inj : ∀ B ∈ blocks, ∀ P ∈ B.pieces, Function.Injective P.key)
    (once : ∀ B ∈ blocks, B.pieces.Pairwise fun P Q => P.slot = Q.slot → ∀ i j, P.key i ≠ Q.key j)
    -- `defect/ranges.py:51, :86` (page `second_model.md`): at most 504 blocks, at most 504 nodes in each direction.
    (few : blocks.length ≤ 504) (small : ∀ B ∈ blocks, B.nodes ≤ 504 * 504)
    -- Line 169: `cell_sums` is empty before the sweep, and each cell is visited once (`orbit/box.py:903-923`; the
    -- recheck of :930-953 is off, since `chk` is 0).
    (empty : ∀ g k, table cell g k = float64Zero)
    -- The quadrature on the cell (page `second_model.md`, `_cell`, Assumes).
    (quadrature : ∀ g k, I g k ≤ ((pieces_of blocks).map
      (share (fun x n col => term_exact x.2.slot (W x.1 n) (q x.1 n) (R x.1 n) (c x.1 x.2 n col)) g k)).sum)
    (out : table' ∈ _cell M keepLow dry cell blocks table) :
    (dry = true → table' = table) ∧
    (∀ d, d ≠ cell → table' d = table d) ∧
    (dry = false → ∀ g k, NonNegOrInf (table' cell g k) ∧
      ((table' cell g k).IsFin → 0 ≤ (table' cell g k).val ∧ I g k ≤ (1 + 2 / 10 ^ 10) * (table' cell g k).val) ∧
      ((∀ x ∈ pieces_of blocks, ¬ hit g k x) → table' cell g k = float64Zero ∧ I g k ≤ 0)) := by
  unfold _cell at out
  cases dry with
  | true =>
    rw [if_pos rfl] at out
    have e := Prog.mem_pure.1 out
    exact ⟨fun _ => e, fun _ _ => by rw [e], fun h => Bool.noConfusion h⟩
  | false =>
    rw [if_neg Bool.false_ne_true] at out
    set t : (x : Σ B : Block κ, Piece κ B.nodes) → Fin x.1.nodes → Fin x.2.width → ℝ :=
      fun x n col => term_exact x.2.slot (W x.1 n) (q x.1 n) (R x.1 n) (c x.1 x.2 n col) with ht
    have good : ∀ x ∈ pieces_of blocks, Good M keepLow (504 * 504) t x := by
      intro x hx
      obtain ⟨B, hB, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
      refine ⟨inj B hB P hP, small B hB, fun n col => term_nonneg _ (W_nonneg B hB n) (q_nonneg B hB n) _,
        fun three n col => ?_⟩
      have enc := term_encloses M keepLow B P (hW B hB) (hq B hB) (hR B hB) (hc B hB P hP three) n col
      have h := orbit.box.upper_end.contract M _ _ enc
      exact ⟨h.1, fun f => (le_max_left _ _).trans (h.2.1 f).1⟩
    have zero : ∀ g k, NonNegOrInf (table cell g k) := fun g k => by rw [empty]; exact nonNegOrInf_zero
    obtain ⟨other, keep, entries⟩ := loop_spec (pieces_of blocks) good table table' out zero
    refine ⟨fun h => Bool.noConfusion h, other, fun _ g k => ⟨(entries g k).1, fun fin => ?_, fun none => ?_⟩⟩
    · have e0 := (entries g k).1.2 fin
      refine ⟨e0, ?_⟩
      obtain ⟨-, low⟩ := (entries g k).2 fin
      have z : (table cell g k).val = 0 := by rw [empty]; simp [float64Zero, Float64Val.val]
      rw [z, mul_zero, zero_add] at low
      have count : hits g k (pieces_of blocks) ≤ 3 * 504 :=
        (hits_flat g k blocks fun B hB => block_hits B g k (slots B hB) (once B hB)).trans (by omega)
      have S0 : 0 ≤ ((pieces_of blocks).map (share t g k)).sum := List.sum_nonneg fun a ha => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
        exact share_nonneg (good y hy) g k
      have big : (1 - u) ^ (1000000 : ℕ) ≤ (1 - u) ^ (hits g k (pieces_of blocks) + 504 * 504) :=
        one_sub_u_pow_anti (by omega)
      have le := (mul_le_mul_of_nonneg_right big S0).trans low
      refine (quadrature g k).trans ?_
      have m := many
      generalize (1 - u) ^ (1000000 : ℕ) = K at le m
      calc ((pieces_of blocks).map (share t g k)).sum
          ≤ (1 + 2 / 10 ^ 10) * K * ((pieces_of blocks).map (share t g k)).sum := le_mul_of_one_le_left S0 m
        _ = (1 + 2 / 10 ^ 10) * (K * ((pieces_of blocks).map (share t g k)).sum) := by ring
        _ ≤ (1 + 2 / 10 ^ 10) * (table' cell g k).val := mul_le_mul_of_nonneg_left le (by positivity)
    · refine ⟨(keep g k none).trans (empty g k), (quadrature g k).trans (le_of_eq ?_)⟩
      refine List.sum_eq_zero fun a ha => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      exact share_of_not_hit (none y hy)

/-- The assumptions of `_cell.contract` can hold: one block with one node and one piece of slot 3, all balls with radius
`+∞`, and every exact number 0. -/
example : ∃ (blocks : List (Block Unit)) (W q R : (B : Block Unit) → Fin B.nodes → ℝ)
    (c : (B : Block Unit) → (P : Piece Unit B.nodes) → Fin B.nodes → Fin P.width → ℂ),
    blocks ≠ [] ∧ (∀ B ∈ blocks, ∀ n, 0 ≤ W B n) ∧ (∀ B ∈ blocks, ∀ n, Encloses (B.weight n) (W B n)) ∧
    (∀ B ∈ blocks, ∀ n, 0 ≤ q B n) ∧ (∀ B ∈ blocks, ∀ n, Encloses (B.q n) (q B n)) ∧
    (∀ B ∈ blocks, ∀ n, Encloses (B.r n) (R B n)) ∧
    (∀ B ∈ blocks, ∀ P ∈ B.pieces, 3 ≤ P.slot → ∀ n col, EnclosesC (P.ball n col) (c B P n col)) ∧
    (∀ B ∈ blocks, ∀ P ∈ B.pieces, P.slot ∈ ([0, 1, 2, 3, 4, 5, 15, 16, 17] : List ℕ)) ∧
    (∀ B ∈ blocks, ∀ P ∈ B.pieces, Function.Injective P.key) ∧
    (∀ B ∈ blocks, B.pieces.Pairwise fun P Q => P.slot = Q.slot → ∀ i j, P.key i ≠ Q.key j) ∧
    blocks.length ≤ 504 ∧ (∀ B ∈ blocks, B.nodes ≤ 504 * 504) ∧
    (∃ table : Unit → Fin 2 → Unit → Float64Val, ∀ g k, table () g k = float64Zero) ∧
    (∃ I : Fin 2 → Unit → ℝ, ∀ g k, I g k ≤ ((pieces_of blocks).map
      (share (fun x n col => term_exact x.2.slot (W x.1 n) (q x.1 n) (R x.1 n) (c x.1 x.2 n col)) g k)).sum) := by
  let U : RealBall := ⟨float64Zero, float64Zero, .posInf⟩
  let V : ComplexBall := ⟨float64Zero, float64Zero, float64Zero, float64Zero, .posInf⟩
  have hU : Encloses U 0 := Encloses.of_not_isFin 0 ⟨by simp [U], fun h => h.elim⟩ (fun h => h.elim)
  have hV : EnclosesC V 0 := EnclosesC.of_not_isFin 0 ⟨by simp [V], fun h => h.elim⟩ (fun h => h.elim)
  let P : Piece Unit 1 := ⟨3, 1, fun _ => (), fun _ _ => V⟩
  let B : Block Unit := ⟨1, fun _ => U, fun _ => U, fun _ => U, [P]⟩
  have only : ∀ C ∈ [B], C = B := fun C h => List.mem_singleton.1 h
  refine ⟨[B], fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ _ => 0, by simp, fun _ _ _ => le_rfl,
    fun C h _ => ?_, fun _ _ _ => le_rfl, fun C h _ => ?_, fun C h _ => ?_, fun C h Q hQ _ _ _ => ?_,
    fun C h Q hQ => ?_, fun C h Q hQ => ?_, fun C h => ?_, by simp, fun C h => ?_,
    ⟨fun _ _ _ => float64Zero, fun _ _ => rfl⟩, ⟨_, fun _ _ => le_rfl⟩⟩
  all_goals obtain rfl := only C h
  · exact hU
  · exact hU
  · exact hU
  · obtain rfl : Q = P := List.mem_singleton.1 hQ
    exact hV
  · obtain rfl : Q = P := List.mem_singleton.1 hQ
    simp [P]
  · obtain rfl : Q = P := List.mem_singleton.1 hQ
    exact Function.injective_of_subsingleton _
  · exact List.pairwise_singleton _ _
  · norm_num [B]

/-! ## `second_model_distance`, lines 181-207 and 222-235 -/

/-- `mult(k)`: 1 for the key 0, else 2. -/
def mult (k : ℤ × ℤ) : ℝ := if k = (0, 0) then 1 else 2

/-- `group_indicator`, lines 183-186, an entry: `mult` of the key in the group 0, 1 in the others, 0 outside the group.
The products with 0 and 1 and the difference `2 - flag` are exact, so the entry is written as the number itself. -/
noncomputable def indicator (M : ArithModel) {K G : ℕ} (keys : Fin K → ℤ × ℤ) (grp : Fin K → Fin G) (k : Fin K)
    (g : Fin G) : Float64Val :=
  if grp k = g then (if (g : ℕ) = 0 then lit M (mult (keys k)) else lit M 1) else float64Zero

/-- `group_weight`, lines 187-189: 2, and 1 for the group 0. -/
noncomputable def groupWeight (M : ArithModel) {G : ℕ} (g : Fin G) : Float64Val :=
  if (g : ℕ) = 0 then lit M 1 else lit M 2

/-- `sup_square`, lines 197-198: `((per_cell.sqrt() @ group_indicator) ** 2 @ group_weight).sum()`. -/
noncomputable def sup_square (M : ArithModel) {N K G : ℕ} (keys : Fin K → ℤ × ℤ) (grp : Fin K → Fin G)
    (per_cell : Fin N → Fin K → Float64Val) : Prog Float64Val := do
  let v ← Prog.each fun c : Fin N => do
    let z ← Prog.each fun g : Fin G =>
      cardDot (fun k => M.sqrt_rn (per_cell c k)) (fun k => indicator M keys grp k g)
    cardDot (fun g => M.mul_rn (z g) (z g)) (fun g => groupWeight M g)
  Assume.torch.sum M v

/-- `mean_square`, line 199: `(per_cell @ key_weight).sum()`. -/
noncomputable def mean_square (M : ArithModel) {N K : ℕ} (keys : Fin K → ℤ × ℤ)
    (per_cell : Fin N → Fin K → Float64Val) : Prog Float64Val := do
  let v ← Prog.each fun c : Fin N => cardDot (per_cell c) (fun k => lit M (mult (keys k)))
  Assume.torch.sum M v

/-- `s * (1 + 1e-8) + 1e-290`, lines 202 and 205. -/
noncomputable def raised_square (M : ArithModel) (s : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn s (M.add_rn (lit M 1) (lit M (1 / 10 ^ 8)))) (lit M (1 / 10 ^ 290))

/-- `(four_pi * arb(...)).sqrt()`, lines 201-207. An infinite double gives no finite ball; the call then stops later
(line 19 of `second_model_stage.py`), here at once. -/
noncomputable def normBall (M : ArithModel) (s : Float64Val) : Prog Arb := do
  Prog.require (raised_square M s).IsFin
  Arb.of (Real.sqrt (4 * Real.pi * (raised_square M s).val))

/-- `l_1`, line 225, with `w` the number of the text `w0`. -/
noncomputable def l_1 (w : ℝ) : ℝ := 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.sqrt w))

/-- The eight texts of the dictionary; `none`: `inf` or `nan`. -/
structure Distance where
  d_grad : Option ℚ
  d_laplacian : Option ℚ
  d_0 : Option ℚ
  d_0_agmon : Option ℚ
  grad_mean : Option ℚ
  laplacian_mean : Option ℚ
  eps : Option ℚ
  eps_half : Option ℚ

/-- `adjoint.second_model.second_model_distance`, lines 181-207 and 222-235. `pcG`, `pcL` are `cell_sums[3]` and
`cell_sums[15]` (cells × keys), `grp k` is `k₁ + k₂`, `largest` the double of line 218, `w0` the number of the text.
Each Arb line gives any ball that contains the exact values. -/
noncomputable def second_model_distance (M : ArithModel) {N K G : ℕ} (keys : Fin K → ℤ × ℤ) (grp : Fin K → Fin G)
    (pcG pcL : Fin N → Fin K → Float64Val) (largest : Float64Val) (w0 : ℝ) : Prog Distance := do
  -- line 195
  Prog.require (∀ c k, (pcG c k).IsFin ∧ 0 ≤ (pcG c k).val)
  Prog.require (∀ c k, (pcL c k).IsFin ∧ 0 ≤ (pcL c k).val)
  let sG ← sup_square M keys grp pcG
  let mG ← mean_square M keys pcG
  let grad ← normBall M sG
  let grad_m ← normBall M mG
  let sL ← sup_square M keys grp pcL
  let mL ← mean_square M keys pcL
  let lap ← normBall M sL
  let lap_m ← normBall M mL
  -- line 219
  Prog.require largest.IsFin
  let agmon ← (Prog.any fun a : Arb => ∀ x y, grad.Contains x → lap.Contains y → 0 ≤ x → 0 ≤ y →
    a.Contains (Real.sqrt (x * y / (2 * Real.pi))) : Prog Arb)
  let d0 ← (Prog.any fun a : Arb => ∃ B, (∀ x, agmon.Contains x → x ≤ B) ∧ a.Contains (min B largest.val) : Prog Arb)
  let gradient_part ← (Prog.any fun a : Arb => ∀ x, grad.Contains x → a.Contains (l_1 w0 * x) : Prog Arb)
  let eps ← (Prog.any fun a : Arb => ∀ g d, gradient_part.Contains g → d0.Contains d →
    a.Contains (g + d / Real.sqrt w0) : Prog Arb)
  let eps_half ← (Prog.any fun a : Arb => ∀ g d, gradient_part.Contains g → d0.Contains d →
    a.Contains (g + d / (2 * Real.sqrt w0)) : Prog Arb)
  let T1 ← _upper_decimal M grad
  let T2 ← _upper_decimal M lap
  let T3 ← _upper_decimal M d0
  let T4 ← _upper_decimal M agmon
  let T5 ← _upper_decimal M grad_m
  let T6 ← _upper_decimal M lap_m
  let T7 ← _upper_decimal M eps
  let T8 ← _upper_decimal M eps_half
  pure ⟨T1, T2, T3, T4, T5, T6, T7, T8⟩

/-- The exact `S` of the page: `Σ_C Σ_n c_n (Σ_{k₁+k₂=n} y_k I_C(k)^{1/2})²`. -/
noncomputable def S_exact {N K G : ℕ} (keys : Fin K → ℤ × ℤ) (grp : Fin K → Fin G) (I : Fin N → Fin K → ℝ) : ℝ :=
  ∑ c, ∑ g : Fin G, (if (g : ℕ) = 0 then 1 else 2) *
    (∑ k, (if grp k = g then (if (g : ℕ) = 0 then mult (keys k) else 1) else 0) * Real.sqrt (I c k)) ^ 2

/-- The exact `M` of the page: `Σ_C Σ_k mult(k) I_C(k)`. -/
noncomputable def M_exact {N K : ℕ} (keys : Fin K → ℤ × ℤ) (I : Fin N → Fin K → ℝ) : ℝ :=
  ∑ c, ∑ k, mult (keys k) * I c k

/-! ### The sums -/

private lemma small_lit (M : ArithModel) (x : ℝ) (x0 : 0 ≤ x) (x2 : x ≤ 2) :
    (lit M x).IsFin ∧ (lit M x).val = M.rn x :=
  lit_val M (by rw [abs_of_nonneg x0]; exact x2.trans two_le_omegaMax)

private lemma lit_one (M : ArithModel) : (lit M 1).IsFin ∧ (lit M 1).val = 1 := by
  obtain ⟨f, v⟩ := small_lit M 1 zero_le_one one_le_two
  exact ⟨f, by rw [v, rn_one]⟩

private lemma lit_two (M : ArithModel) : (lit M 2).IsFin ∧ (lit M 2).val = 2 := by
  obtain ⟨f, v⟩ := small_lit M 2 zero_le_two le_rfl
  refine ⟨f, ?_⟩
  rw [v]
  have h := isFloat64Unbounded_zpow (e := 1) (by norm_num)
  rw [zpow_one] at h
  exact rn_of_unbounded M h

private lemma lit_mult (M : ArithModel) (k : ℤ × ℤ) : (lit M (mult k)).IsFin ∧ (lit M (mult k)).val = mult k := by
  unfold mult
  split_ifs
  · exact lit_one M
  · exact lit_two M

private lemma mult_nonneg (k : ℤ × ℤ) : 0 ≤ mult k := by unfold mult; split_ifs <;> norm_num

private lemma nn_of {x : Float64Val} (h : x.IsFin ∧ 0 ≤ x.val) : NonNegOrInf x := nonNegOrInf_of_fin h.1 h.2

private lemma sqrt_nn (M : ArithModel) {x : Float64Val} (h : x.IsFin ∧ 0 ≤ x.val) :
    NonNegOrInf (M.sqrt_rn x) ∧ ((M.sqrt_rn x).IsFin → (M.sqrt_rn x).val = M.rn (Real.sqrt x.val)) := by
  rw [sqrt_rn_finite M h.1 h.2]
  have r0 : 0 ≤ M.rn (Real.sqrt x.val) := rn_nonneg M (Real.sqrt_nonneg _)
  refine ⟨?_, fun f => roundRNVal_val M f⟩
  unfold roundRNVal
  split_ifs with h1 h2
  · exact nonNegOrInf_of_fin trivial r0
  · exact ⟨by simp, fun c => c.elim⟩
  · refine absurd ?_ h1
    have z : Real.sqrt x.val = 0 := le_antisymm (not_lt.1 h2) (Real.sqrt_nonneg _)
    rw [z, rn_zero, abs_zero]
    exact zero_le_one.trans one_le_omegaMax

/-- One group of one cell: the exact sum of roots is at most the computed number and `7000 η`, up to a factor. -/
private lemma group_low (M : ArithModel) {K G : ℕ} (hK : K ≤ 2000) (keys : Fin K → ℤ × ℤ) (grp : Fin K → Fin G)
    (pc : Fin K → Float64Val) (h : ∀ k, (pc k).IsFin ∧ 0 ≤ (pc k).val) (g : Fin G) {z : Float64Val}
    (hz : z ∈ cardDot (fun k => M.sqrt_rn (pc k)) (fun k => indicator M keys grp k g)) :
    NonNegOrInf z ∧ (z.IsFin → 0 ≤ z.val ∧
      (∑ k, (if grp k = g then (if (g : ℕ) = 0 then mult (keys k) else 1) else 0) * Real.sqrt (pc k).val)
        * (1 - 4 / 10 ^ 13) ≤ z.val + 7000 * etaMin) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  set y : Fin K → ℝ := fun k => if grp k = g then (if (g : ℕ) = 0 then mult (keys k) else 1) else 0 with hy
  have y0 : ∀ k, 0 ≤ y k := fun k => by
    simp only [hy]; split_ifs <;> first | exact mult_nonneg _ | norm_num
  have y2 : ∀ k, y k ≤ 2 := fun k => by
    simp only [hy, mult]; split_ifs <;> norm_num
  have ind : ∀ k, (indicator M keys grp k g).IsFin ∧ (indicator M keys grp k g).val = y k := by
    intro k
    simp only [indicator, hy]
    split_ifs
    · exact lit_mult M _
    · exact lit_one M
    · exact ⟨isFin_float64Zero, val_float64Zero⟩
  have indnn : ∀ k, NonNegOrInf (indicator M keys grp k g) :=
    fun k => nn_of ⟨(ind k).1, by rw [(ind k).2]; exact y0 k⟩
  obtain ⟨zn, low⟩ := cardDot_low hK hz (fun k => (sqrt_nn M (h k)).1) indnn
  refine ⟨zn, fun f => ?_⟩
  obtain ⟨fin, z0, low⟩ := low f
  refine ⟨z0, ?_⟩
  have term : ∀ k, y k * Real.sqrt (pc k).val * (1 - u) - etaMin ≤
      (M.sqrt_rn (pc k)).val * (indicator M keys grp k g).val := by
    intro k
    rw [(sqrt_nn M (h k)).2 (fin k).1, (ind k).2]
    have a := rn_ge M (Real.sqrt_nonneg (pc k).val)
    have b := mul_le_mul_of_nonneg_right a (y0 k)
    have c : etaMin / 2 * y k ≤ etaMin := by
      have := mul_le_mul_of_nonneg_left (y2 k) (show 0 ≤ etaMin / 2 by linarith)
      linarith
    have ex : ((1 - u) * Real.sqrt (pc k).val - etaMin / 2) * y k =
        y k * Real.sqrt (pc k).val * (1 - u) - etaMin / 2 * y k := by ring
    linarith
  have sum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => term k
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at sum
  set W := ∑ k, y k * Real.sqrt (pc k).val with hW
  have W0 : 0 ≤ W := Finset.sum_nonneg fun k _ => mul_nonneg (y0 k) (Real.sqrt_nonneg _)
  have Ke : (K : ℝ) * etaMin ≤ 2000 * etaMin := mul_le_mul_of_nonneg_right (by exact_mod_cast hK) e0
  have a := mul_le_mul_of_nonneg_left sum (show (0 : ℝ) ≤ 1 - 3 / 10 ^ 13 by norm_num)
  have k : (1 : ℝ) - 4 / 10 ^ 13 ≤ (1 - 3 / 10 ^ 13) * (1 - u) := by rw [u_eq]; norm_num
  have b := mul_le_mul_of_nonneg_left k W0
  have c : (1 - 3 / 10 ^ 13 : ℝ) * ((K : ℝ) * etaMin) ≤ (K : ℝ) * etaMin :=
    mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) e0) (by norm_num)
  have ex : (1 - 3 / 10 ^ 13) * (W * (1 - u) - (K : ℝ) * etaMin) =
      W * ((1 - 3 / 10 ^ 13) * (1 - u)) - (1 - 3 / 10 ^ 13) * ((K : ℝ) * etaMin) := by ring
  linarith

/-- The step from a group to its exact integrals: with `W ≤ (1 + 2e-10) z + tiny` the square is below the held square. -/
private lemma square_low {W W' z s2 : ℝ} (W0 : 0 ≤ W) (W'0 : 0 ≤ W') (z0 : 0 ≤ z)
    (h1 : W * (1 - 4 / 10 ^ 13) ≤ z + 7000 * etaMin) (h2 : W' ≤ (1 + 11 / 10 ^ 11) * W)
    (h3 : (1 - u) * z ^ 2 - etaMin / 2 ≤ s2) : W' ^ 2 ≤ (1 + 7 / 10 ^ 10) * s2 + 3 * etaMin := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have e20 : etaMin ≤ 1 / 10 ^ 100 := by
    have a : etaMin ≤ (2 : ℝ) ^ (-400 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have b : (2 : ℝ) ^ (-400 : ℤ) ≤ 1 / 10 ^ 100 := by
      have p : (10 : ℝ) ^ 100 ≤ 2 ^ 400 := by
        rw [show (400 : ℕ) = 4 * 100 from rfl, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      rw [show (-400 : ℤ) = -((400 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (pow_pos (by norm_num) _) p
    exact a.trans b
  have le : W' ≤ (1 + 12 / 10 ^ 11) * z + 8000 * etaMin := by
    have a := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (1 + 12 / 10 ^ 11) by norm_num)
    have k : (1 : ℝ) + 11 / 10 ^ 11 ≤ (1 + 12 / 10 ^ 11) * (1 - 4 / 10 ^ 13) := by norm_num
    have b := mul_le_mul_of_nonneg_right k W0
    have c : (1 + 12 / 10 ^ 11) * (7000 * etaMin) ≤ 8000 * etaMin := by
      have := mul_le_mul_of_nonneg_right (show (1 + 12 / 10 ^ 11 : ℝ) * 7000 ≤ 8000 by norm_num) e0
      linarith
    have ex : (1 + 12 / 10 ^ 11) * (W * (1 - 4 / 10 ^ 13)) = (1 + 12 / 10 ^ 11) * (1 - 4 / 10 ^ 13) * W := by ring
    linarith
  set a := (1 + 12 / 10 ^ 11 : ℝ) * z with ha
  set b := 8000 * etaMin with hb
  have a0 : 0 ≤ a := mul_nonneg (by norm_num) z0
  have b0 : 0 ≤ b := by linarith
  have sq : W' ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ W'0 le 2
  -- the cross term
  have cross : 2 * a * b ≤ a ^ 2 / 10 ^ 10 + 10 ^ 10 * b ^ 2 := by
    have h := sq_nonneg (a - 10 ^ 10 * b)
    have ex : (a - 10 ^ 10 * b) ^ 2 = a ^ 2 - 2 * a * b * 10 ^ 10 + (10 ^ 10) ^ 2 * b ^ 2 := by ring
    have d : 2 * a * b * 10 ^ 10 ≤ a ^ 2 + (10 ^ 10) ^ 2 * b ^ 2 := by linarith
    have ex2 : a ^ 2 / 10 ^ 10 + 10 ^ 10 * b ^ 2 = (a ^ 2 + (10 ^ 10) ^ 2 * b ^ 2) / 10 ^ 10 := by ring
    rw [ex2, le_div_iff₀ (by norm_num)]; exact d
  have bb : (1 + 10 ^ 10) * b ^ 2 ≤ etaMin := by
    have ex : (1 + 10 ^ 10) * b ^ 2 = ((1 + 10 ^ 10) * 8000 ^ 2 * etaMin) * etaMin := by rw [hb]; ring
    rw [ex]
    refine mul_le_of_le_one_left e0 ?_
    have := mul_le_mul_of_nonneg_left e20 (show (0 : ℝ) ≤ (1 + 10 ^ 10) * 8000 ^ 2 by norm_num)
    exact this.trans (by norm_num)
  have a2 : a ^ 2 * (1 + 1 / 10 ^ 10) ≤ (1 + 6 / 10 ^ 10) * z ^ 2 := by
    have ex : a ^ 2 * (1 + 1 / 10 ^ 10) = z ^ 2 * ((1 + 12 / 10 ^ 11) ^ 2 * (1 + 1 / 10 ^ 10)) := by rw [ha]; ring
    rw [ex, mul_comm (1 + 6 / 10 ^ 10)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg z)
  have z2 : (1 + 6 / 10 ^ 10) * z ^ 2 ≤ (1 + 7 / 10 ^ 10) * s2 + 2 * etaMin := by
    have k : (1 : ℝ) + 6 / 10 ^ 10 ≤ (1 + 7 / 10 ^ 10) * (1 - u) := by rw [u_eq]; norm_num
    have c := mul_le_mul_of_nonneg_right k (sq_nonneg z)
    have d := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + 7 / 10 ^ 10 by norm_num)
    have f : (1 + 7 / 10 ^ 10 : ℝ) * (etaMin / 2) ≤ 2 * etaMin := by
      have := mul_le_mul_of_nonneg_right (show (1 + 7 / 10 ^ 10 : ℝ) / 2 ≤ 2 by norm_num) e0
      linarith
    have ex : (1 + 7 / 10 ^ 10) * ((1 - u) * z ^ 2 - etaMin / 2) =
        (1 + 7 / 10 ^ 10) * (1 - u) * z ^ 2 - (1 + 7 / 10 ^ 10) * (etaMin / 2) := by ring
    linarith
  have ex : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
  linarith

/-- The integrals against the stored sums: `√(I)` is at most `(1 + 1.1e-10) √pc`. -/
private lemma root_of_entry {I p : ℝ} (p0 : 0 ≤ p) (h : I ≤ (1 + 2 / 10 ^ 10) * p) :
    Real.sqrt I ≤ (1 + 11 / 10 ^ 11) * Real.sqrt p := by
  have a : (1 + 2 / 10 ^ 10 : ℝ) * p ≤ (1 + 11 / 10 ^ 11) ^ 2 * p :=
    mul_le_mul_of_nonneg_right (by norm_num) p0
  have b := Real.sqrt_le_sqrt (h.trans a)
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)] at b

/-- One cell of `sup_square`. -/
private lemma cell_low (M : ArithModel) {K G : ℕ} (hK : K ≤ 2000) (hG : G ≤ 201) (keys : Fin K → ℤ × ℤ)
    (grp : Fin K → Fin G) (pc : Fin K → Float64Val) (h : ∀ k, (pc k).IsFin ∧ 0 ≤ (pc k).val)
    (I : Fin K → ℝ) (hI : ∀ k, I k ≤ (1 + 2 / 10 ^ 10) * (pc k).val) {z : Fin G → Float64Val} {v : Float64Val}
    (hz : ∀ g, z g ∈ cardDot (fun k => M.sqrt_rn (pc k)) (fun k => indicator M keys grp k g))
    (hv : v ∈ cardDot (fun g => M.mul_rn (z g) (z g)) (fun g => groupWeight M g)) :
    NonNegOrInf v ∧ (v.IsFin → (∑ g : Fin G, (if (g : ℕ) = 0 then 1 else 2) *
      (∑ k, (if grp k = g then (if (g : ℕ) = 0 then mult (keys k) else 1) else 0) * Real.sqrt (I k)) ^ 2)
        ≤ (1 + 8 / 10 ^ 10) * v.val + 10000 * etaMin) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  set cg : Fin G → ℝ := fun g => if (g : ℕ) = 0 then 1 else 2 with hcg
  have cg0 : ∀ g, 0 ≤ cg g := fun g => by simp only [hcg]; split_ifs <;> norm_num
  have cg2 : ∀ g, cg g ≤ 2 := fun g => by simp only [hcg]; split_ifs <;> norm_num
  have gw : ∀ g : Fin G, (groupWeight M g).IsFin ∧ (groupWeight M g).val = cg g := by
    intro g
    simp only [groupWeight, hcg]
    split_ifs
    · exact lit_one M
    · exact lit_two M
  have zg := fun g => group_low M hK keys grp pc h g (hz g)
  have sq : ∀ g, NonNegOrInf (M.mul_rn (z g) (z g)) := fun g => nonNegOrInf_mul_rn M (zg g).1 (zg g).1
  obtain ⟨vn, low⟩ := cardDot_low (by omega) hv sq
    (fun g => nn_of ⟨(gw g).1, by rw [(gw g).2]; exact cg0 g⟩)
  refine ⟨vn, fun f => ?_⟩
  obtain ⟨fin, v0, low⟩ := low f
  have each : ∀ g, cg g *
      (∑ k, (if grp k = g then (if (g : ℕ) = 0 then mult (keys k) else 1) else 0) * Real.sqrt (I k)) ^ 2
      ≤ (1 + 7 / 10 ^ 10) * ((M.mul_rn (z g) (z g)).val * (groupWeight M g).val) + 6 * etaMin := by
    intro g
    have fs := (fin g).1
    have fz := (mul_rn_isFin_args M fs).1
    obtain ⟨z0, zlow⟩ := (zg g).2 fz
    set y : Fin K → ℝ := fun k => if grp k = g then (if (g : ℕ) = 0 then mult (keys k) else 1) else 0 with hy
    have y0 : ∀ k, 0 ≤ y k := fun k => by
      simp only [hy]; split_ifs <;> first | exact mult_nonneg _ | norm_num
    have le : ∑ k, y k * Real.sqrt (I k) ≤ (1 + 11 / 10 ^ 11) * ∑ k, y k * Real.sqrt (pc k).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have a := mul_le_mul_of_nonneg_left (root_of_entry (h k).2 (hI k)) (y0 k)
      have ex : y k * ((1 + 11 / 10 ^ 11) * Real.sqrt (pc k).val) =
          (1 + 11 / 10 ^ 11) * (y k * Real.sqrt (pc k).val) := by ring
      linarith
    have s3 : (1 - u) * (z g).val ^ 2 - etaMin / 2 ≤ (M.mul_rn (z g) (z g)).val := by
      rw [mul_rn_val M fs, pow_two]
      exact rn_ge M (mul_nonneg z0 z0)
    have res := square_low (Finset.sum_nonneg fun k _ => mul_nonneg (y0 k) (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun k _ => mul_nonneg (y0 k) (Real.sqrt_nonneg _)) z0 zlow le s3
    have a := mul_le_mul_of_nonneg_left res (cg0 g)
    have b : cg g * (3 * etaMin) ≤ 6 * etaMin := by
      have := mul_le_mul_of_nonneg_right (cg2 g) (show 0 ≤ 3 * etaMin by linarith)
      linarith
    rw [(gw g).2]
    have ex : cg g * ((1 + 7 / 10 ^ 10) * (M.mul_rn (z g) (z g)).val + 3 * etaMin) =
        (1 + 7 / 10 ^ 10) * ((M.mul_rn (z g) (z g)).val * cg g) + cg g * (3 * etaMin) := by ring
    linarith
  have a := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => each g
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at a
  refine a.trans ?_
  have Ge : (G : ℝ) * (6 * etaMin) ≤ 201 * (6 * etaMin) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (by linarith)
  have b := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ (1 + 71 / 10 ^ 11) by norm_num)
  set P := ∑ g, (M.mul_rn (z g) (z g)).val * (groupWeight M g).val with hP
  have P0 : 0 ≤ P := Finset.sum_nonneg fun g _ =>
    mul_nonneg ((sq g).2 (fin g).1) (by rw [(gw g).2]; exact cg0 g)
  have k : (1 : ℝ) + 7 / 10 ^ 10 ≤ (1 + 71 / 10 ^ 11) * (1 - 3 / 10 ^ 13) := by norm_num
  have c := mul_le_mul_of_nonneg_right k P0
  have d := mul_le_mul_of_nonneg_right (show (1 : ℝ) + 71 / 10 ^ 11 ≤ 1 + 8 / 10 ^ 10 by norm_num) v0
  have f' : (1 + 71 / 10 ^ 11 : ℝ) * (4000 * etaMin) ≤ 5000 * etaMin := by
    have := mul_le_mul_of_nonneg_right (show (1 + 71 / 10 ^ 11 : ℝ) * 4000 ≤ 5000 by norm_num) e0
    linarith
  have ex : (1 + 71 / 10 ^ 11) * ((1 - 3 / 10 ^ 13) * P) = (1 + 71 / 10 ^ 11) * (1 - 3 / 10 ^ 13) * P := by ring
  linarith

/-- The constants of line 202. -/
private lemma constants (M : ArithModel) :
    1 + 9 / 10 ^ 9 ≤ (M.add_rn (lit M 1) (lit M (1 / 10 ^ 8))).val ∨
      ¬ (M.add_rn (lit M 1) (lit M (1 / 10 ^ 8))).IsFin := by
  by_cases f : (M.add_rn (lit M 1) (lit M (1 / 10 ^ 8))).IsFin
  swap
  · exact Or.inr f
  left
  have u0 := u_nonneg
  obtain ⟨f2, v2⟩ := small_lit M (1 / 10 ^ 8) (by norm_num) (by norm_num)
  have e : etaMin ≤ 1 / 10 ^ 30 := by
    have a : etaMin ≤ (2 : ℝ) ^ (-100 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact a.trans (by norm_num)
  have low : 99 / 10 ^ 10 ≤ M.rn (1 / 10 ^ 8) := by
    have h := rn_ge M (x := 1 / 10 ^ 8) (by norm_num)
    have k : 99 / 10 ^ 10 + 1 / 10 ^ 30 ≤ (1 - u) * (1 / 10 ^ 8) := by rw [u_eq]; norm_num
    linarith
  have s := one_sub_mul_le_add_rn M f (by rw [(lit_one M).2, v2]; linarith)
  rw [(lit_one M).2, v2] at s
  have k : 1 + 9 / 10 ^ 9 ≤ (1 - u) * (1 + 99 / 10 ^ 10) := by rw [u_eq]; norm_num
  have m := mul_le_mul_of_nonneg_left (show (1 : ℝ) + 99 / 10 ^ 10 ≤ 1 + M.rn (1 / 10 ^ 8) by linarith)
    (one_sub_u_nonneg)
  linarith

/-- The double of `1e-290`. -/
private lemma constant_e (M : ArithModel) {T : ℝ} (T0 : 0 < T) (T1 : T ≤ 1) (tiny : etaMin ≤ T / 10 ^ 20) :
    T * (9 / 10) ≤ (lit M T).val := by
  obtain ⟨f, v⟩ := small_lit M T T0.le (T1.trans one_le_two)
  rw [v]
  have h := rn_ge M T0.le
  have k : (91 / 100 : ℝ) ≤ 1 - u := by rw [u_eq]; norm_num
  have a := mul_le_mul_of_nonneg_right k T0.le
  have b : T / 10 ^ 20 ≤ T / 100 := div_le_div_of_nonneg_left T0.le (by norm_num) (by norm_num)
  linarith

private lemma T290 : (0 : ℝ) < 1 / 10 ^ 290 ∧ (1 : ℝ) / 10 ^ 290 ≤ 1 ∧ etaMin ≤ 1 / 10 ^ 290 / 10 ^ 20 ∧
    (2 : ℝ) ^ (-970 : ℤ) ≤ 1 / 10 ^ 290 / 2 := by
  have p : (0 : ℝ) < 10 ^ 290 := pow_pos (by norm_num) _
  refine ⟨one_div_pos.2 p, ?_, ?_, ?_⟩
  · rw [div_le_one p]; exact one_le_pow₀ (by norm_num)
  · have e : (1 : ℝ) / 10 ^ 290 / 10 ^ 20 = 1 / 10 ^ 310 := by
      rw [show (310 : ℕ) = 290 + 20 from rfl, pow_add, div_div]
    have q : (10 : ℝ) ^ 310 ≤ 2 ^ 1054 := by
      calc (10 : ℝ) ^ 310 ≤ 10 ^ 312 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ = (10 ^ 3) ^ 104 := by rw [← pow_mul]
        _ ≤ (2 ^ 10) ^ 104 := pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ ≤ 2 ^ 1054 := by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num)
    have a : etaMin ≤ (2 : ℝ) ^ (-1054 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    rw [show (-1054 : ℤ) = -((1054 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast] at a
    rw [e, one_div]
    exact a.trans (inv_anti₀ (pow_pos (by norm_num) _) q)
  · have e : (1 : ℝ) / 10 ^ 290 / 2 = 1 / (10 ^ 290 * 2) := by rw [div_div]
    have q : (10 : ℝ) ^ 290 * 2 ≤ 2 ^ 970 := by
      have a : (10 : ℝ) ^ 290 * 2 ≤ 10 ^ 291 := by
        rw [show (291 : ℕ) = 290 + 1 from rfl, pow_succ]
        exact mul_le_mul_of_nonneg_left (by norm_num) p.le
      calc (10 : ℝ) ^ 290 * 2 ≤ 10 ^ 291 := a
        _ = (10 ^ 3) ^ 97 := by rw [← pow_mul]
        _ ≤ (2 ^ 10) ^ 97 := pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ = 2 ^ 970 := by rw [← pow_mul]
    rw [show (-970 : ℤ) = -((970 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, e, one_div]
    exact inv_anti₀ (mul_pos p two_pos) q

/-! ### The contract -/

private lemma sum_cells (M : ArithModel) {N K G : ℕ} (hN : N ≤ 2400000) (hK : K ≤ 2000) (hG : G ≤ 201)
    (keys : Fin K → ℤ × ℤ) (grp : Fin K → Fin G) (pc : Fin N → Fin K → Float64Val)
    (h : ∀ c k, (pc c k).IsFin ∧ 0 ≤ (pc c k).val) (I : Fin N → Fin K → ℝ)
    (hI : ∀ c k, I c k ≤ (1 + 2 / 10 ^ 10) * (pc c k).val) {s : Float64Val} (hs : s ∈ sup_square M keys grp pc)
    (fin : (raised_square M s).IsFin) :
    S_exact keys grp I ≤ (raised_square M s).val ∧ (2 : ℝ) ^ (-970 : ℤ) ≤ (raised_square M s).val := by
  obtain ⟨v, hv, hs⟩ := hs
  obtain ⟨T0, T1, tiny, big⟩ := T290
  unfold raised_square at fin ⊢
  obtain ⟨fm, -⟩ := add_rn_isFin_args M fin
  have ff := (mul_rn_isFin_args M fm).2
  have hf := (constants M).resolve_right (fun c => c ff)
  have cells : ∀ c, NonNegOrInf (v c) ∧ ((v c).IsFin → (∑ g : Fin G, (if (g : ℕ) = 0 then 1 else 2) *
      (∑ k, (if grp k = g then (if (g : ℕ) = 0 then mult (keys k) else 1) else 0) * Real.sqrt (I c k)) ^ 2)
        ≤ (1 + 8 / 10 ^ 10) * (v c).val + 10000 * etaMin) := by
    intro c
    obtain ⟨z, hz, hv'⟩ := hv c
    exact cell_low M hK hG keys grp (pc c) (h c) (I c) (hI c) hz hv'
  generalize (1 : ℝ) / 10 ^ 290 = T at T0 T1 tiny big fin ⊢
  have a := allowance M hN hs (fun c => (cells c).1) fin T0 tiny hf (constant_e M T0 T1 tiny) _
    (fun c f => (cells c).2 f)
  exact ⟨a.2.1, big.trans a.2.2⟩

private lemma mean_cells (M : ArithModel) {N K : ℕ} (hN : N ≤ 2400000) (hK : K ≤ 2000) (keys : Fin K → ℤ × ℤ)
    (pc : Fin N → Fin K → Float64Val) (h : ∀ c k, (pc c k).IsFin ∧ 0 ≤ (pc c k).val) (I : Fin N → Fin K → ℝ)
    (hI : ∀ c k, I c k ≤ (1 + 2 / 10 ^ 10) * (pc c k).val) {s : Float64Val} (hs : s ∈ mean_square M keys pc)
    (fin : (raised_square M s).IsFin) :
    M_exact keys I ≤ (raised_square M s).val ∧ (2 : ℝ) ^ (-970 : ℤ) ≤ (raised_square M s).val := by
  obtain ⟨v, hv, hs⟩ := hs
  obtain ⟨T0, T1, tiny, big⟩ := T290
  unfold raised_square at fin ⊢
  obtain ⟨fm, -⟩ := add_rn_isFin_args M fin
  have ff := (mul_rn_isFin_args M fm).2
  have hf := (constants M).resolve_right (fun c => c ff)
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have cells : ∀ c, NonNegOrInf (v c) ∧ ((v c).IsFin →
      ∑ k, mult (keys k) * I c k ≤ (1 + 8 / 10 ^ 10) * (v c).val + 10000 * etaMin) := by
    intro c
    have nnk : ∀ k, NonNegOrInf (lit M (mult (keys k))) := fun k =>
      nn_of ⟨(lit_mult M _).1, by rw [(lit_mult M _).2]; exact mult_nonneg _⟩
    obtain ⟨vn, low⟩ := cardDot_low hK (hv c) (fun k => nn_of (h c k)) nnk
    refine ⟨vn, fun f => ?_⟩
    obtain ⟨-, v0, low⟩ := low f
    have le : ∑ k, mult (keys k) * I c k ≤ (1 + 2 / 10 ^ 10) * ∑ k, (pc c k).val * (lit M (mult (keys k))).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [(lit_mult M _).2]
      have a := mul_le_mul_of_nonneg_left (hI c k) (mult_nonneg (keys k))
      have ex : mult (keys k) * ((1 + 2 / 10 ^ 10) * (pc c k).val) =
          (1 + 2 / 10 ^ 10) * ((pc c k).val * mult (keys k)) := by ring
      linarith
    set P := ∑ k, (pc c k).val * (lit M (mult (keys k))).val with hP
    have P0 : 0 ≤ P := Finset.sum_nonneg fun k _ =>
      mul_nonneg (h c k).2 (by rw [(lit_mult M _).2]; exact mult_nonneg _)
    have b := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ (1 + 21 / 10 ^ 11) by norm_num)
    have k : (1 : ℝ) + 2 / 10 ^ 10 ≤ (1 + 21 / 10 ^ 11) * (1 - 3 / 10 ^ 13) := by norm_num
    have d := mul_le_mul_of_nonneg_right k P0
    have g := mul_le_mul_of_nonneg_right (show (1 : ℝ) + 21 / 10 ^ 11 ≤ 1 + 8 / 10 ^ 10 by norm_num) v0
    have f' : (1 + 21 / 10 ^ 11 : ℝ) * (4000 * etaMin) ≤ 10000 * etaMin := by
      have := mul_le_mul_of_nonneg_right (show (1 + 21 / 10 ^ 11 : ℝ) * 4000 ≤ 10000 by norm_num) e0
      linarith
    have ex : (1 + 21 / 10 ^ 11) * ((1 - 3 / 10 ^ 13) * P) = (1 + 21 / 10 ^ 11) * (1 - 3 / 10 ^ 13) * P := by ring
    linarith
  generalize (1 : ℝ) / 10 ^ 290 = T at T0 T1 tiny big fin ⊢
  have a := allowance M hN hs (fun c => (cells c).1) fin T0 tiny hf (constant_e M T0 T1 tiny) _
    (fun c f => (cells c).2 f)
  exact ⟨a.2.1, big.trans a.2.2⟩

/-- A norm ball contains `√(4π raised_square s)`; that number is not below `√(4π X)` and not below `2^-485`. -/
private lemma ball_low {M : ArithModel} {s : Float64Val} {a : Arb} (ha : a ∈ normBall M s) :
    a.Contains (Real.sqrt (4 * Real.pi * (raised_square M s).val)) ∧
      (∀ X, X ≤ (raised_square M s).val → (2 : ℝ) ^ (-970 : ℤ) ≤ (raised_square M s).val →
        Real.sqrt (4 * Real.pi * X) ≤ Real.sqrt (4 * Real.pi * (raised_square M s).val) ∧
        (2 : ℝ) ^ (-485 : ℤ) ≤ Real.sqrt (4 * Real.pi * (raised_square M s).val)) ∧
      (raised_square M s).IsFin := by
  obtain ⟨_, fin, ha⟩ := ha
  refine ⟨ha, fun X hX big => ?_, fin⟩
  have p3 := Real.pi_gt_three
  have t0 : 0 ≤ (raised_square M s).val := le_trans (zpow_nonneg zero_le_two _) big
  refine ⟨Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hX (by positivity)), ?_⟩
  have e : (2 : ℝ) ^ (-970 : ℤ) = ((2 : ℝ) ^ (-485 : ℤ)) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul]; rfl
  refine Real.le_sqrt_of_sq_le ?_
  rw [← e]
  exact big.trans (le_mul_of_one_le_left t0 (by linarith))

/-- A written upper end is not below any number of the ball, if the ball has a number of normal size. -/
private lemma written {M : ArithModel} {a : Arb} {r : Option ℚ} {T : ℚ} (out : r ∈ _upper_decimal M a)
    (hr : r = some T) {y : ℝ} (hy : a.Contains y) (y0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ y) :
    ∀ x, a.Contains x → x ≤ (T : ℝ) :=
  (_upper_decimal.contract M a (Or.inr (y0.trans hy.le_upper)) r out T hr).1

/-- `L₁` is not small for a positive double `w`. -/
private lemma l_1_low {w : ℝ} (w0 : 0 < w) (w1 : w ≤ (2 : ℝ) ^ (1024 : ℤ)) : (2 : ℝ) ^ (-259 : ℤ) ≤ l_1 w := by
  have p0 := Real.pi_pos
  have p4 := Real.pi_le_four
  have a : Real.sqrt (2 * Real.pi) ≤ (2 : ℝ) ^ (2 : ℤ) := by
    refine (Real.sqrt_le_left (zpow_nonneg zero_le_two _)).2 ?_
    have : ((2 : ℝ) ^ (2 : ℤ)) ^ 2 = 16 := by norm_num
    rw [this]; linarith
  have sw : Real.sqrt w ≤ (2 : ℝ) ^ (512 : ℤ) := by
    refine (Real.sqrt_le_left (zpow_nonneg zero_le_two _)).2 ?_
    have e : ((2 : ℝ) ^ (512 : ℤ)) ^ 2 = (2 : ℝ) ^ (1024 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]; rfl
    rw [e]; exact w1
  have b : Real.sqrt (2 * Real.sqrt w) ≤ (2 : ℝ) ^ (257 : ℤ) := by
    refine (Real.sqrt_le_left (zpow_nonneg zero_le_two _)).2 ?_
    have e : ((2 : ℝ) ^ (257 : ℤ)) ^ 2 = 2 * (2 : ℝ) ^ (513 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, show (257 : ℤ) * ((2 : ℕ) : ℤ) = 1 + 513 by norm_num,
        zpow_add₀ (two_ne_zero' ℝ), zpow_one]
    rw [e]
    have le : (2 : ℝ) ^ (512 : ℤ) ≤ 2 ^ (513 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact mul_le_mul_of_nonneg_left (sw.trans le) zero_le_two
  have pos : 0 < Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.sqrt w) := by
    have := Real.sqrt_pos.2 w0
    positivity
  have prod : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.sqrt w) ≤ (2 : ℝ) ^ (259 : ℤ) := by
    have e : (2 : ℝ) ^ (259 : ℤ) = 2 ^ (2 : ℤ) * 2 ^ (257 : ℤ) := by
      rw [← zpow_add₀ (two_ne_zero' ℝ)]; rfl
    rw [e]
    exact mul_le_mul a b (Real.sqrt_nonneg _) (zpow_nonneg zero_le_two _)
  unfold l_1
  rw [show (-259 : ℤ) = -(259 : ℤ) from rfl, zpow_neg, ← one_div]
  exact one_div_le_one_div_of_le pos prod

/-- `second_model_distance`, lines 181-207 and 222-235. Assumed:
- sizes: at most 2000 keys, `k₁+k₂ = grp k` below `G ≤ 201`, at most `2.4·10^6` cells;
- the integrals `IG, IL` of each cell are at most `(1 + 2e-10)` times the stored entries (`_cell`, conclusion);
- `largest` is at least `2^-1022` if it is a number (`cell_suprema` adds `1e-140`);
- `w0` is the number of the text of a positive double.
If the call returns and the eight texts are numbers, then, with `S, M` the exact sums of the page:
1. `d_grad ≥ √(4π S_G)`, `d_laplacian ≥ √(4π S_L)`;
2. `grad_mean ≥ √(4π M_G)`, `laplacian_mean ≥ √(4π M_L)`;
3. every `s ≤ largest` with `s² ≤ N_g N_l / (2π)` for numbers `N_g ≤ √(4π S_G)`, `N_l ≤ √(4π S_L)` is at most `d_0`,
   and every `s` with the second property alone is at most `d_0_agmon`;
4. for the `s` of 3 and `N_g ≤ √(4π S_G)`: `eps ≥ L₁ N_g + s/√w`, `eps_half ≥ L₁ N_g + s/(2√w)`;
5. with `s_G, s_L` the two computed doubles `sup_square` (line 197), `d⁺ = √(4π raised_square s_G)` and
   `Δ⁺ = √(4π raised_square s_L)` the first two bounds before they are written as decimals, there is a number `B`
   (the upper end of line 223) with `√(d⁺ Δ⁺ / (2π)) ≤ B` such that `d° = min(B, largest)` satisfies `d° ≤ d_0`,
   `eps ≥ L₁ d⁺ + d°/√w` and `eps_half ≥ L₁ d⁺ + d°/(2√w)`; also `√(4π S_G) ≤ d⁺ ≤ d_grad`. -/
theorem second_model_distance.contract (M : ArithModel) {N K G : ℕ} (hN : N ≤ 2400000) (hK : K ≤ 2000)
    (hG : G ≤ 201) (keys : Fin K → ℤ × ℤ) (grp : Fin K → Fin G) (pcG pcL : Fin N → Fin K → Float64Val)
    (largest : Float64Val) (w0 : ℝ) (IG IL : Fin N → Fin K → ℝ)
    (entriesG : ∀ c k, IG c k ≤ (1 + 2 / 10 ^ 10) * (pcG c k).val)
    (entriesL : ∀ c k, IL c k ≤ (1 + 2 / 10 ^ 10) * (pcL c k).val)
    (large : largest.IsFin → (2 : ℝ) ^ (-1022 : ℤ) ≤ largest.val)
    (wpos : 0 < w0) (wbig : w0 ≤ (2 : ℝ) ^ (1024 : ℤ))
    (r : Distance) (out : r ∈ second_model_distance M keys grp pcG pcL largest w0)
    (t1 t2 t3 t4 t5 t6 t7 t8 : ℚ)
    (e1 : r.d_grad = some t1) (e2 : r.d_laplacian = some t2) (e3 : r.d_0 = some t3) (e4 : r.d_0_agmon = some t4)
    (e5 : r.grad_mean = some t5) (e6 : r.laplacian_mean = some t6) (e7 : r.eps = some t7)
    (e8 : r.eps_half = some t8) :
    (Real.sqrt (4 * Real.pi * S_exact keys grp IG) ≤ (t1 : ℝ) ∧
      Real.sqrt (4 * Real.pi * S_exact keys grp IL) ≤ (t2 : ℝ)) ∧
    (Real.sqrt (4 * Real.pi * M_exact keys IG) ≤ (t5 : ℝ) ∧
      Real.sqrt (4 * Real.pi * M_exact keys IL) ≤ (t6 : ℝ)) ∧
    (∀ Ng Nl s : ℝ, 0 ≤ Ng → Ng ≤ Real.sqrt (4 * Real.pi * S_exact keys grp IG) → 0 ≤ Nl →
      Nl ≤ Real.sqrt (4 * Real.pi * S_exact keys grp IL) → 0 ≤ s → s ^ 2 ≤ Ng * Nl / (2 * Real.pi) →
      s ≤ (t4 : ℝ) ∧ (s ≤ largest.val → s ≤ (t3 : ℝ) ∧
        l_1 w0 * Ng + s / Real.sqrt w0 ≤ (t7 : ℝ) ∧ l_1 w0 * Ng + s / (2 * Real.sqrt w0) ≤ (t8 : ℝ))) ∧
    (∃ sG ∈ sup_square M keys grp pcG, ∃ sL ∈ sup_square M keys grp pcL, ∃ B : ℝ,
      let dp := Real.sqrt (4 * Real.pi * (raised_square M sG).val)
      let dL := Real.sqrt (4 * Real.pi * (raised_square M sL).val)
      let dz := min B largest.val
      Real.sqrt (4 * Real.pi * S_exact keys grp IG) ≤ dp ∧ dp ≤ (t1 : ℝ) ∧
      Real.sqrt (dp * dL / (2 * Real.pi)) ≤ B ∧ dz ≤ (t3 : ℝ) ∧
      l_1 w0 * dp + dz / Real.sqrt w0 ≤ (t7 : ℝ) ∧ l_1 w0 * dp + dz / (2 * Real.sqrt w0) ≤ (t8 : ℝ)) := by
  obtain ⟨_, hpG, out⟩ := out
  obtain ⟨_, hpL, out⟩ := out
  obtain ⟨sG, hsG, out⟩ := out
  obtain ⟨mG, hmG, out⟩ := out
  obtain ⟨grad, hgrad, out⟩ := out
  obtain ⟨gradm, hgradm, out⟩ := out
  obtain ⟨sL, hsL, out⟩ := out
  obtain ⟨mL, hmL, out⟩ := out
  obtain ⟨lap, hlap, out⟩ := out
  obtain ⟨lapm, hlapm, out⟩ := out
  obtain ⟨_, flarge, out⟩ := out
  obtain ⟨agmon, hag, out⟩ := out
  obtain ⟨d0, hd0, out⟩ := out
  obtain ⟨gp, hgp, out⟩ := out
  obtain ⟨eps, heps, out⟩ := out
  obtain ⟨epsh, hepsh, out⟩ := out
  obtain ⟨T1, h1, out⟩ := out
  obtain ⟨T2, h2, out⟩ := out
  obtain ⟨T3, h3, out⟩ := out
  obtain ⟨T4, h4, out⟩ := out
  obtain ⟨T5, h5, out⟩ := out
  obtain ⟨T6, h6, out⟩ := out
  obtain ⟨T7, h7, out⟩ := out
  obtain ⟨T8, h8, out⟩ := out
  obtain rfl := Prog.mem_pure.1 out
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have p0 := Real.pi_pos
  have h485 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-485 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  -- the four norm balls
  have norm : ∀ (s : Float64Val) (a : Arb) (X : ℝ), a ∈ normBall M s →
      ((raised_square M s).IsFin → X ≤ (raised_square M s).val ∧ (2 : ℝ) ^ (-970 : ℤ) ≤ (raised_square M s).val) →
      a.Contains (Real.sqrt (4 * Real.pi * (raised_square M s).val)) ∧
        Real.sqrt (4 * Real.pi * X) ≤ Real.sqrt (4 * Real.pi * (raised_square M s).val) ∧
        (2 : ℝ) ^ (-485 : ℤ) ≤ Real.sqrt (4 * Real.pi * (raised_square M s).val) := by
    intro s a X ha hX
    obtain ⟨hx, low, fin⟩ := ball_low ha
    obtain ⟨l1, l2⟩ := hX fin
    exact ⟨hx, low X l1 l2⟩
  obtain ⟨cg, lg, bg⟩ := norm sG grad _ hgrad
    (sum_cells M hN hK hG keys grp pcG hpG IG entriesG hsG)
  obtain ⟨cl, ll, bl⟩ := norm sL lap _ hlap
    (sum_cells M hN hK hG keys grp pcL hpL IL entriesL hsL)
  obtain ⟨cgm, lgm, bgm⟩ := norm mG gradm _ hgradm (mean_cells M hN hK keys pcG hpG IG entriesG hmG)
  obtain ⟨clm, llm, blm⟩ := norm mL lapm _ hlapm (mean_cells M hN hK keys pcL hpL IL entriesL hmL)
  set xg := Real.sqrt (4 * Real.pi * (raised_square M sG).val) with hxg
  set xl := Real.sqrt (4 * Real.pi * (raised_square M sL).val) with hxl
  set xgm := Real.sqrt (4 * Real.pi * (raised_square M mG).val) with hxgm
  set xlm := Real.sqrt (4 * Real.pi * (raised_square M mL).val) with hxlm
  have w1 := written h1 e1 cg (h485.trans bg)
  have w2 := written h2 e2 cl (h485.trans bl)
  have w5 := written h5 e5 cgm (h485.trans bgm)
  have w6 := written h6 e6 clm (h485.trans blm)
  refine ⟨⟨lg.trans (w1 _ cg), ll.trans (w2 _ cl)⟩, ⟨lgm.trans (w5 _ cgm), llm.trans (w6 _ clm)⟩, ?_⟩
  have xg0 : 0 ≤ xg := le_trans (zpow_nonneg zero_le_two _) bg
  have xl0 : 0 ≤ xl := le_trans (zpow_nonneg zero_le_two _) bl
  -- the Agmon ball
  have ca := hag xg xl cg cl xg0 xl0
  have ya : (2 : ℝ) ^ (-487 : ℤ) ≤ Real.sqrt (xg * xl / (2 * Real.pi)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have prod := mul_le_mul bg bl (zpow_nonneg zero_le_two _) xg0
    have e : ((2 : ℝ) ^ (-487 : ℤ)) ^ 2 * 16 = 2 ^ (-485 : ℤ) * 2 ^ (-485 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num, ← zpow_add₀ (two_ne_zero' ℝ),
        ← zpow_add₀ (two_ne_zero' ℝ)]
      rfl
    rw [le_div_iff₀ (by positivity)]
    have le : ((2 : ℝ) ^ (-487 : ℤ)) ^ 2 * (2 * Real.pi) ≤ ((2 : ℝ) ^ (-487 : ℤ)) ^ 2 * 16 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    exact le.trans (e ▸ prod)
  have h487 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-487 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have w4 := written h4 e4 ca (h487.trans ya)
  have below : ∀ Ng Nl s : ℝ, Ng ≤ Real.sqrt (4 * Real.pi * S_exact keys grp IG) → 0 ≤ Nl →
      Nl ≤ Real.sqrt (4 * Real.pi * S_exact keys grp IL) → s ^ 2 ≤ Ng * Nl / (2 * Real.pi) →
      s ≤ Real.sqrt (xg * xl / (2 * Real.pi)) := by
    intro Ng Nl s hNg Nl0 hNl hs
    refine Real.le_sqrt_of_sq_le (hs.trans ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul (hNg.trans lg) (hNl.trans ll) Nl0 xg0) (by positivity)
  -- the smaller of the two bounds
  obtain ⟨B, hB, cd⟩ := hd0
  have yB : Real.sqrt (xg * xl / (2 * Real.pi)) ≤ B := hB _ ca
  have lf := large flarge
  have md : (2 : ℝ) ^ (-1022 : ℤ) ≤ min B largest.val := le_min (h487.trans (ya.trans yB)) lf
  have w3 := written h3 e3 cd md
  -- the two sums
  have L0 := l_1_low wpos wbig
  have l0 : 0 ≤ l_1 w0 := le_trans (zpow_nonneg zero_le_two _) L0
  have cgp := hgp xg cg
  have yg : (2 : ℝ) ^ (-744 : ℤ) ≤ l_1 w0 * xg := by
    have e : (2 : ℝ) ^ (-744 : ℤ) = 2 ^ (-259 : ℤ) * 2 ^ (-485 : ℤ) := by
      rw [← zpow_add₀ (two_ne_zero' ℝ)]; rfl
    rw [e]; exact mul_le_mul L0 bg (zpow_nonneg zero_le_two _) l0
  have h744 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-744 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have sw : 0 < Real.sqrt w0 := Real.sqrt_pos.2 wpos
  have md0 : 0 ≤ min B largest.val := le_trans (zpow_nonneg zero_le_two _) md
  have ce := heps _ _ cgp cd
  have ceh := hepsh _ _ cgp cd
  have ye : (2 : ℝ) ^ (-1022 : ℤ) ≤ l_1 w0 * xg + min B largest.val / Real.sqrt w0 :=
    (h744.trans yg).trans (le_add_of_nonneg_right (div_nonneg md0 sw.le))
  have yeh : (2 : ℝ) ^ (-1022 : ℤ) ≤ l_1 w0 * xg + min B largest.val / (2 * Real.sqrt w0) :=
    (h744.trans yg).trans (le_add_of_nonneg_right (div_nonneg md0 (by positivity)))
  have w7 := written h7 e7 ce ye
  have w8 := written h8 e8 ceh yeh
  have sd : ∀ Ng Nl s : ℝ, Ng ≤ Real.sqrt (4 * Real.pi * S_exact keys grp IG) → 0 ≤ Nl →
      Nl ≤ Real.sqrt (4 * Real.pi * S_exact keys grp IL) → s ^ 2 ≤ Ng * Nl / (2 * Real.pi) → s ≤ largest.val →
      s ≤ min B largest.val :=
    fun Ng Nl s hNg Nl0 hNl hs sl => le_min ((below Ng Nl s hNg Nl0 hNl hs).trans yB) sl
  refine ⟨fun Ng Nl s _ hNg Nl0 hNl _ hs => ?_, sG, hsG, sL, hsL, B, lg, w1 _ cg, yB, w3 _ cd, w7 _ ce, w8 _ ceh⟩
  refine ⟨(below Ng Nl s hNg Nl0 hNl hs).trans (w4 _ ca), fun sl => ?_⟩
  have sd := sd Ng Nl s hNg Nl0 hNl hs sl
  have lN : l_1 w0 * Ng ≤ l_1 w0 * xg := mul_le_mul_of_nonneg_left (hNg.trans lg) l0
  refine ⟨sd.trans (w3 _ cd), le_trans (add_le_add lN ?_) (w7 _ ce), le_trans (add_le_add lN ?_) (w8 _ ceh)⟩
  · exact div_le_div_of_nonneg_right sd sw.le
  · exact div_le_div_of_nonneg_right sd (by positivity)

/-! ### A result exists, and the assumptions can hold -/

/-- The ball with radius 0. -/
private def pt (x : ℝ) : Arb := ⟨x, 0, le_rfl⟩

private lemma pt_mem (x : ℝ) : (pt x).Contains x := by
  show |x - x| ≤ (0 : ℝ)
  simp

private lemma pt_eq {x y : ℝ} (h : (pt x).Contains y) : y = x :=
  sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- The number inside the root of a norm ball, then the root. -/
private noncomputable def rootOf (M : ArithModel) (s : Float64Val) : ℝ :=
  Real.sqrt (4 * Real.pi * (raised_square M s).val)

/-- A run of `second_model_distance` with balls of radius 0; `pick` gives the text of a ball. -/
private lemma run (M : ArithModel) {N K G : ℕ} (keys : Fin K → ℤ × ℤ) (grp : Fin K → Fin G)
    (pcG pcL : Fin N → Fin K → Float64Val) (largest : Float64Val) (w0 : ℝ)
    (hpG : ∀ c k, (pcG c k).IsFin ∧ 0 ≤ (pcG c k).val) (hpL : ∀ c k, (pcL c k).IsFin ∧ 0 ≤ (pcL c k).val)
    {sG mG sL mL : Float64Val} (h1 : sG ∈ sup_square M keys grp pcG) (h2 : mG ∈ mean_square M keys pcG)
    (h3 : sL ∈ sup_square M keys grp pcL) (h4 : mL ∈ mean_square M keys pcL)
    (f1 : (raised_square M sG).IsFin) (f2 : (raised_square M mG).IsFin) (f3 : (raised_square M sL).IsFin)
    (f4 : (raised_square M mL).IsFin) (fl : largest.IsFin)
    (pick : Arb → Option ℚ) (hpick : ∀ a, pick a ∈ _upper_decimal M a) :
    let ag := Real.sqrt (rootOf M sG * rootOf M sL / (2 * Real.pi))
    let d := min ag largest.val
    let g := l_1 w0 * rootOf M sG
    (⟨pick (pt (rootOf M sG)), pick (pt (rootOf M sL)), pick (pt d), pick (pt ag), pick (pt (rootOf M mG)),
      pick (pt (rootOf M mL)), pick (pt (g + d / Real.sqrt w0)), pick (pt (g + d / (2 * Real.sqrt w0)))⟩ : Distance)
      ∈ second_model_distance M keys grp pcG pcL largest w0 := by
  intro ag d g
  have nb : ∀ s, (raised_square M s).IsFin → pt (rootOf M s) ∈ normBall M s :=
    fun s f => ⟨(), f, pt_mem _⟩
  have hag : ∀ x y, (pt (rootOf M sG)).Contains x → (pt (rootOf M sL)).Contains y → 0 ≤ x → 0 ≤ y →
      (pt ag).Contains (Real.sqrt (x * y / (2 * Real.pi))) := by
    intro x y hx hy _ _
    rw [pt_eq hx, pt_eq hy]
    exact pt_mem _
  have hd : ∃ B, (∀ x, (pt ag).Contains x → x ≤ B) ∧ (pt d).Contains (min B largest.val) :=
    ⟨ag, fun x hx => (pt_eq hx).le, pt_mem _⟩
  have hg : ∀ x, (pt (rootOf M sG)).Contains x → (pt g).Contains (l_1 w0 * x) := by
    intro x hx
    rw [pt_eq hx]
    exact pt_mem _
  have he : ∀ c : ℝ, ∀ a b, (pt g).Contains a → (pt d).Contains b → (pt (g + d / c)).Contains (a + b / c) := by
    intro c a b ha hb
    rw [pt_eq ha, pt_eq hb]
    exact pt_mem _
  exact ⟨(), hpG, (), hpL, sG, h1, mG, h2, pt (rootOf M sG), nb sG f1, pt (rootOf M mG), nb mG f2, sL, h3, mL, h4,
    pt (rootOf M sL), nb sL f3, pt (rootOf M mL), nb mL f4, (), fl, pt ag, hag, pt d, hd, pt g, hg,
    pt (g + d / Real.sqrt w0), he (Real.sqrt w0), pt (g + d / (2 * Real.sqrt w0)), he (2 * Real.sqrt w0),
    pick (pt (rootOf M sG)), hpick _, pick (pt (rootOf M sL)), hpick _, pick (pt d), hpick _, pick (pt ag), hpick _,
    pick (pt (rootOf M mG)), hpick _, pick (pt (rootOf M mL)), hpick _,
    pick (pt (g + d / Real.sqrt w0)), hpick _, pick (pt (g + d / (2 * Real.sqrt w0))), hpick _, rfl⟩

/-- A result exists if the tests of lines 195 and 219 pass and the four raised sums are finite. -/
theorem second_model_distance.exists_result (M : ArithModel) {N K G : ℕ} (keys : Fin K → ℤ × ℤ)
    (grp : Fin K → Fin G) (pcG pcL : Fin N → Fin K → Float64Val) (largest : Float64Val) (w0 : ℝ)
    (hpG : ∀ c k, (pcG c k).IsFin ∧ 0 ≤ (pcG c k).val) (hpL : ∀ c k, (pcL c k).IsFin ∧ 0 ≤ (pcL c k).val)
    {sG mG sL mL : Float64Val} (h1 : sG ∈ sup_square M keys grp pcG) (h2 : mG ∈ mean_square M keys pcG)
    (h3 : sL ∈ sup_square M keys grp pcL) (h4 : mL ∈ mean_square M keys pcL)
    (f1 : (raised_square M sG).IsFin) (f2 : (raised_square M mG).IsFin) (f3 : (raised_square M sL).IsFin)
    (f4 : (raised_square M mL).IsFin) (fl : largest.IsFin) :
    ∃ r, r ∈ second_model_distance M keys grp pcG pcL largest w0 :=
  ⟨_, run M keys grp pcG pcL largest w0 hpG hpL h1 h2 h3 h4 f1 f2 f3 f4 fl
    (fun a => (_upper_decimal.exists_result M a).choose) fun a => (_upper_decimal.exists_result M a).choose_spec⟩

/-- A ball of radius 0 around a number of `[0, 100]` gets a text that is a number. -/
private lemma number (M : ArithModel) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 100) :
    ∃ D : ℚ, some D ∈ _upper_decimal M (pt y) := by
  have hy : y ∈ defect.defect.upper_end (pt y) := by
    refine ⟨(add_zero y).le, ?_⟩
    show y ≤ y + 0 + (2 : ℝ) ^ (-299 : ℤ) * |y + 0|
    rw [add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (zpow_nonneg zero_le_two _) (abs_nonneg _))
  have big : (202 : ℝ) ≤ omegaMax := by
    have h := two_zpow_le_omegaMax (e := 8) (by norm_num)
    exact le_trans (by norm_num) h
  obtain ⟨ff, fv⟩ := lit_val M (x := y) (by
    rw [abs_of_nonneg y0]
    exact y1.trans (le_trans (by norm_num) big))
  have hf : lit M y ∈ defect.defect.float_of y := by
    intro _
    rw [fv]
    refine ⟨?_, fun h => rn_nonneg M h⟩
    refine (abs_rn_sub_le_of_nonneg M y0).trans ?_
    rw [abs_of_nonneg y0]
    rcases le_total (etaMin / 2) (u * y) with h | h
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  set c := M.add_rn (lit M 1) (lit M (1 / 10 ^ 14)) with hc
  have cf : c.IsFin ∧ |c.val| ≤ 2 := by
    obtain ⟨f1, v1⟩ := lit_one M
    obtain ⟨f2, v2⟩ := small_lit M (1 / 10 ^ 14) (by norm_num) (by norm_num)
    have d0 : 0 ≤ M.rn (1 / 10 ^ 14) := rn_nonneg M (by norm_num)
    have d1 : M.rn (1 / 10 ^ 14) ≤ 1 := by
      have h := rn_mono M (show (1 : ℝ) / 10 ^ 14 ≤ 1 by norm_num)
      rwa [rn_one] at h
    have h2 : IsFloat64Unbounded (2 : ℝ) := by
      have := isFloat64Unbounded_zpow (e := 1) (by norm_num)
      rwa [zpow_one] at this
    have le : |M.rn (1 + M.rn (1 / 10 ^ 14))| ≤ 2 :=
      abs_rn_le_of_abs_le M h2 (by rw [abs_of_nonneg (by linarith)]; linarith)
    have fin : c.IsFin := by
      refine (add_rn_isFin_iff M).2 ⟨f1, f2, ?_⟩
      rw [v1, v2]
      exact le.trans two_le_omegaMax
    refine ⟨fin, ?_⟩
    rw [hc, add_rn_val M fin, v1, v2]
    exact le
  have fb : |(lit M y).val| ≤ 101 := by
    have h101 : IsFloat64Unbounded (101 : ℝ) := ⟨101, 0, by norm_num, by norm_num, by norm_num⟩
    rw [fv]
    exact abs_rn_le_of_abs_le M h101 (by rw [abs_of_nonneg y0]; linarith)
  have vf : (M.mul_rn (lit M y) c).IsFin := by
    refine (mul_rn_isFin_iff M).2 ⟨ff, cf.1, ?_⟩
    have h202 : IsFloat64Unbounded (202 : ℝ) := ⟨202, 0, by norm_num, by norm_num, by norm_num⟩
    refine le_trans (abs_rn_le_of_abs_le M h202 ?_) big
    rw [abs_mul]
    exact (mul_le_mul fb cf.2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨t, ht⟩ := defect.defect.format17e.exists_result (M.mul_rn (lit M y) c)
  obtain ⟨D, hD, -⟩ := ht.1 vf
  subst hD
  exact ⟨D, y, hy, lit M y, hf, ht⟩

/-- The assumptions of `second_model_distance.contract` can hold, with all eight texts numbers: no cells, no keys,
`largest = 1`, `w0 = 1`. -/
example (M : ArithModel) : ∃ (r : Distance) (t1 t2 t3 t4 t5 t6 t7 t8 : ℚ),
    r ∈ second_model_distance M (Fin.elim0 : Fin 0 → ℤ × ℤ) (Fin.elim0 : Fin 0 → Fin 0)
      (fun (_ : Fin 0) => Fin.elim0) (fun (_ : Fin 0) => Fin.elim0) float64One 1 ∧
    r.d_grad = some t1 ∧ r.d_laplacian = some t2 ∧ r.d_0 = some t3 ∧ r.d_0_agmon = some t4 ∧
    r.grad_mean = some t5 ∧ r.laplacian_mean = some t6 ∧ r.eps = some t7 ∧ r.eps_half = some t8 ∧
    (2 : ℝ) ^ (-1022 : ℤ) ≤ float64One.val := by
  -- the four sums are 0
  have hs : float64Zero ∈ sup_square M (Fin.elim0 : Fin 0 → ℤ × ℤ) (Fin.elim0 : Fin 0 → Fin 0)
      (fun (_ : Fin 0) => Fin.elim0) := ⟨fun c => c.elim0, fun c => c.elim0, Or.inr ⟨rfl, rfl⟩⟩
  have hm : float64Zero ∈ mean_square M (Fin.elim0 : Fin 0 → ℤ × ℤ) (fun (_ : Fin 0) => Fin.elim0) :=
    ⟨fun c => c.elim0, fun c => c.elim0, Or.inr ⟨rfl, rfl⟩⟩
  -- the raised sum of 0 is finite and at most 1
  have raised : (raised_square M float64Zero).IsFin ∧ 0 ≤ (raised_square M float64Zero).val ∧
      (raised_square M float64Zero).val ≤ 1 := by
    obtain ⟨f1, v1⟩ := lit_one M
    obtain ⟨f2, v2⟩ := small_lit M (1 / 10 ^ 8) (by norm_num) (by norm_num)
    obtain ⟨f3, v3⟩ := small_lit M (1 / 10 ^ 290) (by positivity)
      (le_trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num))) one_le_two)
    have d0 : 0 ≤ M.rn (1 / 10 ^ 8) := rn_nonneg M (by norm_num)
    have d1 : M.rn (1 / 10 ^ 8) ≤ 1 := by
      have h := rn_mono M (show (1 : ℝ) / 10 ^ 8 ≤ 1 by norm_num)
      rwa [rn_one] at h
    have h2 : IsFloat64Unbounded (2 : ℝ) := by
      have := isFloat64Unbounded_zpow (e := 1) (by norm_num)
      rwa [zpow_one] at this
    have fa : (M.add_rn (lit M 1) (lit M (1 / 10 ^ 8))).IsFin := by
      refine (add_rn_isFin_iff M).2 ⟨f1, f2, ?_⟩
      rw [v1, v2]
      exact (abs_rn_le_of_abs_le M h2 (by rw [abs_of_nonneg (by linarith)]; linarith)).trans two_le_omegaMax
    have e0 : 0 ≤ (lit M (1 / 10 ^ 290)).val := by rw [v3]; exact rn_nonneg M (by positivity)
    have e1 : (lit M (1 / 10 ^ 290)).val ≤ 1 := by
      have h := rn_mono M (show (1 : ℝ) / 10 ^ 290 ≤ 1 from
        div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
      rw [rn_one] at h
      rwa [v3]
    have le : |M.rn (0 + (lit M (1 / 10 ^ 290)).val)| ≤ 1 := by
      rw [zero_add]
      exact abs_rn_le_of_abs_le M isFloat64Unbounded_one (by rw [abs_of_nonneg e0]; exact e1)
    unfold raised_square
    rw [mul_rn_zero_left M fa]
    have fin : (M.add_rn float64Zero (lit M (1 / 10 ^ 290))).IsFin := by
      refine (add_rn_isFin_iff M).2 ⟨isFin_float64Zero, f3, ?_⟩
      rw [val_float64Zero]
      exact le.trans one_le_omegaMax
    refine ⟨fin, ?_⟩
    rw [add_rn_val M fin, val_float64Zero]
    refine ⟨rn_nonneg M (by rw [zero_add]; exact e0), (le_abs_self _).trans le⟩
  obtain ⟨rf, r0, r1⟩ := raised
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have p0 := Real.pi_pos
  set R := rootOf M float64Zero with hR
  have R0 : 0 ≤ R := Real.sqrt_nonneg _
  have R4 : R ≤ 4 := by
    rw [hR]
    unfold rootOf
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    have h := mul_le_mul (show 4 * Real.pi ≤ 16 by linarith) r1 r0 (by norm_num : (0 : ℝ) ≤ 16)
    exact h.trans (by norm_num)
  set ag := Real.sqrt (R * R / (2 * Real.pi)) with hag
  have ag0 : 0 ≤ ag := Real.sqrt_nonneg _
  have ag4 : ag ≤ 4 := by
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul R4 R4 R0 (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  set d := min ag float64One.val with hd
  have d00 : 0 ≤ d := le_min ag0 (by rw [val_float64One]; exact zero_le_one)
  have d11 : d ≤ 1 := by
    rw [hd, val_float64One]
    exact min_le_right _ _
  set g := l_1 1 * R with hg
  have l0 : 0 ≤ l_1 1 := by
    unfold l_1
    exact div_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have l1 : l_1 1 ≤ 1 := by
    unfold l_1
    have a : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := Real.le_sqrt_of_sq_le (by linarith)
    have b : (1 : ℝ) ≤ Real.sqrt (2 * Real.sqrt 1) := Real.le_sqrt_of_sq_le (by rw [Real.sqrt_one]; norm_num)
    have c := mul_le_mul a b zero_le_one (le_trans zero_le_one a)
    rw [one_mul] at c
    exact div_le_self zero_le_one c
  have g0 : 0 ≤ g := mul_nonneg l0 R0
  have g4 : g ≤ 4 := (mul_le_of_le_one_left R0 l1).trans R4
  -- the texts
  classical
  let pick : Arb → Option ℚ := fun a =>
    if h : ∃ D : ℚ, some D ∈ _upper_decimal M a then some h.choose else (_upper_decimal.exists_result M a).choose
  have hpick : ∀ a, pick a ∈ _upper_decimal M a := by
    intro a
    by_cases h : ∃ D : ℚ, some D ∈ _upper_decimal M a
    · rw [show pick a = some h.choose from dif_pos h]
      exact h.choose_spec
    · rw [show pick a = (_upper_decimal.exists_result M a).choose from dif_neg h]
      exact (_upper_decimal.exists_result M a).choose_spec
  have some_of : ∀ y : ℝ, 0 ≤ y → y ≤ 100 → ∃ D, pick (pt y) = some D := by
    intro y y0 y1
    have h := number M y0 y1
    exact ⟨h.choose, dif_pos h⟩
  have out := run M (Fin.elim0 : Fin 0 → ℤ × ℤ) (Fin.elim0 : Fin 0 → Fin 0) (fun (_ : Fin 0) => Fin.elim0)
    (fun (_ : Fin 0) => Fin.elim0) float64One 1 (fun c => c.elim0) (fun c => c.elim0) hs hm hs hm rf rf rf rf
    trivial pick hpick
  obtain ⟨t1, e1⟩ := some_of R R0 (R4.trans (by norm_num))
  obtain ⟨t3, e3⟩ := some_of d d00 (d11.trans (by norm_num))
  obtain ⟨t4, e4⟩ := some_of ag ag0 (ag4.trans (by norm_num))
  have q7 : g + d / Real.sqrt 1 = g + d := by rw [Real.sqrt_one, div_one]
  have q8 : g + d / (2 * Real.sqrt 1) = g + d / 2 := by rw [Real.sqrt_one, mul_one]
  obtain ⟨t7, e7⟩ := some_of (g + d / Real.sqrt 1) (by rw [q7]; exact add_nonneg g0 d00) (by rw [q7]; linarith)
  obtain ⟨t8, e8⟩ := some_of (g + d / (2 * Real.sqrt 1)) (by rw [q8]; exact add_nonneg g0 (div_nonneg d00 zero_le_two))
    (by rw [q8]; linarith)
  refine ⟨_, t1, t1, t3, t4, t1, t1, t7, t8, out, e1, e1, e3, e4, e1, e1, e7, e8, ?_⟩
  rw [val_float64One]
  have h := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (-1022 : ℤ) ≤ 0 by norm_num)
  rwa [zpow_zero] at h

end adjoint.second_model

#print axioms adjoint.second_model._upper_decimal.contract
#print axioms adjoint.second_model._cell.contract
#print axioms adjoint.second_model.second_model_distance.contract
