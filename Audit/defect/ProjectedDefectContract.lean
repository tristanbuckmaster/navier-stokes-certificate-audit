import Audit.defect.ProjectedDefectPieces
import Audit.defect.ProjectedBoundSteps

/-!
# `defect/projected.py`, `projected_defect`: the stored moments and their error number

Page: `projected.md`, `projected_defect`, conclusion 1, *Why* (o) to (iii), *Lost products*, *em = 0*. One cell `K` of the
certificate, one fitted label, one component and one pair `(a, b)`. `projected_defect` is what lines 517, 554-570, 655-659
and the additions of `piece_moments` (lines 747-748) do for these: the list of polar cells that meet `K`, each with its
used pieces, in any order.

`projected_defect.contract`: `|μ̄ - m| + 1e-13 |m| ≤ (1 - 1e-10) em + 1e-284`, and `|μ̄| ≤ 1e-260` if `em = 0`. This is the
hypothesis `moments` of `projected_bound.contract_joined` for one of the 8 parts.

Hypotheses are the contracts of the functions called: `PieceGood` (`rounding_per_bound`, `piece_rules`, `piece_moments`)
and `CellGood` (`cell_pieces`, with the three cases of a very thin ring from `Common/OmittedSets.lean`).
By hand: the plans, the grouping of the pieces, the lists of labels and rows, the integrals themselves.
-/

open NSOrbit NSOrbit.KitFloat Common Real
open defect.projected.Rel

namespace defect.projected

namespace projected_defect

/-- What is stored for one used piece: the outputs of `piece_rules` and `rounding_per_bound`, the middle and half width of
its cell in `t`, its angles, and the number that `piece_moments` adds to `m`. -/
structure Piece where
  E : Float64Val
  t_mid : Float64Val
  t_half : Float64Val
  theta_0 : Float64Val
  theta_1 : Float64Val
  kappa : Float64Val
  tilt : Float64Val
  r_far : Float64Val
  moment : Bound.CF

/-- A polar cell that meets `K`: the radii of its ring, `drop`, the number of parts of the ring, `S = sS` of the label. -/
structure PolarCell where
  inner : Float64Val
  outer : Float64Val
  drop : Float64Val
  splits : ℕ
  S : Float64Val
  pieces : List Piece

/-- Lines 569, 570 for one piece. -/
noncomputable def piece_error (M : ArithModel) (cf diagonal : Float64Val) (C : PolarCell) (p : Piece) : Float64Val :=
  error_number M cf p.E p.t_mid p.t_half p.theta_0 p.theta_1
    (strip M (radial_length M C.inner C.outer diagonal) p.kappa p.tilt p.r_far)

/-- What one polar cell adds to `em`: line 659 and, for each piece, line 748. -/
noncomputable def em_terms (M : ArithModel) (cf dens diagonal : Float64Val) (C : PolarCell) : List Float64Val :=
  M.mul_rn (sliver M dens (radial_length M C.inner C.outer diagonal) C.drop C.splits) C.S ::
    C.pieces.map fun p => M.mul_rn (piece_error M cf diagonal C p) C.S

noncomputable def all_pieces (cells : List PolarCell) : List Piece := cells.flatMap PolarCell.pieces

noncomputable def all_terms (M : ArithModel) (cf dens diagonal : Float64Val) (cells : List PolarCell) : List Float64Val :=
  cells.flatMap (em_terms M cf dens diagonal)

end projected_defect

open projected_defect

/-- `projected_defect` for one cell of the certificate, one fitted label, one component and one `(a, b)`: the stored `m`
and `em`. The tests are lines 540, 547 and the one on the number of pieces. -/
noncomputable def projected_defect (M : ArithModel) (L0 : Float64Val) (q : ℕ)
    (rho_0 rho_1 z_0 z_1 rho_half z_half : Float64Val) (cells : List PolarCell) : Prog (Bound.CF × Float64Val) := do
  let cf ← factor M L0 q rho_half z_half
  let dens ← density M L0 q rho_0 rho_1 z_0 z_1
  let diagonal ← Lib.approx True (8 * u) (2 * etaMin)
    (√((M.sub_rn rho_1 rho_0).val ^ 2 + (M.sub_rn z_1 z_0).val ^ 2))
  Prog.require ((all_pieces cells).length ≤ 2300)
  Prog.require (∀ p ∈ all_pieces cells, (lit M (4 / 10 ^ 13)).le (M.sub_rn p.theta_1 p.theta_0))
  pure (((all_pieces cells).foldl (fun s p => M.add_rn s p.moment.1) float64Zero,
      (all_pieces cells).foldl (fun s p => M.add_rn s p.moment.2) float64Zero),
    (all_terms M cf dens diagonal cells).foldl M.add_rn float64Zero)

namespace projected_defect

/-- The two tests passed: there is a result. -/
theorem exists_result (M : ArithModel) (L0 : Float64Val) (q : ℕ) (rho_0 rho_1 z_0 z_1 rho_half z_half : Float64Val)
    {cells : List PolarCell} (few : (all_pieces cells).length ≤ 2300)
    (wide : ∀ p ∈ all_pieces cells, (lit M (4 / 10 ^ 13)).le (M.sub_rn p.theta_1 p.theta_0)) :
    ∃ r, r ∈ projected_defect M L0 q rho_0 rho_1 z_0 z_1 rho_half z_half cells := by
  unfold projected_defect
  exact Prog.exists_bind (exists_number_over M _ _) fun _ _ => Prog.exists_bind (exists_number_over M _ _) fun _ _ =>
    Prog.exists_bind (Lib.exists_approx (by linarith [u_nonneg]) (by linarith [etaMin_nonneg])) fun _ _ =>
    Prog.exists_bind (Prog.exists_require few) fun _ _ => Prog.exists_bind (Prog.exists_require wide) fun _ _ =>
    Prog.exists_pure _

/-! ### What the called functions give -/

/-- `B = 2 cf t_max (θ₁ - θ₀) ℓ S`. -/
noncomputable def BB (c T Δ len S : ℝ) : ℝ := 2 * c * T * Δ * len * S

/-- One piece. `c` is the exact `cf`, `T = t_max`, `len = ℓ`, `far` the distance of the far corner of `K`; `κ`, `T1` are the
exact numbers of `rounding_per_bound`; `I` is the integral over the piece and `Q` the exact product Gauss rule. -/
structure PieceGood (c T len far : ℝ) (S : Float64Val) (p : Piece) (I Q : ℂ) (κ T1 : ℝ) : Prop where
  κ_size : 1 / 10 ^ 20 ≤ κ
  T1_size : 1 ≤ T1
  κ_held : |p.kappa.val - κ| ≤ 1 / 10 ^ 11 * κ
  T1_held : |p.tilt.val - T1| ≤ 1 / 10 ^ 11 * T1
  far_held : |p.r_far.val - far| ≤ 1 / 10 ^ 11 * far
  t_held : (1 - u) * T ≤ p.t_mid.val + p.t_half.val
  E_nonneg : NonNegOrInf p.E
  fin : S.IsFin → Bound.CFin p.moment
  /-- Contract of `piece_rules`. -/
  rule : S.IsFin → p.E.IsFin → ‖I - Q‖ ≤ c * S.val * p.E.val +
    (21 / 100 * κ + 17 * u * T1 * (far / len)) * BB c T (p.theta_1.val - p.theta_0.val) len S.val
  /-- Contract of `piece_moments`. -/
  sum : S.IsFin → ‖Q - Bound.cv p.moment‖ ≤
    BB c T (p.theta_1.val - p.theta_0.val) len S.val * (64 / 100 * κ + 31 * u * T1 * (far / len)) +
      1 / 10 ^ 290 * max 1 S.val
  size : S.IsFin → ‖Bound.cv p.moment‖ ≤
    62 / 100 * BB c T (p.theta_1.val - p.theta_0.val) len S.val + 1 / 10 ^ 290 * max 1 S.val

/-- The share of `c S ℓ` that is left out on one polar cell: a ring of usual width cut into `n` parts, or a very thin ring
(one part) in one of the cases (a), (b), (c) of the page. -/
def Left (T d : ℝ) (n : ℕ) (X : ℝ) : Prop :=
  X = n * (122 / 100 * T * (115 / 10 ^ 15 + 1127 / 100 * d)) ∨
  ∃ σ O y, 0 ≤ σ ∧ 0 < O ∧ X = OmittedSets.thinX T σ O y + 1375 / 100 * d ∧
    (σ ≤ 11141 / 10 ^ 17 ∧ (24 / 10 * u * O ≤ y ∨ u * O ≤ y ∧ 26 / 10 ^ 14 ≤ d) ∨
      σ ≤ 714 / 10 ^ 16 ∧ (T ≤ 78 / 100 ∧ u * O ≤ y ∨ 17 / 10 * u * O ≤ y))

/-- One polar cell. `μ` is the exact moment of the fitted part over its intersection with `K`, `Is` are the integrals over
its pieces. -/
structure CellGood (c far D : ℝ) (C : PolarCell) (μ : ℂ) (T len X : ℝ) (Is : List ℂ) : Prop where
  T_size : 1 / 10 ^ 12 ≤ T ∧ T ≤ 1
  len_size : 1 / 10 ^ 30 ≤ len
  ring : C.outer.IsFin → len ≤ C.outer.val - C.inner.val
  diagonal : len ≤ D
  drop_nonneg : NonNegOrInf C.drop
  splits : 1 ≤ C.splits ∧ C.splits ≤ 16
  S_nonneg : NonNegOrInf C.S
  pieces : List.Forall₂ (fun p I => ∃ Q κ T1, PieceGood c T len far C.S p I Q κ T1) C.pieces Is
  left : C.drop.IsFin → Left T C.drop.val C.splits X
  /-- Contract of `cell_pieces`: the omitted sets, and the shift of the sides of the pieces. -/
  covered : C.S.IsFin → C.drop.IsFin → ‖μ - Is.sum‖ ≤ c * C.S.val * len * X +
    122 / 100 * c * T * C.S.val * (202 / 10 ^ 14) * far *
      (C.pieces.map fun p => p.theta_1.val - p.theta_0.val).sum

lemma left_paid {T d X : ℝ} {n : ℕ} (T0 : 0 ≤ T) (T1 : T ≤ 1) (d0 : 0 ≤ d) (n1 : 1 ≤ n) (h : Left T d n X) :
    X ≤ (5 / 10 ^ 13 + 17 * d) * n := by
  have n' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have p : 0 ≤ 5 / 10 ^ 13 + 17 * d := by positivity
  rcases h with rfl | ⟨σ, O, y, s0, O0, rfl, ⟨s1, h | h⟩ | ⟨s1, h⟩⟩
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have a := OmittedSets.omitted_paid d0
    have b : 122 / 100 * T * (115 / 10 ^ 15 + 1127 / 100 * d) ≤ 122 / 100 * (115 / 10 ^ 15 + 1127 / 100 * d) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · exact (OmittedSets.thin_a T0 T1 s0 s1 O0 h d0).trans (le_mul_of_one_le_right p n')
  · exact (OmittedSets.thin_b T0 T1 s0 s1 O0 h.1 h.2).trans (le_mul_of_one_le_right p n')
  · exact (OmittedSets.thin_c T0 T1 s0 s1 O0 h d0).trans (le_mul_of_one_le_right p n')

/-! ### One piece and one polar cell -/

/-- *Why* (i), (ii) and *Lost products*: what is needed for a piece against its exact error number. `63/10^14` pays the
additions into `m` and the `1e-13 |m|`. -/
lemma piece_real {c T Δ S len far κ T1 E : ℝ} (c0 : 1 / 10 ^ 3 ≤ c) (T0 : 1 / 10 ^ 12 ≤ T) (Δ0 : 3 / 10 ^ 13 ≤ Δ)
    (S0 : 0 ≤ S) (l0 : 0 < len) (lf : len ≤ far) (f1 : 1 ≤ far) (κ0 : 0 ≤ κ) (T10 : 0 ≤ T1) :
    (c * S * E + (21 / 100 * κ + 17 * u * T1 * (far / len)) * BB c T Δ len S) +
      (BB c T Δ len S * (64 / 100 * κ + 31 * u * T1 * (far / len)) + 1 / 10 ^ 290 * max 1 S) +
      122 / 100 * c * T * S * (202 / 10 ^ 14) * far * Δ +
      63 / 10 ^ 14 * (62 / 100 * BB c T Δ len S + 1 / 10 ^ 290 * max 1 S) ≤
    c * (E + 2 * T * Δ * (len * κ + (4 / 10 ^ 12 + 64 * u * T1) * far)) * S + 2 / 10 ^ 290 := by
  have cp : 0 < c := lt_of_lt_of_le (by norm_num) c0
  have Tp : 0 < T := lt_of_lt_of_le (by norm_num) T0
  have Δp : 0 < Δ := lt_of_lt_of_le (by norm_num) Δ0
  obtain ⟨X, hX⟩ : ∃ X, X = c * T * Δ * S := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have Xlow : 1 / 10 ^ 28 * S ≤ X := by
    rw [hX]
    refine mul_le_mul_of_nonneg_right ?_ S0
    have a := mul_le_mul (mul_le_mul c0 T0 (by norm_num) cp.le) Δ0 (by norm_num) (by positivity)
    refine le_trans (by norm_num) a
  have u0 := u_nonneg
  have B1 : BB c T Δ len S = 2 * (X * len) := by rw [hX]; unfold BB; ring
  have q : far / len * (X * len) = X * far := by field_simp
  have a0 : 0 ≤ X * len * κ := by positivity
  have b0 : 0 ≤ u * T1 * (X * far) := by positivity
  have d1 : X * len ≤ X * far := mul_le_mul_of_nonneg_left lf X0
  have d2 : X ≤ X * far := le_mul_of_one_le_right X0 f1
  have m : max 1 S ≤ 1 + S := max_le (by linarith) (by linarith)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 10 ^ 290 := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have δs : δ ≤ 1 / 10 ^ 50 := by
    rw [hδ]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have δS : δ * S ≤ 1 / 10 ^ 22 * X := by
    have h1 := mul_le_mul_of_nonneg_right δs S0
    have h2 : (1 : ℝ) / 10 ^ 50 * S = 1 / 10 ^ 22 * (1 / 10 ^ 28 * S) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left Xlow (by norm_num))
  have δm := mul_le_mul_of_nonneg_left m δ0
  rw [show (2 : ℝ) / 10 ^ 290 = 2 * δ by rw [hδ]; ring, ← hδ, B1]
  have e1 : (21 / 100 * κ + 17 * u * T1 * (far / len)) * (2 * (X * len)) =
      42 / 100 * (X * len * κ) + 34 * (u * T1 * (X * far)) := by rw [← q]; ring
  have e2 : 2 * (X * len) * (64 / 100 * κ + 31 * u * T1 * (far / len)) =
      128 / 100 * (X * len * κ) + 62 * (u * T1 * (X * far)) := by rw [← q]; ring
  have e3 : 122 / 100 * c * T * S * (202 / 10 ^ 14) * far * Δ = 122 / 100 * (202 / 10 ^ 14) * (X * far) := by
    rw [hX]; ring
  have e4 : c * (E + 2 * T * Δ * (len * κ + (4 / 10 ^ 12 + 64 * u * T1) * far)) * S =
      c * S * E + 2 * (X * len * κ) + 8 / 10 ^ 12 * (X * far) + 128 * (u * T1 * (X * far)) := by rw [hX]; ring
  rw [e1, e2, e3, e4]
  linarith

/-- A stored product `x S` whose first factor carries the factor `UP`. -/
lemma product_low (M : ArithModel) {x S : Float64Val} {y : ℝ} (f : (M.mul_rn x S).IsFin) (S0 : 0 ≤ S.val)
    (h : Lo x (y * (1 + 1 / 10 ^ 9)) 2 64) (y0 : 0 ≤ y) :
    0 ≤ (M.mul_rn x S).val ∧ y * S.val ≤ (1 - 2 / 10 ^ 10) * (M.mul_rn x S).val + 1 / 10 ^ 290 := by
  have x0 := h.val_nonneg
  rw [mul_rn_val M f]
  have r := rn_ge M (mul_nonneg x0 S0)
  have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.2 S0) one_sub_u_nonneg
  have b := mul_le_mul_of_nonneg_right up_pays (mul_nonneg y0 S0)
  have e : (1 - u) * (fl 2 64 * (y * (1 + 1 / 10 ^ 9)) * S.val) = fl 2 65 * (1 + 1 / 10 ^ 9) * (y * S.val) := by
    rw [fl_succ 2 64]; ring
  have η : etaMin / 2 ≤ 1 / 10 ^ 290 := by
    have h1 : etaMin ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 10 ^ 290 := by
      have e3 : (2 : ℝ) ^ (-1000 : ℤ) = 1 / (2 : ℝ) ^ 1000 := by rw [zpow_neg, one_div]; norm_cast
      rw [e3]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [show (10 : ℝ) ^ 290 = (10 ^ 29) ^ 10 from pow_mul 10 29 10,
        show (2 : ℝ) ^ 1000 = (2 ^ 100) ^ 10 from pow_mul 2 100 10]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) 10
    have := etaMin_nonneg
    linarith
  have yS := mul_nonneg y0 S0
  have r0 := rn_nonneg M (mul_nonneg x0 S0)
  refine ⟨r0, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 10 ^ 290 := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  rw [← hδ] at η ⊢
  rw [e] at a
  have k : (1 + 95 / 10 ^ 11) * (y * S.val) ≤ M.rn (x.val * S.val) + δ := by linarith only [a, b, r, η]
  linarith only [k, r0, δ0, yS]

section
variable (M : ArithModel) {L0 : Float64Val} {q : ℕ} {rho_0 rho_1 z_0 z_1 rho_half z_half : Float64Val}

/-- One polar cell: what is needed for the omitted sets and for all its pieces is below what it adds to `em`. -/
lemma cell_paid {c far D : ℝ} {cf dens diagonal : Float64Val} (c0 : 1 / 10 ^ 3 ≤ c) (hcf : Lo cf c 0 30)
    (hd : Lo dens c 0 30) (Df : D ≤ far) (f1 : 1 ≤ far) (diag : diagonal.IsFin → (1 - 12 * u) * D ≤ diagonal.val)
    {C : PolarCell} {μ : ℂ} {T len X : ℝ} {Is : List ℂ} (g : CellGood c far D C μ T len X Is)
    (wide : ∀ p ∈ C.pieces, 3 / 10 ^ 13 ≤ p.theta_1.val - p.theta_0.val)
    (fin : ∀ v ∈ em_terms M cf dens diagonal C, v.IsFin) :
    (∀ v ∈ em_terms M cf dens diagonal C, 0 ≤ v.val) ∧ C.S.IsFin ∧ (∀ p ∈ C.pieces, Bound.CFin p.moment) ∧
    ‖μ - (C.pieces.map fun p => Bound.cv p.moment).sum‖ +
        63 / 10 ^ 14 * (C.pieces.map fun p => ‖Bound.cv p.moment‖).sum ≤
      (1 - 2 / 10 ^ 10) * ((em_terms M cf dens diagonal C).map Float64Val.val).sum +
        3 / 10 ^ 290 * (em_terms M cf dens diagonal C).length := by
  have cp : 0 ≤ c := le_trans (by norm_num) c0
  have T0 : 0 ≤ T := le_trans (by norm_num) g.T_size.1
  have lp : 0 < len := lt_of_lt_of_le (by positivity) g.len_size
  have lf : len ≤ far := g.diagonal.trans Df
  have fs : (M.mul_rn (sliver M dens (radial_length M C.inner C.outer diagonal) C.drop C.splits) C.S).IsFin :=
    fin _ (by simp [em_terms])
  obtain ⟨fsl, fS⟩ := mul_rn_isFin_args M fs
  have S0 := g.S_nonneg.2 fS
  have frl : (radial_length M C.inner C.outer diagonal).IsFin :=
    (mul_rn_isFin_args M (mul_rn_isFin_args M (mul_rn_isFin_args M fsl).1).1).2
  have rl := radial_length_low M g.len_size g.ring g.diagonal diag frl
  obtain ⟨fd, sl⟩ := sliver_low M c0 hd g.len_size rl g.drop_nonneg g.splits.1 g.splits.2 fsl
  have d0 := g.drop_nonneg.2 fd
  -- the omitted sets
  have sl' : Lo (sliver M dens (radial_length M C.inner C.outer diagonal) C.drop C.splits)
      (c * len * ((5 / 10 ^ 13 + 17 * C.drop.val) * C.splits) * (1 + 1 / 10 ^ 9)) 2 64 := by
    have := sl.mono (j := 2) (l := 64) (by norm_num) le_rfl
    rwa [show c * (len * (1 + 1 / 10 ^ 9)) * (5 / 10 ^ 13 + 17 * C.drop.val) * C.splits =
      c * len * ((5 / 10 ^ 13 + 17 * C.drop.val) * C.splits) * (1 + 1 / 10 ^ 9) by ring] at this
  obtain ⟨p0, pl⟩ := product_low M fs S0 sl' (by positivity)
  have om : c * C.S.val * len * X ≤
      (1 - 2 / 10 ^ 10) * (M.mul_rn (sliver M dens (radial_length M C.inner C.outer diagonal) C.drop C.splits) C.S).val +
        1 / 10 ^ 290 := by
    refine le_trans ?_ pl
    have := mul_le_mul_of_nonneg_left (left_paid T0 g.T_size.2 d0 g.splits.1 (g.left fd))
      (show 0 ≤ c * C.S.val * len by positivity)
    refine this.trans (le_of_eq (by ring))
  -- the pieces
  have each : ∀ p I, p ∈ C.pieces → (∃ Q κ T1, PieceGood c T len far C.S p I Q κ T1) →
      0 ≤ (M.mul_rn (piece_error M cf diagonal C p) C.S).val ∧ Bound.CFin p.moment ∧
      ‖I - Bound.cv p.moment‖ + 122 / 100 * c * T * C.S.val * (202 / 10 ^ 14) * far * (p.theta_1.val - p.theta_0.val) +
          63 / 10 ^ 14 * ‖Bound.cv p.moment‖ ≤
        (1 - 2 / 10 ^ 10) * (M.mul_rn (piece_error M cf diagonal C p) C.S).val + 3 / 10 ^ 290 := by
    rintro p I hp ⟨Q, κ, T1, h⟩
    have fp : (M.mul_rn (piece_error M cf diagonal C p) C.S).IsFin :=
      fin _ (by unfold em_terms; exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩))
    have fe := (mul_rn_isFin_args M fp).1
    have fe' := fe
    unfold piece_error error_number at fe'
    have fa := add_rn_isFin_args M (mul_rn_isFin_args M (mul_rn_isFin_args M fe').1).2
    have fst := (mul_rn_isFin_args M fa.2).2
    have κ0 : 0 ≤ κ := le_trans (by norm_num) h.κ_size
    have T10 : 0 ≤ T1 := by linarith [h.T1_size]
    have E0 := h.E_nonneg.2 fa.1
    have Δ0 := wide p hp
    have rl' : Lo (radial_length M C.inner C.outer diagonal) len 0 20 := rl.le lp.le (by linarith)
    have st := strip_low M g.len_size h.κ_size h.T1_size f1 rl' (Lo.held κ0 h.κ_held) (Lo.held T10 h.T1_held)
      (Lo.held (by linarith) h.far_held) fst
    have st0 : 1 / 10 ^ 12 ≤ len * κ + (4 / 10 ^ 12 + 64 * u * T1) * far := by
      have a1 : 0 ≤ len * κ := mul_nonneg lp.le κ0
      have a2 : 0 ≤ 64 * u * T1 := mul_nonneg (mul_nonneg (by norm_num) u_nonneg) T10
      have a3 : 4 / 10 ^ 12 * 1 ≤ (4 / 10 ^ 12 + 64 * u * T1) * far :=
        mul_le_mul (by linarith) f1 (by norm_num) (by positivity)
      linarith
    have el := error_number_low M c0 hcf h.E_nonneg g.T_size.1 h.t_held Δ0 st0 st fe
    have Δp : 0 ≤ p.theta_1.val - p.theta_0.val := le_trans (by norm_num) Δ0
    obtain ⟨P0, Pl⟩ := product_low M fp S0 el
      (mul_nonneg cp (add_nonneg E0 (mul_nonneg (by positivity) (le_trans (by norm_num) st0))))
    refine ⟨P0, h.fin fS, ?_⟩
    have re := piece_real (E := p.E.val) c0 g.T_size.1 Δ0 S0 lp lf f1 κ0 T10
    have tri := norm_sub_le_norm_sub_add_norm_sub I Q (Bound.cv p.moment)
    have r1 := h.rule fS fa.1
    have r2 := h.sum fS
    have r3 := mul_le_mul_of_nonneg_left (h.size fS) (show (0 : ℝ) ≤ 63 / 10 ^ 14 by norm_num)
    have δ : (3 : ℝ) / 10 ^ 290 = 2 / 10 ^ 290 + 1 / 10 ^ 290 := by ring
    linarith
  -- all pieces of the cell
  have all : ∀ (l : List Piece) (Js : List ℂ), List.Forall₂ (fun p I => ∃ Q κ T1, PieceGood c T len far C.S p I Q κ T1) l Js →
      (∀ p ∈ l, p ∈ C.pieces) →
      (∀ p ∈ l, 0 ≤ (M.mul_rn (piece_error M cf diagonal C p) C.S).val ∧ Bound.CFin p.moment) ∧
      ‖Js.sum - (l.map fun p => Bound.cv p.moment).sum‖ +
          122 / 100 * c * T * C.S.val * (202 / 10 ^ 14) * far * (l.map fun p => p.theta_1.val - p.theta_0.val).sum +
          63 / 10 ^ 14 * (l.map fun p => ‖Bound.cv p.moment‖).sum ≤
        (1 - 2 / 10 ^ 10) * (l.map fun p => (M.mul_rn (piece_error M cf diagonal C p) C.S).val).sum +
          3 / 10 ^ 290 * l.length := by
    intro l Js h
    induction h with
    | nil => intro _; simp
    | @cons p I l Js hp _ ih =>
      intro mem
      obtain ⟨a1, a2⟩ := ih fun p hp => mem p (List.mem_cons_of_mem _ hp)
      obtain ⟨b1, b2, b3⟩ := each p I (mem p List.mem_cons_self) hp
      refine ⟨fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ ⟨b1, b2⟩) (a1 x), ?_⟩
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have t := norm_add_le (I - Bound.cv p.moment) (Js.sum - (l.map fun p => Bound.cv p.moment).sum)
      rw [show I - Bound.cv p.moment + (Js.sum - (l.map fun p => Bound.cv p.moment).sum) =
        I + Js.sum - (Bound.cv p.moment + (l.map fun p => Bound.cv p.moment).sum) by ring] at t
      push_cast
      linarith
  obtain ⟨a1, a2⟩ := all C.pieces Is g.pieces fun _ h => h
  refine ⟨?_, fS, fun p hp => (a1 p hp).2, ?_⟩
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact p0
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      exact (a1 p hp).1
  · have cov := g.covered fS fd
    have tri := norm_sub_le_norm_sub_add_norm_sub μ Is.sum (C.pieces.map fun p => Bound.cv p.moment).sum
    have δ : (3 : ℝ) / 10 ^ 290 = 2 / 10 ^ 290 + 1 / 10 ^ 290 := by ring
    have δ0 : (0 : ℝ) ≤ 2 / 10 ^ 290 := by positivity
    simp only [em_terms, List.map_cons, List.sum_cons, List.length_cons, List.map_map, List.length_map, Function.comp_def]
    push_cast
    linarith

end

/-! ### All polar cells, and the additions -/

lemma cells_paid (M : ArithModel) {c far D : ℝ} {cf dens diagonal : Float64Val} (c0 : 1 / 10 ^ 3 ≤ c)
    (hcf : Lo cf c 0 30) (hd : Lo dens c 0 30) (Df : D ≤ far) (f1 : 1 ≤ far)
    (diag : diagonal.IsFin → (1 - 12 * u) * D ≤ diagonal.val) :
    ∀ (cells : List PolarCell) (μs : List ℂ), List.Forall₂ (fun C μ => ∃ T len X Is, CellGood c far D C μ T len X Is) cells μs →
    (∀ p ∈ all_pieces cells, 3 / 10 ^ 13 ≤ p.theta_1.val - p.theta_0.val) →
    (∀ v ∈ all_terms M cf dens diagonal cells, v.IsFin) →
    (∀ v ∈ all_terms M cf dens diagonal cells, 0 ≤ v.val) ∧ (∀ C ∈ cells, C.S.IsFin) ∧
    (∀ p ∈ all_pieces cells, Bound.CFin p.moment) ∧
    ‖μs.sum - ((all_pieces cells).map fun p => Bound.cv p.moment).sum‖ +
        63 / 10 ^ 14 * ((all_pieces cells).map fun p => ‖Bound.cv p.moment‖).sum ≤
      (1 - 2 / 10 ^ 10) * ((all_terms M cf dens diagonal cells).map Float64Val.val).sum +
        3 / 10 ^ 290 * (all_terms M cf dens diagonal cells).length := by
  intro cells μs h
  induction h with
  | nil => intro _ _; simp [all_pieces, all_terms]
  | @cons C μ cells μs hC _ ih =>
    intro wide fin
    obtain ⟨T, len, X, Is, g⟩ := hC
    have ep : all_pieces (C :: cells) = C.pieces ++ all_pieces cells := by simp [all_pieces]
    have et : all_terms M cf dens diagonal (C :: cells) =
      em_terms M cf dens diagonal C ++ all_terms M cf dens diagonal cells := by simp [all_terms]
    rw [ep] at wide ⊢
    rw [et] at fin ⊢
    obtain ⟨a1, a2, a3, a4⟩ := cell_paid M c0 hcf hd Df f1 diag g (fun p hp => wide p (List.mem_append_left _ hp))
      (fun v hv => fin v (List.mem_append_left _ hv))
    obtain ⟨b1, b2, b3, b4⟩ := ih (fun p hp => wide p (List.mem_append_right _ hp))
      (fun v hv => fin v (List.mem_append_right _ hv))
    refine ⟨fun v hv => (List.mem_append.1 hv).elim (a1 v) (b1 v),
      fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ a2) (b2 x),
      fun p hp => (List.mem_append.1 hp).elim (a3 p) (b3 p), ?_⟩
    simp only [List.map_append, List.sum_append, List.length_append, List.sum_cons]
    have t := norm_add_le (μ - (C.pieces.map fun p => Bound.cv p.moment).sum)
      (μs.sum - ((all_pieces cells).map fun p => Bound.cv p.moment).sum)
    rw [show μ - (C.pieces.map fun p => Bound.cv p.moment).sum +
        (μs.sum - ((all_pieces cells).map fun p => Bound.cv p.moment).sum) =
      μ + μs.sum - ((C.pieces.map fun p => Bound.cv p.moment).sum +
        ((all_pieces cells).map fun p => Bound.cv p.moment).sum) by ring] at t
    push_cast
    linarith

/-- `n` roundings, for `n` below a bound `N` of moderate size. -/
lemma pow_small (n : ℕ) (N : ℝ) (h : (n : ℝ) ≤ N) (h1 : N * u ≤ 1) : (1 + u) ^ n ≤ 1 + (N * u + (N * u) ^ 2) := by
  have u0 := u_nonneg
  have x : 1 + u ≤ exp u := by have := add_one_le_exp u; linarith
  have p := pow_le_pow_left₀ (by linarith) x n
  rw [← exp_nat_mul] at p
  have k0 : 0 ≤ (n : ℝ) * u := mul_nonneg (by positivity) u0
  have k : (n : ℝ) * u ≤ N * u := mul_le_mul_of_nonneg_right h u0
  have y := abs_exp_sub_one_sub_id_le (x := (n : ℝ) * u) (by rw [abs_of_nonneg k0]; linarith)
  have z := (abs_le.1 y).2
  have w := pow_le_pow_left₀ k0 k 2
  linarith

/-- The complex number of two sums of additions one after the other, against the exact sum. -/
lemma complex_sum (M : ArithModel) (l : List Piece) (few : l.length ≤ 2300) {m : Bound.CF} (hm : Bound.CFin m)
    (h1 : m.1 = l.foldl (fun s p => M.add_rn s p.moment.1) float64Zero)
    (h2 : m.2 = l.foldl (fun s p => M.add_rn s p.moment.2) float64Zero) :
    ‖(l.map fun p => Bound.cv p.moment).sum - Bound.cv m‖ ≤ 52 / 10 ^ 14 * (l.map fun p => ‖Bound.cv p.moment‖).sum := by
  have one : ∀ (f : Piece → Float64Val) (r : Float64Val) (hr : r.IsFin)
      (e : r = l.foldl (fun s p => M.add_rn s (f p)) float64Zero) (k : ∀ p, |(f p).val| ≤ ‖Bound.cv p.moment‖),
      |r.val - (l.map fun p => (f p).val).sum| ≤ 26 / 10 ^ 14 * (l.map fun p => ‖Bound.cv p.moment‖).sum := by
    intro f r hr e k
    have e' : r = (l.map f).foldl M.add_rn float64Zero := by rw [e, List.foldl_map]
    rw [e'] at hr ⊢
    obtain ⟨-, -, c⟩ := Bound.foldl_add_close M _ _ hr
    simp only [val_float64Zero, abs_zero, zero_add, List.map_map, List.length_map, Function.comp_def] at c
    refine c.trans ?_
    have s0 : 0 ≤ (l.map fun p => |(f p).val|).sum := List.sum_nonneg fun x hx => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _
    have s1 : (l.map fun p => |(f p).val|).sum ≤ (l.map fun p => ‖Bound.cv p.moment‖).sum :=
      List.sum_le_sum fun p _ => k p
    have g : (1 + u) ^ l.length - 1 ≤ 26 / 10 ^ 14 := by
      have a := pow_small l.length 2300 (by exact_mod_cast few) (by unfold u; norm_num)
      have b : (2300 : ℝ) * u + (2300 * u) ^ 2 ≤ 26 / 10 ^ 14 := by unfold u; norm_num
      linarith
    exact mul_le_mul g s1 s0 (by norm_num)
  have a := one (fun p => p.moment.1) m.1 hm.1 h1 fun p => Complex.abs_re_le_norm (Bound.cv p.moment)
  have b := one (fun p => p.moment.2) m.2 hm.2 h2 fun p => Complex.abs_im_le_norm (Bound.cv p.moment)
  have re : ((l.map fun p => Bound.cv p.moment).sum).re = (l.map fun p => p.moment.1.val).sum := by
    clear a b one h1 h2 few
    induction l with
    | nil => simp
    | cons p l ih => simp only [List.map_cons, List.sum_cons, Complex.add_re, ih]; rfl
  have im : ((l.map fun p => Bound.cv p.moment).sum).im = (l.map fun p => p.moment.2.val).sum := by
    clear a b one h1 h2 few re
    induction l with
    | nil => simp
    | cons p l ih => simp only [List.map_cons, List.sum_cons, Complex.add_im, ih]; rfl
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, re, im, abs_sub_comm, abs_sub_comm (l.map fun p => p.moment.2.val).sum]
  change |m.1.val - _| + |m.2.val - _| ≤ _
  linarith

/-- The far corner of a cell, and its diagonal. -/
lemma far_facts {L0 rho_0 rho_1 z_0 z_1 rho_half z_half : Float64Val} {q : ℕ}
    (h : CellOk L0 q rho_0 rho_1 z_0 z_1 rho_half z_half) :
    1 ≤ rpbFar rho_1.val z_1.val ∧ √((rho_1.val - rho_0.val) ^ 2 + (z_1.val - z_0.val) ^ 2) ≤ rpbFar rho_1.val z_1.val := by
  have a := h.rho_side
  have b := h.z_side
  obtain ⟨c, d⟩ := h.corner
  unfold rpbFar
  refine ⟨le_sqrt_of_sq_le (by nlinarith), sqrt_le_sqrt (by nlinarith)⟩

/-- `np.hypot` of the two rounded sides. -/
lemma diagonal_low (M : ArithModel) {L0 rho_0 rho_1 z_0 z_1 rho_half z_half : Float64Val} {q : ℕ}
    (h : CellOk L0 q rho_0 rho_1 z_0 z_1 rho_half z_half) {diagonal : Float64Val}
    (hd : diagonal ∈ Lib.approx True (8 * u) (2 * etaMin)
      (√((M.sub_rn rho_1 rho_0).val ^ 2 + (M.sub_rn z_1 z_0).val ^ 2))) :
    (1 - 12 * u) * √((rho_1.val - rho_0.val) ^ 2 + (z_1.val - z_0.val) ^ 2) ≤ diagonal.val := by
  have a := h.rho_side
  have b := h.z_side
  have u0 := u_nonneg
  have us := u_le
  have near : ∀ {x y : Float64Val}, x.IsFin → y.IsFin → 1 ≤ y.val - x.val → y.val - x.val ≤ 60000 →
      (1 - u) * (y.val - x.val) ≤ (M.sub_rn y x).val ∧ (M.sub_rn y x).val ≤ 2 * (y.val - x.val) := by
    intro x y hx hy l1 l2
    have fin : (M.sub_rn y x).IsFin := by
      rw [sub_rn_finite M hy hx]
      exact (lit_val M (x := y.val - x.val) (by
        rw [abs_of_nonneg (by linarith)]
        have := mid_high
        have := omegaMax_nonneg
        have : (60000 : ℝ) ≤ 10 ^ 200 := by norm_num
        linarith)).1
    have r := abs_le.1 (sub_rn_rel_err M fin)
    rw [abs_of_nonneg (show 0 ≤ y.val - x.val by linarith)] at r
    refine ⟨by linarith [r.1], ?_⟩
    have := mul_le_mul_of_nonneg_right us (show 0 ≤ y.val - x.val by linarith)
    linarith [r.2]
  have r := near h.fins.1.1 h.fins.1.2 a (by linarith [h.corner.1, h.rho_1_le])
  have z := near h.fins.2.1 h.fins.2.2 b (by linarith [h.corner.2, h.z_1_le])
  set w := rho_1.val - rho_0.val
  set v := z_1.val - z_0.val
  set w' := (M.sub_rn rho_1 rho_0).val
  set v' := (M.sub_rn z_1 z_0).val
  have um := one_sub_u_nonneg
  have w0 : 0 ≤ (1 - u) * w := mul_nonneg um (by linarith)
  have v0 : 0 ≤ (1 - u) * v := mul_nonneg um (by linarith)
  have low : (1 - u) * √(w ^ 2 + v ^ 2) ≤ √(w' ^ 2 + v' ^ 2) := by
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_sqrt (by positivity)]
    have s1 := pow_le_pow_left₀ w0 r.1 2
    have s2 := pow_le_pow_left₀ v0 z.1 2
    linarith [show (1 - u) ^ 2 * (w ^ 2 + v ^ 2) = ((1 - u) * w) ^ 2 + ((1 - u) * v) ^ 2 by ring]
  have w1 : w' ≤ 120000 := by linarith [r.2, h.corner.1, h.rho_1_le]
  have v1 : v' ≤ 120000 := by linarith [z.2, h.corner.2, h.z_1_le]
  have high : √(w' ^ 2 + v' ^ 2) ≤ 10 ^ 200 := by
    rw [sqrt_le_left (by positivity)]
    have s1 := pow_le_pow_left₀ (w0.trans r.1) w1 2
    have s2 := pow_le_pow_left₀ (v0.trans z.1) v1 2
    refine (add_le_add s1 s2).trans (by norm_num)
  obtain ⟨-, e⟩ := hd trivial (by
    rw [abs_of_nonneg (sqrt_nonneg _)]
    have := mid_high
    have q : (0 : ℝ) ≤ 10 ^ 200 := by positivity
    linarith)
  rw [abs_of_nonneg (sqrt_nonneg _)] at e
  have e1 := (abs_le.1 e).1
  have D1 : 1 ≤ √(w ^ 2 + v ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  have η : 2 * etaMin ≤ u := two_eta.trans (by unfold u; norm_num)
  have m := mul_le_mul_of_nonneg_left low (show 0 ≤ 1 - 8 * u by linarith)
  have p : 0 ≤ u ^ 2 * √(w ^ 2 + v ^ 2) := by positivity
  have t := mul_le_mul_of_nonneg_left D1 u0
  have ex : (1 - 8 * u) * ((1 - u) * √(w ^ 2 + v ^ 2)) =
      √(w ^ 2 + v ^ 2) - 9 * (u * √(w ^ 2 + v ^ 2)) + 8 * (u ^ 2 * √(w ^ 2 + v ^ 2)) := by ring
  rw [ex] at m
  have : (1 - 12 * u) * √(w ^ 2 + v ^ 2) = √(w ^ 2 + v ^ 2) - 12 * (u * √(w ^ 2 + v ^ 2)) := by ring
  rw [this]
  have : 0 ≤ u * √(w ^ 2 + v ^ 2) := by positivity
  linarith

/-- Rounded additions of numbers that are not large give a finite number. -/
lemma fold_fin (M : ArithModel) : ∀ (l : List Float64Val) (a : Float64Val), a.IsFin → (∀ x ∈ l, x.IsFin) →
    (1 + u) ^ l.length * (|a.val| + (l.map fun x => |x.val|).sum) ≤ omegaMax → (l.foldl M.add_rn a).IsFin
  | [], a, h, _, _ => h
  | x :: l, a, h, hl, s => by
    have S0 : 0 ≤ (l.map fun x => |x.val|).sum := List.sum_nonneg fun y hy => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg _
    simp only [List.length_cons, List.map_cons, List.sum_cons] at s
    have p0 : (1 : ℝ) ≤ (1 + u) ^ (l.length + 1) := one_le_pow₀ (by linarith [u_nonneg])
    have p1 : (0 : ℝ) ≤ (1 + u) ^ l.length := pow_nonneg (by linarith [u_nonneg]) _
    have t0 : 0 ≤ |a.val| + (|x.val| + (l.map fun x => |x.val|).sum) :=
      add_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) S0)
    have hx := hl x List.mem_cons_self
    have ax : |a.val + x.val| ≤ |a.val| + |x.val| := abs_add_le _ _
    have small := (le_mul_of_one_le_left t0 p0).trans s
    have f : (M.add_rn a x).IsFin := by
      rw [add_rn_finite M h hx]
      exact (lit_val M (x := a.val + x.val) (by linarith)).1
    refine fold_fin M l _ f (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (le_trans ?_ s)
    have r := add_rn_rel_err M f
    have v : |(M.add_rn a x).val| ≤ (1 + u) * (|a.val| + |x.val|) := by
      have t := abs_sub_abs_le_abs_sub (M.add_rn a x).val (a.val + x.val)
      have := mul_le_mul_of_nonneg_left ax (show 0 ≤ 1 + u by linarith [u_nonneg])
      linarith
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ p1
    have := mul_nonneg u_nonneg S0
    linarith

/-- The additions into `m` do not overflow if the added numbers are at most `1e300`. -/
theorem moment_finite (M : ArithModel) (l : List Piece) (few : l.length ≤ 2300) (f : Piece → Float64Val)
    (h : ∀ p ∈ l, (f p).IsFin ∧ |(f p).val| ≤ 10 ^ 300) :
    (l.foldl (fun s p => M.add_rn s (f p)) float64Zero).IsFin := by
  rw [← List.foldl_map (f := f) (g := M.add_rn)]
  refine fold_fin M _ _ isFin_float64Zero (fun x hx => ?_) ?_
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact (h p hp).1
  rw [val_float64Zero, abs_zero, zero_add, List.length_map, List.map_map]
  have s : (l.map ((fun x : Float64Val => |x.val|) ∘ f)).sum ≤ l.length • (10 : ℝ) ^ 300 := by
    refine (List.sum_le_card_nsmul _ _ fun x hx => ?_).trans (le_of_eq (by rw [List.length_map]))
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact (h p hp).2
  rw [nsmul_eq_mul] at s
  have n : (l.length : ℝ) ≤ 2300 := by exact_mod_cast few
  have g : (1 + u) ^ l.length ≤ 2 := by
    have a := pow_small l.length 2300 n (by unfold u; norm_num)
    have b : (2300 : ℝ) * u + (2300 * u) ^ 2 ≤ 1 := by unfold u; norm_num
    linarith
  have big := Rel.big_le
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 10 ^ 300 := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  have e : (10 : ℝ) ^ 306 = 10 ^ 6 * W := by rw [hW, ← pow_add]
  rw [e] at big
  rw [← hW] at s
  have s2 := s.trans (mul_le_mul_of_nonneg_right n W0)
  have s0 : 0 ≤ (l.map ((fun x : Float64Val => |x.val|) ∘ f)).sum := List.sum_nonneg fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _
  have om := omegaMax_nonneg
  refine (mul_le_mul g s2 s0 (by norm_num)).trans ?_
  linarith only [big, W0]

end projected_defect

/-- `projected_defect`, conclusion 1 of the page, for one cell `K`, one fitted label with `n ≤ n_max(K)`, one component and
one `(a, b)`. `μs` are the exact moments of the fitted part over the polar cells that meet `K`; `cells` is in any order. If
`em` and `m` are finite, `|μ̄ - m| + 1e-13 |m| ≤ (1 - 1e-10) em + 1e-284`, and if also `em = 0`, then `|μ̄| ≤ 1e-260`. -/
theorem projected_defect.contract (M : ArithModel) {L0 : Float64Val} {q : ℕ}
    {rho_0 rho_1 z_0 z_1 rho_half z_half : Float64Val} (cell : CellOk L0 q rho_0 rho_1 z_0 z_1 rho_half z_half)
    {cells : List PolarCell} {μs : List ℂ} (count : (all_pieces cells).length + cells.length ≤ 40000)
    (good : List.Forall₂ (fun C μ => ∃ T len X Is, CellGood (cfx L0.val q (rho_1.val - rho_0.val) (z_1.val - z_0.val))
      (rpbFar rho_1.val z_1.val) (√((rho_1.val - rho_0.val) ^ 2 + (z_1.val - z_0.val) ^ 2)) C μ T len X Is) cells μs)
    (angles : ∀ p ∈ all_pieces cells, (p.theta_0.IsFin ∧ p.theta_1.IsFin) ∧ |p.theta_0.val| ≤ 2 ∧ |p.theta_1.val| ≤ 2)
    {m : Bound.CF} {em : Float64Val}
    (out : (m, em) ∈ projected_defect M L0 q rho_0 rho_1 z_0 z_1 rho_half z_half cells) (fin : em.IsFin)
    (finm : Bound.CFin m) :
    0 ≤ em.val ∧
    ‖μs.sum - Bound.cv m‖ + 1 / 10 ^ 13 * ‖Bound.cv m‖ ≤ (1 - 1 / 10 ^ 10) * em.val + 1 / 10 ^ 284 ∧
    (em.val = 0 → ‖μs.sum‖ ≤ 1 / 10 ^ 260) := by
  unfold projected_defect at out
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_require] at out
  obtain ⟨cf, hcf, dens, hdens, diagonal, hdiag, -, few, -, wide, e⟩ := out
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have c1 := factor_low M cell hcf
  have c2 := density_low M cell hdens
  obtain ⟨f1, Df⟩ := far_facts cell
  have diag := diagonal_low M cell hdiag
  have ωn : (all_terms M cf dens diagonal cells).length = (all_pieces cells).length + cells.length := by
    clear good count few wide e2 e e1 fin finm angles
    induction cells with
    | nil => simp [all_terms, all_pieces]
    | cons C cells ih =>
      simp only [all_terms, all_pieces, List.flatMap_cons, List.length_append] at ih ⊢
      rw [ih]
      simp only [em_terms, List.length_cons, List.length_map]
      omega
  rw [e2] at fin ⊢
  obtain ⟨-, fl, close⟩ := Bound.foldl_add_close M _ _ fin
  have wide' : ∀ p ∈ all_pieces cells, 3 / 10 ^ 13 ≤ p.theta_1.val - p.theta_0.val := by
    intro p hp
    have w := wide p hp
    have l4 := lit_val M (x := 4 / 10 ^ 13) (by
      rw [abs_of_nonneg (by norm_num)]
      have := mid_high
      have := omegaMax_nonneg
      have : (4 / 10 ^ 13 : ℝ) ≤ 10 ^ 200 := by norm_num
      linarith)
    by_contra no
    rw [not_le] at no
    obtain ⟨⟨t0, t1⟩, b0, b1⟩ := angles p hp
    have f : (M.sub_rn p.theta_1 p.theta_0).IsFin := by
      rw [sub_rn_finite M t1 t0]
      refine (lit_val M (x := p.theta_1.val - p.theta_0.val) ?_).1
      have := abs_sub p.theta_1.val p.theta_0.val
      have := mid_high
      have := omegaMax_nonneg
      have : (4 : ℝ) ≤ 10 ^ 200 := by norm_num
      linarith
    · rw [Pieces.le_fin l4.1 f, l4.2] at w
      have r := (abs_le.1 (sub_rn_rel_err M f)).2
      have low := rn_ge_of_normal M (x := 4 / 10 ^ 13) (normal_low.trans (by
        refine le_trans (half_le_self (by positivity)) (big_of (a := 13) (by norm_num) (by norm_num))))
      have us := u_le
      have u0 := u_nonneg
      rcases le_total 0 (p.theta_1.val - p.theta_0.val) with s | s
      · rw [abs_of_nonneg s] at r
        have := mul_le_mul us no.le s (by norm_num)
        linarith
      · rw [abs_of_nonpos s] at r
        have := mul_le_mul_of_nonneg_right us (show 0 ≤ -(p.theta_1.val - p.theta_0.val) by linarith)
        linarith
  obtain ⟨p0, -, -, main⟩ := cells_paid M (cfx_size cell) c1.2 c2.2 Df f1 (fun _ => diag) cells μs good wide' fl
  rw [ωn] at main
  have abs_eq : ((all_terms M cf dens diagonal cells).map fun x => |x.val|).sum =
      ((all_terms M cf dens diagonal cells).map Float64Val.val).sum := by
    congr 1
    exact List.map_congr_left fun x hx => abs_of_nonneg (p0 x hx)
  have T0 : 0 ≤ ((all_terms M cf dens diagonal cells).map Float64Val.val).sum := List.sum_nonneg fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact p0 y hy
  rw [val_float64Zero, abs_zero, zero_add, zero_add, abs_eq, ωn] at close
  set A := ((all_terms M cf dens diagonal cells).map Float64Val.val).sum
  set em' := ((all_terms M cf dens diagonal cells).foldl M.add_rn float64Zero).val
  have g : (1 + u) ^ ((all_pieces cells).length + cells.length) - 1 ≤ 45 / 10 ^ 13 := by
    have a := pow_small ((all_pieces cells).length + cells.length) 40000 (by exact_mod_cast count) (by unfold u; norm_num)
    have b : (40000 : ℝ) * u + (40000 * u) ^ 2 ≤ 45 / 10 ^ 13 := by unfold u; norm_num
    linarith
  have em_low : (1 - 45 / 10 ^ 13) * A ≤ em' := by
    have h1 := (abs_le.1 close).1
    have h2 := mul_le_mul_of_nonneg_right g T0
    linarith
  have em0 : 0 ≤ em' := le_trans (mul_nonneg (by norm_num) T0) em_low
  have cs := projected_defect.complex_sum M (all_pieces cells) few finm (congrArg Prod.fst e1) (congrArg Prod.snd e1)
  set Mx := ((all_pieces cells).map fun p => Bound.cv p.moment).sum
  set N := ((all_pieces cells).map fun p => ‖Bound.cv p.moment‖).sum
  have MN : ‖Mx‖ ≤ N := by
    have : ∀ l : List Piece, ‖(l.map fun p => Bound.cv p.moment).sum‖ ≤ (l.map fun p => ‖Bound.cv p.moment‖).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih => simpa using (norm_add_le _ _).trans (add_le_add le_rfl ih)
    exact this _
  have N0 : 0 ≤ N := (norm_nonneg _).trans MN
  have mN : ‖Bound.cv m‖ ≤ N + 52 / 10 ^ 14 * N := by
    have := norm_sub_norm_le (Bound.cv m) Mx
    rw [norm_sub_rev] at this
    linarith
  have tri := norm_sub_le_norm_sub_add_norm_sub μs.sum Mx (Bound.cv m)
  have cnt : ((((all_pieces cells).length + cells.length : ℕ)) : ℝ) ≤ 40000 := by exact_mod_cast count
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 10 ^ 290 := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have a1 : 3 / 10 ^ 290 * ((((all_pieces cells).length + cells.length : ℕ)) : ℝ) ≤ 120000 * δ := by
    have := mul_le_mul_of_nonneg_left cnt δ0
    rw [show (3 : ℝ) / 10 ^ 290 = 3 * δ by rw [hδ]; ring]
    linarith
  have a2 : (1 : ℝ) / 10 ^ 284 = 1000000 * δ := by
    rw [hδ, show (10 : ℝ) ^ 290 = 10 ^ 284 * 10 ^ 6 by rw [← pow_add]]; field_simp; norm_num
  have ineq : ‖μs.sum - Bound.cv m‖ + 1 / 10 ^ 13 * ‖Bound.cv m‖ ≤ (1 - 1 / 10 ^ 10) * em' + 1 / 10 ^ 284 := by
    rw [a2]
    have main' := main.trans (add_le_add le_rfl a1)
    linarith only [main', tri, cs, mN, em_low, T0, N0, δ0]
  refine ⟨em0, ineq, fun z => ?_⟩
  rw [z, mul_zero, zero_add, a2] at ineq
  have n1 := norm_nonneg (μs.sum - Bound.cv m)
  have n2 := norm_sub_norm_le μs.sum (Bound.cv m)
  have a3 : 10 ^ 21 * δ ≤ 1 / 10 ^ 260 := by
    rw [hδ, show (10 : ℝ) ^ 290 = 10 ^ 260 * 10 ^ 30 by rw [← pow_add]]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have k := mul_le_mul_of_nonneg_right (show (10 : ℝ) ^ 21 ≤ 10 ^ 30 by norm_num)
      (show (0 : ℝ) ≤ 10 ^ 260 by positivity)
    rw [one_mul, mul_comm ((10 : ℝ) ^ 260)]
    exact k
  linarith

end defect.projected

#print axioms defect.projected.projected_defect.contract
