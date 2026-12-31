import Audit.holds.EnclosuresCellBounds

/-!
# `_bounds`: the assumptions of its statement can hold together, and a result exists

Helper file of `enclosures.lean`. The example for `_majorants` is in `EnclosuresCellMajProof.lean`, the one for `cell`
in `EnclosuresCellTable.lean` and `EnclosuresCellCall.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures

theorem HoldErrors._bounds.exists_example : ∃ A : BoundsArgs, BoundsFacts A := by
  obtain ⟨M⟩ := arith_exists
  have ten : (lit M 10).IsFin ∧ (lit M 10).val = 10 := by
    simpa using holds.fields.lit_nat M (k := 10) (by norm_num)
  have half : (lit M (1 / 2)).IsFin ∧ |(lit M (1 / 2)).val - 1 / 2| ≤ u * (1 / 2) := by
    have a : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
    obtain ⟨f, v⟩ := lit_val M (x := 1 / 2) (by
      rw [a]; exact le_trans (by norm_num) one_le_omegaMax)
    refine ⟨f, ?_⟩
    have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(1 / 2 : ℝ)| := by
      rw [a]
      have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      rwa [zpow_neg_one, ← one_div] at h
    rw [v]
    exact (rn_rel_err M (Or.inr n)).trans (by rw [a])
  have small : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  have big : (1 : ℝ) ≤ 2 ^ (100 : ℤ) := one_le_zpow₀ one_le_two (by norm_num)
  have big10 : (10 : ℝ) ≤ 2 ^ (100 : ℤ) := by
    have h : (2 : ℝ) ^ (4 : ℤ) ≤ 2 ^ (100 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact le_trans (by norm_num) h
  have o : float64One.val = 1 := rfl
  have z : float64Zero.val = 0 := rfl
  have o15 : |float64One.val| ≤ 10 ^ 15 := by rw [o]; norm_num
  have z8 : |float64Zero.val| ≤ 10 ^ 8 := by rw [z]; norm_num
  have o8 : |float64One.val| ≤ 10 ^ 8 := by rw [o]; norm_num
  let G : Mesh := ⟨1, 1, lit M 10, lit M 10, float64One, ![float64Zero, float64One], ![float64Zero, float64One],
    ![float64One, float64Zero], fun _ => lit M (1 / 2), fun _ => lit M (1 / 2), fun _ => float64Zero⟩
  let row : holds.covers.pieces.Row := ⟨0, 0, 0, float64One, float64One, (0, float64One), (0, float64One)⟩
  refine ⟨⟨G, ⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩, row, float64One, float64One,
    ![float64Zero, float64One, float64Zero, float64One]⟩, ?_⟩
  have gap : ∀ w : ℝ, w ≤ 1 → w ≤ float64One.val - float64Zero.val := fun w h => by
    rw [o, z, sub_zero]; exact h
  have halfw : |(lit M (1 / 2)).val - (float64One.val - float64Zero.val) / 2|
      ≤ u * ((float64One.val - float64Zero.val) / 2) := by
    rw [o, z, sub_zero]; exact half.2
  refine ⟨⟨⟨isFin_float64One, isFin_float64One, isFin_float64One, isFin_float64One, isFin_float64One,
      isFin_float64One⟩, ⟨o15, o15, o15, o15, o15, o15⟩, Or.inl rfl, fun _ => ⟨Or.inl rfl, Or.inl rfl⟩,
      fun h => absurd (show (0 : ℕ) = 2 from h) (by norm_num)⟩,
    show (0 : ℕ) ≠ 2 by norm_num, ⟨ten.1, ?_, ?_⟩, ⟨ten.1, ?_, ?_⟩, ⟨?_, gap _ small, gap _ small⟩,
    ⟨gap _ small, gap _ small⟩, ⟨isFin_float64Zero, isFin_float64One, ?_, ?_, ?_⟩, ?_, ⟨half.1, halfw⟩,
    ⟨isFin_float64Zero, isFin_float64One, ?_, ?_, ?_⟩, ⟨half.1, halfw⟩⟩
  · change (2 : ℝ) ^ (-100 : ℤ) ≤ (lit M 10).val
    rw [ten.2]; exact small.trans (by norm_num)
  · change (lit M 10).val ≤ 10 ^ 8
    rw [ten.2]; norm_num
  · change (2 : ℝ) ^ (-100 : ℤ) ≤ (lit M 10).val
    rw [ten.2]; exact small.trans (by norm_num)
  · change (lit M 10).val ≤ 2 ^ (100 : ℤ)
    rw [ten.2]; exact big10
  · intro k
    fin_cases k
    exacts [⟨isFin_float64Zero, z8⟩, ⟨isFin_float64One, o8⟩, ⟨isFin_float64Zero, z8⟩, ⟨isFin_float64One, o8⟩]
  · change (0 : ℝ) ≤ float64Zero.val
    rw [z]
  · change float64Zero.val < float64One.val
    rw [o, z]; exact one_pos
  · change float64One.val ≤ 1
    rw [o]
  · intro _
    refine ⟨isFin_float64Zero, ?_⟩
    change float64Zero.val = 1 - float64One.val
    rw [o, z, sub_self]
  · change (0 : ℝ) ≤ float64Zero.val
    rw [z]
  · change float64Zero.val < float64One.val
    rw [o, z]; exact one_pos
  · change float64One.val ≤ 1
    rw [o]

/-! ## A result exists -/

lemma disc_values_exists (M : ArithModel) (A : BoundsArgs) (s1 s2 : Disc) :
    ∃ p, p ∈ disc_values M A s1 s2 := by
  have init := holds.covers.Disc.__init__.exists_result M
  have add : ∀ a o, ∃ p, p ∈ holds.covers.Disc.__add__.number M a o := fun _ _ => init _ _
  have sub : ∀ a o, ∃ p, p ∈ holds.covers.Disc.__sub__.number M a o := fun _ _ => init _ _
  have mn : ∀ a o, ∃ p, p ∈ holds.covers.Disc.__mul__.number M a o := fun a o =>
    Prog.exists_bind (p := holds.covers.torch.cmul_real _ _) ⟨(.posInf, .posInf), fun _ _ h => h.1.elim⟩ fun _ _ =>
      Prog.exists_bind (init _ _) fun _ _ => Prog.exists_pure _
  have mm : ∀ a b, ∃ p, p ∈ holds.covers.Disc.__mul__ M a b := fun a b =>
    Prog.exists_bind (p := holds.covers.torch.cmul _ _) ⟨(.posInf, .posInf), fun _ _ h => h.1.elim⟩ fun _ _ =>
      Prog.exists_bind (holds.covers.torch.exists_cabs _) fun _ _ =>
        Prog.exists_bind (holds.covers.torch.exists_cabs _) fun _ _ => init _ _
  have inv := holds.covers.Disc.inv.exists_result M
  have up := holds.covers.Disc.upper.exists_result M
  have ell := holds.covers.Disc.ellipse.exists_result M
  have quot := holds.fields.exists_torch_quotient M
  have h8 : u ≤ 8 * u := by linarith [u_nonneg]
  have h5 : u ≤ 51 / 10 * u := by linarith [u_nonneg]
  have eta : etaMin ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
    unfold etaMin; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have asn : ∀ x, ∃ r, r ∈ torch_asin x := fun _ => Lib.exists_approx h5 eta
  have ang : ∀ z, ∃ r, r ∈ torch_angle z := fun _ => Lib.exists_approx h5 eta
  unfold disc_values
  refine Prog.exists_bind (holds.covers.param_map.exists_result M _ _ _ _ _) fun _ _ => ?_
  refine Prog.exists_bind (add _ _) fun _ _ => Prog.exists_bind (inv _) fun _ _ => ?_
  refine Prog.exists_bind (mn _ _) fun _ _ => Prog.exists_bind (mm _ _) fun _ _ => ?_
  refine Prog.exists_bind (inv _) fun _ _ => Prog.exists_bind (mm _ _) fun _ _ => ?_
  refine Prog.exists_bind (mm _ _) fun _ _ => Prog.exists_bind (mm _ _) fun _ _ => ?_
  refine Prog.exists_bind (Lib.exists_rel h8) fun _ _ => Prog.exists_bind (mn _ _) fun _ _ => ?_
  refine Prog.exists_bind (add _ _) fun _ _ => Prog.exists_bind (inv _) fun _ _ => ?_
  refine Prog.exists_bind (quot _ _) fun _ _ => Prog.exists_bind (sub _ _) fun _ _ => ?_
  refine Prog.exists_bind (mn _ _) fun _ _ => Prog.exists_bind (sub _ _) fun _ _ => ?_
  refine Prog.exists_bind (quot _ _) fun _ _ => Prog.exists_bind (sub _ _) fun _ _ => ?_
  refine Prog.exists_bind (mn _ _) fun _ _ => Prog.exists_bind (add _ _) fun _ _ => ?_
  refine Prog.exists_bind (quot _ _) fun _ _ => Prog.exists_bind (sub _ _) fun _ _ => ?_
  refine Prog.exists_bind (mn _ _) fun _ _ => Prog.exists_bind (sub _ _) fun _ _ => ?_
  refine Prog.exists_bind (holds.covers.torch.exists_cabs _) fun _ _ => Prog.exists_bind (asn _) fun _ _ => ?_
  refine Prog.exists_bind (ang _) fun _ _ => ?_
  refine Prog.exists_bind (sub _ _) fun _ _ => Prog.exists_bind (mn _ _) fun _ _ => ?_
  refine Prog.exists_bind (sub _ _) fun _ _ => Prog.exists_bind (sub _ _) fun _ _ => ?_
  refine Prog.exists_bind (mn _ _) fun _ _ => Prog.exists_bind (sub _ _) fun _ _ => ?_
  refine Prog.exists_bind (mn _ _) fun _ _ => Prog.exists_bind (add _ _) fun _ _ => ?_
  refine Prog.exists_bind (ell _) fun _ _ => Prog.exists_bind (ell _) fun _ _ => ?_
  refine Prog.exists_bind (ell _) fun _ _ => Prog.exists_bind (ell _) fun _ _ => ?_
  refine Prog.exists_bind (up _) fun _ _ => Prog.exists_bind (up _) fun _ _ => ?_
  refine Prog.exists_bind (up _) fun _ _ => Prog.exists_bind (up _) fun _ _ => ?_
  refine Prog.exists_bind (up _) fun _ _ => Prog.exists_bind (up _) fun _ _ => ?_
  exact Prog.exists_bind (up _) fun _ _ => Prog.exists_pure _

theorem HoldErrors._bounds.exists_result (M : ArithModel) (A : BoundsArgs) (axis : Fin 2) (rho : ℝ) :
    ∃ out, out ∈ HoldErrors._bounds M A axis rho := by
  have init := holds.covers.Disc.__init__.exists_result M
  unfold HoldErrors._bounds
  refine Prog.exists_bind (holds.covers.ellipse_fill.exists_result M _ _ _) fun _ _ => ?_
  refine Prog.exists_bind (holds.covers.ellipse_boundary.exists_result M _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => ?_) fun _ _ => ?_
  · refine Prog.exists_bind (init _ _) fun _ _ => Prog.exists_bind (init _ _) fun _ _ => ?_
    dsimp only
    split_ifs <;> exact Prog.exists_bind (disc_values_exists M A _ _) fun _ _ => Prog.exists_pure _
  refine Prog.exists_bind (Prog.exists_each fun _ => ?_) fun _ _ => ?_
  · refine Prog.exists_bind (init _ _) fun _ _ => Prog.exists_bind (init _ _) fun _ _ => ?_
    dsimp only
    split_ifs <;> exact Prog.exists_bind (disc_values_exists M A _ _) fun _ _ => Prog.exists_pure _
  refine Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_max (by norm_num : 0 < 28 * 8) _)
    fun _ _ => ?_
  exact Prog.exists_pure _

end holds.enclosures

#print axioms holds.enclosures.HoldErrors._bounds.exists_result
#print axioms holds.enclosures.HoldErrors._bounds.exists_example
