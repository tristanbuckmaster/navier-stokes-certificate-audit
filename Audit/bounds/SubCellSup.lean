import Audit.bounds.SubCellContract

/-!
# `_sub_cell_suprema`: from the samples to the sub-cell, for values in any normed space

Page: `second_model_suprema.md`, steps 5 to 7. The outputs `lam`, `strain_opnorm`, `V_plus`, `V_minus`,
`gradomega_unscaled` and the second bound of a field all use the same step: a function on the sub-cell is bounded at
the nodes, two polynomials miss it by two given numbers, and `ehlich_zeller` of the three numbers bounds it everywhere.
`ez_sup` is this step with its rounding; `ezF_sup` the same for `ehlich_zeller(fac1 * v, 0., e1, e2)`.
`Low` counts the roundings of sums and products of numbers `≥ 0`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

open private field_cut part_sum field_out from Audit.bounds.SubCellFields

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-! ## Counting roundings -/

/-- `v` is not below `X ≥ 0`, up to `k` roundings. -/
def Low (k : ℕ) (X : ℝ) (v : Float64Val) : Prop := 0 ≤ X ∧ (1 - u) ^ k * X ≤ v.val

lemma Low.leaf {v : Float64Val} (h : 0 ≤ v.val) : Low 0 v.val v := ⟨h, by rw [pow_zero, one_mul]⟩

lemma Low.nonneg {k : ℕ} {X : ℝ} {v : Float64Val} (h : Low k X v) : 0 ≤ v.val :=
  le_trans (mul_nonneg (one_sub_u_pow_nonneg k) h.1) h.2

lemma Low.mono {k : ℕ} {X Y : ℝ} {v : Float64Val} (h : Low k X v) (Y0 : 0 ≤ Y) (le : Y ≤ X) : Low k Y v :=
  ⟨Y0, (mul_le_mul_of_nonneg_left le (one_sub_u_pow_nonneg k)).trans h.2⟩

lemma Low.more {k l : ℕ} {X : ℝ} {v : Float64Val} (h : Low k X v) (kl : k ≤ l) : Low l X v :=
  ⟨h.1, (mul_le_mul_of_nonneg_right (one_sub_u_pow_anti kl) h.1).trans h.2⟩

variable {M} in
lemma Low.add {k l : ℕ} {X Y : ℝ} {a b : Float64Val} (ha : Low k X a) (hb : Low l Y b)
    (f : (M.add_rn a b).IsFin) : Low (max k l + 1) (X + Y) (M.add_rn a b) := by
  obtain ⟨af, bf⟩ := add_rn_isFin_args M f
  refine ⟨add_nonneg ha.1 hb.1, ?_⟩
  rw [add_rn_val M f]
  refine le_trans ?_ (rn_add_ge M (isFloat64Unbounded_val af) (isFloat64Unbounded_val bf)
    (add_nonneg ha.nonneg hb.nonneg))
  rw [pow_succ', mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg
  rw [mul_add]
  exact add_le_add (ha.more (le_max_left k l)).2 (hb.more (le_max_right k l)).2

variable {M} in
lemma Low.mul {k l : ℕ} {X Y : ℝ} {a b : Float64Val} (ha : Low k X a) (hb : Low l Y b)
    (f : (M.mul_rn a b).IsFin) (kept : Kept (a.val * b.val)) : Low (k + l + 1) (X * Y) (M.mul_rn a b) := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  rw [mul_rn_val M f]
  refine le_trans ?_ (rn_ge_kept M kept (mul_nonneg ha.nonneg hb.nonneg))
  rw [pow_succ', mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg
  have h := mul_le_mul ha.2 hb.2 (mul_nonneg (one_sub_u_pow_nonneg l) hb.1) ha.nonneg
  exact le_trans (le_of_eq (by rw [pow_add]; ring)) h

/-- `fac - 1` is formed with one rounding. -/
lemma Low.pred {fac : Float64Val} (one : 1 ≤ fac.val) (f : (M.sub_rn fac float64One).IsFin) :
    Low 1 (fac.val - 1) (M.sub_rn fac float64One) := by
  obtain ⟨ff, -⟩ := sub_rn_isFin_args M f
  refine ⟨by linarith, ?_⟩
  have h := rn_add_ge M (a := fac.val) (b := -1) (isFloat64Unbounded_val ff) (unbounded_neg isFloat64Unbounded_one)
    (by linarith)
  rw [sub_rn_val M f, val_float64One, pow_one, sub_eq_add_neg]
  exact h

lemma pow_low {k : ℕ} (hk : k ≤ 40) : 1 - 40 * u ≤ (1 - u) ^ k := by
  refine le_trans ?_ (one_sub_u_pow_anti hk)
  have := bernoulli_one_sub_u 40
  push_cast at this; linarith

/-- Up to 40 roundings cost `50 u`. -/
lemma Low.le {k : ℕ} (hk : k ≤ 40) {X : ℝ} {v : Float64Val} (h : Low k X v) : X ≤ (1 + 50 * u) * v.val := by
  have u0 := u_pos
  have u1 := u_le16
  have h1 := (mul_le_mul_of_nonneg_right (pow_low hk) h.1).trans h.2
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 50 * u by positivity)
  refine le_trans ?_ h2
  rw [← mul_assoc]
  refine le_mul_of_one_le_left h.1 ?_
  nlinarith

/-! ## `ehlich_zeller` on the sub-cell -/

/-- `G` is within `E1` of polynomials of degree `≤ nt` in the first variable, and within `E2` of polynomials of degree
`≤ nx` in the second, on the square. -/
def CutBy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (nt nx : ℕ) (G : ℝ → ℝ → E) (E1 E2 : ℝ) : Prop :=
  (∃ P1 : ℝ → ℝ → E, (∀ η ∈ Set.Icc (-1 : ℝ) 1, IsPoly nt fun ξ => P1 ξ η) ∧
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖G ξ η - P1 ξ η‖ ≤ E1) ∧
  (∃ P2 : ℝ → ℝ → E, (∀ ξ ∈ Set.Icc (-1 : ℝ) 1, IsPoly nx fun η => P2 ξ η) ∧
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖G ξ η - P2 ξ η‖ ≤ E2)

section Cut

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma isPoly_const (n : ℕ) (c : E) : IsPoly n fun _ : ℝ => c := by
  refine ⟨fun k => if k = 0 then c else 0, fun x => ?_⟩
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h

lemma IsPoly.add {n : ℕ} {P Q : ℝ → E} (hP : IsPoly n P) (hQ : IsPoly n Q) : IsPoly n fun x => P x + Q x := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  exact ⟨fun k => p k + q k, fun x => by simp only [hp, hq, smul_add, Finset.sum_add_distrib]⟩

lemma IsPoly.map {n : ℕ} {P : ℝ → E} (hP : IsPoly n P) (g : E →L[ℝ] F) : IsPoly n fun x => g (P x) := by
  obtain ⟨p, hp⟩ := hP
  exact ⟨fun k => g (p k), fun x => by simp only [hp, map_sum, map_smul]⟩

lemma CutBy.add {nt nx : ℕ} {G G' : ℝ → ℝ → E} {E1 E2 E1' E2' : ℝ} (h : CutBy nt nx G E1 E2)
    (h' : CutBy nt nx G' E1' E2') : CutBy nt nx (fun ξ η => G ξ η + G' ξ η) (E1 + E1') (E2 + E2') := by
  obtain ⟨⟨P, p, pe⟩, ⟨Q, q, qe⟩⟩ := h
  obtain ⟨⟨P', p', pe'⟩, ⟨Q', q', qe'⟩⟩ := h'
  refine ⟨⟨fun ξ η => P ξ η + P' ξ η, fun η hη => (p η hη).add (p' η hη), fun ξ hξ η hη => ?_⟩,
    ⟨fun ξ η => Q ξ η + Q' ξ η, fun ξ hξ => (q ξ hξ).add (q' ξ hξ), fun ξ hξ η hη => ?_⟩⟩
  · rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (pe ξ hξ η hη) (pe' ξ hξ η hη))
  · rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (qe ξ hξ η hη) (qe' ξ hξ η hη))

lemma CutBy.const (nt nx : ℕ) (c : E) : CutBy nt nx (fun _ _ => c) 0 0 :=
  ⟨⟨fun _ _ => c, fun _ _ => isPoly_const _ _, fun _ _ _ _ => by simp⟩,
    ⟨fun _ _ => c, fun _ _ => isPoly_const _ _, fun _ _ _ _ => by simp⟩⟩

/-- A constant changes nothing. -/
lemma CutBy.sub_const {nt nx : ℕ} {G : ℝ → ℝ → E} {E1 E2 : ℝ} (h : CutBy nt nx G E1 E2) (c : E) :
    CutBy nt nx (fun ξ η => G ξ η - c) E1 E2 := by
  have := h.add (CutBy.const nt nx (-c))
  simpa only [add_zero, ← sub_eq_add_neg] using this

lemma CutBy.mono {nt nx : ℕ} {G : ℝ → ℝ → E} {E1 E2 E1' E2' : ℝ} (h : CutBy nt nx G E1 E2) (h1 : E1 ≤ E1')
    (h2 : E2 ≤ E2') : CutBy nt nx G E1' E2' := by
  obtain ⟨⟨P, p, pe⟩, ⟨Q, q, qe⟩⟩ := h
  exact ⟨⟨P, p, fun ξ hξ η hη => (pe ξ hξ η hη).trans h1⟩, ⟨Q, q, fun ξ hξ η hη => (qe ξ hξ η hη).trans h2⟩⟩

/-- A linear map of norm `≤ 1`. -/
lemma CutBy.map {nt nx : ℕ} {G : ℝ → ℝ → E} {E1 E2 : ℝ} (h : CutBy nt nx G E1 E2) (g : E →L[ℝ] F)
    (g1 : ∀ x, ‖g x‖ ≤ ‖x‖) : CutBy nt nx (fun ξ η => g (G ξ η)) E1 E2 := by
  obtain ⟨⟨P, p, pe⟩, ⟨Q, q, qe⟩⟩ := h
  refine ⟨⟨fun ξ η => g (P ξ η), fun η hη => (p η hη).map g, fun ξ hξ η hη => ?_⟩,
    ⟨fun ξ η => g (Q ξ η), fun ξ hξ => (q ξ hξ).map g, fun ξ hξ η hη => ?_⟩⟩
  · rw [← map_sub]; exact (g1 _).trans (pe ξ hξ η hη)
  · rw [← map_sub]; exact (g1 _).trans (qe ξ hξ η hη)

end Cut

/-- The products of `ehlich_zeller` lose nothing by being small. -/
structure EzKept (zt zx v rnd e1 e2 : Float64Val) : Prop where
  k1 : Kept (zx.val * (M.add_rn (M.add_rn v rnd) e2).val)
  k2 : Kept (zt.val * (M.add_rn (M.add_rn (M.mul_rn zx (M.add_rn (M.add_rn v rnd) e2)) e2) e1).val)
  k3 : Kept ((M.add_rn (M.mul_rn zt (M.add_rn (M.add_rn (M.mul_rn zx (M.add_rn (M.add_rn v rnd) e2)) e2) e1)) e1).val *
    (ru1 M).val)

lemma ez_args {zt zx v rnd e1 e2 : Float64Val} (f : (ez M zt zx v rnd e1 e2).IsFin) :
    v.IsFin ∧ rnd.IsFin ∧ e1.IsFin ∧ e2.IsFin := by
  unfold ez at f
  obtain ⟨g6, -⟩ := mul_rn_isFin_args M f
  obtain ⟨g5, e1f⟩ := add_rn_isFin_args M g6
  obtain ⟨-, g4⟩ := mul_rn_isFin_args M g5
  obtain ⟨g3, -⟩ := add_rn_isFin_args M g4
  obtain ⟨g2, e2f⟩ := add_rn_isFin_args M g3
  obtain ⟨-, g1⟩ := mul_rn_isFin_args M g2
  obtain ⟨g0, -⟩ := add_rn_isFin_args M g1
  obtain ⟨vf, rf⟩ := add_rn_isFin_args M g0
  exact ⟨vf, rf, e1f, e2f⟩

variable {P : Proposals nh} {T : Tables} {C : Coefs nh nct ncx} {zt zx : Float64Val}
  {czT : Fin (nodeCount P.nt) → Float64Val} {czX : Fin (nodeCount P.nx) → Float64Val}
  {hn : Fin (nodeCount P.nx) → Float64Val} {L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)}
  {a : Fin nh → Fin 24 → ℝ → ℝ → ℂ}

/-- **(5.1) with (5.2)**: `ehlich_zeller` bounds a function on the whole sub-cell. The nodes and the two cut errors
may exceed the held numbers by `1300 u`. -/
theorem ez_sup (H : Run M D P T C zt zx czT czX hn L a) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → ℝ → E} {v rnd e1 e2 : Float64Val} (fin : (ez M zt zx v rnd e1 e2).IsFin) (v0 : 0 ≤ v.val)
    (r0 : 0 ≤ rnd.val) (e10 : 0 ≤ e1.val) (e20 : 0 ≤ e2.val) (kept : EzKept M zt zx v rnd e1 e2)
    (cut : CutBy P.nt P.nx G ((1 + 1300 * u) * e1.val) ((1 + 1300 * u) * e2.val))
    (nodes : ∀ i j, ‖G (yT M D czT i) (yH D hn j)‖ ≤ (1 + 1300 * u) * (v.val + rnd.val)) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1,
      (1 + 7000 * u) * ‖G ξ η‖ ≤ (ez M zt zx v rnd e1 e2).val := by
  intro ξ hξ η hη
  have u0 := u_pos
  have u1 := u_le16
  obtain ⟨c1, c2, S1, S2, bt, bx, c10, c20, c1zt, c12⟩ :=
    sampling M D H.ok H.nt0 H.nt1 H.nx0 H.nx1 H.hzt H.hzx H.testT H.testX H.testK H.hct H.hcx H.hhn
  obtain ⟨⟨P1, p1, pe⟩, ⟨P2, p2, qe⟩⟩ := cut
  have K0 : (0 : ℝ) ≤ 1 + 1300 * u := by linarith
  have vr0 : 0 ≤ v.val + rnd.val := add_nonneg v0 r0
  have main := two_var S1 S2 (fun i => abs_le.1 (bt i)) (fun j => abs_le.1 (bx j)) G P1 P2 p1 p2 pe qe nodes hξ hη
  have zt0 : 0 ≤ zt.val := le_trans zero_le_one H.testT.2
  have zx0 : 0 ≤ zx.val := le_trans zero_le_one H.testX.2
  have all := two_var_le (V := (1 + 1300 * u) * (v.val + rnd.val)) (K := 1) (mul_nonneg K0 vr0)
    (mul_nonneg K0 e10) (mul_nonneg K0 e20) (one_mul _).ge (one_mul _).ge le_rfl c10 c20 c1zt c12 zt0 zx0
    (mul_nonneg K0 e10) (mul_nonneg K0 e20)
  have low := ez_low M fin H.testT.2 H.testX.2 v0 r0 e10 e20 kept.k1 kept.k2 kept.k3
  set X := zt.val * (zx.val * (v.val + rnd.val + e2.val) + e2.val + e1.val) + e1.val with hX
  have X0 : 0 ≤ X := by positivity
  have h1 : ‖G ξ η‖ ≤ (1 + 1300 * u) * X := by
    refine (main.trans all).trans (le_of_eq ?_)
    rw [hX]; ring
  refine le_trans ?_ low
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 7000 * u by linarith)
  refine h2.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ X0
  nlinarith

/-- What `ehlich_zeller(fac1 * v, 0., e1, e2)` must not lose. -/
structure EzFKept (zt zx fac1 v e1 e2 : Float64Val) : Prop where
  mul : Kept (fac1.val * v.val)
  ez : EzKept M zt zx (M.mul_rn fac1 v) float64Zero e1 e2

lemma ezF_args {fac1 v e1 e2 : Float64Val} (f : (ezF M zt zx fac1 v e1 e2).IsFin) :
    (M.mul_rn fac1 v).IsFin ∧ fac1.IsFin ∧ v.IsFin ∧ e1.IsFin ∧ e2.IsFin := by
  obtain ⟨vf, -, e1f, e2f⟩ := ez_args M f
  obtain ⟨ff, wf⟩ := mul_rn_isFin_args M vf
  exact ⟨vf, ff, wf, e1f, e2f⟩

/-- The same for `ehlich_zeller(fac1 * v, 0., e1, e2)`. -/
theorem ezF_sup (H : Run M D P T C zt zx czT czX hn L a) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → ℝ → E} {fac1 v e1 e2 : Float64Val} (fin : (ezF M zt zx fac1 v e1 e2).IsFin) (f0 : 0 ≤ fac1.val)
    (v0 : 0 ≤ v.val) (e10 : 0 ≤ e1.val) (e20 : 0 ≤ e2.val) (kept : EzFKept M zt zx fac1 v e1 e2)
    (cut : CutBy P.nt P.nx G ((1 + 1300 * u) * e1.val) ((1 + 1300 * u) * e2.val))
    (nodes : ∀ i j, ‖G (yT M D czT i) (yH D hn j)‖ ≤ fac1.val * ((1 + 1000 * u) * v.val)) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1,
      (1 + 7000 * u) * ‖G ξ η‖ ≤ (ezF M zt zx fac1 v e1 e2).val := by
  have u0 := u_pos
  have u1 := u_le16
  have w := (Low.leaf f0).mul (M := M) (Low.leaf v0) (ezF_args M fin).1 kept.mul
  have zero : (float64Zero : Float64Val).val = 0 := rfl
  refine ez_sup M D H fin w.nonneg zero.ge e10 e20 kept.ez cut fun i j => (nodes i j).trans ?_
  rw [zero, add_zero]
  have h := w.le (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + 1000 * u by linarith)
  refine le_trans (le_of_eq (by ring)) (h1.trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ w.nonneg
  nlinarith

/-- The field of the labels in `S'` is within `e1`, `e2` of the polynomials, for all angles. -/
lemma field_cutBy (H : Run M D P T C zt zx czT czX hn L a) (many : nh ≤ 1200) {S S' : Finset (Fin nh)} (hS : S' ⊆ S)
    (p : Fin 4) {e1 e2 : Float64Val} (h1 : e1 ∈ weighted M D S (fun h => (L h).fTq p))
    (h2 : e2 ∈ weighted M D S (fun h => (L h).fXq p)) (e1f : e1.IsFin) (e2f : e2.IsFin) (α1 α2 : ℝ) :
    0 ≤ e1.val ∧ 0 ≤ e2.val ∧ CutBy P.nt P.nx (fun ξ η => field D S' p (fun h c => a h c ξ η) α1 α2)
      ((1 + 1300 * u) * e1.val) ((1 + 1300 * u) * e2.val) := by
  obtain ⟨ft, e10, e1l⟩ := weighted_low M D many S (fun h _ => (nn_label M D H h p).1) h1 e1f
  obtain ⟨fx, e20, e2l⟩ := weighted_low M D many S (fun h _ => (nn_label M D H h p).2.1) h2 e2f
  have cut := field_cut M D H hS p ft fx α1 α2
  obtain ⟨-, E1l⟩ := part_sum D hS (g := fun h => ((L h).fTq p).val)
    (fun h hh => (nn_label M D H h p).1.2 (ft h hh)) e10 e1l
  obtain ⟨-, E2l⟩ := part_sum D hS (g := fun h => ((L h).fXq p).val)
    (fun h hh => (nn_label M D H h p).2.1.2 (fx h hh)) e20 e2l
  refine ⟨e10, e20, ⟨_, fun η _ => field_poly D S' p (fun h c x => ChebyshevCut.chebCut P.nt (fun t => a h c t η) x)
      (fun _ _ => chebCut_poly _ _) α1 α2, fun ξ hξ η hη => (cut ξ hξ η hη).1.trans E1l⟩,
    ⟨_, fun ξ _ => field_poly D S' p (fun h c y => ChebyshevCut.chebCut P.nx (fun t => a h c ξ t) y)
      (fun _ _ => chebCut_poly _ _) α1 α2, fun ξ hξ η hη => (cut ξ hξ η hη).2.trans E2l⟩⟩

/-- The labels `O'` of the rest are below `out`, with `6000 u` left. -/
lemma out_low (H : Run M D P T C zt zx czT czX hn L a) (many : nh ≤ 1200) {O O' : Finset (Fin nh)} (hO : O' ⊆ O)
    (p : Fin 4) {out : Float64Val} (hout : out ∈ weighted M D O (fun h => (L h).boundH p)) (outf : out.IsFin)
    {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) (hη : η ∈ Set.Icc (-1 : ℝ) 1) (α1 α2 : ℝ) :
    0 ≤ out.val ∧ (1 + 6000 * u) * ‖field D O' p (fun h c => a h c ξ η) α1 α2‖ ≤ out.val := by
  have u0 := u_pos
  have u1 := u_le16
  obtain ⟨fb, out0, outl⟩ := weighted_low M D many O (fun h _ => (nn_label M D H h p).2.2) hout outf
  refine ⟨out0, le_trans ?_ (field_out M D H hO p fb outl hξ hη α1 α2)⟩
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  nlinarith

lemma field_union {S' O' : Finset (Fin nh)} (dis : Disjoint S' O') (p : Fin 4) (A : Fin nh → Fin 24 → ℂ)
    (α1 α2 : ℝ) : field D (S' ∪ O') p A α1 α2 = field D S' p A α1 α2 + field D O' p A α1 α2 := by
  ext i
  simp only [field, PiLp.add_apply, WithLp.ofLp_toLp]
  rw [Finset.sum_union dis]

/-! ## Angles -/

/-- One angle: a trigonometric polynomial in the first angle, `N` samples. -/
lemma angle_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J N : ℕ} {F : ℝ → E} {v : ℝ} (hN : 2 * J < N)
    (tr : ∀ g : E →L[ℝ] ℝ, IsTrig J fun α => g (F α)) (sv : ∀ s : Fin N, ‖F (angle s)‖ ≤ v) (α : ℝ) :
    ‖F α‖ ≤ angleFactor J N * v := by
  have one : angleFactor 0 1 = 1 := by unfold angleFactor; simp
  have h := angle_bound (F := fun α1 _ => F α1) (F0 := fun _ => 0) (J := J) (L := 0) (N1 := N) (N2 := 1) (v := v)
    (D := v) hN (by norm_num) (fun g _ => tr g) (fun g a1 => isTrig_const 0 _) (fun s hs t _ => sv ⟨s, hs⟩)
    (fun s hs t _ => by rw [sub_zero]; exact sv ⟨s, hs⟩) α 0
  rw [one, sub_self, zero_mul, add_zero] at h
  exact h

/-- The norm of a vector of stored numbers. -/
lemma norm_stored {n : ℕ} (X : Fin n → Float64Val) :
    ‖(WithLp.toLp 2 fun i => (X i).val : EuclideanSpace ℝ (Fin n))‖ = Real.sqrt (∑ i, (X i).val ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  simp only [Real.norm_eq_abs, sq_abs]

/-- **From the samples to the sub-cell and all angles.** `G ξ η α1 α2` has degree `≤ J` in the first angle and `≤ Lm` in
the second, and `G0` does not depend on the second. If `G` is `≤ v` and `G - G0` is `≤ dd` at the samples, then
`ehlich_zeller(fac1 * arg, 0., e1, e2)` bounds `G` everywhere, for `arg ≥ v + (fac2 - 1) dd`. -/
theorem sample_sup (H : Run M D P T C zt zx czT czX hn L a) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → ℝ → ℝ → ℝ → E} {G0 : ℝ → ℝ → ℝ → E} {J Lm N1 N2 : ℕ} (hN1 : 2 * J < N1) (hN2 : 2 * Lm < N2)
    {fac1 arg e1 e2 : Float64Val} {fac2 v dd : ℝ} (f1 : angleFactor J N1 ≤ fac1.val) (f2 : angleFactor Lm N2 ≤ fac2)
    (fin : (ezF M zt zx fac1 arg e1 e2).IsFin) (arg0 : 0 ≤ arg.val) (e10 : 0 ≤ e1.val) (e20 : 0 ≤ e2.val)
    (kept : EzFKept M zt zx fac1 arg e1 e2)
    (cut : ∀ α1 α2, CutBy P.nt P.nx (fun ξ η => G ξ η α1 α2) ((1 + 1300 * u) * e1.val) ((1 + 1300 * u) * e2.val))
    (t1 : ∀ (g : E →L[ℝ] ℝ) ξ η α2, IsTrig J fun α1 => g (G ξ η α1 α2))
    (t2 : ∀ (g : E →L[ℝ] ℝ) ξ η α1, IsTrig Lm fun α2 => g (G ξ η α1 α2))
    (sv : ∀ s : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx),
      ‖G (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1) (angle s.2.1)‖ ≤ v)
    (sD : ∀ s : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx),
      ‖G (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1) (angle s.2.1)
        - G0 (yT M D czT s.2.2.1) (yH D hn s.2.2.2) (angle s.1)‖ ≤ dd)
    (arg_ok : v + (fac2 - 1) * dd ≤ (1 + 1000 * u) * arg.val) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 7000 * u) * ‖G ξ η α1 α2‖ ≤ (ezF M zt zx fac1 arg e1 e2).val := by
  intro ξ hξ η hη α1 α2
  have o1 := one_le_angleFactor hN1
  have o2 := one_le_angleFactor hN2
  have f10 : 0 ≤ fac1.val := by linarith
  have s0 : Sample N1 N2 (nodeCount P.nt) (nodeCount P.nx) :=
    (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by unfold nodeCount; omega⟩, ⟨0, by unfold nodeCount; omega⟩)
  have v0 := (norm_nonneg _).trans (sv s0)
  have d0 := (norm_nonneg _).trans (sD s0)
  refine ezF_sup M D H (G := fun ξ η => G ξ η α1 α2) fin f10 arg0 e10 e20 kept (cut α1 α2) (fun i j => ?_) ξ hξ η hη
  have ab := angle_bound (F := G (yT M D czT i) (yH D hn j)) (F0 := G0 (yT M D czT i) (yH D hn j)) hN1 hN2
    (fun g b => t1 g _ _ b) (fun g b => t2 g _ _ b) (fun s hs t ht => sv (⟨s, hs⟩, ⟨t, ht⟩, i, j))
    (fun s hs t ht => sD (⟨s, hs⟩, ⟨t, ht⟩, i, j)) α1 α2
  refine ab.trans (mul_le_mul f1 (le_trans ?_ arg_ok) ?_ f10)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) d0)
  · exact add_nonneg v0 (mul_nonneg (by linarith) d0)

/-! ## Stored factors -/

lemma onePlus_low {x : ℝ} (x0 : 1 / 10 ^ 11 ≤ x) (x1 : x ≤ 1 / 10 ^ 6) :
    1 + x / 2 ≤ (onePlus M x).val := (one_plus M x0 x1).2

/-- `v * (1 + x)`. -/
lemma Low.up {v : Float64Val} {x : ℝ} (v0 : 0 ≤ v.val) (x0 : 1 / 10 ^ 11 ≤ x) (x1 : x ≤ 1 / 10 ^ 6)
    (f : (M.mul_rn v (onePlus M x)).IsFin) (kept : Kept (v.val * (onePlus M x).val)) :
    Low 1 (v.val * (1 + x / 2)) (M.mul_rn v (onePlus M x)) := by
  have k := onePlus_low M x0 x1
  have x00 : 0 ≤ x := le_trans (by positivity) x0
  have k0 : 0 ≤ 1 + x / 2 := by linarith
  exact ((Low.leaf v0).mul (Low.leaf (k0.trans k)) f kept).mono (mul_nonneg v0 k0)
    (mul_le_mul_of_nonneg_left k v0)

/-- The products of `err_a2` lose nothing by being small. -/
structure ErrKept (fac2 a2 e0 : Float64Val) : Prop where
  a : Kept (a2.val * (onePlus M (1 / 10 ^ 9)).val)
  b : Kept ((M.sub_rn fac2 float64One).val * (M.add_rn (M.mul_rn a2 (onePlus M (1 / 10 ^ 9))) e0).val)

/-- `err_a2` is not below `(fac2 - 1) (a2 (1 + 5e-10) + e0)`. -/
lemma errA2_low {fac2 a2 e0 : Float64Val} (f : (errA2 M fac2 a2 e0).IsFin) (one2 : 1 ≤ fac2.val) (a20 : 0 ≤ a2.val)
    (e00 : 0 ≤ e0.val) (k : ErrKept M fac2 a2 e0) :
    Low 4 ((fac2.val - 1) * (a2.val * (1 + 1 / 10 ^ 9 / 2) + e0.val)) (errA2 M fac2 a2 e0) := by
  obtain ⟨sf, qf⟩ := mul_rn_isFin_args M f
  obtain ⟨mf, -⟩ := add_rn_isFin_args M qf
  have h1 : Low 1 _ _ := Low.up M a20 (x := 1 / 10 ^ 9) (by norm_num) (by norm_num) mf k.a
  exact (Low.pred M one2 sf).mul (h1.add (Low.leaf e00) qf) f k.b

/-- What `(λ₂ - 1) D` of (6.1) needs of `err_a2`. -/
lemma errA2_ge {fac2 a2 e0 : Float64Val} (f : (errA2 M fac2 a2 e0).IsFin) (one2 : 1 ≤ fac2.val) (a20 : 0 ≤ a2.val)
    (e00 : 0 ≤ e0.val) (k : ErrKept M fac2 a2 e0) :
    0 ≤ (errA2 M fac2 a2 e0).val ∧
      (fac2.val - 1) * ((1 + 11 * u) * a2.val + 96 / 100 * e0.val) ≤ (1 + 50 * u) * (errA2 M fac2 a2 e0).val := by
  have h := errA2_low M f one2 a20 e00 k
  refine ⟨h.nonneg, le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) (h.le (by norm_num))⟩
  have u1 := u_le16
  have : (1 + 11 * u) * a2.val ≤ a2.val * (1 + 1 / 10 ^ 9 / 2) := by
    rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ a20
    norm_num at u1 ⊢; linarith
  linarith

lemma tmin_two {x y r : Float64Val} (h : r ∈ tmin ![x, y]) : r = x ∨ r = y := by
  obtain ⟨⟨i, hi⟩, -⟩ := h
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

end bounds.second_model_suprema.SubCell

#print axioms bounds.second_model_suprema.SubCell.ez_sup
#print axioms bounds.second_model_suprema.SubCell.ezF_sup
#print axioms bounds.second_model_suprema.SubCell.sample_sup
#print axioms bounds.second_model_suprema.SubCell.errA2_ge
