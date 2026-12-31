import Audit.Common.Lengths.Parts

/-!
# Part A, first statement: the samples of the combined forces (`FForceStatement`)

Page `Common/Lengths.md`. `forcing_mix` (`orbit/box.py:227-231`) is a short product without tables of at most 100
velocity amplitudes of forces with real factors of size at most 10. `short_apply_size` asks that the low words of the
balls are small; this holds for every velocity amplitude, since each is zero, one jet, or the result of an addition or a
multiplication of complex balls (`velocity_small`).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables orbit.box

namespace Common.Lengths

/-! ### The low words of the velocity amplitudes -/

/-- Finite low words are small. -/
def Words (x : ComplexBall) : Prop := x.lo.IsFin → x.ilo.IsFin → SmallWords x

private lemma se_small (M : ArithModel) (x y : Float64Val) (f : (arith.kernels.exact_arith.sum_exact M x y).2.IsFin) :
    |(arith.kernels.exact_arith.sum_exact M x y).2.val| ≤
      2 * u * |(arith.kernels.exact_arith.sum_exact M x y).1.val| := by
  have h := (arith.kernels.exact_arith.sum_exact.contract M (a := x) (b := y)
    (s := (arith.kernels.exact_arith.sum_exact M x y).1)
    (e := (arith.kernels.exact_arith.sum_exact M x y).2) rfl).2.2.1 f
  exact h.2.2.trans (mul_le_mul_of_nonneg_right (by linarith [u_nonneg]) (abs_nonneg _))

private lemma ps_small (M : ArithModel) (ah al bh bl : Float64Val) (f : (pair_sum M ah al bh bl).2.IsFin) :
    |(pair_sum M ah al bh bl).2.val| ≤ 2 * u * |(pair_sum M ah al bh bl).1.val| := by
  rw [pair_sum_def] at f ⊢
  exact se_small M _ _ f

private lemma words_add (M : ArithModel) (a b : ComplexBall) : Words (ball_add_CC M a b) := by
  intro f g
  have e : (ball_add_CC M a b).hi = (pair_sum M a.hi a.lo b.hi b.lo).1 ∧
      (ball_add_CC M a b).lo = (pair_sum M a.hi a.lo b.hi b.lo).2 ∧
      (ball_add_CC M a b).ihi = (pair_sum M a.ihi a.ilo b.ihi b.ilo).1 ∧
      (ball_add_CC M a b).ilo = (pair_sum M a.ihi a.ilo b.ihi b.ilo).2 := by
    rw [ball_add_CC_def]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4⟩ := e
  unfold SmallWords
  rw [e2] at f ⊢
  rw [e4] at g ⊢
  rw [e1, e3]
  exact ⟨ps_small M _ _ _ _ f, ps_small M _ _ _ _ g⟩

private lemma words_mul (M : ArithModel) (a b : ComplexBall) : Words (ball_mul_CC M a b) := by
  intro f g
  have e : ∃ p q r s p' q' r' s' : Float64Val,
      (ball_mul_CC M a b).hi = (pair_sum M p q r s).1 ∧ (ball_mul_CC M a b).lo = (pair_sum M p q r s).2 ∧
      (ball_mul_CC M a b).ihi = (pair_sum M p' q' r' s').1 ∧ (ball_mul_CC M a b).ilo = (pair_sum M p' q' r' s').2 := by
    rw [ball_mul_CC_def]; exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl⟩
  obtain ⟨p, q, r, s, p', q', r', s', e1, e2, e3, e4⟩ := e
  unfold SmallWords
  rw [e2] at f ⊢
  rw [e4] at g ⊢
  rw [e1, e3]
  exact ⟨ps_small M _ _ _ _ f, ps_small M _ _ _ _ g⟩

private lemma words_neg {x : ComplexBall} (h : Words x) : Words (ball_neg_C x) := by
  have e : (ball_neg_C x).hi = x.hi.neg ∧ (ball_neg_C x).lo = x.lo.neg ∧
      (ball_neg_C x).ihi = x.ihi.neg ∧ (ball_neg_C x).ilo = x.ilo.neg := by
    rw [ball_neg_C_def]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4⟩ := e
  intro f g
  rw [e2, isFin_neg_iff] at f
  rw [e4, isFin_neg_iff] at g
  have k := h f g
  unfold SmallWords at k ⊢
  rw [e1, e2, e3, e4]
  simpa only [val_neg, abs_neg] using k

private lemma words_zero : Words (zeroC : ComplexBall) := by
  intro _ _
  have z : (float64Zero).val = 0 := rfl
  change |float64Zero.val| ≤ 2 * u * |float64Zero.val| ∧ |float64Zero.val| ≤ 2 * u * |float64Zero.val|
  rw [z]
  simp

private lemma words_jet (M : ArithModel) {Nt Nx : ℕ} (s : Scalar Nt Nx) (it : Fin Nt) (ix : Fin Nx) (a : Fin 7)
    (b : Fin 4) : Words (jet M s it ix a b) := by
  intro f g
  have key : ∀ (re im : Float64Val × Float64Val) (r : Float64Val), (finish M re im r).lo.IsFin →
      (finish M re im r).ilo.IsFin → SmallWords (finish M re im r) := by
    intro re im r f1 f2
    rw [finish_eq] at f1 f2 ⊢
    exact ⟨se_small M _ _ f1, se_small M _ _ f2⟩
  exact key _ _ _ f g

private def AllWords (S : Set (BallOf .complex)) : Prop := ∀ x ∈ S, Words x

private lemma words_setAdd (M : ArithModel) (S T : Set (BallOf .complex)) :
    AllWords (AnyOrder.add M (k₁ := .complex) (k₂ := .complex) S T) := by
  rintro r ⟨a, -, b, -, rfl | rfl⟩
  · exact words_add M a b
  · exact words_add M b a

private lemma words_setMul (M : ArithModel) (S T : Set (BallOf .complex)) :
    AllWords (AnyOrder.mul M (k₁ := .complex) (k₂ := .complex) S T) := by
  rintro r ⟨a, -, b, -, rfl | rfl⟩
  · exact words_mul M a b
  · exact words_mul M b a

private lemma words_setNeg {S : Set (BallOf .complex)} (h : AllWords S) : AllWords (AnyOrder.neg (k := .complex) S) := by
  rintro r ⟨a, ha, rfl⟩
  exact words_neg (h a ha)

open Common.Lengths.Order in
private lemma words_anySum (M : ArithModel) {l : List (BallOf .complex)} {r : BallOf .complex} (h : AnySum M l r) :
    (∀ a ∈ l, Words a) → Words r := by
  induction h with
  | one a => exact fun h => h a List.mem_cons_self
  | fromZero a r e =>
    intro _
    rcases e with rfl | rfl
    · exact words_add M _ _
    · exact words_add M _ _
  | add _ _ e _ _ =>
    intro _
    rcases e with rfl | rfl
    · exact words_add M _ _
    · exact words_add M _ _
  | perm p _ ih => exact fun h => ih fun a ha => h a (p.mem_iff.1 ha)

open Common.Lengths.Order in
private lemma words_FS (M : ArithModel) (kl : Bool) {Nt Nx : ℕ} (K : Key Nt Nx) (it : Fin Nt) (ix : Fin Nx)
    (n : Name) : AllWords (FS M kl K it ix n 0 0) := by
  unfold FS
  rw [dif_pos (show (0 : ℕ) < 7 ∧ (0 : ℕ) < 4 by norm_num)]
  rintro r (⟨-, rfl⟩ | ⟨l, hl, hs⟩)
  · exact words_zero
  refine words_anySum M hs fun a ha => ?_
  have all : ∀ {l : List (BallOf .complex)} {L : List (Set (BallOf .complex))},
      List.Forall₂ (fun a S => a ∈ S) l L → (∀ S ∈ L, AllWords S) → ∀ a ∈ l, Words a := by
    intro l L h
    induction h with
    | nil => simp
    | cons h _ ih =>
      intro hL a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hL _ List.mem_cons_self a h
      · exact ih (fun S hS => hL S (List.mem_cons_of_mem _ hS)) a ha
  refine all hl (fun S hS => ?_) a ha
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hS
  intro x hx
  have e : x = jet M s it ix 0 0 := hx
  rw [e]
  exact words_jet M s it ix 0 0

open Common.Lengths.Order in
private lemma words_velS (M : ArithModel) (kl : Bool) {Nt Nx : ℕ} (K : Key Nt Nx) (it : Fin Nt) (ix : Fin Nx)
    (i : Fin 3) : AllWords (velS M kl K it ix i) := by
  unfold velS valuesS
  split_ifs
  · fin_cases i
    · exact words_setNeg (words_setAdd M _ _)
    · exact words_setNeg (words_setAdd M _ _)
    · exact words_setAdd M _ _
  · fin_cases i
    · exact words_FS M kl K it ix _
    · exact words_FS M kl K it ix _
    · exact words_setMul M _ _

/-- **The velocity amplitudes have small low words**, if their low words are finite. -/
theorem velocity_small (M : ArithModel) (kl : Bool) (C : Cell) (e : ℕ) (i : Fin 3) :
    ∀ x ∈ AmpSet M kl C .vel e i, Words x := by
  rintro x (rfl | ⟨it, ix, K, -, -, hx⟩)
  · exact words_zero
  exact words_velS M kl K it ix i x hx

/-! ### A1 -/

/-- The combined force amplitudes: at most `31·10^28 (1-a)^2`. -/
lemma force_amp_size (M : ArithModel) (kl : Bool) (C : Cell) (i : Fin 3) :
    ∀ x ∈ ForceSet M kl C i, BoundC x (31 * 10 ^ 28 * (1 - C.a) ^ 2) := by
  rintro x ⟨nf, lam, X, nf100, hlam, hX, rfl⟩
  have s := width_pos C
  have s0 : 0 ≤ 1 - C.a := le_trans (by norm_num) s.1
  set σ := (1 - C.a) ^ 2 with hσ
  have σ1 : σ ≤ 1 := pow_le_one₀ s0 s.2
  have σlo : 1 / 10 ^ 10 ≤ σ := by
    have h := pow_le_pow_left₀ (by norm_num) s.1 2
    exact le_trans (by norm_num) h
  have σ0 : 0 ≤ σ := le_trans (by norm_num) σlo
  set B : ℝ := 3 * 10 ^ 26 * σ with hB
  have B0 : 0 ≤ B := mul_nonneg (by norm_num) σ0
  have B1 : B ≤ 3 * 10 ^ 26 := mul_le_of_le_one_right (by norm_num) σ1
  have big : (10 : ℝ) ^ 27 ≤ P400 := by
    unfold P400
    calc (10 : ℝ) ^ 27 ≤ (2 ^ 4) ^ 27 := pow_le_pow_left₀ (by norm_num) (by norm_num) 27
      _ = 2 ^ 108 := (pow_mul 2 4 27).symm
      _ ≤ 2 ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (2 : ℝ) ^ (400 : ℤ) := (zpow_natCast 2 400).symm
  have z : (float64Zero).val = 0 := rfl
  have lamB : ∀ f : Fin nf, BoundC ⟨lam f, float64Zero, float64Zero, float64Zero, float64Zero⟩ 10 ∧
      SmallWords ⟨lam f, float64Zero, float64Zero, float64Zero, float64Zero⟩ := by
    intro f
    refine ⟨⟨(hlam f).1, trivial, trivial, trivial, trivial, le_rfl, ?_⟩, ?_⟩
    · change |(lam f).val| + |float64Zero.val| + |float64Zero.val| + |float64Zero.val| + float64Zero.val ≤ 10
      rw [z]; simpa using (hlam f).2
    · change |float64Zero.val| ≤ 2 * u * |(lam f).val| ∧ |float64Zero.val| ≤ 2 * u * |float64Zero.val|
      rw [z]
      exact ⟨by rw [abs_zero]; exact mul_nonneg (mul_nonneg two_pos.le u_nonneg) (abs_nonneg _), by simp⟩
  have XB : ∀ f : Fin nf, BoundC (X f) B ∧ SmallWords (X f) := by
    intro f
    have h : BoundC (X f) B := amp_size M kl C .vel (by norm_num) i (X f) (hX f)
    exact ⟨h, velocity_small M kl C 1 i _ (hX f) h.2.1 h.2.2.2.1⟩
  have main := short_apply_size M false true (K := nf) (n := nf)
    (a := fun f => if h : f < nf then ⟨lam ⟨f, h⟩, float64Zero, float64Zero, float64Zero, float64Zero⟩
      else ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩)
    (c := fun f => if h : f < nf then X ⟨f, h⟩
      else ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩)
    (A := fun _ => 10) (C := fun _ => B) (by omega) (by omega)
    (fun k hk => by simp only [dif_pos hk]; exact lamB ⟨k, hk⟩)
    (fun k hk => by simp only [dif_pos hk]; exact XB ⟨k, hk⟩)
    (fun _ _ => le_trans (by norm_num) big) (fun _ _ => B1.trans (le_trans (by norm_num) big))
  refine Bnd.mono (k := .complex) main ?_
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul,
    nsmul_eq_mul]
  have nR : (nf : ℝ) ≤ 100 := by exact_mod_cast nf100
  have n0 : (0 : ℝ) ≤ nf := Nat.cast_nonneg _
  have w : wide ≤ 1001 / 1000 := by unfold wide; norm_num
  have w0 := wide_pos
  have t0 := tiny_pos
  have m1 : (nf : ℝ) * (10 * B) ≤ 100 * (10 * B) := mul_le_mul_of_nonneg_right nR (by linarith)
  have m2 := mul_le_mul w m1 (mul_nonneg n0 (by linarith)) (by norm_num : (0 : ℝ) ≤ 1001 / 1000)
  have inner : 1 + (nf : ℝ) * 10 + (nf : ℝ) * B ≤ 10 ^ 30 := by
    have := mul_le_mul nR B1 B0 (by norm_num : (0 : ℝ) ≤ 100)
    linarith
  have t : tiny * (1 + (nf : ℝ) * 10 + (nf : ℝ) * B) ≤ 1 := by
    have h1 : tiny * 10 ^ 30 ≤ 1 := by
      have h : (10 : ℝ) ^ 30 ≤ 2 ^ 120 := by norm_num
      refine (mul_le_mul_of_nonneg_left h t0.le).trans ?_
      unfold tiny
      rw [← zpow_natCast (2 : ℝ) 120, ← zpow_add₀ two_ne_zero]
      exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
    exact (mul_le_mul_of_nonneg_left inner t0.le).trans h1
  linarith

/-- **A1.** -/
theorem fForce : FForceStatement := by
  intro torus enclosed M kl C x hx
  obtain ⟨i, hx⟩ := hx
  have s := width_pos C
  have s0 : 0 ≤ 1 - C.a := le_trans (by norm_num) s.1
  set σ := (1 - C.a) ^ 2 with hσ
  have σ1 : σ ≤ 1 := pow_le_one₀ s0 s.2
  have σlo : 1 / 10 ^ 10 ≤ σ := by
    have h := pow_le_pow_left₀ (by norm_num) s.1 2
    exact le_trans (by norm_num) h
  have σ0 : 0 ≤ σ := le_trans (by norm_num) σlo
  have B0 : (0 : ℝ) ≤ 31 * 10 ^ 28 * σ := mul_nonneg (by norm_num) σ0
  have B1 : (31 : ℝ) * 10 ^ 28 * σ ≤ 31 * 10 ^ 28 := mul_le_of_le_one_right (by norm_num) σ1
  have big : (31 : ℝ) * 10 ^ 28 ≤ P400 / 2 ^ (20 : ℤ) := by
    have h : P400 / 2 ^ (20 : ℤ) = 2 ^ 380 := by
      unfold P400; rw [← zpow_sub₀ two_ne_zero]; norm_num
    rw [h]
    calc (31 : ℝ) * 10 ^ 28 ≤ 2 ^ 100 := by norm_num
      _ ≤ 2 ^ 380 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h := samples_of_size M torus (fun y hy => (enclosed M kl C).2 i y hy) B0 (B1.trans big)
    (fun y hy => force_amp_size M kl C i y hy) x hx
  refine Bnd.mono (k := .real) h ?_
  have t : (2 : ℝ) ^ (-250 : ℤ) * (1 + 31 * 10 ^ 28 * σ) ≤ 1 := by
    have h1 : (2 : ℝ) ^ (-250 : ℤ) * (1 + 31 * 10 ^ 28) ≤ 1 := by rw [zpow_neg]; norm_num
    exact (mul_le_mul_of_nonneg_left (by linarith only [B1]) (by positivity)).trans h1
  linarith only [t, σlo]

end Common.Lengths
