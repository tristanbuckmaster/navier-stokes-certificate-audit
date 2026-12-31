import Audit.Common.Lengths.Parts

/-!
# Part A, second statement: the size of a ball of F (`FSizeStatement`)

Page `Common/Lengths.md`. The sizes of the samples (`samples_size`, and `FForceStatement` for the forces) are put
through the formula `F_i = V(12+i) + r⁻¹ N_i + b_i` of `FSet`. All bounds here are without powers of `1 - t`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables orbit.box

namespace Common.Lengths

variable (M : ArithModel)

private def RBnd (S : Set (BallOf .real)) (B : ℝ) : Prop := ∀ x ∈ S, BoundR x B

private lemma RBnd.mono {S : Set (BallOf .real)} {A B : ℝ} (h : RBnd S A) (le : A ≤ B) : RBnd S B :=
  fun x hx => Bnd.mono (k := .real) (h x hx) le

private lemma RBnd.union {S T : Set (BallOf .real)} {B : ℝ} (h : RBnd S B) (h' : RBnd T B) : RBnd (S ∪ T) B :=
  fun x hx => hx.elim (h x) (h' x)

private lemma RBnd.pm {S : Set (BallOf .real)} {B : ℝ} (h : RBnd S B) : RBnd (pm S) B := by
  rintro x (hx | ⟨a, ha, rfl⟩)
  · exact h x hx
  · exact neg_R_size (h a ha)

private lemma P400_big : (10 : ℝ) ^ 100 ≤ P400 := by
  unfold P400
  calc (10 : ℝ) ^ 100 ≤ (2 ^ 4) ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
    _ = 2 ^ 400 := (pow_mul 2 4 100).symm
    _ = (2 : ℝ) ^ (400 : ℤ) := (zpow_natCast 2 400).symm

private lemma tiny_pow (k : ℕ) (hk : k ≤ 990) : tiny * 2 ^ k ≤ 1 := by
  unfold tiny
  rw [← zpow_natCast (2 : ℝ) k, ← zpow_add₀ two_ne_zero]
  exact zpow_le_one_of_nonpos₀ one_le_two (by omega)

private lemma tiny_small : tiny * 10 ^ 100 ≤ 1 := by
  have h : (10 : ℝ) ^ 100 ≤ 2 ^ 400 := by
    calc (10 : ℝ) ^ 100 ≤ (2 ^ 4) ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
      _ = 2 ^ 400 := (pow_mul 2 4 100).symm
  exact (mul_le_mul_of_nonneg_left h tiny_pos.le).trans (tiny_pow 400 (by norm_num))

private lemma grow_le11 : grow ≤ 1 + 1 / 10 ^ 11 := by unfold grow; rw [zpow_neg]; norm_num

private lemma one_le_grow' : (1 : ℝ) ≤ grow := by
  unfold grow; have : (0 : ℝ) ≤ 2 ^ (-40 : ℤ) := by positivity
  linarith

private lemma mulR_bnd {S T : Set (BallOf .real)} {A B C : ℝ} (hS : RBnd S A) (hT : RBnd T B) (A1 : A ≤ 10 ^ 99)
    (B1 : B ≤ 10 ^ 99) (h : A * B * (1 + 1 / 10 ^ 11) + 1 ≤ C) : RBnd (mulR M S T) C := by
  rintro r ⟨a, ha, b, hb, e⟩
  have x := hS a ha
  have y := hT b hb
  have A0 := BoundR.nonneg (a := a) x
  have B0 := BoundR.nonneg (a := b) y
  have big : (10 : ℝ) ^ 99 ≤ P400 := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) P400_big
  have t : tiny * (1 + A + B) ≤ 1 := by
    have h1 : 1 + A + B ≤ 10 ^ 100 := by
      have : (10 : ℝ) ^ 100 = 10 * 10 ^ 99 := by ring
      have one : (1 : ℝ) ≤ 10 ^ 99 := one_le_pow₀ (by norm_num)
      linarith
    exact (mul_le_mul_of_nonneg_left h1 tiny_pos.le).trans tiny_small
  have g := mul_le_mul_of_nonneg_right grow_le11 (mul_nonneg A0 B0)
  have g' : grow * (B * A) = grow * (A * B) := by ring
  have t' : tiny * (1 + B + A) = tiny * (1 + A + B) := by ring
  rcases e with rfl | rfl
  · exact Bnd.mono (k := .real) (mul_RR_size M x y (A1.trans big) (B1.trans big)) (by linarith)
  · exact Bnd.mono (k := .real) (mul_RR_size M y x (B1.trans big) (A1.trans big)) (by rw [g', t']; linarith)

private lemma add_bnd {a b r : BallOf .real} {A B : ℝ} (ha : BoundR a A) (hb : BoundR b B) (h : A + B ≤ P900)
    (hr : r ∈ (AnyOrder.add M (k₁ := .real) (k₂ := .real) {a} {b} : Set (BallOf .real))) :
    BoundR r (grow * (A + B) + tiny) := by
  obtain ⟨a', ha', b', hb', e⟩ := hr
  rw [Set.mem_singleton_iff] at ha' hb'
  subst a' b'
  rcases e with rfl | rfl
  · exact add_RR_size M ha hb h
  · have := add_RR_size M hb ha (by rw [add_comm]; exact h)
    rw [add_comm B A] at this
    exact this

/-- A sum of `n ≤ 8` balls of size at most `B`. -/
private lemma sums_size {S : Set (BallOf .real)} {B : ℝ} (hS : RBnd S B) (B0 : 0 ≤ B) (B1 : B ≤ 10 ^ 90) {n : ℕ}
    {x : BallOf .real} (h : Sums M S n x) :
    1 ≤ n ∧ (n ≤ 8 → BoundR x (grow ^ (n - 1) * (n * B + (n - 1) * tiny))) := by
  have g1 := one_le_grow'
  have g0 := grow_pos
  have t0 := tiny_pos
  induction h with
  | one ha =>
    refine ⟨le_rfl, fun _ => ?_⟩
    simpa using hS _ ha
  | @add n m a b x _ _ e iha ihb =>
    obtain ⟨n1, ha⟩ := iha
    obtain ⟨m1, hb⟩ := ihb
    refine ⟨by omega, fun le => ?_⟩
    have X := ha (by omega)
    have Y := hb (by omega)
    have nR : (1 : ℝ) ≤ n := by exact_mod_cast n1
    have mR : (1 : ℝ) ≤ m := by exact_mod_cast m1
    have small : ∀ k : ℕ, 1 ≤ k → k ≤ 8 → grow ^ (k - 1) * ((k : ℝ) * B + (k - 1) * tiny) ≤ 10 ^ 92 := by
      intro k k1 k8
      have kR : (k : ℝ) ≤ 8 := by exact_mod_cast k8
      have kR1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
      have gk : grow ^ (k - 1) ≤ 2 := by
        refine (pow_le_pow_right₀ g1 (show k - 1 ≤ 7 by omega)).trans ?_
        unfold grow; rw [zpow_neg]; norm_num
      have t1 : tiny ≤ 1 := by simpa using tiny_pow 0 (by norm_num)
      have i1 : (k : ℝ) * B + (k - 1) * tiny ≤ 8 * 10 ^ 90 + 7 :=
        add_le_add (mul_le_mul kR B1 B0 (by norm_num))
          (le_trans (mul_le_mul (show (k : ℝ) - 1 ≤ 7 by linarith) t1 t0.le (by norm_num)) (by norm_num))
      have i0 : 0 ≤ (k : ℝ) * B + (k - 1) * tiny :=
        add_nonneg (mul_nonneg (by linarith) B0) (mul_nonneg (by linarith) t0.le)
      exact (mul_le_mul gk i1 i0 (by norm_num)).trans (by norm_num)
    have p9 : (10 : ℝ) ^ 93 ≤ P900 := by
      refine le_trans ?_ (le_trans P400_big (by unfold P400 P900; exact zpow_le_zpow_right₀ one_le_two (by norm_num)))
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have s := add_bnd M X Y (by
      have := add_le_add (small n n1 (by omega)) (small m m1 (by omega))
      exact this.trans (le_trans (by norm_num) p9)) e
    refine Bnd.mono (k := .real) s ?_
    have e1 : n + m - 1 = (n - 1) + (m - 1) + 1 := by omega
    have pn : grow ^ (n - 1) ≤ grow ^ ((n - 1) + (m - 1)) := pow_le_pow_right₀ g1 (by omega)
    have pm' : grow ^ (m - 1) ≤ grow ^ ((n - 1) + (m - 1)) := pow_le_pow_right₀ g1 (by omega)
    set P := grow ^ ((n - 1) + (m - 1)) with hP
    have P1 : 1 ≤ P := one_le_pow₀ g1
    have u : 0 ≤ (n : ℝ) * B + (n - 1) * tiny :=
      add_nonneg (mul_nonneg (by linarith) B0) (mul_nonneg (by linarith) t0.le)
    have v : 0 ≤ (m : ℝ) * B + (m - 1) * tiny :=
      add_nonneg (mul_nonneg (by linarith) B0) (mul_nonneg (by linarith) t0.le)
    have h1 := add_le_add (mul_le_mul_of_nonneg_right pn u) (mul_le_mul_of_nonneg_right pm' v)
    have h2 := mul_le_mul_of_nonneg_left h1 g0.le
    have PG : 1 ≤ grow * P := one_le_mul_of_one_le_of_one_le g1 P1
    have h3 : tiny ≤ grow * P * tiny := le_mul_of_one_le_left t0.le PG
    rw [e1, pow_succ, ← hP]
    push_cast
    linarith only [h2, h3]

private lemma sumsS_bnd {S : Set (BallOf .real)} {B C : ℝ} {N : ℕ} (hS : RBnd S B) (B0 : 0 ≤ B) (B1 : B ≤ 10 ^ 90)
    (N8 : N ≤ 8) (h : (N : ℝ) * B * (1 + 1 / 10 ^ 9) + 1 ≤ C) : RBnd (sumsS M S N) C := by
  rintro x ⟨n, nN, hx⟩
  obtain ⟨n1, b⟩ := sums_size M hS B0 B1 hx
  refine Bnd.mono (k := .real) (b (by omega)) ?_
  have g1 := one_le_grow'
  have t0 := tiny_pos
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have nN' : (n : ℝ) ≤ N := by exact_mod_cast nN
  have n8 : (n : ℝ) ≤ 8 := by exact_mod_cast (show n ≤ 8 by omega)
  have gk : grow ^ (n - 1) ≤ 1 + 1 / 10 ^ 9 := by
    refine (pow_le_pow_right₀ g1 (show n - 1 ≤ 7 by omega)).trans ?_
    unfold grow; rw [zpow_neg]; norm_num
  have t1 : tiny ≤ 1 / 10 ^ 9 := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by norm_num : (10 : ℝ) ^ 9 ≤ 2 ^ 30) t0.le).trans (tiny_pow 30 (by norm_num))
  have t7 : ((n : ℝ) - 1) * tiny ≤ 7 * (1 / 10 ^ 9) := mul_le_mul (by linarith) t1 t0.le (by norm_num)
  have nB : (n : ℝ) * B ≤ N * B := mul_le_mul_of_nonneg_right nN' B0
  have i0 : 0 ≤ (n : ℝ) * B + (n - 1) * tiny :=
    add_nonneg (mul_nonneg (by linarith) B0) (mul_nonneg (by linarith) t0.le)
  have := mul_le_mul gk (add_le_add nB t7) i0 (by norm_num)
  linarith only [this, h]

/-! ### The leaves -/

private lemma Q_bnd (C : Cell) : RBnd (QSet M C) (105 / 100) := by
  rintro x ⟨it, ix, K, H, rfl⟩
  obtain ⟨x0, x1, qpos, -⟩ := C.x_facts ix
  exact H.node.q.size (V := 1) (by rw [abs_of_pos qpos]; have := sq_nonneg (C.x ix); linarith) (by norm_num)

private lemma Rinv_bnd (C : Cell) : RBnd (RinvSet M C) (27 * 10 ^ 6) := by
  rintro x ⟨it, ix, K, H, ⟨a, ha, rfl⟩⟩
  have ea : a = (K.node.r : RealBall) := ha
  subst ea
  change BoundR (ball_inv M K.node.r) (27 * 10 ^ 6)
  obtain ⟨-, -, s1, Rpos, Rinv, -⟩ := C.t_facts it
  have n := H.node.r
  have enc : Encloses K.node.r (C.R it) := Encloses.of_finite n.1 n.2.1 n.2.2.1 n.2.2.2.2.2.1 n.2.2.2.2.2.2
  refine Bnd.mono (k := .real) (inv_size M enc H.node.rinv).2 ?_
  rw [abs_of_pos Rpos, div_eq_mul_one_div]
  have h : 1 / C.R it ≤ 84 * 10 ^ 5 := Rinv.trans (mul_le_of_le_one_right (by norm_num) s1)
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num)

/-- A crude size of `constant_ball(dbeta)`. -/
private lemma co_ball (d : ℚ) (hd : |d| ≤ 40) (x : RealBall) (hx : x ∈ arith.balls.rational_to_ball M d) :
    BoundR x 2000 := by
  obtain ⟨-, ⟨f1, f2, f3⟩, r0, -⟩ := arith.balls.rational_to_ball.contract M d hx
  refine ⟨f1, f2, f3, r0, ?_⟩
  unfold arith.balls.rational_to_ball at hx
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure, exists_and_left, exists_const] at hx
  obtain ⟨h1, h2, h3, -, e⟩ := hx
  have dR : |(d : ℝ)| ≤ 40 := by exact_mod_cast hd
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have e1 : etaMin ≤ 1 / 10 ^ 6 := by
    refine le_trans (b := (2 : ℝ) ^ (-30 : ℤ)) (zpow_le_zpow_right₀ one_le_two (by norm_num)) ?_
    rw [zpow_neg]; norm_num
  have near : ∀ y B : ℝ, |y| ≤ B → B ≤ 200 → |M.rn y| ≤ B + 1 := by
    intro y B hy hB
    have := rn_abs_le M y
    have h := mul_le_mul (show 1 + u ≤ 1 + 1 / 10 ^ 6 by linarith) hy (abs_nonneg _) (by norm_num)
    linarith
  have val : ∀ y : ℝ, (lit M y).IsFin → (lit M y).val = M.rn y := fun y f => roundRNVal_val M f
  have H : |(lit M (d : ℝ)).val| ≤ 41 := by
    rw [val _ h1]; exact (near _ _ dR (by norm_num)).trans (by norm_num)
  have D : |(d : ℝ) - (lit M (d : ℝ)).val| ≤ 81 := (abs_sub _ _).trans (by linarith)
  have L : |(lit M ((d : ℝ) - (lit M (d : ℝ)).val)).val| ≤ 82 := by
    rw [val _ h2]; exact (near _ _ D (by norm_num)).trans (by norm_num)
  set err := |(d : ℝ) - (lit M (d : ℝ)).val - (lit M ((d : ℝ) - (lit M (d : ℝ)).val)).val| with herr
  have E : err ≤ 163 := by rw [herr]; exact (abs_sub _ _).trans (by linarith)
  have R : |(lit M err).val| ≤ 164 := by
    rw [val _ h3]
    have h : |err| ≤ 163 := by
      rw [abs_of_nonneg (show 0 ≤ err by rw [herr]; exact abs_nonneg _)]; exact E
    exact (near err 163 h (by norm_num)).trans (by norm_num)
  have rad : x.rad.val ≤ 1000 := by
    have finr : x.rad.IsFin := f3
    have er : x.rad = if (lit M err).val < err then nextAfterUp (lit M err) else lit M err := by rw [e]
    rw [er] at finr ⊢
    split_ifs at finr ⊢
    · unfold nextAfterUp at finr ⊢
      split_ifs at finr ⊢ with ex
      · have spec := ex.choose_spec
        obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin h3
        have v164 : v ≤ 164 := by
          have := R
          rw [ev] at this
          exact (le_abs_self _).trans this
        have big : IsFloat64 (1000 : ℝ) := by
          simpa using isFloat64_natCast (n := 1000) (by norm_num)
        generalize ex.choose = c at spec ⊢
        rw [ev] at spec
        have s := spec.1 1000 big (by linarith)
        cases c with
        | finite nv _ => exact s.2
        | posInf => exact s.elim
        | negInf => exact s.elim
        | nan => exact s.elim
      · exact finr.elim
    · exact (le_abs_self _).trans (R.trans (by norm_num))
  have eh : x.hi = lit M (d : ℝ) := by rw [e]
  have el : x.lo = lit M ((d : ℝ) - (lit M (d : ℝ)).val) := by rw [e]
  unfold sizeR
  rw [eh, el]
  linarith

private lemma Co_bnd : RBnd (CoSet M) 2000 := by
  rintro x ⟨d, hd, hx⟩
  exact co_ball M d hd _ hx

/-! ### A2 -/

/-- **A2.** -/
theorem fSize : FSizeStatement := by
  intro torus enclosed force M kl C x hx
  have s := width_pos C
  have s0 : 0 ≤ 1 - C.a := le_trans (by norm_num) s.1
  have samp : ∀ (f : Fld) (i : Fin 3), ∀ b ∈ Samples M (AmpSet M kl C f 0 i), BoundR b f.sample := by
    intro f i b hb
    refine Bnd.mono (k := .real) (samples_size M kl C torus enclosed f (by norm_num) i b hb) ?_
    have f0 : 0 ≤ f.sample := by cases f <;> norm_num [Fld.sample]
    exact mul_le_of_le_one_right f0 (pow_le_one₀ s0 s.2)
  have V : RBnd (VelSamples M kl C 0) (13 * 10 ^ 32) := fun b ⟨i, h⟩ => samp .vel i b h
  have W : RBnd (RcurlSamples M kl C) (9 * 10 ^ 40) := fun b ⟨i, h⟩ => samp .rcurl i b h
  have S : RBnd (SlotSamples M kl C) (16 * 10 ^ 81) := fun b ⟨i, h⟩ =>
    Bnd.mono (k := .real) (samp .slot i b h) (by norm_num [Fld.sample])
  have KS : RBnd (KslotSamples M kl C) (5 * 10 ^ 35) := fun b ⟨i, h⟩ => samp .kslot i b h
  have Fo : RBnd (ForceSamples M kl C) (16 * 10 ^ 81) := by
    intro b hb
    refine Bnd.mono (k := .real) (force torus enclosed M kl C b hb) ?_
    exact (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ s0 s.2)).trans (by norm_num)
  unfold FSet at hx
  dsimp only at hx
  set WU := pm (mulR M (RcurlSamples M kl C) (VelSamples M kl C 0)) with hWU
  have wu : RBnd WU (12 * 10 ^ 73) :=
    (mulR_bnd M W V (by norm_num) (by norm_num) (by norm_num)).pm
  have qwu : RBnd (pm (mulR M (QSet M C) WU)) (13 * 10 ^ 73) :=
    (mulR_bnd M (Q_bnd M C) wu (by norm_num) (by norm_num) (by norm_num)).pm
  have s4 : RBnd (sumsS M (WU ∪ pm (mulR M (QSet M C) WU)) 4) (53 * 10 ^ 73) :=
    sumsS_bnd M ((wu.mono (by norm_num)).union qwu) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s4' : RBnd (sumsS M WU 4) (49 * 10 ^ 73) :=
    sumsS_bnd M wu (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q4 : RBnd (pm (mulR M (QSet M C) (sumsS M WU 4))) (53 * 10 ^ 73) :=
    (mulR_bnd M (Q_bnd M C) s4' (by norm_num) (by norm_num) (by norm_num)).pm
  have nl : RBnd (pm (mulR M (RinvSet M C) (sumsS M (WU ∪ pm (mulR M (QSet M C) WU)) 4 ∪
      pm (mulR M (QSet M C) (sumsS M WU 4))))) (16 * 10 ^ 81) :=
    (mulR_bnd M (Rinv_bnd M C) (s4.union q4) (by norm_num) (by norm_num) (by norm_num)).pm
  have co : RBnd (mulR M (CoSet M) (KslotSamples M kl C)) (16 * 10 ^ 81) :=
    mulR_bnd M (Co_bnd M) KS (by norm_num) (by norm_num) (by norm_num)
  have all := sumsS_bnd M (N := 8) (C := 13 * 10 ^ 82) (((S.union Fo).union co).union nl) (by norm_num)
    (by norm_num) le_rfl (by norm_num)
  exact all x hx

end Common.Lengths
