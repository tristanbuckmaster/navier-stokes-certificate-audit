import Audit.Common.Lengths.BallSizes

/-!
# Short rules for the sizes of formulas

Every value of the velocity, its curl and the slots is a sum of products of numbers of a node with jets. Its size is
kept in the form `c * σ`: `c` a number written out, `σ` the power of `1 - t`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls

namespace Common.Lengths

lemma ten_le_two {k n : ℕ} (h : 10 * k ≤ n) : (10 : ℝ) ^ (3 * k) ≤ 2 ^ n := by
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by norm_num) (show (10 : ℝ) ^ 3 ≤ 2 ^ 10 by norm_num) k).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) h

private lemma two_neg_le {n : ℕ} (k : ℕ) (h : 10 * k ≤ n) : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 / 10 ^ (3 * k) := by
  rw [zpow_neg, zpow_natCast, one_div]
  exact inv_anti₀ (by positivity) (ten_le_two h)

lemma tiny_le : tiny ≤ 1 / 10 ^ 201 := two_neg_le (n := 990) 67 (by norm_num)

lemma etaMin_le : etaMin ≤ 1 / 10 ^ 201 := two_neg_le (n := 1074) 67 (by norm_num)

lemma grow_le : grow ≤ 1 + 1 / 10 ^ 9 := by unfold grow; norm_num

lemma P400_ge : (10 : ℝ) ^ 120 ≤ P400 := by
  unfold P400; exact_mod_cast ten_le_two (k := 40) (n := 400) (by norm_num)

lemma P900_ge : (10 : ℝ) ^ 201 ≤ P900 := by
  unfold P900; exact_mod_cast ten_le_two (k := 67) (n := 900) (by norm_num)

variable (M : ArithModel)

/-- A sum of two sizes with the same factor. -/
lemma vadd {k₁ k₂ : Kind} {a : BallOf k₁} {b : BallOf k₂} {σ c₁ c₂ c₃ : ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1)
    (ha : Bnd a (c₁ * σ)) (hb : Bnd b (c₂ * σ)) (h1 : 1 ≤ c₁) (h2 : 1 ≤ c₂) (h3 : 101 / 100 * (c₁ + c₂) ≤ c₃)
    (h4 : c₃ ≤ 10 ^ 100) : Bnd (BallOf.add M a b) (c₃ * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have p9 := P900_ge
  have le : c₁ * σ + c₂ * σ ≤ P900 := by
    have : (c₁ + c₂) * σ ≤ 10 ^ 100 * 1 :=
      mul_le_mul (by linarith) G1 s0 (by positivity)
    have e : (10 : ℝ) ^ 100 * 1 ≤ 10 ^ 201 := by norm_num
    linarith
  refine (bnd_add M ha hb le).mono ?_
  have gs : grow * (c₁ * σ + c₂ * σ) ≤ (1 + 1 / 10 ^ 9) * ((c₁ + c₂) * σ) := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right grow_le (mul_nonneg (by linarith) s0)
  have t := tiny_le
  have low : 2 * (1 / 10 ^ 30) ≤ (c₁ + c₂) * σ := mul_le_mul (by linarith) G (by norm_num) (by linarith)
  have up : 101 / 100 * ((c₁ + c₂) * σ) ≤ c₃ * σ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 s0
  have e : (1 : ℝ) / 10 ^ 201 ≤ 1 / 10 ^ 40 := by norm_num
  linarith

/-- A number of a node times a value. -/
lemma smul {k₁ k₂ : Kind} {n : BallOf k₁} {a : BallOf k₂} {σ N c c₃ : ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1)
    (hn : Bnd n N) (ha : Bnd a (c * σ)) (N0 : 0 ≤ N) (NT : N ≤ 10 ^ 20) (c1 : 1 ≤ c) (cT : c ≤ 10 ^ 100)
    (h : 101 / 100 * N * c + 1 ≤ c₃) : Bnd (BallOf.mul M n a) (c₃ * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have p4 := P400_ge
  have cs : c * σ ≤ 10 ^ 100 := by
    have := mul_le_mul cT G1 s0 (by positivity)
    linarith
  have cs0 : 0 ≤ c * σ := mul_nonneg (by linarith) s0
  have l1 : N ≤ P400 := le_trans NT (le_trans (by norm_num) p4)
  have l2 : c * σ ≤ P400 := le_trans cs (le_trans (by norm_num) p4)
  refine (bnd_mul M hn ha l1 l2).mono ?_
  have gs : grow * (N * (c * σ)) ≤ (1 + 1 / 10 ^ 9) * (N * (c * σ)) :=
    mul_le_mul_of_nonneg_right grow_le (mul_nonneg N0 cs0)
  have t : tiny * (1 + N + c * σ) ≤ 1 / 10 ^ 201 * 10 ^ 101 := by
    refine mul_le_mul tiny_le ?_ (by linarith) (by positivity)
    have e : (1 : ℝ) + 10 ^ 20 + 10 ^ 100 ≤ 10 ^ 101 := by norm_num
    linarith
  have e : (1 : ℝ) / 10 ^ 201 * 10 ^ 101 ≤ 1 / 10 ^ 30 := by norm_num
  have up : (101 / 100 * N * c + 1) * σ ≤ c₃ * σ := mul_le_mul_of_nonneg_right h s0
  have z : 0 ≤ N * (c * σ) := mul_nonneg N0 cs0
  have ex : (101 / 100 * N * c + 1) * σ = 101 / 100 * (N * (c * σ)) + σ := by ring
  linarith

/-- A product of two numbers of a node. -/
lemma nmul {k₁ k₂ : Kind} {a : BallOf k₁} {b : BallOf k₂} {A B C : ℝ} (ha : Bnd a A) (hb : Bnd b B) (A0 : 0 ≤ A)
    (B0 : 0 ≤ B) (AT : A ≤ 10 ^ 20) (BT : B ≤ 10 ^ 20) (h : 101 / 100 * (A * B) + 1 / 10 ^ 100 ≤ C) :
    Bnd (BallOf.mul M a b) C := by
  have p4 := P400_ge
  refine (bnd_mul M ha hb (le_trans AT (le_trans (by norm_num) p4)) (le_trans BT (le_trans (by norm_num) p4))).mono ?_
  have gs : grow * (A * B) ≤ (1 + 1 / 10 ^ 9) * (A * B) := mul_le_mul_of_nonneg_right grow_le (mul_nonneg A0 B0)
  have t : tiny * (1 + A + B) ≤ 1 / 10 ^ 201 * 10 ^ 21 := by
    refine mul_le_mul tiny_le ?_ (by linarith) (by positivity)
    have e : (1 : ℝ) + 10 ^ 20 + 10 ^ 20 ≤ 10 ^ 21 := by norm_num
    linarith
  have e : (1 : ℝ) / 10 ^ 201 * 10 ^ 21 ≤ 1 / 10 ^ 100 := by norm_num
  have z : 0 ≤ A * B := mul_nonneg A0 B0
  linarith

/-- A sum of two numbers of a node. -/
lemma nadd {k₁ k₂ : Kind} {a : BallOf k₁} {b : BallOf k₂} {A B C : ℝ} (ha : Bnd a A) (hb : Bnd b B) (A0 : 0 ≤ A)
    (B0 : 0 ≤ B) (AT : A ≤ 10 ^ 20) (BT : B ≤ 10 ^ 20) (h : 101 / 100 * (A + B) + 1 / 10 ^ 100 ≤ C) :
    Bnd (BallOf.add M a b) C := by
  have p9 := P900_ge
  have le : A + B ≤ P900 := by
    have e : (10 : ℝ) ^ 20 + 10 ^ 20 ≤ 10 ^ 201 := by norm_num
    linarith
  refine (bnd_add M ha hb le).mono ?_
  have gs : grow * (A + B) ≤ (1 + 1 / 10 ^ 9) * (A + B) := mul_le_mul_of_nonneg_right grow_le (add_nonneg A0 B0)
  have t : tiny ≤ 1 / 10 ^ 100 := le_trans tiny_le (by norm_num)
  linarith

/-- `lit M 2`. -/
noncomputable def two : Float64Val := lit M 2

/-- `lit M (1/2)`. -/
noncomputable def half : Float64Val := lit M (2 ^ (-1 : ℤ))

lemma lit_float {x : ℝ} (hx : IsFloat64 x) : (lit M x).IsFin ∧ (lit M x).val = x := by
  have e : lit M x = .finite x hx := roundRNVal_eq_self M hx
  rw [e]; exact ⟨trivial, rfl⟩

lemma two_val : (two M).IsFin ∧ (two M).val = 2 := by
  have h := lit_float M (x := ((2 : ℕ) : ℝ)) (isFloat64_natCast (by norm_num))
  simpa [two] using h

lemma half_val : (half M).IsFin ∧ (half M).val = 2 ^ (-1 : ℤ) :=
  lit_float M (isFloat64_zpow (by norm_num) (by norm_num))

/-- A number of Python, as an exact ball. -/
noncomputable def numBall (x : ℝ) : BallOf .real := (⟨lit M x, float64Zero, float64Zero⟩ : RealBall)

lemma numBall_size {x X : ℝ} (hx : |x| ≤ X) (X6 : X ≤ 10 ^ 6) :
    Bnd (k := .real) (numBall M x) (101 / 100 * X + 1 / 10 ^ 100) := by
  have om : |x| ≤ omegaMax := by
      exact le_trans hx (le_trans X6 (le_trans (by norm_num) ten_pow_100_le_omegaMax))
  obtain ⟨f, v⟩ := lit_val M om
  have a := rn_abs_le M x
  refine ⟨f, trivial, trivial, le_rfl, ?_⟩
  change |(lit M x).val| + |(float64Zero).val| + (float64Zero).val ≤ _
  have z : (float64Zero).val = 0 := rfl
  rw [v, z, abs_zero, add_zero, add_zero]
  refine a.trans ?_
  have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
  have e1 : etaMin ≤ 1 / 10 ^ 100 := le_trans etaMin_le (by norm_num)
  have X0 : 0 ≤ X := le_trans (abs_nonneg _) hx
  have h1 : (1 + u) * |x| ≤ 101 / 100 * X :=
    mul_le_mul (by linarith) hx (abs_nonneg _) (by norm_num)
  linarith

/-- The two factors `2` and `1/2`. -/
lemma vtwo (kl : Bool) {k : Kind} {a : BallOf k} {σ c c₃ : ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1)
    (ha : Bnd a (c * σ)) (c1 : 1 ≤ c) (cT : c ≤ 10 ^ 100) (h : 101 / 100 * 2 * c ≤ c₃) :
    Bnd (BallOf.scale2 M kl (two M) a) (c₃ * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have p4 := P400_ge
  have cs : c * σ ≤ 10 ^ 100 := by
    have := mul_le_mul cT G1 s0 (by positivity)
    linarith
  obtain ⟨tf, tv⟩ := two_val M
  have t2 : |(two M).val| = 2 := by rw [tv]; norm_num
  have tP : |(two M).val| ≤ P400 := by rw [t2]; exact le_trans (by norm_num) p4
  refine (bnd_scale2 M kl tf tP ha (le_trans cs (le_trans (by norm_num) p4))).mono ?_
  rw [t2]
  have gs : grow * (2 * (c * σ)) ≤ (1 + 1 / 10 ^ 9) * (2 * (c * σ)) :=
    mul_le_mul_of_nonneg_right grow_le (mul_nonneg (by norm_num) (mul_nonneg (by linarith) s0))
  have t : tiny ≤ 1 / 10 ^ 40 := le_trans tiny_le (by norm_num)
  have low : 1 * (1 / 10 ^ 30) ≤ c * σ := mul_le_mul c1 G (by norm_num) (by linarith)
  have up : (101 / 100 * 2 * c) * σ ≤ c₃ * σ := mul_le_mul_of_nonneg_right h s0
  have ex : (101 / 100 * 2 * c) * σ = 101 / 50 * (c * σ) := by ring
  have e : (1 : ℝ) / 10 ^ 40 ≤ 1 / 10 ^ 33 := by norm_num
  linarith

lemma nhalf (kl : Bool) {k : Kind} {a : BallOf k} {A C : ℝ} (ha : Bnd a A) (A0 : 0 ≤ A) (AT : A ≤ 10 ^ 20)
    (h : 101 / 200 * A + 1 / 10 ^ 100 ≤ C) : Bnd (BallOf.scale2 M kl (half M) a) C := by
  have p4 := P400_ge
  obtain ⟨tf, tv⟩ := half_val M
  have t2 : |(half M).val| = 1 / 2 := by rw [tv]; norm_num
  have tP : |(half M).val| ≤ P400 := by rw [t2]; exact le_trans (by norm_num) p4
  refine (bnd_scale2 M kl tf tP ha (le_trans AT (le_trans (by norm_num) p4))).mono ?_
  rw [t2]
  have gs : grow * (1 / 2 * A) ≤ (1 + 1 / 10 ^ 9) * (1 / 2 * A) :=
    mul_le_mul_of_nonneg_right grow_le (by linarith)
  have t : tiny ≤ 1 / 10 ^ 100 := le_trans tiny_le (by norm_num)
  linarith

/-! ### The sum over the scalars of one name -/

/-- The ball of zeros. -/
def zeroC : BallOf .complex := ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩

lemma zeroC_size : Bnd (k := .complex) zeroC 0 := by
  have z : (float64Zero).val = 0 := rfl
  refine ⟨trivial, trivial, trivial, trivial, trivial, le_of_eq z.symm, le_of_eq ?_⟩
  change |(float64Zero).val| + |(float64Zero).val| + |(float64Zero).val| + |(float64Zero).val| + (float64Zero).val = 0
  rw [z]; norm_num

/-- Addition of two complex balls. -/
noncomputable def cadd (a b : BallOf .complex) : BallOf .complex := ball_add_CC M a b

/-- A sum in the order of the list. -/
noncomputable def fsum (l : List (BallOf .complex)) : BallOf .complex := l.foldl (cadd M) zeroC

lemma grow_pow_le {n : ℕ} (hn : n ≤ 682) : grow ^ n ≤ 1001 / 1000 := by
  have g1 : (1 : ℝ) ≤ grow := by unfold grow; have : (0 : ℝ) ≤ 2 ^ (-40 : ℤ) := by positivity
                                 linarith
  refine (pow_le_pow_right₀ g1 hn).trans ?_
  set x : ℝ := 2 ^ (-40 : ℤ) with hx
  have x0 : 0 ≤ x := by positivity
  have h1 : grow ≤ Real.exp x := by
    have := Real.add_one_le_exp x
    unfold grow; rw [← hx]; linarith
  have h2 := pow_le_pow_left₀ grow_pos.le h1 682
  rw [← Real.exp_nat_mul] at h2
  have y1 : |((682 : ℕ) : ℝ) * x| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), hx]; norm_num
  have h3 := (abs_le.1 (Real.abs_exp_sub_one_le y1)).2
  have y2 : 2 * |((682 : ℕ) : ℝ) * x| ≤ 1 / 1000 := by
    rw [abs_of_nonneg (by positivity), hx]; norm_num
  have h4 : Real.exp (((682 : ℕ) : ℝ) * x) ≤ 1001 / 1000 := by
    have h5 := h3.trans y2
    rw [sub_le_iff_le_add] at h5
    exact h5.trans (le_of_eq (by norm_num))
  exact h2.trans h4

lemma fsum_size {l : List (BallOf .complex)} {σ c c₃ : ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1)
    (h : ∀ a ∈ l, Bnd (k := .complex) a (c * σ)) (len : l.length ≤ 682) (c1 : 1 ≤ c) (cT : c ≤ 10 ^ 90)
    (h3 : 683 * c ≤ c₃) : Bnd (k := .complex) (fsum M l) (c₃ * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have cs0 : 0 ≤ c * σ := mul_nonneg (by linarith) s0
  have cs : c * σ ≤ 10 ^ 90 := by
    have := mul_le_mul cT G1 s0 (by positivity)
    linarith
  have g1 : (1 : ℝ) ≤ grow := by unfold grow; have : (0 : ℝ) ≤ 2 ^ (-40 : ℤ) := by positivity
                                 linarith
  set d := c * σ + tiny with hd
  have d0 : 0 ≤ d := add_nonneg cs0 tiny_pos.le
  have t1 : tiny ≤ 1 := le_trans tiny_le (by norm_num)
  have key : ∀ (l : List (BallOf .complex)) (acc : BallOf .complex) (n : ℕ),
      (∀ a ∈ l, Bnd (k := .complex) a (c * σ)) → Bnd (k := .complex) acc (grow ^ n * n * d) → n + l.length ≤ 682 →
      Bnd (k := .complex) (l.foldl (cadd M) acc)
        (grow ^ (n + l.length) * (n + l.length : ℕ) * d) := by
    intro l
    induction l with
    | nil => intro acc n _ ha _; simpa using ha
    | cons a l ih =>
      intro acc n hl ha hn
      rw [List.length_cons] at hn
      have hA : grow ^ n * n * d ≤ 10 ^ 100 := by
        have a1 : grow ^ n * (n : ℝ) ≤ 1001 / 1000 * 682 :=
          mul_le_mul (grow_pow_le (by omega)) (by exact_mod_cast (show n ≤ 682 by omega)) (Nat.cast_nonneg _)
            (by norm_num)
        have a2 : d ≤ 10 ^ 90 + 1 := add_le_add cs t1
        refine (mul_le_mul a1 a2 d0 (by norm_num)).trans (by norm_num)
      have p9 := P900_ge
      have e : (10 : ℝ) ^ 100 + 10 ^ 90 ≤ 10 ^ 201 := by norm_num
      have step : Bnd (k := .complex) (cadd M acc a) (grow * (grow ^ n * n * d + c * σ) + tiny) :=
        bnd_add M (k₁ := .complex) (k₂ := .complex) ha (hl a (by simp))
          (show grow ^ n * n * d + c * σ ≤ P900 by linarith)
      have step' : Bnd (k := .complex) (cadd M acc a) (grow ^ (n + 1) * (n + 1 : ℕ) * d) := by
        refine Bnd.mono (k := .complex) step ?_
        have b1 : (1 : ℝ) ≤ grow ^ (n + 1) := one_le_pow₀ g1
        have b2 : grow * (c * σ) + tiny ≤ grow * d := by
          rw [hd, mul_add]
          exact add_le_add le_rfl (le_mul_of_one_le_left tiny_pos.le g1)
        have b3 : grow * d ≤ grow ^ (n + 1) * d :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ g1 (by omega)) d0
        have b4 : grow * (grow ^ n * n * d) = grow ^ (n + 1) * n * d := by rw [pow_succ]; ring
        have b5 : grow ^ (n + 1) * ((n + 1 : ℕ) : ℝ) * d = grow ^ (n + 1) * n * d + grow ^ (n + 1) * d := by
          push_cast; ring
        rw [mul_add, b4, b5]
        linarith
      have := ih _ (n + 1) (fun b hb => hl b (by simp [hb])) step' (by omega)
      rw [List.foldl_cons, List.length_cons, show n + (l.length + 1) = n + 1 + l.length by omega]
      exact this
  have z : Bnd (k := .complex) zeroC (grow ^ 0 * (0 : ℕ) * d) := by
    refine Bnd.mono (k := .complex) zeroC_size (by simp)
  have := key l zeroC 0 h z (by omega)
  rw [Nat.zero_add] at this
  refine Bnd.mono (k := .complex) this ?_
  have a1 : grow ^ l.length * (l.length : ℝ) ≤ 1001 / 1000 * 682 :=
    mul_le_mul (grow_pow_le len) (by exact_mod_cast len) (Nat.cast_nonneg _) (by norm_num)
  refine (mul_le_mul_of_nonneg_right a1 d0).trans ?_
  have low : 1 * (1 / 10 ^ 30) ≤ c * σ := mul_le_mul c1 G (by norm_num) (by linarith)
  have t2 : tiny ≤ 1 / 10 ^ 40 := le_trans tiny_le (by norm_num)
  have e : (1 : ℝ) / 10 ^ 40 ≤ 1 / 10 ^ 34 := by norm_num
  have up : 683 * c * σ ≤ c₃ * σ := mul_le_mul_of_nonneg_right h3 s0
  have ex : 683 * c * σ = 683 * (c * σ) := by ring
  rw [hd]
  linarith

end Common.Lengths
