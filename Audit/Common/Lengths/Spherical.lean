import Audit.Common.Lengths.Formulas

/-!
# The sizes of the velocity, `R·curl` and the slots, from the sizes of the summed jets

The sizes are written `c * σ`; the numbers `c` are written out. `fb a b` bounds the summed jet of row `a` and order
`b` in `x`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls

namespace Common.Lengths

variable (M : ArithModel) (kl : Bool)

lemma Bnd.up {k : Kind} {a : BallOf k} {σ c c' : ℝ} (h : Bnd a (c * σ)) (le : c ≤ c') (s0 : 0 ≤ σ) :
    Bnd a (c' * σ) := h.mono (mul_le_mul_of_nonneg_right le s0)

lemma ntwo {k : Kind} {a : BallOf k} {A C : ℝ} (ha : Bnd a A) (A0 : 0 ≤ A) (AT : A ≤ 10 ^ 20)
    (h : 101 / 50 * A + 1 / 10 ^ 100 ≤ C) : Bnd (BallOf.scale2 M kl (two M) a) C := by
  have p4 := P400_ge
  obtain ⟨tf, tv⟩ := two_val M
  have t2 : |(two M).val| = 2 := by rw [tv]; norm_num
  have tP : |(two M).val| ≤ P400 := by rw [t2]; exact le_trans (by norm_num) p4
  refine (bnd_scale2 M kl tf tP ha (le_trans AT (le_trans (by norm_num) p4))).mono ?_
  rw [t2]
  have gs : grow * (2 * A) ≤ (1 + 1 / 10 ^ 9) * (2 * A) := mul_le_mul_of_nonneg_right grow_le (by linarith)
  have t : tiny ≤ 1 / 10 ^ 100 := le_trans tiny_le (by norm_num)
  linarith

lemma numb {x X C : ℝ} (hx : |x| ≤ X) (X6 : X ≤ 10 ^ 6) (h : 101 / 100 * X + 1 / 10 ^ 100 ≤ C) :
    Bnd (k := .real) (numBall M x) C := Bnd.mono (k := .real) (numBall_size M hx X6) h

/-- `dx_q`. -/
lemma dq_size {q x : BallOf .real} {F : ℕ → BallOf .complex} {b : ℕ} (b3 : b ≤ 3) {σ C : ℝ} {c : ℕ → ℝ}
    (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1) (hq : Bnd q (105 / 100)) (hx : Bnd x (105 / 100))
    (hF : ∀ j ≤ b, Bnd (F j) (c j * σ)) (c1 : ∀ j ≤ b, 1 ≤ c j) (cT : ∀ j ≤ b, c j ≤ 10 ^ 90)
    (hC : 2 * c b + 8 * c (b - 1) + 8 * c (b - 2) ≤ C) (CT : C ≤ 10 ^ 99) : Bnd (dq M q x F b) (C * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have x2 : Bnd (BallOf.mul M (numBall M 2 : BallOf .real) x) (22 / 10) :=
    nmul M (numb M (x := 2) (X := 2) (C := 203 / 100) (by norm_num) (by norm_num) (by norm_num)) hx (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have top : (10 : ℝ) ^ 90 * 1000 ≤ 10 ^ 99 := by norm_num
  have top2 : (10 : ℝ) ^ 99 ≤ 10 ^ 100 := by norm_num
  have t90 : (10 : ℝ) ^ 90 ≤ 10 ^ 100 := by norm_num
  interval_cases b
  · have a0 := c1 0 le_rfl
    have u0 := cT 0 le_rfl
    simp only [Nat.zero_sub] at hC
    refine smul M G G1 hq (hF 0 le_rfl) (by norm_num) (by norm_num) a0 (u0.trans t90) ?_
    linarith
  · have a0 := c1 0 (by norm_num)
    have a1 := c1 1 le_rfl
    have u0 := cT 0 (by norm_num)
    have u1 := cT 1 le_rfl
    norm_num only at hC
    simp only [dq, one_ne_zero, if_false, if_true]
    have h1 : Bnd (BallOf.mul M q (F 1)) ((107 / 100 * c 1 + 1) * σ) :=
      smul M G G1 hq (hF 1 le_rfl) (by norm_num) (by norm_num) a1 (u1.trans t90) (by linarith)
    have h2 := smul M G G1 x2 (hF 0 (by norm_num)) (by norm_num) (by norm_num) a0 (u0.trans t90)
      (c₃ := 223 / 100 * c 0 + 1) (by linarith)
    exact vadd M G G1 h1 (bnd_neg h2) (by linarith) (by linarith) (by linarith) (by linarith)
  · have a0 := c1 0 (by norm_num)
    have a1 := c1 1 (by norm_num)
    have a2 := c1 2 le_rfl
    have u0 := cT 0 (by norm_num)
    have u1 := cT 1 (by norm_num)
    have u2 := cT 2 le_rfl
    norm_num only at hC
    simp only [dq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, if_false, Nat.cast_ofNat]
    have x4 : Bnd (BallOf.mul M (numBall M (2 * 2) : BallOf .real) x) (44 / 10) :=
      nmul M (numb M (x := 2 * 2) (X := 4) (C := 405 / 100) (by norm_num) (by norm_num) (by norm_num)) hx
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have n2 : Bnd (k := .real) (numBall M (2 * (2 - 1))) (203 / 100) :=
      numb M (X := 2) (by norm_num) (by norm_num) (by norm_num)
    have h1 : Bnd (BallOf.mul M q (F 2)) ((107 / 100 * c 2 + 1) * σ) :=
      smul M G G1 hq (hF 2 le_rfl) (by norm_num) (by norm_num) a2 (u2.trans t90) (by linarith)
    have h2 := smul M G G1 x4 (hF 1 (by norm_num)) (by norm_num) (by norm_num) a1 (u1.trans t90)
      (c₃ := 445 / 100 * c 1 + 1) (by linarith)
    have h3 := smul M G G1 n2 (hF 0 (by norm_num)) (by norm_num) (by norm_num) a0 (u0.trans t90)
      (c₃ := 206 / 100 * c 0 + 1) (by linarith)
    have h12 := vadd M G G1 h1 (bnd_neg h2) (by linarith) (by linarith)
      (c₃ := 109 / 100 * c 2 + 45 / 10 * c 1 + 3) (by linarith) (by linarith)
    exact vadd M G G1 h12 (bnd_neg h3) (by linarith) (by linarith) (by linarith) (by linarith)
  · have a1 := c1 1 (by norm_num)
    have a2 := c1 2 (by norm_num)
    have a3 := c1 3 le_rfl
    have u1 := cT 1 (by norm_num)
    have u2 := cT 2 (by norm_num)
    have u3 := cT 3 le_rfl
    norm_num only at hC
    simp only [dq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, if_false, Nat.cast_ofNat]
    have x6 : Bnd (BallOf.mul M (numBall M (2 * 3) : BallOf .real) x) (65 / 10) :=
      nmul M (numb M (x := 2 * 3) (X := 6) (C := 607 / 100) (by norm_num) (by norm_num) (by norm_num)) hx
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have n6 : Bnd (k := .real) (numBall M (3 * (3 - 1))) (607 / 100) :=
      numb M (X := 6) (by norm_num) (by norm_num) (by norm_num)
    have h1 : Bnd (BallOf.mul M q (F 3)) ((107 / 100 * c 3 + 1) * σ) :=
      smul M G G1 hq (hF 3 le_rfl) (by norm_num) (by norm_num) a3 (u3.trans t90) (by linarith)
    have h2 := smul M G G1 x6 (hF 2 (by norm_num)) (by norm_num) (by norm_num) a2 (u2.trans t90)
      (c₃ := 657 / 100 * c 2 + 1) (by linarith)
    have h3 := smul M G G1 n6 (hF 1 (by norm_num)) (by norm_num) (by norm_num) a1 (u1.trans t90)
      (c₃ := 614 / 100 * c 1 + 1) (by linarith)
    have h12 := vadd M G G1 h1 (bnd_neg h2) (by linarith) (by linarith)
      (c₃ := 10807 / 10000 * c 3 + 66357 / 10000 * c 2 + 202 / 100) (by linarith) (by linarith)
    exact vadd M G G1 h12 (bnd_neg h3) (by linarith) (by linarith) (by linarith) (by linarith)

/-! ### The summed jets -/

/-- The bound of the summed jet of row `a`, at order 0 in `x`. -/
noncomputable def Fa : ℕ → ℝ
  | 0 => 22 * 10 ^ 17
  | 1 => 29 * 10 ^ 23
  | 2 => 36 * 10 ^ 29
  | 3 => 48 * 10 ^ 35
  | 4 => 29 * 10 ^ 23
  | 5 => 36 * 10 ^ 29
  | _ => 29 * 10 ^ 23

/-- At order `b` in `x`. -/
noncomputable def fb (a b : ℕ) : ℝ := Fa a * 25000000 ^ b

/-- The same for the coefficient of `κ`, rows 4, 5, 6. -/
noncomputable def gb (a b : ℕ) : ℝ := (if a = 5 then 31 * 10 ^ 25 else 23 * 10 ^ 19) * 25000000 ^ b

/-! ### `spherical` -/

/-- The sizes of the numbers of the velocity. `uA`, `uB` are those of `U[0][0]` and `U[1][0]`, which the slots divide
by `q` and multiply by `k`. -/
structure VB (v : Values) (σ uA uB : ℝ) : Prop where
  U00 : Bnd v.U00 (uA * σ)
  U01 : Bnd v.U01 (3 * 10 ^ 33 * σ)
  U02 : Bnd v.U02 (7 * 10 ^ 40 * σ)
  U10 : Bnd v.U10 (uB * σ)
  U11 : Bnd v.U11 (4 * 10 ^ 39 * σ)
  V00 : Bnd v.V00 (3 * 10 ^ 24 * σ)
  V01 : Bnd v.V01 (74 * 10 ^ 30 * σ)
  V10 : Bnd v.V10 (37 * 10 ^ 29 * σ)
  V11 : Bnd v.V11 (92 * 10 ^ 36 * σ)
  V20 : Bnd v.V20 (49 * 10 ^ 35 * σ)
  W00 : Bnd v.W00 (3 * 10 ^ 26 * σ)
  W01 : Bnd v.W01 (7 * 10 ^ 33 * σ)
  W02 : Bnd v.W02 (2 * 10 ^ 41 * σ)
  W10 : Bnd v.W10 (4 * 10 ^ 32 * σ)
  W20 : Bnd v.W20 (5 * 10 ^ 38 * σ)
  t0 : Bnd v.t0 (15 * 10 ^ 31 * σ)
  t1 : Bnd v.t1 (4 * 10 ^ 30 * σ)
  t2 : Bnd v.t2 (4 * 10 ^ 32 * σ)

lemma azim1_size {q x ki : BallOf .real} {U V : ℕ → ℕ → BallOf .complex} {a b : ℕ} (b2 : b ≤ 2) {σ C c0 c1 : ℝ}
    {cv : ℕ → ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1) (hq : Bnd q (105 / 100)) (hx : Bnd x (105 / 100))
    (hk : Bnd ki 2) (h1 : Bnd (U (a + 1) b) (c1 * σ)) (h0 : Bnd (U a b) (c0 * σ))
    (hv : ∀ j ≤ b + 1, Bnd (V a j) (cv j * σ)) (a0 : 1 ≤ c0) (a1 : 1 ≤ c1) (av : ∀ j ≤ b + 1, 1 ≤ cv j)
    (u0 : c0 ≤ 10 ^ 60) (u1 : c1 ≤ 10 ^ 60) (uv : ∀ j ≤ b + 1, cv j ≤ 10 ^ 60)
    (hC : 21 / 10 * (c1 + 21 / 10 * c0 + 2 * cv (b + 1) + 8 * cv b + 8 * cv (b - 1)) + 1 ≤ C)
    (CT : C ≤ 10 ^ 90) : Bnd (azim1 M kl q x ki U V a b) (C * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have m1 := uv (b + 1) le_rfl
  have m2 := uv b (by omega)
  have m3 := uv (b - 1) (by omega)
  have p1 := av (b + 1) le_rfl
  have p2 := av b (by omega)
  have p3 := av (b - 1) (by omega)
  have big : (10 : ℝ) ^ 60 * 1000 ≤ 10 ^ 90 := by norm_num
  have big2 : (10 : ℝ) ^ 90 ≤ 10 ^ 99 := by norm_num
  have big3 : (10 : ℝ) ^ 90 ≤ 10 ^ 100 := by norm_num
  have d := dq_size M (F := V a) (b := b + 1) (by omega) (c := cv)
    (C := 2 * cv (b + 1) + 8 * cv b + 8 * cv (b - 1)) G G1 hq hx hv av (fun j hj => (uv j hj).trans (by norm_num))
    (by rw [show b + 1 - 1 = b by omega, show b + 1 - 2 = b - 1 by omega]) (by linarith)
  have t := vtwo M kl G G1 h0 a0 (u0.trans (by norm_num)) (c₃ := 101 / 100 * 2 * c0) le_rfl
  have s := vadd M G G1 h1 t a1 (by linarith) (c₃ := 101 / 100 * (c1 + 101 / 100 * 2 * c0)) le_rfl (by linarith)
  have s' := vadd M G G1 s (bnd_neg d) (by linarith) (by linarith)
    (c₃ := 101 / 100 * (101 / 100 * (c1 + 101 / 100 * 2 * c0) + (2 * cv (b + 1) + 8 * cv b + 8 * cv (b - 1))))
    le_rfl (by linarith)
  exact smul M G G1 (bnd_timesI hk) s' (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)

/-- Evaluate the numbers `fb`. -/
local macro "nums" : tactic => `(tactic| (simp only [fb, gb, Fa]; norm_num))

/-- `k ≠ 0`. -/
lemma values1_size {q x ki : BallOf .real} {F : Name → ℕ → ℕ → BallOf .complex} {σ : ℝ} (G : 1 / 10 ^ 30 ≤ σ)
    (G1 : σ ≤ 1) (hq : Bnd q (105 / 100)) (hx : Bnd x (105 / 100)) (hk : Bnd ki 2)
    (hU : ∀ a < 7, ∀ b < 4, Bnd (F .ur a b) (fb a b * σ))
    (hV : ∀ a < 7, ∀ b < 4, Bnd (F .utheta a b) (fb a b * σ)) :
    VB (values1 M kl q x ki F) σ (22 * 10 ^ 17) (29 * 10 ^ 23) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have U : ∀ a b (c : ℝ), a < 7 → b < 4 → fb a b ≤ c → Bnd (F .ur a b) (c * σ) :=
    fun a b c ha hb h => (hU a ha b hb).up h s0
  have V : ∀ a b (c : ℝ), a < 7 → b < 4 → fb a b ≤ c → Bnd (F .utheta a b) (c * σ) :=
    fun a b c ha hb h => (hV a ha b hb).up h s0
  have fb1 : ∀ a b, 1 ≤ fb a b := by
    intro a b
    have h : (1 : ℝ) ≤ Fa a := by unfold Fa; split <;> norm_num
    exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num))
  have fbT : ∀ a b, b ≤ 3 → fb a b ≤ 10 ^ 60 := by
    intro a b hb
    have h : Fa a ≤ 10 ^ 37 := by unfold Fa; split <;> norm_num
    refine (mul_le_mul h (pow_le_pow_right₀ (by norm_num) hb) (by positivity) (by positivity)).trans (by norm_num)
  have W : ∀ a b (C : ℝ), a + 1 < 7 → b ≤ 2 →
      21 / 10 * (fb (a + 1) b + 21 / 10 * fb a b + 2 * fb a (b + 1) + 8 * fb a b + 8 * fb a (b - 1)) + 1 ≤ C →
      C ≤ 10 ^ 90 → Bnd (azim1 M kl q x ki (F .ur) (F .utheta) a b) (C * σ) := by
    intro a b C ha hb h hC
    exact azim1_size M kl hb (cv := fb a) (c0 := fb a b) (c1 := fb (a + 1) b) G G1 hq hx hk
      (hU _ ha b (by omega)) (hU a (by omega) b (by omega)) (fun j hj => hV a (by omega) j (by omega))
      (fb1 _ _) (fb1 _ _) (fun j _ => fb1 _ _) (fbT _ _ (by omega)) (fbT _ _ (by omega))
      (fun j hj => fbT _ _ (by omega)) h hC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact U 0 0 _ (by norm_num) (by norm_num) (by nums)
  · exact U 0 1 _ (by norm_num) (by norm_num) (by nums)
  · exact U 0 2 _ (by norm_num) (by norm_num) (by nums)
  · exact U 1 0 _ (by norm_num) (by norm_num) (by nums)
  · exact U 1 1 _ (by norm_num) (by norm_num) (by nums)
  · exact V 0 0 _ (by norm_num) (by norm_num) (by nums)
  · exact V 0 1 _ (by norm_num) (by norm_num) (by nums)
  · exact V 1 0 _ (by norm_num) (by norm_num) (by nums)
  · exact V 1 1 _ (by norm_num) (by norm_num) (by nums)
  · exact V 2 0 _ (by norm_num) (by norm_num) (by nums)
  · exact W 0 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact W 0 1 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact W 0 2 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact W 1 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact W 2 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact U 4 0 _ (by norm_num) (by norm_num) (by nums)
  · exact V 4 0 _ (by norm_num) (by norm_num) (by nums)
  · exact W 4 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)

/-- `r` times a jet with one more factor `s = 1 - t`. -/
lemma rmul {r : BallOf .real} {a : BallOf .complex} {σ s c c₃ : ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1)
    (s5 : 1 / 10 ^ 5 ≤ s) (s1 : s ≤ 1) (hr : Bnd r (105 / s)) (ha : Bnd a (c * (σ * s))) (c1 : 1 ≤ c)
    (cT : c ≤ 10 ^ 60) (h : 107 * c ≤ c₃) : Bnd (BallOf.mul M r a) (c₃ * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have sp : 0 < s := lt_of_lt_of_le (by norm_num) s5
  have p4 := P400_ge
  have rT : 105 / s ≤ 105 * 10 ^ 5 := by
    rw [div_le_iff₀ sp]
    linarith
  have r0 : (0 : ℝ) ≤ 105 / s := div_nonneg (by norm_num) sp.le
  have cs : c * (σ * s) ≤ 10 ^ 60 := by
    have h1 : σ * s ≤ 1 * 1 := mul_le_mul G1 s1 sp.le zero_le_one
    have := mul_le_mul cT h1 (mul_nonneg s0 sp.le) (by positivity)
    linarith
  have cs0 : 0 ≤ c * (σ * s) := mul_nonneg (by linarith) (mul_nonneg s0 sp.le)
  refine (bnd_mul M hr ha (rT.trans (le_trans (by norm_num) p4)) (cs.trans (le_trans (by norm_num) p4))).mono ?_
  have e : grow * (105 / s * (c * (σ * s))) = grow * (105 * (c * σ)) := by
    have : 105 / s * (c * (σ * s)) = 105 * (c * σ) := by
      field_simp
    rw [this]
  rw [e]
  have gs : grow * (105 * (c * σ)) ≤ (1 + 1 / 10 ^ 9) * (105 * (c * σ)) :=
    mul_le_mul_of_nonneg_right grow_le (mul_nonneg (by norm_num) (mul_nonneg (by linarith) s0))
  have t : tiny * (1 + 105 / s + c * (σ * s)) ≤ 1 / 10 ^ 201 * 10 ^ 61 := by
    refine mul_le_mul tiny_le ?_ (by linarith) (by positivity)
    have e : (1 : ℝ) + 105 * 10 ^ 5 + 10 ^ 60 ≤ 10 ^ 61 := by norm_num
    linarith
  have e' : (1 : ℝ) / 10 ^ 201 * 10 ^ 61 ≤ 1 / 10 ^ 30 := by norm_num
  have low : 1 * (1 / 10 ^ 30) ≤ c * σ := mul_le_mul c1 G (by norm_num) (by linarith)
  have up : 107 * c * σ ≤ c₃ * σ := mul_le_mul_of_nonneg_right h s0
  have ex : 107 * c * σ = 107 * (c * σ) := by ring
  linarith

/-- `k = 0`. -/
lemma values0_size {q x r : BallOf .real} {F : Name → ℕ → ℕ → BallOf .complex} {σ s : ℝ} (G : 1 / 10 ^ 30 ≤ σ)
    (G1 : σ ≤ 1) (s5 : 1 / 10 ^ 5 ≤ s) (s1 : s ≤ 1) (hq : Bnd q (105 / 100)) (hx : Bnd x (105 / 100))
    (hr : Bnd r (105 / s)) (hP : ∀ a < 7, ∀ b < 4, Bnd (F .psi a b) (fb a b * σ))
    (hS : ∀ a < 7, ∀ b < 4, Bnd (F .swirl a b) (fb a b * σ))
    (hO : ∀ a < 7, ∀ b < 4, Bnd (F .omega a b) (fb a b * (σ * s))) :
    VB (values0 M kl q x r F) σ (12 * 10 ^ 25) (15 * 10 ^ 31) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have sp : 0 ≤ s := le_trans (by norm_num) s5
  have σs : 0 ≤ σ * s := mul_nonneg s0 sp
  have fb1 : ∀ a b, 1 ≤ fb a b := by
    intro a b
    have h : (1 : ℝ) ≤ Fa a := by unfold Fa; split <;> norm_num
    exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num))
  have fbT : ∀ a b, b ≤ 3 → fb a b ≤ 10 ^ 60 := by
    intro a b hb
    have h : Fa a ≤ 10 ^ 37 := by unfold Fa; split <;> norm_num
    refine (mul_le_mul h (pow_le_pow_right₀ (by norm_num) hb) (by positivity) (by positivity)).trans (by norm_num)
  have big : (10 : ℝ) ^ 60 * 1000 ≤ 10 ^ 90 := by norm_num
  have big2 : (10 : ℝ) ^ 90 ≤ 10 ^ 99 := by norm_num
  have Ub : ∀ a b (C : ℝ), a < 7 → b + 1 ≤ 3 → 2 * fb a (b + 1) + 8 * fb a b + 8 * fb a (b - 1) ≤ C → C ≤ 10 ^ 90 →
      Bnd (BallOf.neg (dq M q x (F .psi a) (b + 1))) (C * σ) := by
    intro a b C ha hb h hC
    refine bnd_neg (dq_size M hb (c := fb a) G G1 hq hx (fun j hj => hP a ha j (by omega)) (fun j _ => fb1 _ _)
      (fun j hj => (fbT _ _ (by omega)).trans (by norm_num)) ?_ (hC.trans big2))
    rw [show b + 1 - 1 = b by omega, show b + 1 - 2 = b - 1 by omega]
    exact h
  have Vb : ∀ a b (C : ℝ), a + 1 < 7 → b < 4 → 101 / 100 * (fb (a + 1) b + 101 / 50 * fb a b) ≤ C → C ≤ 10 ^ 90 →
      Bnd (BallOf.neg (BallOf.add M (F .psi (a + 1) b) (BallOf.scale2 M kl (two M) (F .psi a b)))) (C * σ) := by
    intro a b C ha hb h hC
    have b3 : b ≤ 3 := by omega
    have p1 := fb1 (a + 1) b
    have p0 := fb1 a b
    have q1 := fbT (a + 1) b b3
    have q0 := fbT a b b3
    have t := vtwo M kl G G1 (hP a (by omega) b hb) p0 (q0.trans (by norm_num)) (c₃ := 101 / 50 * fb a b) (by linarith)
    exact bnd_neg (vadd M G G1 (hP _ ha b hb) t p1 (by linarith) h
      (hC.trans (by norm_num)))
  have Wb : ∀ (o : BallOf .complex) a b (co C : ℝ), a < 7 → b < 4 → Bnd o (co * (σ * s)) → 1 ≤ co → co ≤ 10 ^ 50 →
      101 / 100 * (107 * co + fb a b) ≤ C → C ≤ 10 ^ 90 →
      Bnd (BallOf.add M (BallOf.mul M r o) (F .swirl a b)) (C * σ) := by
    intro o a b co C ha hb ho o1 oT h hC
    have b3 : b ≤ 3 := by omega
    have p0 := fb1 a b
    have m := rmul M G G1 s5 s1 hr ho o1 (oT.trans (by norm_num)) (c₃ := 107 * co) le_rfl
    exact vadd M G G1 m (hS a ha b hb) (by linarith) p0 h (hC.trans (by norm_num))
  have O : ∀ a b, a < 7 → b < 4 → Bnd (F .omega a b) (fb a b * (σ * s)) := fun a b ha hb => hO a ha b hb
  have small : ∀ a b, a < 3 → b < 3 → fb a b ≤ 10 ^ 46 := by
    intro a b ha hb
    have h : Fa a ≤ 36 * 10 ^ 29 := by
      interval_cases a <;> (simp only [Fa]; norm_num)
    refine (mul_le_mul h (pow_le_pow_right₀ (by norm_num) (show b ≤ 2 by omega)) (by positivity)
      (by positivity)).trans (by norm_num)
  -- the two sums over `i ≤ a` of `omega`, for `a = 1, 2`; `s` enters only through the product with `r`
  have σsG : 1 / 10 ^ 35 ≤ σ * s := by
    have := mul_le_mul G s5 (by norm_num) s0
    exact le_trans (by norm_num) this
  have o10 : Bnd (BallOf.add M (F .omega 0 0) (F .omega 1 0)) (3 * 10 ^ 24 * (σ * s)) := by
    refine (bnd_add M (O 0 0 (by norm_num) (by norm_num)) (O 1 0 (by norm_num) (by norm_num)) ?_).mono ?_
    · have h : (fb 0 0 + fb 1 0) * (σ * s) ≤ 10 ^ 40 * 1 :=
        mul_le_mul (by nums) (mul_le_one₀ G1 sp s1) σs (by positivity)
      have e : (10 : ℝ) ^ 40 * 1 ≤ 10 ^ 201 := by norm_num
      have := P900_ge
      linarith
    · have c : fb 0 0 + fb 1 0 ≤ 291 * 10 ^ 22 := by nums
      have h : grow * (fb 0 0 * (σ * s) + fb 1 0 * (σ * s)) ≤ (1 + 1 / 10 ^ 9) * (291 * 10 ^ 22 * (σ * s)) := by
        rw [← add_mul]
        exact mul_le_mul grow_le (mul_le_mul_of_nonneg_right c σs)
          (mul_nonneg (add_nonneg (le_trans zero_le_one (fb1 _ _)) (le_trans zero_le_one (fb1 _ _))) σs)
          (by positivity)
      have t : tiny ≤ 1 / 10 ^ 40 := le_trans tiny_le (by norm_num)
      have e : (1 : ℝ) / 10 ^ 40 ≤ 1 / 10 ^ 35 := by norm_num
      linarith
  have o20 : Bnd (BallOf.add M (BallOf.add M (F .omega 0 0) (BallOf.scale2 M kl (two M) (F .omega 1 0)))
      (F .omega 2 0)) (38 * 10 ^ 29 * (σ * s)) := by
    have σs1 : σ * s ≤ 1 := mul_le_one₀ G1 sp s1
    have p4 := P400_ge
    have p9 := P900_ge
    have c1 : fb 1 0 * (σ * s) ≤ 10 ^ 30 * 1 := mul_le_mul (by nums) σs1 σs (by positivity)
    obtain ⟨tf, tv⟩ := two_val M
    have t2 : |(two M).val| = 2 := by rw [tv]; norm_num
    have tw : Bnd (BallOf.scale2 M kl (two M) (F .omega 1 0)) (59 * 10 ^ 23 * (σ * s)) := by
      refine (bnd_scale2 M kl tf (by rw [t2]; exact le_trans (by norm_num) p4) (O 1 0 (by norm_num) (by norm_num))
        (c1.trans (le_trans (by norm_num) p4))).mono ?_
      rw [t2]
      have c : fb 1 0 ≤ 29 * 10 ^ 23 := by nums
      have h : grow * (2 * (fb 1 0 * (σ * s))) ≤ (1 + 1 / 10 ^ 9) * (2 * (29 * 10 ^ 23 * (σ * s))) :=
        mul_le_mul grow_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c σs) (by norm_num))
          (mul_nonneg (by norm_num) (mul_nonneg (le_trans zero_le_one (fb1 _ _)) σs)) (by positivity)
      have t : tiny ≤ 1 / 10 ^ 40 := le_trans tiny_le (by norm_num)
      have e : (1 : ℝ) / 10 ^ 40 ≤ 1 / 10 ^ 35 := by norm_num
      linarith
    have s1' : Bnd (BallOf.add M (F .omega 0 0) (BallOf.scale2 M kl (two M) (F .omega 1 0)))
        (60 * 10 ^ 23 * (σ * s)) := by
      refine (bnd_add M (O 0 0 (by norm_num) (by norm_num)) tw ?_).mono ?_
      · have h : (fb 0 0 + 59 * 10 ^ 23) * (σ * s) ≤ 10 ^ 40 * 1 :=
          mul_le_mul (by nums) σs1 σs (by positivity)
        have e : (10 : ℝ) ^ 40 * 1 ≤ 10 ^ 201 := by norm_num
        linarith
      · have c : fb 0 0 + 59 * 10 ^ 23 ≤ 591 * 10 ^ 22 := by nums
        have h : grow * (fb 0 0 * (σ * s) + 59 * 10 ^ 23 * (σ * s)) ≤ (1 + 1 / 10 ^ 9) * (591 * 10 ^ 22 * (σ * s)) := by
          rw [← add_mul]
          exact mul_le_mul grow_le (mul_le_mul_of_nonneg_right c σs)
            (mul_nonneg (add_nonneg (le_trans zero_le_one (fb1 _ _)) (by positivity)) σs) (by positivity)
        have t : tiny ≤ 1 / 10 ^ 40 := le_trans tiny_le (by norm_num)
        have e : (1 : ℝ) / 10 ^ 40 ≤ 1 / 10 ^ 35 := by norm_num
        linarith
    refine (bnd_add M s1' (O 2 0 (by norm_num) (by norm_num)) ?_).mono ?_
    · have h : (60 * 10 ^ 23 + fb 2 0) * (σ * s) ≤ 10 ^ 40 * 1 := mul_le_mul (by nums) σs1 σs (by positivity)
      have e : (10 : ℝ) ^ 40 * 1 ≤ 10 ^ 201 := by norm_num
      linarith
    · have c : 60 * 10 ^ 23 + fb 2 0 ≤ 37 * 10 ^ 29 := by nums
      have h : grow * (60 * 10 ^ 23 * (σ * s) + fb 2 0 * (σ * s)) ≤ (1 + 1 / 10 ^ 9) * (37 * 10 ^ 29 * (σ * s)) := by
        rw [← add_mul]
        exact mul_le_mul grow_le (mul_le_mul_of_nonneg_right c σs)
          (mul_nonneg (add_nonneg (by positivity) (le_trans zero_le_one (fb1 _ _))) σs) (by positivity)
      have t : tiny ≤ 1 / 10 ^ 40 := le_trans tiny_le (by norm_num)
      have e : (1 : ℝ) / 10 ^ 40 ≤ 1 / 10 ^ 35 := by norm_num
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Ub 0 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Ub 0 1 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Ub 0 2 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Ub 1 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Ub 1 1 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Vb 0 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Vb 0 1 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Vb 1 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Vb 1 1 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Vb 2 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Wb _ 0 0 (fb 0 0) _ (by norm_num) (by norm_num) (O 0 0 (by norm_num) (by norm_num)) (fb1 _ _)
      ((small 0 0 (by norm_num) (by norm_num)).trans (by norm_num)) (by nums) (by norm_num)
  · exact Wb _ 0 1 (fb 0 1) _ (by norm_num) (by norm_num) (O 0 1 (by norm_num) (by norm_num)) (fb1 _ _)
      ((small 0 1 (by norm_num) (by norm_num)).trans (by norm_num)) (by nums) (by norm_num)
  · exact Wb _ 0 2 (fb 0 2) _ (by norm_num) (by norm_num) (O 0 2 (by norm_num) (by norm_num)) (fb1 _ _)
      ((small 0 2 (by norm_num) (by norm_num)).trans (by norm_num)) (by nums) (by norm_num)
  · exact Wb _ 1 0 (3 * 10 ^ 24) _ (by norm_num) (by norm_num) o10 (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Wb _ 2 0 (38 * 10 ^ 29) _ (by norm_num) (by norm_num) o20 (by norm_num) (by norm_num) (by nums)
      (by norm_num)
  · exact Ub 4 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Vb 4 0 _ (by norm_num) (by norm_num) (by nums) (by norm_num)
  · exact Wb _ 4 0 (fb 6 0) _ (by norm_num) (by norm_num) (O 6 0 (by norm_num) (by norm_num)) (fb1 _ _)
      ((show fb 6 0 ≤ 10 ^ 50 by nums)) (by nums) (by norm_num)

end Common.Lengths
