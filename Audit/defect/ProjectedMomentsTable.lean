import Audit.defect.ProjectedMomentsFrame

/-!
# `defect/projected.py`, `piece_moments`: the real factor, the sum of the errors, the table of constants

Page: `projected.md`, `piece_moments`, *Comparison of the constants* and *Why*, step 7.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd4a Common Real

namespace defect.projected

open Pieces Bound

namespace piece_moments

/-! ### The real factor at one node -/

/-- Lines 735-737. `x` is the width, `h` half the angle, `Σ` the divisor `2 √(ρ_h z_h)`. -/
lemma jac_step (M : ArithModel) {L0 t sn w half wu wv ρh zh : Float64Val} {t0 T' εt x ℓ' εw h ωu ωv hρ hz : ℝ}
    (Lf : L0.IsFin) (L1 : 10 ≤ L0.val) (L2 : L0.val ≤ 100) (ht : Ap t t0 T' εt) (sf : sn.IsFin) (s1 : |sn.val| ≤ 2)
    (hw : Ap w x ℓ' εw) (hf : half.IsFin) (hh : |half.val - h| ≤ u * h) (wuf : wu.IsFin) (hu : |wu.val - ωu| ≤ 2 * u * ωu)
    (wvf : wv.IsFin) (hv : |wv.val - ωv| ≤ 2 * u * ωv) (ρf : ρh.IsFin ∧ |ρh.val - hρ| ≤ u * hρ)
    (zf : zh.IsFin ∧ |zh.val - hz| ≤ u * hz) (ρs : 5 / 8 ≤ hρ ∧ hρ ≤ 10 ^ 5) (zs : 5 / 8 ≤ hz ∧ hz ≤ 10 ^ 5)
    (sT : Rel.Sz T' 30) (sℓ : Rel.Sz ℓ' 9) (sh : Rel.Sz h 14) (su : Rel.Sz ωu 10) (sv' : Rel.Sz ωv 10)
    (small : εt + εw ≤ 1 / 100) :
    Ap (jacobian M L0 t sn w half wu wv ρh zh) (L0.val * L0.val * t0 * (sn.val * x / 2 * h * ωv) * ωu / (2 * √(hρ * hz)))
      (L0.val * L0.val * T' * ((|sn.val| + 1 / 10 ^ 100) * ℓ' / 2 * h * ωv) * ωu / (2 * √(hρ * hz))) (εt + εw + 25 * u) := by
  have u0 := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have et0 := ht.ε0
  have ew0 := hw.ε0
  have lohi : ∀ {B : ℝ} {k : ℕ}, Rel.Sz B k → k ≤ 200 → 1 / 10 ^ 200 ≤ B ∧ B ≤ 10 ^ 200 := fun h hk => h.mid hk
  have S2 : Rel.Sz 2 1 := Rel.Sz.one_le (by norm_num) (by norm_num)
  have Ss : Rel.Sz (|sn.val| + 1 / 10 ^ 100) 100 := by
    refine Rel.Sz.of_bounds (by linarith [abs_nonneg sn.val]) ?_
    have a : (1 : ℝ) / 10 ^ 100 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    have b : (3 : ℝ) ≤ 10 ^ 100 := le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact le_trans (by linarith) b
  have SL : Rel.Sz (L0.val * L0.val) 4 := by
    refine Rel.Sz.one_le (by nlinarith) (by nlinarith)
  -- the divisor
  have a1 : Rel.Wi ρh hρ 1 0 := projected_defect.wi_near ρf.1 (by linarith) ρf.2
  have a2 : Rel.Wi zh hz 1 0 := projected_defect.wi_near zf.1 (by linarith) zf.2
  have Sr : Rel.Sz hρ 5 := Rel.Sz.of_bounds (le_trans (by norm_num) ρs.1) ρs.2
  have Sz' : Rel.Sz hz 5 := Rel.Sz.of_bounds (le_trans (by norm_num) zs.1) zs.2
  have a3 := Rel.Wi.mul M a1 a2 (Sr.mul Sz') (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a4, S4⟩ := projected_defect.wi_sqrt M a3 (Sr.mul Sz') (by norm_num) (by norm_num)
  have a5 := Rel.Wi.mul M (Rel.Wi.exact isFin_float64Two val_float64Two two_pos) a4 (S2.mul S4) (by norm_num) (by norm_num) (by norm_num)
  have pd : 5 / 8 * (5 / 8) ≤ hρ * hz := mul_le_mul ρs.1 zs.1 (by norm_num) (by linarith)
  have rl : 5 / 8 ≤ √(hρ * hz) := le_sqrt_of_sq_le (by linarith)
  have rh : √(hρ * hz) ≤ 10 ^ 5 := by
    refine (sqrt_le_left (by positivity)).2 ?_
    rw [sq]; exact mul_le_mul ρs.2 zs.2 (by linarith) (by positivity)
  set Q := 2 * √(hρ * hz) with hQ
  have SQ : Rel.Sz Q 6 := Rel.Sz.one_le (by linarith) (by linarith)
  have dQ : |(M.mul_rn float64Two (M.sqrt_rn (M.mul_rn ρh zh))).val - Q| ≤ 102 / 10 * u * Q := by
    have x0 := a5.val_pos
    obtain ⟨-, -, l, r⟩ := a5
    have F : Rel.Fac (0 + (1 + 1 + 1 + 1) + 1) (0 + 0) ≤ 1 + 101 / 10 * u := by
      change Rel.cu ^ 5 * Rel.phi ^ 0 ≤ _
      rw [pow_zero, mul_one]
      unfold Rel.cu u
      norm_num
    have r' := r.trans (mul_le_mul_of_nonneg_left F SQ.pos.le)
    have l' := l.trans (mul_le_mul_of_nonneg_left F x0.le)
    have uQ := mul_nonneg u0 SQ.pos.le
    have uuQ := mul_le_mul_of_nonneg_right us uQ
    have ur := mul_le_mul_of_nonneg_left r' u0
    refine abs_le.2 ⟨by linarith, by linarith⟩
  -- the products
  have b1 := Ap.mul M (Ap.exact sf (show |sn.val| ≤ |sn.val| + 1 / 10 ^ 100 by simp)) hw (by linarith)
    (lohi (Ss.mul sℓ) (by norm_num)).1 (lohi (Ss.mul sℓ) (by norm_num)).2
  have b2 := Ap.div M (S := 2) (k := 0) b1 isFin_float64Two two_pos (by rw [val_float64Two]; simp) le_rfl (by norm_num) (by linarith)
    (lohi ((Ss.mul sℓ).div S2) (by norm_num)).1 (lohi ((Ss.mul sℓ).div S2) (by norm_num)).2
  have h' : Ap half h h u := Ap.of_err hf (abs_of_pos sh.pos).le hh u0
  have wv' : Ap wv ωv ωv (2 * u) := Ap.of_err wvf (abs_of_pos sv'.pos).le hv (by linarith)
  have wu' : Ap wu ωu ωu (2 * u) := Ap.of_err wuf (abs_of_pos su.pos).le hu (by linarith)
  have S3 := ((Ss.mul sℓ).div S2).mul sh
  have b3 := Ap.mul M b2 h' (by linarith) (lohi S3 (by norm_num)).1 (lohi S3 (by norm_num)).2
  have S5 := S3.mul sv'
  have b4 := Ap.mul M b3 wv' (by linarith) (lohi S5 (by norm_num)).1 (lohi S5 (by norm_num)).2
  have L' : Ap L0 L0.val L0.val 0 := Ap.exact Lf (abs_of_pos (by linarith)).le
  have c1 := Ap.mul M L' L' (by norm_num) (lohi SL (by norm_num)).1 (lohi SL (by norm_num)).2
  have S6 := SL.mul sT
  have c2 := Ap.mul M c1 ht (by linarith) (lohi S6 (by norm_num)).1 (lohi S6 (by norm_num)).2
  have S7 := S6.mul S5
  have c3 := Ap.mul M c2 b4 (by linarith) (lohi S7 (by norm_num)).1 (lohi S7 (by norm_num)).2
  have S8 := S7.mul su
  have c4 := Ap.mul M c3 wu' (by linarith) (lohi S8 (by norm_num)).1 (lohi S8 (by norm_num)).2
  have S9 := S8.div SQ
  have c5 := Ap.div M c4 a5.fin SQ.pos dQ (by linarith) (by linarith) (by linarith) (lohi S9 (by norm_num)).1 (lohi S9 (by norm_num)).2
  exact c5.mono (by linarith)

/-! ### One node: how the errors come together -/

lemma node_combine {Ah s' s Y BY γ A ε E d : ℝ} {Gh G0 : ℂ}
    (hA : |Ah - s' * Y| ≤ (exp ε - 1) * ((|s'| + 1 / 10 ^ 100) * BY)) (hY : |Y| ≤ BY) (hs : |s' - s| ≤ 1131 / 100 * u)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (γ0 : 0 ≤ γ) (γ2 : γ ≤ 2) (sγ : s * γ ≤ 11852 / 10000) (A0 : 0 ≤ A) (ε0 : 0 ≤ ε)
    (ε1 : ε ≤ 2 / 1000) (E0 : 0 ≤ E) (E1 : E ≤ 1 / 10 ^ 6) (d0 : 0 ≤ d) (hG : ‖G0‖ ≤ γ * A)
    (hGh : ‖Gh - G0‖ ≤ γ * E * A + 240 * u * A + d) :
    ‖(Ah : ℂ) * Gh - ((s * Y : ℝ) : ℂ) * G0‖ ≤
        BY * (A * (118522 / 100000 * (1002 / 1000 * ε + E) + 263 * u) + 11 / 10 * d) ∧
      |Ah| * ‖Gh‖ ≤ BY * (12 / 10 * A + 2 * d) := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have B0 : 0 ≤ BY := (abs_nonneg _).trans hY
  obtain ⟨e, he⟩ : ∃ e, e = exp ε - 1 := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; linarith [add_one_le_exp ε]
  have e1 : e ≤ 1002 / 1000 * ε := by
    have h := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := ε) (by rw [abs_of_nonneg ε0]; linarith))).2
    have h2 := mul_le_mul_of_nonneg_right ε1 ε0
    rw [he]; linarith [sq ε]
  rw [← he] at hA
  -- the held sine with the small number
  obtain ⟨p, hp⟩ : ∃ p, p = |s'| + 1 / 10 ^ 100 := ⟨_, rfl⟩
  rw [← hp] at hA
  have tiny : (1 : ℝ) / 10 ^ 100 ≤ 1 / 100 * u := by unfold u; norm_num
  have sp : |s'| ≤ p := by rw [hp]; linarith [show (0 : ℝ) ≤ 1 / 10 ^ 100 by positivity]
  have p0 : 0 ≤ p := (abs_nonneg _).trans sp
  have p1 : p ≤ s + 1132 / 100 * u := by
    have := abs_sub_abs_le_abs_sub s' s
    rw [abs_of_nonneg s0] at this
    rw [hp]; linarith
  have p2 : p ≤ 1001 / 1000 := by linarith
  have pγ : p * γ ≤ 11852 / 10000 + 2264 / 100 * u := by
    have a := mul_le_mul_of_nonneg_right p1 γ0
    have b := mul_le_mul_of_nonneg_left γ2 (show 0 ≤ 1132 / 100 * u by linarith)
    linarith
  have pγ' : p * γ ≤ 118521 / 100000 := by linarith
  have uA := mul_nonneg hu A0
  have uA' := mul_le_mul_of_nonneg_right us A0
  have EA := mul_nonneg E0 A0
  have EA' := mul_le_mul_of_nonneg_right E1 A0
  -- `p` times the size and the error of `Gh`
  have g1 : p * ‖Gh - G0‖ ≤ 118521 / 100000 * (E * A) + 2403 / 10 * (u * A) + 1001 / 1000 * d := by
    have a := mul_le_mul_of_nonneg_left hGh p0
    have b := mul_le_mul_of_nonneg_right pγ' EA
    have c := mul_le_mul_of_nonneg_right p2 uA
    have f := mul_le_mul_of_nonneg_right p2 d0
    linarith
  have g2 : p * ‖Gh‖ ≤ 118522 / 100000 * A + 1001 / 1000 * d := by
    have a := norm_sub_norm_le Gh G0
    have b := mul_le_mul_of_nonneg_left (show ‖Gh‖ ≤ γ * A + ‖Gh - G0‖ by linarith) p0
    have c := mul_le_mul_of_nonneg_right pγ A0
    linarith
  have pG0 : 0 ≤ p * ‖Gh‖ := mul_nonneg p0 (norm_nonneg _)
  constructor
  · have id : (Ah : ℂ) * Gh - ((s * Y : ℝ) : ℂ) * G0 = ((Ah - s' * Y : ℝ) : ℂ) * Gh + ((s' * Y : ℝ) : ℂ) * (Gh - G0) +
        (((s' - s) * Y : ℝ) : ℂ) * G0 := by push_cast; ring
    rw [id]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs,
      norm_eq_abs, abs_mul s' Y, abs_mul (s' - s) Y]
    have t1 : |Ah - s' * Y| * ‖Gh‖ ≤ BY * (e * (118522 / 100000 * A + 1001 / 1000 * d)) := by
      have a := mul_le_mul_of_nonneg_right hA (norm_nonneg Gh)
      have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g2 e0) B0
      linarith
    have t2 : |s'| * |Y| * ‖Gh - G0‖ ≤ BY * (118521 / 100000 * (E * A) + 2403 / 10 * (u * A) + 1001 / 1000 * d) := by
      have a := mul_le_mul_of_nonneg_right (mul_le_mul sp hY (abs_nonneg _) p0) (norm_nonneg (Gh - G0))
      have b := mul_le_mul_of_nonneg_left g1 B0
      linarith
    have t3 : |s' - s| * |Y| * ‖G0‖ ≤ BY * (2262 / 100 * (u * A)) := by
      have a := mul_le_mul (mul_le_mul hs hY (abs_nonneg _) (by linarith)) (hG.trans (mul_le_mul_of_nonneg_right γ2 A0))
        (norm_nonneg _) (mul_nonneg (by linarith) B0)
      linarith
    have e2 := mul_le_mul_of_nonneg_right e1 A0
    have e3 := mul_le_mul_of_nonneg_right (e1.trans (show 1002 / 1000 * ε ≤ 1 / 100 by linarith)) d0
    have k : e * (118522 / 100000 * A + 1001 / 1000 * d) + (118521 / 100000 * (E * A) + 2403 / 10 * (u * A) + 1001 / 1000 * d) +
        2262 / 100 * (u * A) ≤ A * (118522 / 100000 * (1002 / 1000 * ε + E) + 263 * u) + 11 / 10 * d := by linarith
    have := mul_le_mul_of_nonneg_left k B0
    linarith
  · have a : |Ah| ≤ (1 + e) * (p * BY) := by
      have h1 := abs_sub_abs_le_abs_sub Ah (s' * Y)
      have h2 := mul_le_mul sp hY (abs_nonneg _) p0
      rw [abs_mul] at h1
      linarith
    have b := mul_le_mul_of_nonneg_right a (norm_nonneg Gh)
    have c : (1 + e) * (p * ‖Gh‖) ≤ 12 / 10 * A + 2 * d := by
      have h1 := mul_le_mul_of_nonneg_right (show 1 + e ≤ 101 / 100 by linarith) pG0
      linarith
    have := mul_le_mul_of_nonneg_left c B0
    linarith

/-! ### One node -/

/-- A stored node `x` and weight `w` of a Gauss rule, for the exact `ξ` and `ω` (contract of `gauss_on_card`). -/
structure Stored (x w : Float64Val) (ξ ω : ℝ) : Prop where
  xf : x.IsFin
  wf : w.IsFin
  ξ1 : |ξ| ≤ 1
  x1 : |x.val| ≤ 1
  hx : |x.val - ξ| ≤ 2 * u
  hw : |w.val - ω| ≤ 2 * u * ω
  low : 1 / 10 ^ 10 ≤ ω
  high : ω ≤ 2

/-- Error of a stored `P_D` with an argument that errs by `e`. -/
noncomputable def legE (D : ℕ) (e : ℝ) : ℝ := 57 / 10 * ((D : ℝ) * (D - 1)) * u + 10067 / 10000 * ((D : ℝ) * (D + 1) / 2) * e

lemma amul {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma phase_near {a b : ℝ} : ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ ≤ |a - b| := by
  have f : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b) =
      Complex.exp (Complex.I * b) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [f, norm_mul, mul_comm Complex.I (b : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

lemma cis_one (a : ℝ) : ‖Complex.exp (Complex.I * a)‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The five numbers of the table, against what the steps need. The names stand for the products of the page. -/
structure Needs (Dt Dx q K : ℕ) (T1 μ ν Lf Th Xh X Wβ κ : ℝ) : Prop where
  Dt1 : (1 : ℝ) ≤ Dt
  Dx1 : (1 : ℝ) ≤ Dx
  q1 : (1 : ℝ) ≤ q
  t : (Dt * (Dt + 1)) * (64 * (T1 * μ * u / Th) + 64 / 10 * (u / Th)) ≤ κ
  x : (Dx : ℝ) * Dx * (16 * (u / Xh)) ≤ κ
  p : q * (q + 1) * (66 * (T1 * u * X)) ≤ κ
  ph : 64 * (Wβ * u * (T1 * ν)) + 64 * (Wβ * u * Lf) ≤ κ
  sum : (Dt * (Dt + 1)) * (64 * (T1 * μ * u / Th) + 64 / 10 * (u / Th)) + (Dx : ℝ) * Dx * (16 * (u / Xh)) +
    q * (q + 1) * (66 * (T1 * u * X)) + (64 * (Wβ * u * (T1 * ν)) + 64 * (Wβ * u * Lf)) +
    (4 * (K : ℝ) + 16 * ((Dt : ℝ) * Dt + Dx * Dx) + 1600) * u ≤ κ

lemma needs {Dt Dx q W Nu Nv : ℕ} {T1 μ ν Lf Th Xh X β κ : ℝ} (L : Lines Dt Dx q W Nu Nv T1 μ ν Lf Th Xh X β κ)
    (h1 : 1 ≤ Dt) (h2 : 1 ≤ Dx) (h3 : 1 ≤ q) (T : 1 ≤ T1) (Th0 : 0 < Th) (Lf0 : 0 ≤ Lf) (β0 : 0 ≤ β) :
    Needs Dt Dx q (Nv * Nu) T1 μ ν Lf Th Xh X (W * β) κ := by
  have hu := u_nonneg
  have a1 : (1 : ℝ) ≤ Dt := by exact_mod_cast h1
  have a2 : (1 : ℝ) ≤ Dx := by exact_mod_cast h2
  have a3 : (1 : ℝ) ≤ q := by exact_mod_cast h3
  have w0 : 0 ≤ (W : ℝ) * β := mul_nonneg (Nat.cast_nonneg _) β0
  have t : (Dt * (Dt + 1)) * (64 * (T1 * μ * u / Th) + 64 / 10 * (u / Th)) ≤
      T1 * (Dt * (Dt + 1)) * (64 * u) * (μ + 1 / 10) / Th := by
    have e : T1 * (Dt * (Dt + 1)) * (64 * u) * (μ + 1 / 10) / Th - (Dt * (Dt + 1)) * (64 * (T1 * μ * u / Th) + 64 / 10 * (u / Th)) =
        (T1 - 1) * ((Dt * (Dt + 1)) * (64 / 10) * (u / Th)) := by field_simp; ring
    have : 0 ≤ (T1 - 1) * (((Dt : ℝ) * (Dt + 1)) * (64 / 10) * (u / Th)) := mul_nonneg (by linarith) (by positivity)
    linarith
  have p : 64 * (W * β * u * (T1 * ν)) + 64 * (W * β * u * Lf) ≤ T1 * W * β * (64 * u) * (ν + 1 + Lf) := by
    have e : T1 * W * β * (64 * u) * (ν + 1 + Lf) - (64 * (W * β * u * (T1 * ν)) + 64 * (W * β * u * Lf)) =
        64 * (T1 * (W * β * u) + (T1 - 1) * (W * β * u * Lf)) := by ring
    have : 0 ≤ 64 * (T1 * (W * β * u) + (T1 - 1) * (W * β * u * Lf)) := by
      have := mul_nonneg w0 hu
      have := mul_nonneg (by linarith : 0 ≤ T1 - 1) (mul_nonneg this Lf0)
      have := mul_nonneg (by linarith : 0 ≤ T1) (mul_nonneg w0 hu)
      linarith
    linarith
  have x' : (Dx : ℝ) * Dx * (16 * (u / Xh)) = (Dx : ℝ) * Dx * (16 * u) / Xh := by ring
  have p' : q * (q + 1) * (66 * (T1 * u * X)) = T1 * (q * (q + 1)) * (66 * u) * X := by ring
  exact ⟨a1, a2, a3, t.trans L.t, x'.le.trans L.x, p'.le.trans L.p, p.trans L.ph, by linarith [L.sum]⟩

set_option maxHeartbeats 1000000 in
/-- The error numbers of one node, from the table. `F ℓ` stands for `T₁ u far / ℓ`. -/
lemma table {Dt Dx q K : ℕ} {T1 μ ν Lf Th Xh X Wβ κ Fl T' eφ : ℝ} (N : Needs Dt Dx q K T1 μ ν Lf Th Xh X Wβ κ)
    (κ1 : κ ≤ 4001 / 10 ^ 11) (T0 : 1 ≤ T1) (μ0 : 0 ≤ μ) (ν0 : 0 ≤ ν) (Lf0 : 0 ≤ Lf) (Th0 : 0 < Th) (Xh0 : 0 < Xh) (X0 : 0 ≤ X)
    (W0 : 0 ≤ Wβ) (q10 : (q : ℝ) ≤ 10) (hT : 199 / 100 * Th ≤ T') (Fl0 : 0 ≤ Fl) (Fl1 : Fl ≤ 2781 / 10 ^ 8)
    (hφ : eφ ≤ 256 / 10 * (Wβ * u * (T1 * ν)) + 1707 / 100 * (Wβ * u * Lf) + 17 * u) (φ0 : 0 ≤ eφ) :
    let ε := (2522 / 100 * T1 * μ + 201 / 100) * u / T' + 5042 / 100 / (1 + 51 / 10 ^ 5) * Fl +
      2 * legE q (278 / 10 * (T1 * u * X)) + 34 * u
    let E := 100001 / 100000 * (legE Dt ((2523 / 100 * T1 * μ + 457 / 100) * u / Th) + legE Dx (1387 / 100 * u / Xh) +
      103 / 100 * (((Dt + 1 : ℕ) : ℝ) + ((Dx + 1 : ℕ) : ℝ)) * u + eφ)
    (0 ≤ (2522 / 100 * T1 * μ + 201 / 100) * u / T' ∧ (2522 / 100 * T1 * μ + 201 / 100) * u / T' ≤ 1 / 10 ^ 6) ∧
    (0 ≤ legE q (278 / 10 * (T1 * u * X)) ∧ legE q (278 / 10 * (T1 * u * X)) ≤ 1 / 10 ^ 6) ∧
    (0 ≤ legE Dt ((2523 / 100 * T1 * μ + 457 / 100) * u / Th) ∧ legE Dt ((2523 / 100 * T1 * μ + 457 / 100) * u / Th) ≤ 1 / 10 ^ 5) ∧
    (0 ≤ legE Dx (1387 / 100 * u / Xh) ∧ legE Dx (1387 / 100 * u / Xh) ≤ 1 / 10 ^ 5) ∧
    ε ≤ 2 / 1000 ∧ 0 ≤ E ∧ E ≤ 1 / 10 ^ 6 ∧
    118522 / 100000 * (1002 / 1000 * ε + E) + 263 * u + 1212 / 1000 * (K * u) ≤ 12455 / 10000 * κ + 6033 / 100 * Fl := by
  intro ε E
  have hu := u_nonneg
  have us : u ≤ 1112 / 10 ^ 19 := u_hi
  obtain ⟨a1, a2, a3, t, x, p, ph, sum⟩ := N
  have T'0 : 0 < T' := by linarith
  have Tμ : 0 ≤ T1 * μ := mul_nonneg (by linarith) μ0
  -- the products
  obtain ⟨DD, hDD⟩ : ∃ y : ℝ, y = Dt * (Dt + 1) := ⟨_, rfl⟩
  have DD2 : 2 ≤ DD := by rw [hDD]; nlinarith
  obtain ⟨α, hα⟩ : ∃ y, y = DD * (T1 * μ * u / Th) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ y, y = DD * (u / Th) := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ y, y = (Dx : ℝ) * Dx * (u / Xh) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ y, y = (q : ℝ) * (q + 1) * (T1 * u * X) := ⟨_, rfl⟩
  have α0 : 0 ≤ α := by rw [hα]; positivity
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  have χ0 : 0 ≤ χ := by rw [hχ]; positivity
  have ψ0 : 0 ≤ ψ := by rw [hψ]; exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by linarith) hu) X0)
  have ω1 : 0 ≤ Wβ * u * (T1 * ν) := mul_nonneg (mul_nonneg W0 hu) (mul_nonneg (by linarith) ν0)
  have ω2 : 0 ≤ Wβ * u * Lf := mul_nonneg (mul_nonneg W0 hu) Lf0
  rw [← hDD] at t sum
  have t' : 64 * α + 64 / 10 * β ≤ κ := by rw [hα, hβ]; linarith
  have x' : 16 * χ ≤ κ := by rw [hχ]; linarith
  have p' : 66 * ψ ≤ κ := by rw [hψ]; linarith
  have sum' : 64 * α + 64 / 10 * β + 16 * χ + 66 * ψ + (64 * (Wβ * u * (T1 * ν)) + 64 * (Wβ * u * Lf)) +
      (4 * (K : ℝ) + 16 * ((Dt : ℝ) * Dt + Dx * Dx) + 1600) * u ≤ κ := by rw [hα, hβ, hχ, hψ]; linarith
  have dt0 : 0 ≤ (Dt : ℝ) * Dt * u := by positivity
  have dx0 : 0 ≤ (Dx : ℝ) * Dx * u := by positivity
  have k0 : 0 ≤ (K : ℝ) * u := by positivity
  -- what each step gives
  have e1 : (2522 / 100 * T1 * μ + 201 / 100) * u / T' ≤ 634 / 100 * α + 51 / 100 * β := by
    have h0 : 0 ≤ (2522 / 100 * (T1 * μ) + 201 / 100) * u := by positivity
    have h1 : (2522 / 100 * T1 * μ + 201 / 100) * u / T' ≤ (2522 / 100 * (T1 * μ) + 201 / 100) * u / (199 / 100 * Th) := by
      rw [show 2522 / 100 * T1 * μ = 2522 / 100 * (T1 * μ) by ring]
      exact div_le_div_of_nonneg_left h0 (by positivity) hT
    have h2 : (2522 / 100 * (T1 * μ) + 201 / 100) * u / (199 / 100 * Th) =
        2522 / 199 * (T1 * μ * u / Th) + 201 / 199 * (u / Th) := by field_simp
    have h3 := mul_le_mul_of_nonneg_right DD2 (show 0 ≤ T1 * μ * u / Th by positivity)
    have h4 := mul_le_mul_of_nonneg_right DD2 (show 0 ≤ u / Th by positivity)
    rw [← hα] at h3
    rw [← hβ] at h4
    rw [h2] at h1
    linarith
  have e10 : 0 ≤ (2522 / 100 * T1 * μ + 201 / 100) * u / T' := by
    rw [show 2522 / 100 * T1 * μ = 2522 / 100 * (T1 * μ) by ring]; positivity
  have e2 : legE Dt ((2523 / 100 * T1 * μ + 457 / 100) * u / Th) =
      57 / 10 * ((Dt : ℝ) * (Dt - 1)) * u + 10067 / 20000 * (2523 / 100 * α + 457 / 100 * β) := by
    rw [hα, hβ, hDD]; unfold legE; ring
  have e3 : legE Dx (1387 / 100 * u / Xh) ≤ 57 / 10 * ((Dx : ℝ) * Dx * u) + 1397 / 100 * χ := by
    have h1 : (Dx : ℝ) * (Dx + 1) / 2 ≤ Dx * Dx := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ u / Xh by positivity)
    have h3 := mul_nonneg (show (0 : ℝ) ≤ Dx by linarith) hu
    rw [← hχ] at h2
    have e : legE Dx (1387 / 100 * u / Xh) = 57 / 10 * ((Dx : ℝ) * Dx * u) - 57 / 10 * (Dx * u) +
        10067 / 10000 * (1387 / 100) * ((Dx : ℝ) * (Dx + 1) / 2 * (u / Xh)) := by unfold legE; ring
    rw [e]
    linarith
  have e30 : 0 ≤ legE Dx (1387 / 100 * u / Xh) := by
    unfold legE
    have : 0 ≤ (Dx : ℝ) * (Dx - 1) := mul_nonneg (by linarith) (by linarith)
    positivity
  have e4 : legE q (278 / 10 * (T1 * u * X)) ≤ 513 * u + 14 * ψ := by
    have h1 : (q : ℝ) * (q - 1) ≤ 90 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hu
    have e : legE q (278 / 10 * (T1 * u * X)) = 57 / 10 * ((q : ℝ) * (q - 1) * u) + 10067 / 20000 * (278 / 10) * ψ := by
      rw [hψ]; unfold legE; ring
    rw [e]; linarith
  have e40 : 0 ≤ legE q (278 / 10 * (T1 * u * X)) := by
    have e : legE q (278 / 10 * (T1 * u * X)) = 57 / 10 * ((q : ℝ) * (q - 1) * u) + 10067 / 20000 * (278 / 10) * ψ := by
      rw [hψ]; unfold legE; ring
    have : 0 ≤ (q : ℝ) * (q - 1) * u := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hu
    rw [e]; linarith
  have d1 : 0 ≤ (Dt : ℝ) * (Dt - 1) * u := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hu
  have d2 : (Dt : ℝ) * u ≤ Dt * Dt * u := mul_le_mul_of_nonneg_right (by nlinarith) hu
  have d3 : (Dx : ℝ) * u ≤ Dx * Dx * u := mul_le_mul_of_nonneg_right (by nlinarith) hu
  have d4 : 0 ≤ (Dt : ℝ) * u := by positivity
  have d5 : 0 ≤ (Dx : ℝ) * u := by positivity
  have fl : 5042 / 100 / (1 + 51 / 10 ^ 5) * Fl ≤ 503944 / 10000 * Fl := mul_le_mul_of_nonneg_right (by norm_num) Fl0
  have fl0 : 0 ≤ 5042 / 100 / (1 + 51 / 10 ^ 5) * Fl := by positivity
  have hE : E = 100001 / 100000 * (57 / 10 * ((Dt : ℝ) * (Dt - 1)) * u + 10067 / 20000 * (2523 / 100 * α + 457 / 100 * β) +
      legE Dx (1387 / 100 * u / Xh) + 103 / 100 * ((Dt : ℝ) + 1 + (Dx + 1)) * u + eφ) := by
    simp only [E]; rw [e2]; push_cast; ring
  refine ⟨⟨e10, by linarith⟩, ⟨e40, by linarith⟩, ⟨by rw [e2]; linarith, by rw [e2]; linarith⟩, ⟨e30, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · simp only [ε]; linarith
  · rw [hE]; linarith
  · rw [hE]; linarith
  · rw [hE]; simp only [ε]; linarith

end piece_moments

end defect.projected
