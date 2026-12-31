import Audit.defect.ProjectedMomentsOne
import Audit.defect.ProjectedDefectContract

/-!
# `defect/projected.py`, `piece_moments`: the contract

Page: `projected.md`, `piece_moments`. `defect.projected.piece_moments` (`ProjectedMomentsFrame.lean`) is lines 685-744 for
one piece and one label: the stored moments `m̂` for all components and all `(a, b)`. `piece_moments.contract`: if `m̂` is
finite, it is near the exact product Gauss rule for the exact integrand,
`‖m̂ - m*‖ ≤ B (0.64 κ + 31 u T₁ far/ℓ) + 1e-290 max(1, S)`, and `‖m̂‖ ≤ 0.62 B + 1e-290 max(1, S)`.
These are the fields `sum` and `size` of `projected_defect.PieceGood`.

`κ` is `rpbKappa` and `T₁` is `rpbTilt`, the exact numbers of the contract of `rounding_per_bound`.
All roundings, the losses near 0 and the values that are not finite are in it (steps 1 to 8 and 10 of *Why*).

By hand (hypotheses `Geometry`, `Lengths`): what the exact points of the rule satisfy, by the contract of `ring_pieces` and
the limits (L) (page, *Why*, step 4 *Outside*, step 6 *t above t_max* and *2e/ℓ is small*). Not here: the order of the
arrays (step 9) and the additions into `m` and `em` (lines 745-748; they are in `projected_defect`).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd4a Common Real

namespace defect.projected

open Pieces Bound

namespace piece_moments

/-- The exact product Gauss rule `m*` for the exact integrand. -/
noncomputable def ruleX {Dt Dx q Nu Nv : ℕ} (I : Input Dt Dx q) (G : Frame) (ξ ωu : Fin Nu → ℝ) (η ωv : Fin Nv → ℝ) (a b : ℕ)
    (i : Fin 3) : ℂ :=
  ∑ k : Fin Nv × Fin Nu, nodeX I G a b i (ξ k.2) (ωu k.2) (η k.1) (ωv k.1)

lemma eta_tiny : etaMin ≤ 1 / 10 ^ 312 := by
  unfold etaMin
  rw [zpow_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [show (1074 : ℤ) = ((1074 : ℕ) : ℤ) from rfl, zpow_natCast]
  exact (pow_le_pow_right₀ (by norm_num) (by norm_num : 312 ≤ 3 * 104)).trans
    ((ten_two 104).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))

/-- *Step 8*: the matrix product over the nodes. `Y k` bounds the real factor, `V` is their sum. -/
lemma sum_nodes {ι : Type} [Fintype ι] {K : ℕ} (hK : K ≤ 40000) {A : ι → Float64Val} {x : ι → CF} {z : CF} {Y : ι → ℝ} {X : ι → ℂ}
    {V AS c d : ℝ} (AS0 : 0 ≤ AS) (d0 : 0 ≤ d)
    (hz : ‖cv z - ∑ j, ((A j).val : ℂ) * cv (x j)‖ ≤
      ((K : ℝ) * u / (1 - (K : ℝ) * u)) * ∑ j, |(A j).val| * ‖cv (x j)‖ + 4 * (K : ℝ) * etaMin)
    (h1 : ∀ j, ‖((A j).val : ℂ) * cv (x j) - X j‖ ≤ Y j * (AS * (c - 1212 / 1000 * ((K : ℝ) * u)) + 11 / 10 * d))
    (h2 : ∀ j, |(A j).val| * ‖cv (x j)‖ ≤ Y j * (12 / 10 * AS + 2 * d)) (hV : ∑ j, Y j = V) (V0 : 0 ≤ V) :
    ‖cv z - ∑ j, X j‖ ≤ V * (AS * c) + 12 / 10 * (V * d) + 160000 * etaMin ∧
      ‖cv z‖ ≤ 12001 / 10000 * (V * AS) + 3 * (V * d) + 160000 * etaMin := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have η0 := etaMin_nonneg
  obtain ⟨g0, g1⟩ := gamma_small (K := K) (by omega)
  have Kr : (K : ℝ) ≤ 40000 := by exact_mod_cast hK
  have K0 : 0 ≤ (K : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
  have K1 : (K : ℝ) * u ≤ 1 / 10 ^ 10 := by
    have := mul_le_mul Kr us hu (by norm_num); linarith
  set γ := (K : ℝ) * u / (1 - (K : ℝ) * u)
  have s1 : ∑ j, |(A j).val| * ‖cv (x j)‖ ≤ V * (12 / 10 * AS + 2 * d) := by
    rw [← hV, Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => h2 j
  have s2 : ‖∑ j, ((A j).val : ℂ) * cv (x j) - ∑ j, X j‖ ≤ V * (AS * (c - 1212 / 1000 * ((K : ℝ) * u)) + 11 / 10 * d) := by
    rw [← Finset.sum_sub_distrib, ← hV, Finset.sum_mul]; exact norm_sum_le_of_le _ fun j _ => h1 j
  have s3 : ‖∑ j, ((A j).val : ℂ) * cv (x j)‖ ≤ V * (12 / 10 * AS + 2 * d) := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_) s1)
    rw [norm_mul, Complex.norm_real, norm_eq_abs]
  have VA := mul_nonneg V0 AS0
  have Vd := mul_nonneg V0 d0
  have B0 : 0 ≤ V * (12 / 10 * AS + 2 * d) := mul_nonneg V0 (by linarith)
  have t1 : γ * ∑ j, |(A j).val| * ‖cv (x j)‖ ≤ 101 / 100 * ((K : ℝ) * u) * (V * (12 / 10 * AS + 2 * d)) :=
    (mul_le_mul_of_nonneg_left s1 g0).trans (mul_le_mul_of_nonneg_right g1 B0)
  have t2 := mul_le_mul_of_nonneg_right K1 Vd
  have t3 := mul_le_mul_of_nonneg_right K1 VA
  have t4 := mul_le_mul_of_nonneg_right Kr η0
  have t5 : 101 / 100 * ((K : ℝ) * u) * (V * (12 / 10 * AS + 2 * d)) =
      1212 / 1000 * ((K : ℝ) * u * (V * AS)) + 202 / 100 * ((K : ℝ) * u * (V * d)) := by ring
  rw [t5] at t1
  constructor
  · have t := norm_sub_le_norm_sub_add_norm_sub (cv z) (∑ j, ((A j).val : ℂ) * cv (x j)) (∑ j, X j)
    have e : V * (AS * (c - 1212 / 1000 * ((K : ℝ) * u)) + 11 / 10 * d) =
        V * (AS * c) - 1212 / 1000 * ((K : ℝ) * u * (V * AS)) + 11 / 10 * (V * d) := by ring
    rw [e] at s2
    linarith
  · have t := norm_sub_norm_le (cv z) (∑ j, ((A j).val : ℂ) * cv (x j))
    linarith

/-- The sum of the bounds of the real factor: `∑ ωu = ∑ ωv = 2`. -/
lemma sum_BY {Dt Dx q Nu Nv : ℕ} {I : Input Dt Dx q} {G : Frame} {T ℓ : ℝ} (a b : ℕ) {ωu : Fin Nu → ℝ} {ωv : Fin Nv → ℝ}
    (hu : ∑ j, ωu j = 2) (hv : ∑ j, ωv j = 2) :
    ∑ k : Fin Nv × Fin Nu, BY I G T ℓ a b (ωu k.2) (ωv k.1) =
      √(2 * a + 1) * √(2 * b + 1) * ((10067 / 10000) ^ 2 * (1 + 2 / 10 ^ 5) * (1 + 51 / 10 ^ 5)) *
        (I.L0.val * I.L0.val * T * ℓ * (I.θ1.val - I.θ0.val) / √((G.ρ1 - G.ρ0) * (G.z1 - G.z0))) := by
  have e : ∀ k : Fin Nv × Fin Nu, BY I G T ℓ a b (ωu k.2) (ωv k.1) = (√(2 * a + 1) * √(2 * b + 1) *
      ((10067 / 10000) ^ 2 * (1 + 2 / 10 ^ 5) * (1 + 51 / 10 ^ 5)) *
        (I.L0.val * I.L0.val * T * ℓ * (I.θ1.val - I.θ0.val) / √((G.ρ1 - G.ρ0) * (G.z1 - G.z0))) / 4) * (ωv k.1 * ωu k.2) := by
    intro k; unfold BY; ring
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum, Fintype.sum_prod_type]
  simp only
  rw [← Finset.sum_mul_sum, hu, hv]
  ring

/-- What is lost near 0. -/
lemma small_part {Y S : ℝ} (Y0 : 0 ≤ Y) (Y2 : Y ≤ 10 ^ 12) :
    3 * (Y * (50000 * etaMin)) + 160000 * etaMin ≤ 1 / 10 ^ 290 * max 1 S := by
  have η0 := etaMin_nonneg
  have h1 := mul_le_mul_of_nonneg_right Y2 η0
  have h2 := eta_tiny
  have h3 : (1 : ℝ) / 10 ^ 312 = 1 / 10 ^ 22 * (1 / 10 ^ 290) := by rw [one_div_mul_one_div, ← pow_add]
  have h4 : 0 ≤ (1 : ℝ) / 10 ^ 290 := by positivity
  have h5 := mul_le_mul_of_nonneg_left (le_max_left 1 S) h4
  rw [h3] at h2
  generalize (1 : ℝ) / 10 ^ 290 = y at h2 h4 h5 ⊢
  linarith only [h1, h2, h4, h5, η0]

lemma size_part {Y S NZ : ℝ} (S0 : 0 ≤ S) (NZ0 : 0 ≤ NZ)
    (Y1 : Y ≤ (10067 / 10000) ^ 2 * (1 + 2 / 10 ^ 5) * (1 + 51 / 10 ^ 5) * NZ) :
    Y * ((10067 / 10000) ^ 2 * S) ≤ 1027616 / 1000000 * (NZ * S) := by
  have h1 := mul_le_mul_of_nonneg_right Y1 (show 0 ≤ (10067 / 10000 : ℝ) ^ 2 * S by positivity)
  have h2 := mul_nonneg NZ0 S0
  linarith only [h1, h2]

/-- The last comparison: `1.027616 · 1.2455 ≤ 1.28`, `1.027616 · 60.33 ≤ 62`, `1.2001 · 1.027616 ≤ 1.24`. -/
lemma final_part {Y AS NS κ f d e S t : ℝ} (NS0 : 0 ≤ NS * S) (κ0 : 0 ≤ κ) (f0 : 0 ≤ f)
    (YS : Y * AS ≤ 1027616 / 1000000 * (NS * S)) (Yd : 0 ≤ Y * d) (h : 3 * (Y * d) + e ≤ t) :
    Y * (AS * (12455 / 10000 * κ + 6033 / 100 * f)) + 12 / 10 * (Y * d) + e ≤
        2 * NS * S * (64 / 100 * κ + 31 * f) + t ∧
      12001 / 10000 * (Y * AS) + 3 * (Y * d) + e ≤ 62 / 100 * (2 * NS * S) + t := by
  have h1 := mul_le_mul_of_nonneg_right YS (show 0 ≤ 12455 / 10000 * κ + 6033 / 100 * f by linarith)
  have h2 := mul_nonneg NS0 κ0
  have h3 := mul_nonneg NS0 f0
  constructor
  · linarith only [h1, h2, h3, h, Yd]
  · linarith only [YS, NS0, h]

lemma root_pair {q : ℕ} (a b : Fin (q + 1)) : √(2 * (a.val : ℝ) + 1) * √(2 * (b.val : ℝ) + 1) ≤ ((2 * q + 1 : ℕ) : ℝ) := by
  have h : ∀ k : Fin (q + 1), √(2 * (k.val : ℝ) + 1) ≤ √(((2 * q + 1 : ℕ) : ℝ)) := by
    intro k
    refine sqrt_le_sqrt ?_
    have : 2 * k.val + 1 ≤ 2 * q + 1 := by omega
    exact_mod_cast this
  exact (mul_le_mul (h a) (h b) (sqrt_nonneg _) (sqrt_nonneg _)).trans (mul_self_sqrt (Nat.cast_nonneg _)).le

/-! ### A result exists -/

private lemma any_none {P : CF → Prop} : ∃ r, r ∈ (Prog.any fun r => CFin r → P r) :=
  ⟨(.posInf, .posInf), fun h => absurd h.1 (by simp [Float64Val.IsFin])⟩

lemma exists_cis (φ : Float64Val) : ∃ r, r ∈ cis φ := by
  obtain ⟨M⟩ := arith_exists
  set z := Complex.exp (Complex.I * φ.val) with hz
  have n1 : ‖z‖ = 1 := cis_one _
  have a := (Complex.abs_re_le_norm z).trans n1.le
  have b := (Complex.abs_im_le_norm z).trans n1.le
  have big : (1 : ℝ) ≤ 10 ^ 300 := one_le_pow₀ (by norm_num)
  obtain ⟨f1, v1⟩ := litv M (a.trans big)
  obtain ⟨f2, v2⟩ := litv M (b.trans big)
  refine ⟨(lit M z.re, lit M z.im), fun _ => ⟨⟨f1, f2⟩, ?_⟩⟩
  have e1 := rn_near M z.re
  have e2 := rn_near M z.im
  have hu := u_nonneg
  have h1 := mul_le_mul_of_nonneg_left a hu
  have h2 := mul_le_mul_of_nonneg_left b hu
  have h3 : etaMin ≤ u := eta_small.trans (by unfold u; norm_num)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have r1 : (cv (lit M z.re, lit M z.im) - z).re = M.rn z.re - z.re := by rw [← v1]; rfl
  have r2 : (cv (lit M z.re, lit M z.im) - z).im = M.rn z.im - z.im := by rw [← v2]; rfl
  rw [r1, r2]
  linarith

/-- The program of the definition always has a result. -/
theorem exists_result (M : ArithModel) {Dt Dx q Nu Nv : ℕ} (I : Input Dt Dx q) (xu wu : Fin Nu → Float64Val)
    (xv wv : Fin Nv → Float64Val) : ∃ m, m ∈ defect.projected.piece_moments M I xu wu xv wv := by
  have hu := u_nonneg
  have η0 := etaMin_nonneg
  have fits : ∀ {m n : ℕ} (Pt : Fin m → Float64Val) (Px : Fin n → Float64Val) (C : Fin m → Fin n → CF), ∃ r, r ∈ fit Pt Px C :=
    fun _ _ _ => Prog.exists_bind (Prog.exists_each fun _ => any_none) fun _ _ => any_none
  have ph : ∀ r rc β w : Float64Val, ∃ x, x ∈ phase_angle M r rc β w := fun _ _ _ _ =>
    Prog.exists_bind (exists_torch_div_number M _ _) fun _ _ =>
      Prog.exists_bind (Lib.exists_approx (by linarith) le_rfl) fun _ _ => Lib.exists_approx (by linarith) (by linarith)
  have comp : ∀ (s c : Float64Val) (a : Fin 3 → CF) (i : Fin 3), ∃ r, r ∈ component M s c a i := by
    intro s c a i
    fin_cases i
    · exact Prog.exists_bind any_none fun _ _ => any_none
    · exact any_none
    · exact Prog.exists_bind any_none fun _ _ => Prog.exists_bind any_none fun _ _ => Prog.exists_pure _
  refine Prog.exists_bind (Prog.exists_each fun k => ?_) fun _ _ =>
    Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ => any_none
  exact Prog.exists_bind (Lib.exists_approx (by linarith) le_rfl) fun _ _ =>
    Prog.exists_bind (Lib.exists_approx (by linarith) le_rfl) fun _ _ =>
    Prog.exists_bind (legendre.exists_result M _ _) fun _ _ =>
    Prog.exists_bind (legendre.exists_result M _ _) fun _ _ =>
    Prog.exists_bind (Prog.exists_each fun _ => fits _ _ _) fun _ _ =>
    Prog.exists_bind (ph _ _ _ _) fun _ _ =>
    Prog.exists_bind (exists_cis _) fun _ _ =>
    Prog.exists_bind (Prog.exists_each fun _ => comp _ _ _ _) fun _ _ =>
    Prog.exists_bind (Prog.exists_each fun _ => any_none) fun _ _ =>
    Prog.exists_bind (legendre.exists_result M _ _) fun _ _ =>
    Prog.exists_bind (legendre.exists_result M _ _) fun _ _ => Prog.exists_pure _

end piece_moments

set_option maxHeartbeats 1000000 in
open piece_moments projected_defect in
/-- **Contract of `piece_moments`**, for one piece, one label, the component `i` and the pair `(a, b)`. -/
theorem piece_moments.contract (M : ArithModel) {Dt Dx q W Nu Nv : ℕ} {I : Input Dt Dx q} {G : Frame} {Rb S : Float64Val}
    (H : Held I G Rb W Nu Nv) {T ℓ : ℝ} (Le : Lengths G T ℓ) (wf : I.w.IsFin) (w12 : |I.w.val| ≤ 10 ^ 12)
    (wW : |I.w.val| ≤ W ∨ S.val = 0) (hS : ∀ i, ∑ a, ∑ b, ‖cv (I.C i a b)‖ ≤ S.val)
    {xu wu : Fin Nu → Float64Val} {xv wv : Fin Nv → Float64Val} {ξ ωu : Fin Nu → ℝ} {η ωv : Fin Nv → ℝ}
    (U : ∀ j, Stored (xu j) (wu j) (ξ j) (ωu j)) (V : ∀ j, Stored (xv j) (wv j) (η j) (ωv j))
    (su : ∑ j, ωu j = 2) (sv : ∑ j, ωv j = 2) (P : ∀ j k, Geometry I G Rb.val T ℓ (ξ j) (η k))
    {m : Fin (q + 1) → Fin (q + 1) → Fin 3 → CF} (hm : m ∈ defect.projected.piece_moments M I xu wu xv wv)
    (a b : Fin (q + 1)) (i : Fin 3) (fin : CFin (m a b i)) :
    ‖ruleX I G ξ ωu η ωv a b i - cv (m a b i)‖ ≤
        BB (cfx I.L0.val q (G.ρ1 - G.ρ0) (G.z1 - G.z0)) T (I.θ1.val - I.θ0.val) ℓ S.val *
          (64 / 100 * kappa I G Rb.val W Nu Nv + 31 * u * tilt I * (G.far / ℓ)) + 1 / 10 ^ 290 * max 1 S.val ∧
      ‖cv (m a b i)‖ ≤
        62 / 100 * BB (cfx I.L0.val q (G.ρ1 - G.ρ0) (G.z1 - G.z0)) T (I.θ1.val - I.θ0.val) ℓ S.val +
          1 / 10 ^ 290 * max 1 S.val := by
  have hu := u_nonneg
  have η0 := etaMin_nonneg
  have S0 : 0 ≤ S.val := (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hS 0)
  obtain ⟨V0, hV0, hm⟩ := Prog.mem_bind.1 hm
  have hV1 : ∀ k : Fin Nv × Fin Nu, V0 k ∈ node M I (xu k.2) (wu k.2) (xv k.1) (wv k.1) := Prog.mem_each.1 hV0
  have h1 := Prog.mem_each.1 (Prog.mem_each.1 (Prog.mem_each.1 hm a) b) i
  obtain ⟨ent, row⟩ := Prog.mem_any.1 h1 fin
  have nd : ∀ k : Fin Nv × Fin Nu, _ := fun k =>
    node_step M H Le wf w12 wW hS (U k.2) (V k.1) (P k.2 k.1) (o := V0 k) (hV1 k) a b i (ent k).2
  obtain ⟨F1, F2, -, -, -, -⟩ := far_size H
  have ℓ0 : 0 < ℓ := by have := Le.thin; linarith
  have T1 := tilt_one I
  have κ0 : 0 ≤ kappa I G Rb.val W Nu Nv := by
    have L := lines H
    have : 0 ≤ (4 * ((Nv * Nu : ℕ) : ℝ) + 16 * ((Dt : ℝ) * Dt + Dx * Dx) + 1600) * u := by positivity
    exact this.trans L.c
  set κ := kappa I G Rb.val W Nu Nv with hκ
  set Q := √((G.ρ1 - G.ρ0) * (G.z1 - G.z0)) with hQ
  have Δ0 : 0 ≤ I.θ1.val - I.θ0.val := by
    have h1 := H.base.θ_order
    have h2 : (0 : ℝ) < 1 / 10 ^ 13 := by positivity
    linarith
  have Δ1 : I.θ1.val - I.θ0.val ≤ 2 := by
    have h1 := H.base.θ1_le
    have h2 : 0 ≤ I.θ0.val := by
      rcases H.θ0 with h | h
      · exact h.ge
      · exact le_trans (by positivity) h
    have h3 : I.θ1.val ≤ 15708 / 10000 := h1.trans (by norm_num)
    linarith
  have T0 : 0 ≤ T := by
    have h1 : 0 < G.Th := lt_of_lt_of_le (by positivity) H.base.Th_size.1
    have := Le.T_low
    linarith
  have L1 := H.base.L0_size.1
  have LL : I.L0.val * I.L0.val ≤ 10 ^ 4 := by have := H.L0; nlinarith
  have LL0 : 0 ≤ I.L0.val * I.L0.val := mul_self_nonneg _
  have Q1 : 1 ≤ Q := by
    refine le_sqrt_of_sq_le ?_
    have := mul_le_mul (show 1 ≤ G.ρ1 - G.ρ0 by linarith [H.sides.1]) (show 1 ≤ G.z1 - G.z0 by linarith [H.sides.2]) zero_le_one
      (by linarith [H.sides.1])
    linarith
  -- the common size
  obtain ⟨Z, hZ⟩ : ∃ y, y = I.L0.val * I.L0.val * T * ℓ * (I.θ1.val - I.θ0.val) / Q := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg LL0 T0) ℓ0.le) Δ0) (by linarith)
  have Z1 : Z ≤ 10 ^ 10 := by
    rw [hZ, div_le_iff₀ (by linarith)]
    have h1 := mul_le_mul LL Le.T_high T0 (by norm_num)
    have h2 := mul_le_mul h1 (Le.short.trans (show 2 * G.far ≤ 2 * 84853 by linarith)) ℓ0.le (by norm_num)
    have h3 := mul_le_mul h2 Δ1 Δ0 (by norm_num)
    linarith
  obtain ⟨N, hN⟩ : ∃ y : ℝ, y = ((2 * q + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have N1 : 1 ≤ N := by rw [hN]; exact_mod_cast (show 1 ≤ 2 * q + 1 by omega)
  have N2 : N ≤ 21 := by
    have := H.q10
    rw [hN]; exact_mod_cast (show 2 * q + 1 ≤ 21 by omega)
  have eB : BB (cfx I.L0.val q (G.ρ1 - G.ρ0) (G.z1 - G.z0)) T (I.θ1.val - I.θ0.val) ℓ S.val = 2 * (N * Z) * S.val := by
    unfold BB cfx
    rw [hN, hZ, ← hQ]; ring
  rw [eB]
  have hV := sum_BY (I := I) (G := G) (T := T) (ℓ := ℓ) a b su sv
  rw [← hQ, ← hZ] at hV
  obtain ⟨Y, hY⟩ : ∃ y, y = √(2 * (a.val : ℝ) + 1) * √(2 * (b.val : ℝ) + 1) *
      ((10067 / 10000) ^ 2 * (1 + 2 / 10 ^ 5) * (1 + 51 / 10 ^ 5)) * Z := ⟨_, rfl⟩
  rw [← hY] at hV
  have NZ : 0 ≤ N * Z := mul_nonneg (by linarith) Z0
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have Y1 : Y ≤ (10067 / 10000) ^ 2 * (1 + 2 / 10 ^ 5) * (1 + 51 / 10 ^ 5) * (N * Z) := by
    have := mul_le_mul_of_nonneg_right (root_pair a b) (show 0 ≤ ((10067 / 10000 : ℝ) ^ 2 * (1 + 2 / 10 ^ 5) * (1 + 51 / 10 ^ 5)) * Z by positivity)
    rw [← hN] at this
    rw [hY]; linarith
  have Y2 : Y ≤ 10 ^ 12 := by
    have := mul_le_mul N2 Z1 Z0 (by norm_num)
    linarith
  obtain ⟨r1, r2⟩ := sum_nodes H.nodes (AS := (10067 / 10000) ^ 2 * S.val) (d := 50000 * etaMin)
    (c := 12455 / 10000 * κ + 6033 / 100 * (tilt I * u * (G.far / ℓ))) (by positivity) (by positivity) row (fun k => (nd k).1)
    (fun k => (nd k).2) hV Y0
  have e1 := small_part Y0 Y2 (S := S.val)
  have YS := size_part S0 NZ Y1
  have f0 : 0 ≤ tilt I * u * (G.far / ℓ) := mul_nonneg (mul_nonneg (by linarith only [T1]) hu) (div_nonneg (by linarith only [F1]) ℓ0.le)
  have fin' := final_part (mul_nonneg NZ S0) κ0 f0 YS (mul_nonneg Y0 (mul_nonneg (by norm_num) η0)) e1
  rw [show 31 * u * tilt I * (G.far / ℓ) = 31 * (tilt I * u * (G.far / ℓ)) by ring]
  exact ⟨by rw [norm_sub_rev]; exact r1.trans fin'.1, r2.trans fin'.2⟩

end defect.projected

#print axioms defect.projected.piece_moments.contract
