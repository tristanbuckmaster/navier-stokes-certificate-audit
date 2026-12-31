import Mathlib
import Audit.bounds.second_model_suprema
import Audit.Common.ChebyshevCut
import NSOrbit.Proofs.Sup04Main

/-!
# `_sub_cell_suprema`: the mathematics of the samples

Page: `second_model_suprema.md`, section `_sub_cell_suprema`, steps 2, 5 (5.1) and 6 (6.1). No rounding here.
- `angle_bound` is (6.1).
- `node_sampler` is the one-variable part of (5.1), for nodes that are displaced from the Chebyshev zeros. The page
  uses Bernstein's inequality. Here the displaced nodes are read as a covering of the angles (`SUP_04` of the old
  project), with the constant `1 / (cos (pi n / 2m) * (1 - 2 δ n^2))`.
- `two_var` is (5.1) for values in a normed space.
- `chebCut_poly` says that the cut series of step 2 is a polynomial.
-/

open Polynomial

namespace bounds.second_model_suprema.SubCell

/-! ## Equal angles -/

/-- `T` is a real trigonometric polynomial of degree at most `n`. -/
def IsTrig (n : ℕ) (T : ℝ → ℝ) : Prop := ∃ c : ℤ → ℂ, ∀ a, (T a : ℂ) = NSOrbit.trigSum n c a

lemma isTrig_const (n : ℕ) (κ : ℝ) : IsTrig n fun _ => κ := by
  refine ⟨fun j => if j = 0 then (κ : ℂ) else 0, fun a => ?_⟩
  unfold NSOrbit.trigSum
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.Icc (-(n : ℤ)) n) (0 : ℤ), if_pos (by simp)]
  simp

lemma IsTrig.add {n : ℕ} {S T : ℝ → ℝ} (hS : IsTrig n S) (hT : IsTrig n T) : IsTrig n fun a => S a + T a := by
  obtain ⟨c, hc⟩ := hS
  obtain ⟨d, hd⟩ := hT
  refine ⟨fun j => c j + d j, fun a => ?_⟩
  push_cast
  rw [hc, hd]
  unfold NSOrbit.trigSum
  simp only [smul_add, Finset.sum_add_distrib]

lemma IsTrig.const_mul {n : ℕ} {T : ℝ → ℝ} (hT : IsTrig n T) (r : ℝ) : IsTrig n fun a => r * T a := by
  obtain ⟨c, hc⟩ := hT
  refine ⟨fun j => (r : ℂ) * c j, fun a => ?_⟩
  push_cast
  rw [hc]
  unfold NSOrbit.trigSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul]
  ring

lemma IsTrig.sum {ι : Type} (s : Finset ι) {n : ℕ} {T : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsTrig n (T i)) :
    IsTrig n fun a => ∑ i ∈ s, T i a := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isTrig_const n 0
  | @insert i s hi ih =>
    have e : (fun a => ∑ j ∈ insert i s, T j a) = fun a => T i a + ∑ j ∈ s, T j a := by
      funext a; rw [Finset.sum_insert hi]
    rw [e]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- One term of a field: `Re (z exp (i (k a + b)))`. -/
lemma isTrig_re {n : ℕ} (z : ℂ) (k : ℤ) (hk : k.natAbs ≤ n) (b : ℝ) :
    IsTrig n fun a => (z * Complex.exp ((((k : ℝ) * a + b : ℝ) : ℂ) * Complex.I)).re := by
  set w : ℂ := z * Complex.exp ((b : ℂ) * Complex.I) with hw
  refine ⟨fun j => (if j = k then w / 2 else 0) + (if j = -k then (starRingEnd ℂ) w / 2 else 0), fun a => ?_⟩
  have m1 : k ∈ Finset.Icc (-(n : ℤ)) n := by simp only [Finset.mem_Icc]; omega
  have m2 : -k ∈ Finset.Icc (-(n : ℤ)) n := by simp only [Finset.mem_Icc]; omega
  have e1 : z * Complex.exp ((((k : ℝ) * a + b : ℝ) : ℂ) * Complex.I) =
      w * Complex.exp ((k : ℂ) * (a : ℂ) * Complex.I) := by
    rw [hw, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have e2 : Complex.exp (((-k : ℤ) : ℂ) * (a : ℂ) * Complex.I) =
      (starRingEnd ℂ) (Complex.exp ((k : ℂ) * (a : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
    ring
  unfold NSOrbit.trigSum
  simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.Icc (-(n : ℤ)) n) k, if_pos m1,
    Finset.sum_ite_eq' (Finset.Icc (-(n : ℤ)) n) (-k), if_pos m2, e1, e2, Complex.re_eq_add_conj, map_mul]
  ring

/-- The equal angles cover the circle. -/
private lemma covers_equal (N : ℕ) (hN : 0 < N) :
    NSOrbit.Covers {x | ∃ s < N, x = 2 * Real.pi * (s : ℝ) / (N : ℝ)} (Real.pi / (N : ℝ)) := by
  intro θ
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp := Real.pi_pos
  set k : ℤ := round (θ * N / (2 * Real.pi)) with hk
  have near : |θ * N / (2 * Real.pi) - k| ≤ 1 / 2 := abs_sub_round _
  have Ni : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  set r : ℤ := k % (N : ℤ) with hr
  set q : ℤ := k / (N : ℤ) with hq
  have r0 : 0 ≤ r := Int.emod_nonneg _ Ni.ne'
  have r1 : r < N := Int.emod_lt_of_pos _ Ni
  have split : (k : ℝ) = (r : ℝ) + (N : ℝ) * (q : ℝ) := by
    have : k = r + (N : ℤ) * q := (Int.emod_add_mul_ediv k N).symm
    exact_mod_cast this
  have rn : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
    have : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg r0
    exact_mod_cast this
  refine ⟨_, ⟨r.toNat, by omega, rfl⟩, q, ?_⟩
  have e : θ - 2 * Real.pi * (r.toNat : ℝ) / N - 2 * Real.pi * q =
      (2 * Real.pi / N) * (θ * N / (2 * Real.pi) - k) := by
    rw [rn, split]; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / N)]
  calc 2 * Real.pi / N * |θ * N / (2 * Real.pi) - k| ≤ 2 * Real.pi / N * (1 / 2) :=
        mul_le_mul_of_nonneg_left near (by positivity)
    _ = Real.pi / N := by ring

/-- The factor for `N` equal angles and degree `n`. -/
noncomputable def angleFactor (n N : ℕ) : ℝ := 1 / Real.cos (Real.pi * (n : ℝ) / (N : ℝ))

lemma cos_angle_pos {n N : ℕ} (h : 2 * n < N) : 0 < Real.cos (Real.pi * (n : ℝ) / (N : ℝ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h2 : (2 : ℝ) * n < N := by exact_mod_cast h
  have hp := Real.pi_pos
  have a0 : 0 ≤ Real.pi * (n : ℝ) / (N : ℝ) := by positivity
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith, ?_⟩
  rw [div_lt_div_iff₀ hN two_pos]
  nlinarith

lemma one_le_angleFactor {n N : ℕ} (h : 2 * n < N) : 1 ≤ angleFactor n N := by
  unfold angleFactor
  rw [le_div_iff₀ (cos_angle_pos h), one_mul]
  exact Real.cos_le_one _

/-- N10 for equal angles. -/
lemma trig_equi {n N : ℕ} {T : ℝ → ℝ} {B : ℝ} (hT : IsTrig n T) (h : 2 * n < N)
    (hB : ∀ s < N, |T (2 * Real.pi * (s : ℝ) / (N : ℝ))| ≤ B) (a : ℝ) : |T a| ≤ B * angleFactor n N := by
  obtain ⟨c, hc⟩ := hT
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have cp := cos_angle_pos h
  have eq : (n : ℝ) * (Real.pi / (N : ℝ)) = Real.pi * (n : ℝ) / (N : ℝ) := by ring
  have small : (n : ℝ) * (Real.pi / (N : ℝ)) ≤ Real.pi / 2 := by
    rw [eq, div_le_div_iff₀ hNr two_pos]
    have h2 : (2 : ℝ) * n < N := by exact_mod_cast h
    nlinarith [Real.pi_pos]
  have hres := NSOrbit.trigCovering_ok ℂ n c
    {x | ∃ s < N, x = 2 * Real.pi * (s : ℝ) / (N : ℝ)} (Real.pi / (N : ℝ)) B
    (by positivity) small (covers_equal N hN) (by
      rintro x ⟨s, hs, rfl⟩
      rw [← hc, Complex.norm_real, Real.norm_eq_abs]
      exact hB s hs) a
  rw [← hc, Complex.norm_real, Real.norm_eq_abs, eq] at hres
  unfold angleFactor
  rw [mul_one_div, le_div_iff₀ cp]
  exact hres

/-! ## (6.1): from the sampled angles to all angles -/

/-- **(6.1).** `F` has degree `≤ J` in the first angle and `≤ L` in the second, `F0` does not depend on the second.
If `‖F‖ ≤ v` and `‖F - F0‖ ≤ D` at all sampled angles, then `‖F‖ ≤ z₁ (v + (z₂ - 1) D)` everywhere. -/
theorem angle_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J L N1 N2 : ℕ} {F : ℝ → ℝ → E}
    {F0 : ℝ → E} {v D : ℝ} (h1 : 2 * J < N1) (h2 : 2 * L < N2)
    (t1 : ∀ g : E →L[ℝ] ℝ, ∀ a2, IsTrig J fun a1 => g (F a1 a2))
    (t2 : ∀ g : E →L[ℝ] ℝ, ∀ a1, IsTrig L fun a2 => g (F a1 a2))
    (sv : ∀ s < N1, ∀ t < N2, ‖F (2 * Real.pi * s / N1) (2 * Real.pi * t / N2)‖ ≤ v)
    (sD : ∀ s < N1, ∀ t < N2, ‖F (2 * Real.pi * s / N1) (2 * Real.pi * t / N2) - F0 (2 * Real.pi * s / N1)‖ ≤ D)
    (a1 a2 : ℝ) : ‖F a1 a2‖ ≤ angleFactor J N1 * (v + (angleFactor L N2 - 1) * D) := by
  have c2 := one_le_angleFactor h2
  have N2pos : 0 < N2 := by omega
  have step : ∀ s < N1, ∀ a2, ‖F (2 * Real.pi * s / N1) a2‖ ≤ v + (angleFactor L N2 - 1) * D := by
    intro s hs b
    obtain ⟨g, gn, ge⟩ := exists_dual_vector'' ℝ (F (2 * Real.pi * s / N1) b)
    have gle : ∀ x : E, |g x| ≤ ‖x‖ := fun x => by
      rw [← Real.norm_eq_abs]
      exact (g.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) gn)
    set a := 2 * Real.pi * (s : ℝ) / (N1 : ℝ) with ha
    set p : ℕ → ℝ := fun t => g (F a (2 * Real.pi * t / N2)) with hp
    have ne : (Finset.range N2).Nonempty := ⟨0, Finset.mem_range.2 N2pos⟩
    set U := (Finset.range N2).sup' ne p with hU
    set V := (Finset.range N2).inf' ne p with hV
    have mid : ∀ t < N2, |p t - (U + V) / 2| ≤ (U - V) / 2 := by
      intro t ht
      have h3 : p t ≤ U := Finset.le_sup' p (Finset.mem_range.2 ht)
      have h4 : V ≤ p t := Finset.inf'_le p (Finset.mem_range.2 ht)
      rw [abs_le]
      constructor <;> linarith
    have trig : IsTrig L fun y => g (F a y) - (U + V) / 2 := by
      have := (t2 g a).add (isTrig_const L (-((U + V) / 2)))
      simpa [sub_eq_add_neg] using this
    have all := trig_equi trig h2 (B := (U - V) / 2) (fun t ht => mid t ht) b
    have Uv : U ≤ v := Finset.sup'_le ne p fun t ht =>
      (le_abs_self _).trans ((gle _).trans (sv s hs t (Finset.mem_range.1 ht)))
    have near : ∀ t < N2, |p t - g (F0 a)| ≤ D := by
      intro t ht
      have h5 := gle (F a (2 * Real.pi * t / N2) - F0 a)
      rw [map_sub] at h5
      exact h5.trans (sD s hs t ht)
    have UD : U ≤ g (F0 a) + D := Finset.sup'_le ne p fun t ht => by
      have := (abs_le.1 (near t (Finset.mem_range.1 ht))).2
      linarith
    have VD : g (F0 a) - D ≤ V := Finset.le_inf' ne p fun t ht => by
      have := (abs_le.1 (near t (Finset.mem_range.1 ht))).1
      linarith
    have UV : 0 ≤ U - V := by
      have h3 := mid 0 N2pos
      have h4 := (abs_nonneg _).trans h3
      linarith
    have up := (le_abs_self _).trans all
    have ge' : g (F a b) = ‖F a b‖ := by simpa using ge
    rw [← ge']
    have key : (U - V) / 2 * (angleFactor L N2 - 1) ≤ D * (angleFactor L N2 - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  obtain ⟨g, gn, ge⟩ := exists_dual_vector'' ℝ (F a1 a2)
  have gle : ∀ x : E, |g x| ≤ ‖x‖ := fun x => by
    rw [← Real.norm_eq_abs]
    exact (g.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) gn)
  have all := trig_equi (t1 g a2) h1 (B := v + (angleFactor L N2 - 1) * D)
    (fun s hs => (gle _).trans (step s hs a2)) a1
  have := (le_abs_self _).trans all
  have ge' : g (F a1 a2) = ‖F a1 a2‖ := by simpa using ge
  rw [ge'] at this
  rwa [mul_comm]

/-! ## Displaced Chebyshev zeros -/

/-- A displacement `δ` of a zero of `T_m` in `x` moves its angle by at most `δ m`. -/
private lemma angle_err {m : ℕ} (m0 : 33 ≤ m) (m1 : m ≤ 513) {δ θ φ : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 10 ^ 7)
    (f0 : Real.pi / (2 * m) ≤ φ) (f1 : φ ≤ Real.pi - Real.pi / (2 * m)) (t0 : 0 ≤ θ) (t1 : θ ≤ Real.pi)
    (h : |Real.cos θ - Real.cos φ| ≤ δ) : |θ - φ| ≤ δ * m := by
  have pi3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have pi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  have mr : (33 : ℝ) ≤ m := by exact_mod_cast m0
  have mr1 : (m : ℝ) ≤ 513 := by exact_mod_cast m1
  have mp : (0 : ℝ) < m := by linarith
  set k := (θ - φ) / 2 with hk
  set s := (θ + φ) / 2 with hs
  have pm0 : 0 < Real.pi / (2 * m) := by positivity
  have kb : |k| ≤ Real.pi / 2 := by
    rw [abs_le, hk]; constructor <;> linarith
  have prod : 2 * Real.sin s * Real.sin |k| ≤ δ ∨ Real.sin s < 0 := by
    by_cases sneg : Real.sin s < 0
    · exact Or.inr sneg
    left
    rw [not_lt] at sneg
    have e : |Real.cos θ - Real.cos φ| = 2 * Real.sin s * Real.sin |k| := by
      have ks : 0 ≤ Real.sin |k| :=
        Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (kb.trans (by linarith))
      have e2 : |Real.sin k| = Real.sin |k| := by
        rcases le_total 0 k with c | c
        · rw [abs_of_nonneg c, abs_of_nonneg (by rwa [abs_of_nonneg c] at ks)]
        · rw [abs_of_nonpos c, Real.sin_neg] at ks ⊢
          rw [abs_of_nonpos (by linarith)]
      rw [Real.cos_sub_cos, ← hs, ← hk, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg sneg, e2]
    rw [← e]; exact h
  have low : ∀ x : ℝ, Real.pi / (4 * m) ≤ x → x ≤ Real.pi - Real.pi / (4 * m) →
      Real.sin (Real.pi / (4 * m)) ≤ Real.sin x := by
    intro x x0 x1
    have q0 : 0 ≤ Real.pi / (4 * m) := by positivity
    rcases le_total x (Real.pi / 2) with c | c
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) c x0
    · rw [← Real.sin_pi_sub x]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have quarter : Real.pi / (4 * m) = Real.pi / (2 * m) / 2 := by ring
  have s0 : Real.pi / (4 * m) ≤ s := by rw [quarter, hs]; linarith
  have s1 : s ≤ Real.pi - Real.pi / (4 * m) := by rw [quarter, hs]; linarith
  have q1 : 1 / (2 * (m : ℝ)) ≤ Real.sin (Real.pi / (4 * m)) := by
    have h1 := Real.mul_le_sin (x := Real.pi / (4 * m)) (by positivity) (by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith)
    have e : 2 / Real.pi * (Real.pi / (4 * m)) = 1 / (2 * (m : ℝ)) := by
      have := Real.pi_pos.ne'
      field_simp
      ring
    rwa [e] at h1
  have sins : 1 / (2 * (m : ℝ)) ≤ Real.sin s := q1.trans (low s s0 s1)
  have sp : 0 < Real.sin s := lt_of_lt_of_le (by positivity) sins
  have prod' : 2 * Real.sin s * Real.sin |k| ≤ δ := prod.resolve_right (not_lt.2 sp.le)
  have sk0 : 0 ≤ Real.sin |k| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (kb.trans (by linarith))
  have sk1 : Real.sin |k| ≤ δ * m := by
    have h1 : 1 / (m : ℝ) * Real.sin |k| ≤ δ := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ sk0) prod'
      calc 1 / (m : ℝ) = 2 * (1 / (2 * m)) := by field_simp
        _ ≤ 2 * Real.sin s := by linarith
    rwa [div_mul_eq_mul_div, one_mul, div_le_iff₀ mp] at h1
  have dm : δ * m ≤ 52 / 10 ^ 6 := by
    have := mul_le_mul d1 mr1 mp.le (by positivity)
    norm_num at this ⊢; linarith
  have kj : 2 / Real.pi * |k| ≤ Real.sin |k| := Real.mul_le_sin (abs_nonneg _) kb
  have k1 : |k| ≤ 82 / 10 ^ 6 := by
    have h1 : 2 / Real.pi * |k| ≤ 52 / 10 ^ 6 := kj.trans (sk1.trans dm)
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h1
    norm_num at h1 pi4 ⊢
    nlinarith [abs_nonneg k]
  have half : |s - φ| = |k| := by
    congr 1; rw [hs, hk]; ring
  have x0 : 12 / 10 / (m : ℝ) ≤ Real.pi / (2 * m) - 82 / 10 ^ 6 := by
    have e : Real.pi / (2 * m) - 12 / 10 / (m : ℝ) = (Real.pi / 2 - 12 / 10) / m := by ring
    have h1 : 82 / 10 ^ 6 ≤ (Real.pi / 2 - 12 / 10) / m := by
      rw [le_div_iff₀ mp]; norm_num at pi3 ⊢; linarith
    linarith
  set x := Real.pi / (2 * m) - 82 / 10 ^ 6 with hx
  have xp : 0 ≤ x := le_trans (by positivity) x0
  have x1 : x ≤ 5 / 100 := by
    have h1 : Real.pi / (2 * m) ≤ 5 / 100 := by
      rw [div_le_iff₀ (by positivity)]; norm_num at pi4 ⊢; linarith
    rw [hx]; norm_num at h1 ⊢; linarith
  have sx : 11 / 10 / (m : ℝ) ≤ Real.sin s := by
    have hsp := abs_le.1 (half.le.trans k1)
    have sa : x ≤ s := by rw [hx]; linarith [hsp.1]
    have sb : s ≤ Real.pi - x := by rw [hx]; linarith [hsp.2]
    have mono : Real.sin x ≤ Real.sin s := by
      rcases le_total s (Real.pi / 2) with c | c
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) c sa
      · rw [← Real.sin_pi_sub s]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    refine le_trans ?_ ((Real.sin_ge_sub_cube xp).trans mono)
    have x2 : x ^ 2 ≤ 25 / 10000 := by
      have := pow_le_pow_left₀ xp x1 2
      norm_num at this ⊢; linarith
    have x3 : x ^ 3 ≤ 25 / 10000 * x := by
      have := mul_le_mul_of_nonneg_right x2 xp
      calc x ^ 3 = x ^ 2 * x := by ring
        _ ≤ _ := this
    have e : 12 / 10 / (m : ℝ) = 12 / 11 * (11 / 10 / m) := by ring
    have p : (0 : ℝ) ≤ 11 / 10 / m := by positivity
    linarith
  have sk2 : Real.sin |k| ≤ δ * m * (5 / 11) := by
    have h1 : 22 / 10 / (m : ℝ) * Real.sin |k| ≤ δ := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ sk0) prod'
      calc 22 / 10 / (m : ℝ) = 2 * (11 / 10 / m) := by ring
        _ ≤ 2 * Real.sin s := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ mp] at h1
    linarith
  have k2 : |k| ≤ δ * m / 2 := by
    have h1 := Real.sin_ge_sub_cube (abs_nonneg k)
    have k3 : |k| ^ 3 ≤ 1 / 100 * |k| := by
      have h2 : |k| ^ 2 ≤ 1 / 100 := by
        have := pow_le_pow_left₀ (abs_nonneg k) k1 2
        norm_num at this ⊢; linarith
      calc |k| ^ 3 = |k| ^ 2 * |k| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    have dm0 : 0 ≤ δ * m := mul_nonneg d0 mp.le
    linarith
  have e : |θ - φ| = 2 * |k| := by
    rw [hk, abs_div, abs_two]; ring
  rw [e]; linarith

/-- The factor for the displaced zeros: degree `n`, `8 n + 1` zeros, displacement `δ`. -/
noncomputable def nodeFactor (n : ℕ) (δ : ℝ) : ℝ :=
  1 / (Real.cos (Real.pi * (n : ℝ) / (2 * ((8 * n + 1 : ℕ) : ℝ))) * (1 - 2 * δ * (n : ℝ) ^ 2))

/-- **(5.1), one variable.** A polynomial of degree `≤ n` that is `≤ v` at `8 n + 1` points within `δ` of the
Chebyshev zeros is `≤ v · nodeFactor` on `[-1, 1]`. -/
theorem node_sampler {n m : ℕ} (hm : m = 8 * n + 1) (n0 : 4 ≤ n) (n1 : n ≤ 64) {δ : ℝ} (d0 : 0 ≤ δ)
    (d1 : δ ≤ 1 / 10 ^ 7) (y : Fin m → ℝ) (yb : ∀ i, |y i| ≤ 1)
    (near : ∀ i : Fin m, |y i + Real.cos ((2 * ((i : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))| ≤ δ)
    (p : ℝ[X]) (hp : p.natDegree ≤ n) (v : ℝ) (hv : ∀ i, |p.eval (y i)| ≤ v) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ v * nodeFactor n δ := by
  intro x hx
  have m0 : 33 ≤ m := by omega
  have m1 : m ≤ 513 := by omega
  have pi3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have pi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  have mr : (33 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m0
  have mr1 : (m : ℝ) ≤ 513 := by exact_mod_cast m1
  have mp : (0 : ℝ) < (m : ℝ) := by linarith
  have nr : (4 : ℝ) ≤ n := by exact_mod_cast n0
  have nr1 : (n : ℝ) ≤ 64 := by exact_mod_cast n1
  have mn : (m : ℝ) = 8 * n + 1 := by rw [hm]; push_cast; ring
  set d := Real.pi / (2 * (m : ℝ)) + δ * m with hd
  set a := Real.pi * (n : ℝ) / (2 * (m : ℝ)) with haa
  set e := (n : ℝ) * (δ * m) with he
  have dm : δ * m ≤ 52 / 10 ^ 6 := by
    have := mul_le_mul d1 mr1 mp.le (by positivity)
    norm_num at this ⊢; linarith
  have e0 : 0 ≤ e := by rw [he]; positivity
  have e1 : e ≤ 34 / 10 ^ 4 := by
    have := mul_le_mul nr1 dm (mul_nonneg d0 mp.le) (by norm_num : (0 : ℝ) ≤ 64)
    rw [he]; norm_num at this ⊢; linarith
  have a0 : 0 ≤ a := by rw [haa]; positivity
  have a1 : a ≤ 1964 / 10000 := by
    rw [haa, div_le_iff₀ (by positivity), mn]
    have := mul_le_mul_of_nonneg_right pi4.le (by positivity : (0 : ℝ) ≤ (n : ℝ))
    norm_num at this ⊢; linarith
  have nd : (n : ℝ) * d = a + e := by rw [hd, haa, he]; ring
  have nd1 : (n : ℝ) * d < Real.pi / 2 := by
    rw [nd]; norm_num at pi3 e1 a1 ⊢; linarith
  have ca : 98 / 100 ≤ Real.cos a := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := a)
    have h2 := pow_le_pow_left₀ a0 a1 2
    norm_num at h2 ⊢; linarith
  have sa : Real.sin a ≤ 21 / 100 * Real.cos a := by
    refine (Real.sin_le a0).trans ?_
    norm_num at a1 ca ⊢; linarith
  have sa0 : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi a0 (by norm_num at a1 pi3 ⊢; linarith)
  have low : Real.cos a * (1 - 2 * δ * (n : ℝ) ^ 2) ≤ Real.cos ((n : ℝ) * d) := by
    rw [nd, Real.cos_add]
    have c1 := Real.one_sub_sq_div_two_le_cos (x := e)
    have s1 : Real.sin e ≤ e := Real.sin_le e0
    have s0 : 0 ≤ Real.sin e :=
      Real.sin_nonneg_of_nonneg_of_le_pi e0 (by norm_num at e1 pi3 ⊢; linarith)
    have h1 : Real.cos a * (1 - e ^ 2 / 2) ≤ Real.cos a * Real.cos e :=
      mul_le_mul_of_nonneg_left c1 (by linarith)
    have h2 : Real.sin a * Real.sin e ≤ 21 / 100 * Real.cos a * e :=
      mul_le_mul sa s1 s0 (by linarith)
    have e2 : e ^ 2 ≤ 34 / 10 ^ 4 * e := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right e1 e0
    have en : e ≤ δ * (n : ℝ) ^ 2 * (33 / 4) := by
      have h3 : (m : ℝ) ≤ 33 / 4 * n := by rw [mn]; linarith
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)) d0)
      rw [he]
      calc (n : ℝ) * (δ * m) = n * δ * m := by ring
        _ ≤ n * δ * (33 / 4 * n) := this
        _ = _ := by ring
    have key : e ^ 2 / 2 + 21 / 100 * e ≤ 2 * δ * (n : ℝ) ^ 2 := by
      have dn : 0 ≤ δ * (n : ℝ) ^ 2 := by positivity
      norm_num at e2 ⊢; linarith
    have := mul_le_mul_of_nonneg_left key (show 0 ≤ Real.cos a by linarith)
    linarith
  have big : 2 * δ * (n : ℝ) ^ 2 < 1 := by
    have h2 : (n : ℝ) ^ 2 ≤ 4096 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (n : ℝ)) nr1 2
      norm_num at this ⊢; linarith
    have := mul_le_mul d1 h2 (sq_nonneg _) (by positivity)
    norm_num at this ⊢; linarith
  have prodpos : 0 < Real.cos a * (1 - 2 * δ * (n : ℝ) ^ 2) := mul_pos (by linarith) (by linarith)
  have zero : ∀ i : Fin m, Real.cos (Real.pi - (2 * ((i : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) =
      -Real.cos ((2 * ((i : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := fun i => Real.cos_pi_sub _
  have mirror : ∀ j : ℕ, j < m → ∃ i : Fin m,
      Real.pi - (2 * ((i : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) = (2 * (j : ℝ) + 1) * Real.pi / (2 * m) := by
    intro j hj
    refine ⟨⟨m - 1 - j, by omega⟩, ?_⟩
    have c : ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    simp only [c]
    field_simp
    ring
  have cover : ∀ b ∈ Set.Icc 0 Real.pi, ∃ i : Fin m, |b - Real.arccos (y i)| ≤ d := by
    intro b hb
    set j := min ⌊b * m / Real.pi⌋₊ (m - 1) with hj
    have jm : j < m := by omega
    have q0 : 0 ≤ b * m / Real.pi := div_nonneg (mul_nonneg hb.1 mp.le) Real.pi_pos.le
    have j1 : (j : ℝ) ≤ b * m / Real.pi :=
      le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le q0)
    have j2 : b * m / Real.pi ≤ (j : ℝ) + 1 := by
      rcases le_total ⌊b * m / Real.pi⌋₊ (m - 1) with c | c
      · rw [hj, min_eq_left c]; exact (Nat.lt_floor_add_one _).le
      · rw [hj, min_eq_right c]
        have : b * m / Real.pi ≤ m := by
          rw [div_le_iff₀ Real.pi_pos, mul_comm (m : ℝ)]
          exact mul_le_mul_of_nonneg_right hb.2 mp.le
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
    obtain ⟨i, hi⟩ := mirror j jm
    refine ⟨i, ?_⟩
    set φ := Real.pi - (2 * ((i : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) with hφ
    have bφ : |b - φ| ≤ Real.pi / (2 * m) := by
      have e2 : b - φ = Real.pi / m * (b * m / Real.pi - j - 1 / 2) := by
        rw [hi]
        have := Real.pi_pos.ne'
        field_simp
        ring
      rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / m)]
      have h3 : |b * m / Real.pi - j - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq (by ring))
    have f0 : Real.pi / (2 * m) ≤ φ := by
      rw [hi, div_le_div_iff_of_pos_right (by positivity)]
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      nlinarith [Real.pi_pos]
    have f1 : φ ≤ Real.pi - Real.pi / (2 * m) := by
      rw [hφ]
      have : Real.pi / (2 * m) ≤ (2 * ((i : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) := by
        rw [div_le_div_iff_of_pos_right (by positivity)]
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith [Real.pi_pos]
      linarith
    have yi := abs_le.1 (yb i)
    have cy : Real.cos (Real.arccos (y i)) = y i := Real.cos_arccos yi.1 yi.2
    have move : |Real.arccos (y i) - φ| ≤ δ * m := by
      refine angle_err m0 m1 d0 d1 f0 f1 (Real.arccos_nonneg _) (Real.arccos_le_pi _) ?_
      rw [cy, hφ, zero, sub_neg_eq_add]
      exact near i
    have := abs_sub_le b φ (Real.arccos (y i))
    rw [abs_sub_comm φ] at this
    rw [hd]; linarith
  have res := NSOrbit.sup_04 n m p (fun i => Real.arccos (y i)) d v (by omega) hp
    (fun i => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩) (by rw [hd]; positivity) cover nd1
    (fun i => by
      have yi := abs_le.1 (yb i)
      rw [Real.cos_arccos yi.1 yi.2]; exact hv i) x hx
  have v0 : 0 ≤ v := (abs_nonneg _).trans (hv ⟨0, by omega⟩)
  refine res.trans ?_
  unfold nodeFactor
  rw [← hm, ← haa, mul_one_div]
  exact div_le_div_of_nonneg_left v0 prodpos low

/-! ## (5.1) for values in a normed space -/

section Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `P` is a polynomial of degree `≤ n` with coefficients in `E`. -/
def IsPoly (n : ℕ) (P : ℝ → E) : Prop := ∃ c : ℕ → E, ∀ x, P x = ∑ k ∈ Finset.range (n + 1), x ^ k • c k

/-- A bound at the nodes `y` gives `c` times the bound on `[-1, 1]`, for real polynomials of degree `≤ n`. -/
def Samples {ι : Type} (n : ℕ) (y : ι → ℝ) (c : ℝ) : Prop :=
  ∀ p : ℝ[X], p.natDegree ≤ n → ∀ v : ℝ, (∀ i, |p.eval (y i)| ≤ v) →
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ v * c

lemma norm_sample {ι : Type} {n : ℕ} {y : ι → ℝ} {c v : ℝ} (S : Samples n y c) {P : ℝ → E} (hP : IsPoly n P)
    (hv : ∀ i, ‖P (y i)‖ ≤ v) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : ‖P x‖ ≤ v * c := by
  obtain ⟨b, hb⟩ := hP
  obtain ⟨g, gn, ge⟩ := exists_dual_vector'' ℝ (P x)
  set p : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (g (b k)) * Polynomial.X ^ k with hp
  have ev : ∀ z, p.eval z = g (P z) := by
    intro z
    rw [hb, map_sum, hp, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_smul, smul_eq_mul,
      mul_comm]
  have deg : p.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by
      have := Finset.mem_range.1 hk; omega)
  have h := S p deg v (fun i => by
    rw [ev, ← Real.norm_eq_abs]
    exact ((g.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) gn)).trans (hv i)) x hx
  rw [ev] at h
  have := (le_abs_self _).trans h
  rw [ge] at this
  simpa using this

/-- **(5.1).** -/
theorem two_var {ι κ : Type} {n1 n2 : ℕ} {y1 : ι → ℝ} {y2 : κ → ℝ} {c1 c2 v E1 E2 : ℝ}
    (S1 : Samples n1 y1 c1) (S2 : Samples n2 y2 c2)
    (b1 : ∀ i, y1 i ∈ Set.Icc (-1 : ℝ) 1) (b2 : ∀ j, y2 j ∈ Set.Icc (-1 : ℝ) 1)
    (f P1 P2 : ℝ → ℝ → E)
    (p1 : ∀ η ∈ Set.Icc (-1 : ℝ) 1, IsPoly n1 fun ξ => P1 ξ η)
    (p2 : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, IsPoly n2 fun η => P2 ξ η)
    (e1 : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖f ξ η - P1 ξ η‖ ≤ E1)
    (e2 : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ‖f ξ η - P2 ξ η‖ ≤ E2)
    (at_nodes : ∀ i j, ‖f (y1 i) (y2 j)‖ ≤ v) {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1)
    (hη : η ∈ Set.Icc (-1 : ℝ) 1) : ‖f ξ η‖ ≤ (((v + E2) * c2 + E2) + E1) * c1 + E1 := by
  have back : ∀ a b : E, ‖a‖ ≤ ‖b‖ + ‖a - b‖ := fun a b => by
    have := norm_add_le b (a - b)
    rwa [add_sub_cancel] at this
  have forth : ∀ a b : E, ‖b‖ ≤ ‖a‖ + ‖a - b‖ := fun a b => by
    rw [norm_sub_rev]; exact back b a
  have row : ∀ i, ∀ z ∈ Set.Icc (-1 : ℝ) 1, ‖f (y1 i) z‖ ≤ (v + E2) * c2 + E2 := by
    intro i z hz
    have h1 : ‖P2 (y1 i) z‖ ≤ (v + E2) * c2 :=
      norm_sample S2 (p2 _ (b1 i)) (fun j =>
        (forth (f (y1 i) (y2 j)) _).trans (add_le_add (at_nodes i j) (e2 _ (b1 i) _ (b2 j)))) hz
    exact (back _ (P2 (y1 i) z)).trans (add_le_add h1 (e2 _ (b1 i) z hz))
  have h2 : ‖P1 ξ η‖ ≤ ((v + E2) * c2 + E2 + E1) * c1 :=
    norm_sample S1 (p1 η hη) (fun i =>
      (forth (f (y1 i) η) _).trans (add_le_add (row i η hη) (e1 _ (b1 i) η hη))) hξ
  exact (back _ (P1 ξ η)).trans (add_le_add h2 (e1 ξ hξ η hη))

/-- The cut series of step 2 is a polynomial. -/
lemma chebCut_poly (n : ℕ) (g : ℝ → E) : IsPoly n (ChebyshevCut.chebCut n g) := by
  refine ⟨fun k => ∑ j ∈ Finset.range (n + 1), (Polynomial.Chebyshev.T ℝ (j : ℤ)).coeff k • ChebyshevCut.chebCoef g j,
    fun x => ?_⟩
  unfold ChebyshevCut.chebCut
  have one : ∀ j ∈ Finset.range (n + 1), (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x • ChebyshevCut.chebCoef g j =
      ∑ k ∈ Finset.range (n + 1), x ^ k • ((Polynomial.Chebyshev.T ℝ (j : ℤ)).coeff k • ChebyshevCut.chebCoef g j) := by
    intro j hj
    have deg : (Polynomial.Chebyshev.T ℝ (j : ℤ)).natDegree < n + 1 := by
      rw [Polynomial.Chebyshev.natDegree_T]
      have := Finset.mem_range.1 hj
      omega
    rw [Polynomial.eval_eq_sum_range' deg, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_comm]
  rw [Finset.sum_congr rfl one, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.smul_sum]

end Normed

end bounds.second_model_suprema.SubCell
