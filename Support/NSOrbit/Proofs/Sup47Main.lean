import Mathlib
import NSOrbit.Statements.ChebyshevSeries
import NSOrbit.Proofs.Est17Main
import NSOrbit.Proofs.Est18Main

open Polynomial

namespace NSOrbit.Sup47Main

private lemma affine_mem_ellipse {mid rad ρ : ℝ} (hrad : rad ≠ 0) {z : ℂ}
    (hz : z ∈ bernsteinRegion ρ) :
    ((((mid : ℂ) + (rad : ℂ) * z).re - mid) / (rad * bernsteinA ρ)) ^ 2 +
      (((mid : ℂ) + (rad : ℂ) * z).im / (rad * bernsteinB ρ)) ^ 2 ≤ 1 := by
  have hre : ((mid : ℂ) + (rad : ℂ) * z).re - mid = rad * z.re := by simp
  have him : ((mid : ℂ) + (rad : ℂ) * z).im = rad * z.im := by simp
  rw [hre, him, mul_div_mul_left _ _ hrad, mul_div_mul_left _ _ hrad]
  exact hz

private lemma affine_interp_error {a b ρ M : ℝ} {n : ℕ} {w : ℂ → ℂ} {U : Set ℂ} {p : ℂ[X]}
    (hab : a < b) (hρ : 1 < ρ) (hn : 1 ≤ n) (hM : 0 ≤ M)
    (hU : IsOpen U)
    (hsub : {t : ℂ | ((t.re - (a + b) / 2) / ((b - a) / 2 * bernsteinA ρ)) ^ 2 +
      (t.im / ((b - a) / 2 * bernsteinB ρ)) ^ 2 ≤ 1} ⊆ U)
    (hw_an : AnalyticOnNhd ℂ w U)
    (hw_bd : ∀ t ∈ {t : ℂ | ((t.re - (a + b) / 2) / ((b - a) / 2 * bernsteinA ρ)) ^ 2 +
      (t.im / ((b - a) / 2 * bernsteinB ρ)) ^ 2 ≤ 1}, ‖w t‖ ≤ M) :
    let mid := (a + b) / 2
    let rad := (b - a) / 2
    (∃ U' : Set ℂ, IsOpen U' ∧ bernsteinRegion ρ ⊆ U' ∧
      AnalyticOnNhd ℂ (fun z => w ((mid : ℂ) + (rad : ℂ) * z)) U' ∧
      ∀ z ∈ bernsteinRegion ρ, ‖w ((mid : ℂ) + (rad : ℂ) * z)‖ ≤ M) ∧
    (p.natDegree ≤ n →
      (∀ k ≤ n, p.eval (((mid + rad * Polynomial.Chebyshev.node n k : ℝ) : ℂ)) =
        w (((mid + rad * Polynomial.Chebyshev.node n k : ℝ) : ℂ))) →
      ∀ t ∈ Set.Icc a b,
        ‖w (t : ℂ) - p.eval (t : ℂ)‖ ≤ 4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1)) := by
  intro mid rad
  have hrad_pos : 0 < rad := by dsimp [rad]; linarith
  have hrad_ne : rad ≠ 0 := hrad_pos.ne'
  let φ : ℂ → ℂ := fun z => (mid : ℂ) + (rad : ℂ) * z
  let U' : Set ℂ := φ ⁻¹' U
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_an : ∀ z : ℂ, AnalyticAt ℂ φ z := fun z =>
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hU'_open : IsOpen U' := hU.preimage hφ_cont
  have hU'_sub : bernsteinRegion ρ ⊆ U' := fun z hz => hsub (affine_mem_ellipse hrad_ne hz)
  have hcomp_an : AnalyticOnNhd ℂ (fun z => w (φ z)) U' :=
    fun z hz => (hw_an (φ z) hz).comp (hφ_an z)
  have hcomp_bd : ∀ z ∈ bernsteinRegion ρ, ‖w (φ z)‖ ≤ M :=
    fun z hz => hw_bd (φ z) (affine_mem_ellipse hrad_ne hz)
  refine ⟨⟨U', hU'_open, hU'_sub, hcomp_an, hcomp_bd⟩, ?_⟩
  intro hdeg hinterp t ht
  let lin : ℂ[X] := C (mid : ℂ) + C (rad : ℂ) * X
  let q : ℂ[X] := p.comp lin
  have hlin_deg : lin.natDegree ≤ 1 := by
    dsimp [lin]
    compute_degree!
  have hq_deg : q.natDegree ≤ n := by
    calc q.natDegree ≤ p.natDegree * lin.natDegree := natDegree_comp_le
      _ ≤ n * 1 := Nat.mul_le_mul hdeg hlin_deg
      _ = n := mul_one n
  have hq_interp : ∀ k ≤ n,
      q.eval (Polynomial.Chebyshev.node n k : ℂ) = w (φ (Polynomial.Chebyshev.node n k : ℂ)) := by
    intro k hk
    have hev : lin.eval (Polynomial.Chebyshev.node n k : ℂ) =
        ((mid + rad * Polynomial.Chebyshev.node n k : ℝ) : ℂ) := by
      simp [lin]
    dsimp [q]
    rw [eval_comp, hev]
    simpa [φ] using hinterp k hk
  have hell_bd : ∀ z ∈ bernsteinEllipse ρ, ‖w (φ z)‖ ≤ M := by
    intro z hz
    apply hcomp_bd z
    show (z.re / bernsteinA ρ) ^ 2 + (z.im / bernsteinB ρ) ^ 2 ≤ 1
    exact le_of_eq hz
  let x : ℝ := (t - mid) / rad
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · rw [le_div_iff₀ hrad_pos]; dsimp [mid, rad]; linarith [ht.1]
    · rw [div_le_iff₀ hrad_pos]; dsimp [mid, rad]; linarith [ht.2]
  have hφx : φ (x : ℂ) = (t : ℂ) := by
    dsimp [φ, x]
    have hrad_c : (rad : ℂ) ≠ 0 := by exact_mod_cast hrad_ne
    push_cast
    field_simp [hrad_c]
    ring
  have hqx : q.eval (x : ℂ) = p.eval (t : ℂ) := by
    dsimp [q]
    rw [eval_comp]
    have : lin.eval (x : ℂ) = (t : ℂ) := by
      simpa [lin, φ] using hφx
    rw [this]
  have h := est_17 n ρ M U' (fun z => w (φ z)) q hn hρ hM hU'_open hU'_sub hcomp_an hell_bd
    hq_deg hq_interp x hx_mem
  simpa [hφx, hqx] using h

private lemma zpow_neg_nonneg {c : ℝ} {k : ℕ} (h : k = 0 ∨ 0 < c) :
    0 ≤ c ^ (-(k : ℤ)) := by
  rcases h with rfl | hc
  · simp
  · exact zpow_nonneg hc.le _

end NSOrbit.Sup47Main

namespace NSOrbit

open NSOrbit.Sup47Main

theorem sup_47 : SUP_47 := by
  constructor
  · intro a b L0 r_c ρ kt ks kd n ha hab hb hL0 hrc hρ hn mid rad A B M hkt hks hkd
    obtain ⟨⟨U, hU_open, hU_sub, hw_an⟩, hw_bd⟩ :=
      est_18.1 a b L0 r_c ρ kt ks kd ha hab hb hL0 hrc hρ hkt hks hkd
    have hden_pos : 0 < L0 ^ 2 + r_c ^ 2 := by positivity
    have hM_nn : 0 ≤ M := by
      dsimp only [M]
      refine mul_nonneg (mul_nonneg (zpow_neg_nonneg hkt) (zpow_neg_nonneg hks)) ?_
      apply zpow_neg_nonneg
      rcases hkd with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr (mul_pos hden_pos hpos)
    have hres := fun (p : ℂ[X]) =>
      affine_interp_error (p := p) hab hρ hn hM_nn hU_open hU_sub hw_an hw_bd
    exact ⟨(hres 0).1, fun p hp hinterp => (hres p).2 hp hinterp⟩
  · intro a b ρ ky kv n ha hab hb hρ hn mid rad A M hky hkv
    obtain ⟨⟨U, hU_open, hU_sub, hw_an⟩, hw_bd⟩ :=
      est_18.2 a b ρ ky kv ha hab hb hρ hky (Or.inr hkv)
    have hM_nn : 0 ≤ M :=
      mul_nonneg (zpow_neg_nonneg hky) (zpow_neg_nonneg (Or.inr hkv))
    have hres := fun (p : ℂ[X]) =>
      affine_interp_error (p := p) hab hρ hn hM_nn hU_open hU_sub hw_an hw_bd
    exact ⟨(hres 0).1, fun p hp hinterp => (hres p).2 hp hinterp⟩

end NSOrbit
