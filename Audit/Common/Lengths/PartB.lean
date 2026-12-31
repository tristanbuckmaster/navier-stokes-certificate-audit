import Audit.Common.Lengths.Parts

/-!
# Part B, first statement: the size of a weight ball

`Common.Lengths.WeightStatement` (`Parts.lean`), page `Common/Lengths.md`, section 5. **Proved**, as stated:
`weight_statement : WeightStatement`. The bound that comes out is `1.5·10^17 / (1 - a)^3`, the statement asks for
`2·10^17 / (1 - a)^3`.

The radial column encloses the exact weight `(b - a) c_i vol(t_i) p(t_i) / om(t_i)`, `p` the interpolant of `om`
(`orbit/tables.py`, `radial_weights_on_cell`, `signed = 1`). `p` is close to `om` by the theorem on ellipses, with the
first ellipse (`Weights.lean`), for every number `n` of points that is at least 8; the upper ends that Arb reports do
not enter. The angular column is `(d - c) c_j`. A narrow ball has about the size of the number that it encloses.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables
open Polynomial
open private key from Audit.Common.Lengths.Weights
open private radial_bound column_contract radialDen_le radialDen_pos from Audit.orbit.tables

namespace Common.Lengths.PartB

variable (M : ArithModel) (C : Cell)

/-- The weights of a rule of Gauss on `[0, 1]` are at most 1. -/
lemma gauss_weight_le {N : ℕ} {y c : Fin N → ℝ} (g : GaussRule01 N y c) (i : Fin N) : c i ≤ 1 := by
  have h := g.rule 1 (by simp)
  simp at h
  rw [h]
  exact Finset.single_le_sum (fun j _ => (g.pos j).le) (Finset.mem_univ i)

/-- A column that is narrow about its own midpoint has a midpoint of about the size of the number that it encloses. -/
lemma mid_le {r : RealBall} {x X : ℝ} (col : Column r x) (nar : Narrow r (r.hi.val + r.lo.val)) (hx : |x| ≤ X) :
    |r.hi.val + r.lo.val| ≤ 102 / 100 * X + 1 / 10 ^ 190 := by
  obtain ⟨-, -, rf, -, rad, -, -⟩ := nar
  have h := (col.2 rf).2.2.2.1
  have e0 := etaMin_pos
  have h1 := abs_sub_abs_le_abs_sub (r.hi.val + r.lo.val) x
  rw [abs_sub_comm] at h1
  have X0 : 0 ≤ X := (abs_nonneg _).trans hx
  have e : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 191 := by norm_num
  have e' : (102 : ℝ) / 100 * (1 / 10 ^ 191) ≤ 1 / 10 ^ 190 := by norm_num
  linarith

/-- The exact number of a radial column with `p_d ≤ 4`: at most `1.3·10^17 / (1 - a)^3`. -/
lemma radial_exact {pd n : ℕ} (pd4 : pd ≤ 4) (n8 : 8 ≤ n) {col : Fin C.Nt → RealBall} {E : Float64Val}
    (out : (col, E) ∈ radial_weights_on_cell M C.a C.b C.yt C.ct 0 0 pd C.L0 C.rc n true) (i : Fin C.Nt) :
    ∃ x : ℝ, Column (col i) x ∧ |x| ≤ 128 * 10 ^ 15 / (1 - C.a) ^ 3 := by
  have ab := C.cell_t.2.2.1
  have a0 : 0 ≤ C.a := (C.tested.range_grid C.a C.cell_t.1).1
  have b1 : C.b ≤ 1 := (C.tested.range_grid C.b C.cell_t.2.1).2
  have facts := C.cell_facts
  have L0p : 0 < C.L0 := lt_of_lt_of_le (by norm_num) C.L0_lo
  have rcp : 0 < C.rc := lt_of_lt_of_le (by norm_num) C.rc_lo
  have nod := nodes C.m C.tested C.cell_t C.inner C.cell_x C.gauss_t C.gauss_x C.Nt_le C.Nx_le C.L0_lo C.L0_hi
  have width : C.b - C.a ≤ 0.34 := nod.1.2.2.1
  set t := nodeOn C.a C.b C.yt i with ht
  have tmem : t ∈ Set.Icc C.a C.b := facts.2.2 i
  have wid : C.b - C.a ≤ 0.51 * (1 - t) := nod.1.2.2.2 t tmem
  rw [radial_weights_on_cell_def] at out
  obtain ⟨⟨⟩, -, q, call, col', hcol, E', -, out⟩ := out
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
  refine ⟨_, column_contract M (hcol i), ?_⟩
  set p := inT C.a C.b q.1 with hp
  -- the polynomial against the weight
  have ratio : |p.eval t| ≤ 72 * 10 ^ 9 * radialOm C.L0 C.rc 0 0 pd t ∧ 0 < radialOm C.L0 C.rc 0 0 pd t := by
    have om : ∀ s, radialOm C.L0 C.rc 0 0 pd s = 1 / radialDen C.L0 C.rc s ^ pd := fun s => by
      unfold radialOm; simp
    have den := radialDen_pos L0p rcp t
    have om0 : 0 < radialOm C.L0 C.rc 0 0 pd t := by
      rw [om]; exact one_div_pos.2 (pow_pos den _)
    refine ⟨?_, om0⟩
    by_cases z : pd = 0
    · rw [if_pos ⟨rfl, rfl, z⟩] at call
      obtain rfl := Prog.mem_pure.1 call
      have e : p = 1 := by simp [hp, inT]
      rw [e, eval_one, om, z]
      norm_num
    rw [if_neg (by simp [z])] at call
    obtain ⟨⟨deg, atn⟩, -⟩ := call
    obtain ⟨use, b0, bound⟩ := key M (n := n) C.L0_lo C.L0_hi C.rc_lo C.rc_hi ab width pd4 n8
    have ρ1 : 1 < rho0 M := lt_of_lt_of_le (by norm_num) (rho0_near M).1
    have pdeg : p.natDegree ≤ n := by
      have h1 : (Polynomial.C ((C.b - C.a) / 2)⁻¹ * (X - Polynomial.C ((C.a + C.b) / 2)) : ℝ[X]).natDegree ≤ 1 := by
        compute_degree
      exact (natDegree_comp_le.trans (Nat.mul_le_mul deg h1)).trans (by omega)
    have l0 : (C.b - C.a) / 2 ≠ 0 := (div_pos (sub_pos.2 ab) two_pos).ne'
    have atp : ∀ k ≤ n, p.eval ((C.a + C.b) / 2 + (C.b - C.a) / 2 * Chebyshev.node n k) =
        radialOm C.L0 C.rc 0 0 pd ((C.a + C.b) / 2 + (C.b - C.a) / 2 * Chebyshev.node n k) := by
      intro k hk
      have e : p.eval ((C.a + C.b) / 2 + (C.b - C.a) / 2 * Chebyshev.node n k) = q.1.eval (Chebyshev.node n k) := by
        rw [hp, inT, eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_C, add_sub_cancel_left,
          inv_mul_cancel_left₀ l0]
      rw [e]; exact atn k hk
    have err := (radial_bound a0 ab b1 L0p rcp (by omega : 1 ≤ n) (rho0 M) ρ1 use p pdeg atp t tmem).1
    change |p.eval t - _| ≤ boundAt C.L0 C.rc 0 0 pd n C.a C.b (rho0 M) at err
    set e := boundAt C.L0 C.rc 0 0 pd n C.a C.b (rho0 M) with he
    set D := max (radialDen C.L0 C.rc C.a) (radialDen C.L0 C.rc C.b) with hD
    have D0 : 0 < D := lt_of_lt_of_le (radialDen_pos L0p rcp C.a) (le_max_left _ _)
    have X := (bound e D b0 (by linarith) ⟨le_rfl, by linarith⟩).2
    rw [pow_zero, pow_zero, one_mul, one_mul, div_div_eq_mul_div, div_one] at X
    have dle : radialDen C.L0 C.rc t ≤ D := radialDen_le ab tmem (le_max_left _ _) (le_max_right _ _)
    have h1 : e * radialDen C.L0 C.rc t ^ pd ≤ 716 * 10 ^ 8 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ den.le dle _) b0).trans (X.trans (by norm_num))
    have h2 : e ≤ 716 * 10 ^ 8 * radialOm C.L0 C.rc 0 0 pd t := by
      rw [om, mul_one_div, le_div_iff₀ (pow_pos den _)]
      exact h1
    have h3 : (1 : ℝ) * radialOm C.L0 C.rc 0 0 pd t ≤ 4 * 10 ^ 8 * radialOm C.L0 C.rc 0 0 pd t :=
      mul_le_mul_of_nonneg_right (by norm_num) om0.le
    have h4 := abs_sub_abs_le_abs_sub (p.eval t) (radialOm C.L0 C.rc 0 0 pd t)
    rw [abs_of_pos om0] at h4
    linarith
  obtain ⟨r1, om0⟩ := ratio
  -- the other factors
  have s1 : 1 / 10 ^ 5 ≤ 1 - t := le_trans (by linarith [facts.1]) (show 1 - C.b ≤ 1 - t by linarith [tmem.2])
  have s0 : 0 < 1 - t := lt_of_lt_of_le (by norm_num) s1
  have t0 : 0 ≤ t := a0.trans tmem.1
  have sa : 1 - C.a ≤ 151 / 100 * (1 - t) := facts.2.1.trans (by linarith [tmem.2])
  have a1 : 0 < 1 - C.a := by linarith [tmem.1]
  have w0 : 0 ≤ weightOn C.a C.b C.ct i := mul_nonneg (by linarith) (C.gauss_t.pos i).le
  have w1 : weightOn C.a C.b C.ct i ≤ 0.51 * (1 - t) :=
    (mul_le_of_le_one_right (by linarith) (gauss_weight_le C.gauss_t i)).trans wid
  have v0 : 0 ≤ radialVol C.L0 t := by
    unfold radialVol; positivity
  have v1 : radialVol C.L0 t ≤ 10 ^ 6 / (1 - t) ^ 4 := by
    unfold radialVol
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg s0.le _)
    have h1 : C.L0 ^ 3 ≤ 100 ^ 3 := pow_le_pow_left₀ L0p.le C.L0_hi 3
    have h2 : t ^ 2 ≤ 1 := pow_le_one₀ t0 (by linarith)
    exact (mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have e0 : (0 : ℝ) = 0 := rfl
  show |weightOn C.a C.b C.ct i * radialVol C.L0 t * (p.eval t + _) / radialOm C.L0 C.rc 0 0 pd t| ≤ _
  rw [if_pos rfl, add_zero, abs_div, abs_mul, abs_mul, abs_of_nonneg w0, abs_of_nonneg v0, abs_of_pos om0,
    div_le_iff₀ om0]
  have m := mul_le_mul (mul_le_mul w1 v1 v0 (by positivity)) r1 (abs_nonneg _) (by positivity)
  refine m.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ om0.le
  have e : 0.51 * (1 - t) * (10 ^ 6 / (1 - t) ^ 4) * (72 * 10 ^ 9) = 36720 * 10 ^ 12 / (1 - t) ^ 3 := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ (pow_pos s0 _) (pow_pos a1 _)]
  have c : (1 - C.a) ^ 3 ≤ (151 / 100) ^ 3 * (1 - t) ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ a1.le sa 3
  refine (mul_le_mul_of_nonneg_left c (by norm_num)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg s0.le _)

/-- **Part B, first statement** (`WeightStatement`). -/
theorem weight_statement : WeightStatement := by
  rintro M C w ⟨pd, n, nx, colt, Et, colx, Ex, pd4, n8, ht, hx, nt, nx', it, ix, e⟩
  have s := width_pos C
  have a1 : 0 < 1 - C.a := lt_of_lt_of_le (by norm_num) s.1
  have s3 : 0 < (1 - C.a) ^ 3 := pow_pos a1 _
  have big1 : 1 ≤ 10 ^ 17 / (1 - C.a) ^ 3 := by
    rw [le_div_iff₀ s3, one_mul]
    exact (pow_le_one₀ a1.le s.2).trans (by norm_num)
  have up : 10 ^ 17 / (1 - C.a) ^ 3 ≤ 10 ^ 32 := by
    have h : (1 / 10 ^ 5 : ℝ) ^ 3 ≤ (1 - C.a) ^ 3 := pow_le_pow_left₀ (by norm_num) s.1 3
    rw [div_le_iff₀ s3]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left h (by norm_num))
  set Q := 10 ^ 17 / (1 - C.a) ^ 3 with hQ
  have split : ∀ k : ℝ, k / (1 - C.a) ^ 3 = k / 10 ^ 17 * Q := fun k => by rw [hQ]; ring
  have Q0 : 0 ≤ Q := le_trans zero_le_one big1
  have big17 : 10 ^ 17 ≤ Q := by
    rw [hQ, le_div_iff₀ s3]
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ a1.le s.2)
  -- the radial ball
  have A : BoundR (colt it) (135 / 100 * Q) := by
    obtain ⟨x, col, bx⟩ := radial_exact M C pd4 n8 ht it
    rw [split] at bx
    have v := mid_le col (nt it) bx
    refine (nt it).size (C := 135 / 100 * Q) v ?_
    have t : (103 : ℝ) / 100 * (1 / 10 ^ 190) + 1 / 10 ^ 190 ≤ 1 / 10 ^ 100 := by norm_num
    have t' : (1 : ℝ) / 10 ^ 100 ≤ 1 / 10 ^ 3 := by norm_num
    norm_num only at bx v ⊢
    linarith
  -- the angular ball
  have B : BoundR (colx ix) (107 / 100) := by
    have cc : C.c ∈ C.m.common_x := C.tested.sub_x C.cell_x.1
    have dd : C.d ∈ C.m.common_x := C.tested.sub_x C.cell_x.2.1
    have cd := C.cell_x.2.2.1
    have w1 : C.d - C.c ≤ 1 := by
      linarith [(C.tested.range_x _ cc).1, (C.tested.range_x _ dd).2]
    rw [angular_weights_on_cell_def] at hx
    obtain ⟨⟨⟩, -, hx⟩ := hx
    rw [if_pos ⟨rfl, rfl⟩] at hx
    obtain ⟨col, hcol, out⟩ := hx
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
    have bx : |weightOn C.c C.d C.cx ix| ≤ 1 := by
      unfold weightOn
      rw [abs_of_nonneg (mul_nonneg (by linarith) (C.gauss_x.pos ix).le)]
      exact (mul_le_of_le_one_right (by linarith) (gauss_weight_le C.gauss_x ix)).trans w1
    have v := mid_le (column_contract M (hcol ix)) (nx' ix) bx
    refine (nx' ix).size v ?_
    have t : (103 : ℝ) / 100 * (1 / 10 ^ 190) + 1 / 10 ^ 190 ≤ 1 / 10 ^ 100 := by norm_num
    have t' : (1 : ℝ) / 10 ^ 100 ≤ 1 / 10 ^ 3 := by norm_num
    linarith
  have p4 := P400_ge
  have h := mul_RR_size M A B (le_trans (by linarith : 135 / 100 * Q ≤ 10 ^ 120) p4)
    (le_trans (by norm_num : (107 : ℝ) / 100 ≤ 10 ^ 120) p4)
  have ew : w = ball_mul_RR M (colt it) (colx ix) := e
  rw [ew]
  refine Bnd.mono (k := .real) h ?_
  have gl := grow_le
  have tl := tiny_le
  have g0 := grow_pos
  have h1 : grow * (135 / 100 * Q * (107 / 100)) ≤ 1.45 * Q := by
    have := mul_le_mul_of_nonneg_right gl (show (0 : ℝ) ≤ 135 / 100 * Q * (107 / 100) by positivity)
    linarith
  have h2 : tiny * (1 + 135 / 100 * Q + 107 / 100) ≤ 1 := by
    have m := mul_le_mul tl (show 1 + 135 / 100 * Q + 107 / 100 ≤ 10 ^ 33 by linarith)
      (by positivity) (by positivity)
    exact m.trans (by norm_num)
  have e2 : 2 * 10 ^ 17 / (1 - C.a) ^ 3 = 2 * Q := by rw [hQ]; ring
  rw [e2]
  linarith

end Common.Lengths.PartB
