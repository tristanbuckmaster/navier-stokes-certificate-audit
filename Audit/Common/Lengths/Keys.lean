import Audit.Common.Lengths.Spherical

/-!
# The values of one key

Page: `Common/Lengths.md`, section 5 ("the values of one key"). Theorem: `Common.Lengths.values_of_one_key`.

Nothing here assumes a size of a jet, a slot or `eta`. What is assumed (`KeyData`):
* the tests of the data: cells of a tested grid, `3 ≤ m ≤ 20`, `|j₁|, |j₂| ≤ 100`, coefficients with real and imaginary
  part at most `5·10⁵`, the exponents;
* the tables of the basis are made as `XTable`, `TTable` say (narrow balls of Arb, `CellGrid.table`, finite `eta`);
* **L4**: the balls of the node values are narrow (`Narrow`);
* the radii of the two inverses `1/q`, `1/r` are finite;
* `48 · S ≤ 32764` for the `S` scalars of the key (the limit of a kernel argument).

The formulas are those of `Formulas.lean`, written by hand from the program (no `Denotes` theorem).
The numbers are cruder than the page: velocity `3·10²⁶ s^{1+e}`, `R·curl` `2·10³⁴ s^{1+e}`, slots 12 to 14
`10⁶² s^{1+e}`, their `κ`-part `10²⁹ s^{1+e}`, with `s = 1 - t`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables

namespace Common.Lengths

/-! ### The cell -/

/-- A tested grid, a cell of class 0 in `t`, a cell in `x`, the two rules of Gauss and the three numbers `L₀`, `r_c`,
`β` of the data (section 2, a). -/
structure Cell where
  m : Meshes
  tested : Tested m
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  cell_t : IsCell m.grid_t a b
  inner : m.cls a b = 0
  cell_x : IsCell m.fields_x c d
  Nt : ℕ
  Nx : ℕ
  yt : Fin Nt → ℝ
  ct : Fin Nt → ℝ
  yx : Fin Nx → ℝ
  cx : Fin Nx → ℝ
  gauss_t : GaussRule01 Nt yt ct
  gauss_x : GaussRule01 Nx yx cx
  Nt_le : Nt ≤ 144
  Nx_le : Nx ≤ 128
  L0 : ℝ
  rc : ℝ
  β : ℝ
  L0_lo : 10 ≤ L0
  L0_hi : L0 ≤ 100
  rc_lo : 10 ≤ rc
  rc_hi : rc ≤ 200
  β_lo : 0 < β
  β_hi : β ≤ 40

namespace Cell

variable (C : Cell)

/-- The nodes in `t` and in `x`. -/
def t (it : Fin C.Nt) : ℝ := nodeOn C.a C.b C.yt it
def x (ix : Fin C.Nx) : ℝ := nodeOn C.c C.d C.yx ix

/-- `R = L₀ t / (1 - t)`, and the two numbers of `orbit/cell_grid.py:58-65`. -/
noncomputable def R (it : Fin C.Nt) : ℝ := C.L0 * C.t it / (1 - C.t it)
noncomputable def cc (it : Fin C.Nt) : ℝ := C.R it ^ 2 / (C.R it ^ 2 + C.rc ^ 2)
noncomputable def ee (it : Fin C.Nt) : ℝ := C.rc ^ 2 / (C.R it ^ 2 + C.rc ^ 2)

lemma cell_facts : C.b ≤ 1 - 1 / 10 ^ 5 ∧ 1 - C.a ≤ 151 / 100 * (1 - C.b) ∧ (∀ it, C.t it ∈ Set.Icc C.a C.b) := by
  have h := nodes C.m C.tested C.cell_t C.inner C.cell_x C.gauss_t C.gauss_x C.Nt_le C.Nx_le C.L0_lo C.L0_hi
  have ab := C.cell_t.2.2.1
  refine ⟨?_, ?_, fun it => ?_⟩
  · refine h.1.1.trans (le_of_eq ?_); norm_num
  · have w := h.1.2.2.2 C.b ⟨ab.le, le_rfl⟩
    norm_num at w ⊢
    linarith
  · have y := C.gauss_t.mem it
    have y0 : 0 ≤ C.yt it := y.1.le
    have y1 : C.yt it ≤ 1 := y.2.le
    have w : 0 ≤ C.b - C.a := by linarith
    have m0 := mul_nonneg w y0
    have m1 := mul_le_of_le_one_right w y1
    unfold t nodeOn
    exact ⟨by linarith, by linarith⟩

lemma t_facts (it : Fin C.Nt) : 0 ≤ C.t it ∧ 1 / 10 ^ 5 ≤ 1 - C.t it ∧ 1 - C.t it ≤ 1 ∧ 0 < C.R it ∧
    1 / C.R it ≤ 84 * 10 ^ 5 * (1 - C.t it) ∧ C.R it ≤ 100 / (1 - C.t it) := by
  have h := (nodes C.m C.tested C.cell_t C.inner C.cell_x C.gauss_t C.gauss_x C.Nt_le C.Nx_le C.L0_lo C.L0_hi).2.1 it
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := h
  have t0 : (0 : ℝ) ≤ nodeOn C.a C.b C.yt it := le_trans (by norm_num) h1
  refine ⟨t0, ?_, ?_, h4, ?_, h6⟩
  · refine le_trans (le_of_eq ?_) h2; norm_num
  · unfold t; linarith
  · refine h5.trans (le_of_eq ?_); unfold t; norm_num

lemma x_facts (ix : Fin C.Nx) : 0 ≤ C.x ix ∧ C.x ix < 1 ∧ 0 < 1 - C.x ix ^ 2 ∧ 1 / (1 - C.x ix ^ 2) ≤ 166 * 10 ^ 6 := by
  have h := (nodes C.m C.tested C.cell_t C.inner C.cell_x C.gauss_t C.gauss_x C.Nt_le C.Nx_le C.L0_lo C.L0_hi).2.2 ix
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, h4.trans (le_of_eq (by norm_num))⟩

end Cell

/-! ### The balls of a node and of a key -/

/-- **L4**: a ball of Arb of the number `v` stored as a ball whose radius is at most `|v|/100` (the program's is about
`2⁻⁶⁰ |v|`), with small low word, that encloses `v`. -/
def Narrow (a : RealBall) (v : ℝ) : Prop :=
  a.hi.IsFin ∧ a.lo.IsFin ∧ a.rad.IsFin ∧ 0 ≤ a.rad.val ∧ a.rad.val ≤ |v| / 100 + 1 / 10 ^ 200 ∧
    |a.lo.val| ≤ u * |a.hi.val| ∧ |v - (a.hi.val + a.lo.val)| ≤ a.rad.val

lemma Narrow.size {a : RealBall} {v V C : ℝ} (h : Narrow a v) (hv : |v| ≤ V) (hC : 103 / 100 * V + 1 / 10 ^ 190 ≤ C) :
    Bnd (k := .real) a C := by
  obtain ⟨f1, f2, f3, r0, r1, low, err⟩ := h
  refine ⟨f1, f2, f3, r0, ?_⟩
  unfold sizeR
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have V0 : 0 ≤ V := le_trans (abs_nonneg _) hv
  have r : a.rad.val ≤ V / 100 + 1 / 10 ^ 200 := by linarith
  have s : |a.hi.val + a.lo.val| ≤ |v| + a.rad.val := by
    have h1 := abs_sub_abs_le_abs_sub (a.hi.val + a.lo.val) v
    rw [abs_sub_comm] at h1
    linarith
  have h2 : |a.hi.val| - |a.lo.val| ≤ |a.hi.val + a.lo.val| := by
    have := abs_sub_abs_le_abs_add a.hi.val a.lo.val
    linarith
  have hh : |a.hi.val| * (1 - u) ≤ |v| + a.rad.val := by
    have : |a.hi.val| * (1 - u) = |a.hi.val| - u * |a.hi.val| := by ring
    linarith
  have hh0 := abs_nonneg a.hi.val
  have hu : u * |a.hi.val| ≤ 1 / 10 ^ 6 * |a.hi.val| := mul_le_mul_of_nonneg_right u1 hh0
  have e : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 195 := by norm_num
  have e' : (3 : ℝ) * (1 / 10 ^ 195) ≤ 1 / 10 ^ 190 := by norm_num
  linarith

/-- What is assumed of the balls of a node and a key: they are narrow balls of the exact numbers, and the radii of the
two inverses are finite. -/
structure NodeData (M : ArithModel) (C : Cell) (it : Fin C.Nt) (ix : Fin C.Nx) (j1 j2 : ℤ) (mm : ℕ)
    (n : NodeBalls) : Prop where
  q : Narrow n.q (1 - C.x ix ^ 2)
  x : Narrow n.x (C.x ix)
  r : Narrow n.r (C.R it)
  K : Narrow n.K (C.β * C.cc it)
  K1 : Narrow n.K1 (2 * C.β * C.cc it * C.ee it)
  K2 : Narrow n.K2 (4 * C.β * (C.ee it - C.cc it) * C.cc it * C.ee it)
  Z0 : Narrow n.Z0 (C.β * C.ee it)
  ki : j1 + j2 ≠ 0 → Narrow n.ki (1 / ((mm : ℝ) * (j1 + j2)))
  qinv : (ball_inv M n.q).rad.IsFin
  rinv : (ball_inv M n.r).rad.IsFin

/-- A scalar of a key with the exponent `e` (0: state and tangent, 1: force, 2: adjoint). `low`: the exponent of
`1 - t` that the data test gives; or all coefficients are 0. The second case is the scalar of another field of the same
batch: the linear tables compute tangents, forces and adjoints in one batch (`orbit/box.py:811`), with the signatures
of all. -/
structure ScalarData (M : ArithModel) (C : Cell) (e : ℕ) (s : Scalar C.Nt C.Nx) : Prop where
  nt0 : 0 < s.nt
  nx0 : 0 < s.nx
  ttable : TTable M C.a C.b s.e1 C.t s.Bt
  xtable : XTable M s.Bx
  low : (∀ p j, s.re p j = 0 ∧ s.im p j = 0) ∨ (1 + e ≤ s.e1 ∧ (s.name = .omega → 2 + e ≤ s.e1))
  high : s.e1 ≤ 4
  coeff : ∀ p j, |s.re p j| ≤ 500000 ∧ |s.im p j| ≤ 500000

/-- One key: its indices, the exponent, the balls and the scalars. -/
structure Key (Nt Nx : ℕ) where
  mm : ℕ
  j1 : ℤ
  j2 : ℤ
  e : ℕ
  node : NodeBalls
  scalars : List (Scalar Nt Nx)

structure KeyData (M : ArithModel) (C : Cell) (it : Fin C.Nt) (ix : Fin C.Nx) (K : Key C.Nt C.Nx) : Prop where
  m_lo : 3 ≤ K.mm
  m_hi : K.mm ≤ 20
  j1 : |K.j1| ≤ 100
  j2 : |K.j2| ≤ 100
  e : K.e ≤ 2
  node : NodeData M C it ix K.j1 K.j2 K.mm K.node
  argument : 48 * K.scalars.length ≤ 32764
  scalars : ∀ s ∈ K.scalars, ScalarData M C K.e s

/-! ### The values -/

namespace Key

variable (M : ArithModel) (kl : Bool) {Nt Nx : ℕ} (K : Key Nt Nx) (it : Fin Nt) (ix : Fin Nx)

/-- The numbers `w = j₁ - j₂` and `k = m (j₁ + j₂)`. -/
noncomputable def wb : BallOf .real := numBall M ((K.j1 : ℝ) - K.j2)
noncomputable def kb : BallOf .real := numBall M ((K.mm : ℝ) * ((K.j1 : ℝ) + K.j2))

/-- Lines 97-100: `s₀, s₁, s₂`, `z` and the coefficient `z'` of `κ` in `z`. -/
noncomputable def s0 : BallOf .complex := BallOf.timesI (BallOf.mul M K.node.K (K.wb M))
noncomputable def s1 : BallOf .complex := BallOf.timesI (BallOf.mul M K.node.K1 (K.wb M))
noncomputable def s2 : BallOf .complex := BallOf.timesI (BallOf.mul M K.node.K2 (K.wb M))
noncomputable def z : BallOf .complex :=
  BallOf.neg (BallOf.scale2 M kl (half M) (BallOf.timesI (BallOf.mul M K.node.Z0 (K.wb M))))
noncomputable def zk : BallOf .complex := BallOf.neg (BallOf.scale2 M kl (half M) (BallOf.timesI (K.wb M)))

/-- The jets of one scalar with the phase, at order `b`. -/
noncomputable def jets (s : Scalar Nt Nx) (b : Fin 4) : Fin 7 → BallOf .complex :=
  phased M kl (K.s0 M) (K.s1 M) (K.s2 M) (K.z M kl) (fun a => jet M s it ix a b)

noncomputable def jetsK (s : Scalar Nt Nx) (b : Fin 4) : Fin 3 → BallOf .complex :=
  phasedK M (K.zk M kl) (K.s0 M) (fun a => jet M s it ix a b)

/-- The scalars of one name. -/
def named (n : Name) : List (Scalar Nt Nx) := K.scalars.filter fun s => decide (s.name = n)

/-- `f[a][b]`: the sum over the scalars of the name. -/
noncomputable def F (n : Name) (a b : ℕ) : BallOf .complex :=
  if h : a < 7 ∧ b < 4 then fsum M ((K.named n).map fun s => K.jets M kl it ix s ⟨b, h.2⟩ ⟨a, h.1⟩) else zeroC

/-- The same for the coefficient of `κ`, rows 4, 5, 6. -/
noncomputable def G (n : Name) (a b : ℕ) : BallOf .complex :=
  if h : (4 ≤ a ∧ a < 7) ∧ b < 4 then
    fsum M ((K.named n).map fun s => K.jetsK M kl it ix s ⟨b, h.2⟩ ⟨a - 4, by omega⟩) else zeroC

/-- `i k`; the formal zero for `k = 0`. -/
noncomputable def ik : BallOf .complex := if K.j1 + K.j2 = 0 then zeroC else BallOf.timesI (K.kb M)

noncomputable def values : Values :=
  if K.j1 + K.j2 = 0 then values0 M kl K.node.q K.node.x K.node.r (K.F M kl it ix)
  else values1 M kl K.node.q K.node.x K.node.ki (K.F M kl it ix)

/-- Slots 0 to 2. -/
noncomputable def vel (i : Fin 3) : BallOf .complex := velocity (K.values M kl it ix) i

/-- Slots 3 to 5. -/
noncomputable def rcurl (i : Fin 3) : BallOf .complex :=
  curl M K.node.q K.node.x (ball_inv M K.node.q) (K.ik M) (K.values M kl it ix) i

/-- Slots 12 to 14. -/
noncomputable def slot (i : Fin 3) : BallOf .complex :=
  full M K.node.q K.node.x (ball_inv M K.node.q) (ball_inv M K.node.r) (K.ik M) (K.values M kl it ix)
    (K.F M kl it ix .pres 0 0) (K.F M kl it ix .pres 1 0) (K.F M kl it ix .pres 0 1) i

/-- The coefficient of `κ` in slots 12 to 14. -/
noncomputable def kslot (i : Fin 3) : BallOf .complex :=
  if K.j1 + K.j2 = 0 then timed0 M kl K.node.q K.node.x K.node.r (K.G M kl it ix) i
  else timed1 M kl K.node.q K.node.x K.node.ki (K.G M kl it ix) i

end Key

/-- The power `s^{1+e}`, `s = 1 - t`. -/
noncomputable def sig (C : Cell) (it : Fin C.Nt) (e : ℕ) : ℝ := (1 - C.t it) ^ (1 + e)

lemma sig_range (C : Cell) (it : Fin C.Nt) {e : ℕ} (e2 : e ≤ 2) : 1 / 10 ^ 15 ≤ sig C it e ∧ sig C it e ≤ 1 := by
  obtain ⟨-, s5, s1, -⟩ := C.t_facts it
  have s0 : 0 ≤ 1 - C.t it := le_trans (by norm_num) s5
  refine ⟨?_, pow_le_one₀ s0 s1⟩
  have h1 : (1 / 10 ^ 5 : ℝ) ^ 3 ≤ (1 - C.t it) ^ 3 := pow_le_pow_left₀ (by norm_num) s5 3
  have h2 : (1 - C.t it) ^ 3 ≤ (1 - C.t it) ^ (1 + e) := pow_le_pow_of_le_one s0 s1 (by omega)
  exact le_trans (by norm_num) (h1.trans h2)

/-! ### The phase -/

section
variable (M : ArithModel) (kl : Bool)

private lemma phased_size {s0 s1 s2 z : BallOf .complex} {S : Fin 7 → BallOf .complex} {τ B : ℝ}
    (G : 1 / 10 ^ 30 ≤ τ) (G1 : τ ≤ 1) (h0 : Bnd s0 (10 ^ 4)) (h1 : Bnd s1 (10 ^ 4)) (h2 : Bnd s2 (10 ^ 4))
    (hz : Bnd z (10 ^ 4)) (B1 : 1 ≤ B) (BT : B ≤ 10 ^ 23)
    (hS : ∀ a, Bnd (S a) (31 * 10 ^ 14 * 1250000 ^ rowOrder a * B * τ)) (a : Fin 7) :
    Bnd (phased M kl s0 s1 s2 z S a) (Fa a / 683 * B * τ) := by
  have v0 : Bnd (S 0) (31 * 10 ^ 14 * B * τ) := by
    refine (hS 0).mono (le_of_eq ?_); rw [show rowOrder 0 = 0 from rfl]; ring
  have v1 : Bnd (S 1) (3875 * 10 ^ 18 * B * τ) := by
    refine (hS 1).mono (le_of_eq ?_); rw [show rowOrder 1 = 1 from rfl]; ring
  have v2 : Bnd (S 2) (484375 * 10 ^ 22 * B * τ) := by
    refine (hS 2).mono (le_of_eq ?_); rw [show rowOrder 2 = 2 from rfl]; ring
  have v3 : Bnd (S 3) (60546875 * 10 ^ 26 * B * τ) := by
    refine (hS 3).mono (le_of_eq ?_); rw [show rowOrder 3 = 3 from rfl]; ring
  have v4 : Bnd (S 4) (3875 * 10 ^ 18 * B * τ) := by
    refine (hS 4).mono (le_of_eq ?_); rw [show rowOrder 4 = 1 from rfl]; ring
  have v5 : Bnd (S 5) (484375 * 10 ^ 22 * B * τ) := by
    refine (hS 5).mono (le_of_eq ?_); rw [show rowOrder 5 = 2 from rfl]; ring
  have v6 : Bnd (S 6) (3875 * 10 ^ 18 * B * τ) := by
    refine (hS 6).mono (le_of_eq ?_); rw [show rowOrder 6 = 1 from rfl]; ring
  have B0 : 0 ≤ B := le_trans zero_le_one B1
  have three : Bnd (k := .real) (numBall M 3) 4 := numb M (X := 3) (by norm_num) (by norm_num) (by norm_num)
  have ss : Bnd (BallOf.mul M s0 s0) (102 * 10 ^ 6) :=
    nmul M h0 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s1ss : Bnd (BallOf.add M s1 (BallOf.mul M s0 s0)) (104 * 10 ^ 6) :=
    nadd M h1 ss (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have P1 : Bnd (BallOf.add M (S 1) (BallOf.mul M s0 (S 0))) (42 * 10 ^ 20 * B * τ) := by
    have m := smul M G G1 h0 v0 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 314 * 10 ^ 17 * B) (by linarith)
    exact vadd M G G1 v1 m (by linarith) (by linarith) (by linarith) (by linarith)
  have zS0 := smul M G G1 hz v0 (by norm_num) (by norm_num) (by linarith) (by linarith)
    (c₃ := 314 * 10 ^ 17 * B) (by linarith)
  have P4 : Bnd (BallOf.add M (S 4) (BallOf.mul M z (S 0))) (42 * 10 ^ 20 * B * τ) :=
    vadd M G G1 v4 zS0 (by linarith) (by linarith) (by linarith) (by linarith)
  fin_cases a
  · change Bnd (S 0) (Fa 0 / 683 * B * τ)
    refine v0.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) (le_trans (by norm_num) G))
    simp only [Fa]; norm_num
  · change Bnd (BallOf.add M (S 1) (BallOf.mul M s0 (S 0))) (Fa 1 / 683 * B * τ)
    refine P1.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) (le_trans (by norm_num) G))
    simp only [Fa]; norm_num
  · change Bnd (BallOf.add M (BallOf.add M (S 2) (BallOf.mul M (BallOf.scale2 M kl (two M) s0) (S 1)))
      (BallOf.mul M (BallOf.add M s1 (BallOf.mul M s0 s0)) (S 0))) (Fa 2 / 683 * B * τ)
    have tw : Bnd (BallOf.scale2 M kl (two M) s0) (21 * 10 ^ 3) :=
      ntwo M kl h0 (by norm_num) (by norm_num) (by norm_num)
    have m1 := smul M G G1 tw v1 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 83 * 10 ^ 24 * B) (by linarith)
    have m2 := smul M G G1 s1ss v0 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 33 * 10 ^ 22 * B) (by linarith)
    have a1 := vadd M G G1 v2 m1 (by linarith) (by linarith) (c₃ := 498 * 10 ^ 25 * B) (by linarith) (by linarith)
    have a2 := vadd M G G1 a1 m2 (by linarith) (by linarith) (c₃ := 52 * 10 ^ 26 * B) (by linarith) (by linarith)
    refine a2.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) (le_trans (by norm_num) G))
    simp only [Fa]; norm_num
  · change Bnd (BallOf.add M (BallOf.add M (BallOf.add M (S 3)
      (BallOf.mul M (BallOf.mul M (numBall M 3 : BallOf .real) s0) (S 2)))
      (BallOf.mul M (BallOf.mul M (numBall M 3 : BallOf .real) (BallOf.add M s1 (BallOf.mul M s0 s0))) (S 1)))
      (BallOf.mul M (BallOf.add M (BallOf.add M s2 (BallOf.mul M (BallOf.mul M (numBall M 3 : BallOf .real) s0) s1))
        (BallOf.mul M (BallOf.mul M s0 s0) s0)) (S 0))) (Fa 3 / 683 * B * τ)
    have ts : Bnd (BallOf.mul M (numBall M 3 : BallOf .real) s0) (41 * 10 ^ 3) :=
      nmul M three h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have tss : Bnd (BallOf.mul M (numBall M 3 : BallOf .real) (BallOf.add M s1 (BallOf.mul M s0 s0))) (43 * 10 ^ 7) :=
      nmul M three s1ss (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have tsn : Bnd (BallOf.mul M (BallOf.mul M (numBall M 3 : BallOf .real) s0) s1) (42 * 10 ^ 7) :=
      nmul M ts h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have n1 : Bnd (BallOf.add M s2 (BallOf.mul M (BallOf.mul M (numBall M 3 : BallOf .real) s0) s1)) (43 * 10 ^ 7) :=
      nadd M h2 tsn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have n2 : Bnd (BallOf.mul M (BallOf.mul M s0 s0) s0) (104 * 10 ^ 10) :=
      nmul M ss h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have n3 : Bnd (BallOf.add M (BallOf.add M s2 (BallOf.mul M (BallOf.mul M (numBall M 3 : BallOf .real) s0) s1))
        (BallOf.mul M (BallOf.mul M s0 s0) s0)) (106 * 10 ^ 10) :=
      nadd M n1 n2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have m1 := smul M G G1 ts v2 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 21 * 10 ^ 31 * B) (by linarith)
    have m2 := smul M G G1 tss v1 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 17 * 10 ^ 29 * B) (by linarith)
    have m3 := smul M G G1 n3 v0 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 34 * 10 ^ 26 * B) (by linarith)
    have a1 := vadd M G G1 v3 m1 (by linarith) (by linarith) (c₃ := 633 * 10 ^ 31 * B) (by linarith) (by linarith)
    have a2 := vadd M G G1 a1 m2 (by linarith) (by linarith) (c₃ := 64 * 10 ^ 32 * B) (by linarith) (by linarith)
    have a3 := vadd M G G1 a2 m3 (by linarith) (by linarith) (c₃ := 7 * 10 ^ 33 * B) (by linarith) (by linarith)
    refine a3.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) (le_trans (by norm_num) G))
    simp only [Fa]; norm_num
  · change Bnd (BallOf.add M (S 4) (BallOf.mul M z (S 0))) (Fa 4 / 683 * B * τ)
    refine P4.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) (le_trans (by norm_num) G))
    simp only [Fa]; norm_num
  · change Bnd (BallOf.add M (BallOf.add M (BallOf.add M (S 5) (BallOf.mul M s0 (S 4)))
      (BallOf.mul M z (BallOf.add M (S 1) (BallOf.mul M s0 (S 0)))))
      (BallOf.mul M (BallOf.scale2 M kl (half M) s1) (S 0))) (Fa 5 / 683 * B * τ)
    have hs1 : Bnd (BallOf.scale2 M kl (half M) s1) (51 * 10 ^ 2) :=
      nhalf M kl h1 (by norm_num) (by norm_num) (by norm_num)
    have m1 := smul M G G1 h0 v4 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 4 * 10 ^ 25 * B) (by linarith)
    have m2 := smul M G G1 hz P1 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 43 * 10 ^ 24 * B) (by linarith)
    have m3 := smul M G G1 hs1 v0 (by norm_num) (by norm_num) (by linarith) (by linarith)
      (c₃ := 16 * 10 ^ 18 * B) (by linarith)
    have a1 := vadd M G G1 v5 m1 (by linarith) (by linarith) (c₃ := 494 * 10 ^ 25 * B) (by linarith) (by linarith)
    have a2 := vadd M G G1 a1 m2 (by linarith) (by linarith) (c₃ := 504 * 10 ^ 25 * B) (by linarith) (by linarith)
    have a3 := vadd M G G1 a2 m3 (by linarith) (by linarith) (c₃ := 52 * 10 ^ 26 * B) (by linarith) (by linarith)
    refine a3.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) (le_trans (by norm_num) G))
    simp only [Fa]; norm_num
  · change Bnd (BallOf.add M (S 6) (BallOf.mul M z (S 0))) (Fa 6 / 683 * B * τ)
    have P6 : Bnd (BallOf.add M (S 6) (BallOf.mul M z (S 0))) (42 * 10 ^ 20 * B * τ) :=
      vadd M G G1 v6 zS0 (by linarith) (by linarith) (by linarith) (by linarith)
    refine P6.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ B0) (le_trans (by norm_num) G))
    simp only [Fa]; norm_num

private lemma phasedK_size {zk s0 : BallOf .complex} {S : Fin 7 → BallOf .complex} {τ B : ℝ}
    (G : 1 / 10 ^ 30 ≤ τ) (G1 : τ ≤ 1) (h0 : Bnd s0 (10 ^ 4)) (hz : Bnd zk 105) (B1 : 1 ≤ B) (BT : B ≤ 10 ^ 23)
    (hS : ∀ a, Bnd (S a) (31 * 10 ^ 14 * 1250000 ^ rowOrder a * B * τ)) (i : Fin 3) :
    Bnd (phasedK M zk s0 S i) ((if i = 1 then 45 * 10 ^ 22 else 33 * 10 ^ 16) * B * τ) := by
  have v0 : Bnd (S 0) (31 * 10 ^ 14 * B * τ) := by
    refine (hS 0).mono (le_of_eq ?_); rw [show rowOrder 0 = 0 from rfl]; ring
  have v1 : Bnd (S 1) (3875 * 10 ^ 18 * B * τ) := by
    refine (hS 1).mono (le_of_eq ?_); rw [show rowOrder 1 = 1 from rfl]; ring
  have zS0 := smul M G G1 hz v0 (by norm_num) (by norm_num) (by linarith) (by linarith)
    (c₃ := 33 * 10 ^ 16 * B) (by linarith)
  have m := smul M G G1 h0 v0 (by norm_num) (by norm_num) (by linarith) (by linarith)
    (c₃ := 314 * 10 ^ 17 * B) (by linarith)
  have P1 : Bnd (BallOf.add M (S 1) (BallOf.mul M s0 (S 0))) (42 * 10 ^ 20 * B * τ) :=
    vadd M G G1 v1 m (by linarith) (by linarith) (by linarith) (by linarith)
  have zP1 := smul M G G1 hz P1 (by norm_num) (by norm_num) (by linarith) (by linarith)
    (c₃ := 45 * 10 ^ 22 * B) (by linarith)
  fin_cases i
  · change Bnd (BallOf.mul M zk (S 0)) (33 * 10 ^ 16 * B * τ); exact zS0
  · change Bnd (BallOf.mul M zk (BallOf.add M (S 1) (BallOf.mul M s0 (S 0)))) (45 * 10 ^ 22 * B * τ); exact zP1
  · change Bnd (BallOf.mul M zk (S 0)) (33 * 10 ^ 16 * B * τ); exact zS0

end

/-! ### The slots from the velocity -/

private lemma slots_size (M : ArithModel) {q x qinv rinv : BallOf .real} {ik : BallOf .complex} {v : Values}
    {P00 P10 P01 : BallOf .complex} {σ N uA uB : ℝ} (G : 1 / 10 ^ 30 ≤ σ) (G1 : σ ≤ 1) (hq : Bnd q (105 / 100))
    (hx : Bnd x (105 / 100)) (hqi : Bnd qinv (10 ^ 9)) (hri : Bnd rinv (3 * 10 ^ 7)) (hik : Bnd ik N) (N0 : 0 ≤ N)
    (NT : N ≤ 4050) (A1 : 1 ≤ uA) (AT : uA ≤ 2 * 10 ^ 26) (B1 : 1 ≤ uB) (BT : uB ≤ 2 * 10 ^ 32)
    (NA : N * uA ≤ 9 * 10 ^ 21) (NB : N * uB ≤ 12 * 10 ^ 27) (h : VB v σ uA uB)
    (p00 : Bnd P00 (22 * 10 ^ 17 * σ)) (p10 : Bnd P10 (3 * 10 ^ 24 * σ)) (p01 : Bnd P01 (56 * 10 ^ 24 * σ))
    (i : Fin 3) :
    Bnd (velocity v i) (3 * 10 ^ 26 * σ) ∧ Bnd (curl M q x qinv ik v i) (2 * 10 ^ 34 * σ) ∧
      Bnd (full M q x qinv rinv ik v P00 P10 P01 i) (10 ^ 62 * σ) := by
  have s0 : 0 ≤ σ := le_trans (by norm_num) G
  have NT' : N ≤ 10 ^ 20 := NT.trans (by norm_num)
  have big : (10 : ℝ) ^ 90 ≤ 10 ^ 99 := by norm_num
  -- `dx_q W`
  have dqW1 : Bnd (dq M q x (fun b => if b = 0 then v.W00 else v.W01) 1) (141 * 10 ^ 32 * σ) := by
    refine dq_size M (c := fun b => if b = 0 then 3 * 10 ^ 26 else 7 * 10 ^ 33) (by norm_num) G G1 hq hx
      (fun j hj => ?_) (fun j _ => ?_) (fun j _ => ?_) (by norm_num) (by norm_num)
    · interval_cases j
      · simpa using h.W00
      · simpa using h.W01
    · split <;> norm_num
    · split <;> norm_num
  have dqW2 : Bnd (dq M q x (fun b => if b = 0 then v.W00 else if b = 1 then v.W01 else v.W02) 2)
      (401 * 10 ^ 39 * σ) := by
    refine dq_size M (c := fun b => if b = 0 then 3 * 10 ^ 26 else if b = 1 then 7 * 10 ^ 33 else 2 * 10 ^ 41)
      (by norm_num) G G1 hq hx (fun j hj => ?_) (fun j _ => ?_) (fun j _ => ?_) (by norm_num) (by norm_num)
    · interval_cases j
      · simpa using h.W00
      · simpa using h.W01
      · simpa using h.W02
    · split
      · norm_num
      · split <;> norm_num
    · split
      · norm_num
      · split <;> norm_num
  -- the curl
  have c0 : Bnd (BallOf.add M (BallOf.neg (dq M q x (fun b => if b = 0 then v.W00 else v.W01) 1))
      (BallOf.neg (BallOf.mul M ik v.V00))) (15 * 10 ^ 33 * σ) := by
    have m := smul M G G1 hik h.V00 N0 NT' (by norm_num) (by norm_num) (c₃ := 13 * 10 ^ 27) (by linarith)
    exact vadd M G G1 (bnd_neg dqW1) (bnd_neg m) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c1 : Bnd (BallOf.add M (BallOf.add M (BallOf.mul M ik (BallOf.mul M qinv v.U00)) (BallOf.neg v.W10))
      (BallOf.neg v.W00)) (5 * 10 ^ 32 * σ) := by
    have m := smul M G G1 hqi h.U00 (by norm_num) (by norm_num) A1 (AT.trans (by norm_num))
      (c₃ := 101 / 100 * 10 ^ 9 * uA + 1) le_rfl
    have m' := smul M G G1 hik m N0 NT' (by linarith) (by linarith) (c₃ := 10 ^ 31) (by
      have e : 101 / 100 * N * (101 / 100 * 10 ^ 9 * uA + 1) + 1 =
          10201 / 10000 * 10 ^ 9 * (N * uA) + 101 / 100 * N + 1 := by ring
      rw [e]; linarith)
    have a := vadd M G G1 m' (bnd_neg h.W10) (by norm_num) (by norm_num) (c₃ := 415 * 10 ^ 30) (by norm_num)
      (by norm_num)
    exact vadd M G G1 a (bnd_neg h.W00) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2 : Bnd (BallOf.add M (BallOf.add M v.V10 v.V00) v.U01) (4 * 10 ^ 33 * σ) := by
    have a := vadd M G G1 h.V10 h.V00 (by norm_num) (by norm_num) (c₃ := 374 * 10 ^ 28) (by norm_num) (by norm_num)
    exact vadd M G G1 a h.U01 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcurl : ∀ i, Bnd (curl M q x qinv ik v i) (2 * 10 ^ 34 * σ) := by
    intro i
    fin_cases i
    · exact Bnd.up c0 (by norm_num) s0
    · exact Bnd.up c1 (by norm_num) s0
    · exact Bnd.up c2 (by norm_num) s0
  -- the second curl
  have c0x : Bnd (BallOf.add M
      (BallOf.neg (dq M q x (fun b => if b = 0 then v.W00 else if b = 1 then v.W01 else v.W02) 2))
      (BallOf.neg (BallOf.mul M ik v.V01))) (41 * 10 ^ 40 * σ) := by
    have m := smul M G G1 hik h.V01 N0 NT' (by norm_num) (by norm_num) (c₃ := 31 * 10 ^ 34) (by linarith)
    exact vadd M G G1 (bnd_neg dqW2) (bnd_neg m) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c1D : Bnd (BallOf.add M (BallOf.add M (BallOf.mul M ik (BallOf.mul M qinv v.U10)) (BallOf.neg v.W20))
      (BallOf.neg v.W10)) (6 * 10 ^ 38 * σ) := by
    have m := smul M G G1 hqi h.U10 (by norm_num) (by norm_num) B1 (BT.trans (by norm_num))
      (c₃ := 101 / 100 * 10 ^ 9 * uB + 1) le_rfl
    have m' := smul M G G1 hik m N0 NT' (by linarith) (by linarith) (c₃ := 13 * 10 ^ 36) (by
      have e : 101 / 100 * N * (101 / 100 * 10 ^ 9 * uB + 1) + 1 =
          10201 / 10000 * 10 ^ 9 * (N * uB) + 101 / 100 * N + 1 := by ring
      rw [e]; linarith)
    have a := vadd M G G1 m' (bnd_neg h.W20) (by norm_num) (by norm_num) (c₃ := 52 * 10 ^ 37) (by norm_num)
      (by norm_num)
    exact vadd M G G1 a (bnd_neg h.W10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2D : Bnd (BallOf.add M (BallOf.add M v.V20 v.V10) v.U11) (42 * 10 ^ 38 * σ) := by
    have a := vadd M G G1 h.V20 h.V10 (by norm_num) (by norm_num) (c₃ := 5 * 10 ^ 36) (by norm_num) (by norm_num)
    exact vadd M G G1 a h.U11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2x : Bnd (BallOf.add M (BallOf.add M v.V11 v.V01) v.U02) (73 * 10 ^ 39 * σ) := by
    have a := vadd M G G1 h.V11 h.V01 (by norm_num) (by norm_num) (c₃ := 94 * 10 ^ 36) (by norm_num) (by norm_num)
    exact vadd M G G1 a h.U02 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have two2 : Bnd (BallOf.mul M (numBall M 2 : BallOf .real) x) (22 / 10) :=
    nmul M (numb M (x := 2) (X := 2) (C := 203 / 100) (by norm_num) (by norm_num) (by norm_num)) hx (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have g : ∀ i, Bnd (curl2 M q x qinv ik v i) (7 * 10 ^ 46 * σ) := by
    intro i
    have g0 : Bnd (curl2 M q x qinv ik v 0) (9 * 10 ^ 40 * σ) := by
      have m1 := smul M G G1 hq c2x (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c₃ := 78 * 10 ^ 39)
        (by norm_num)
      have m2 := smul M G G1 two2 c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c₃ := 9 * 10 ^ 33)
        (by norm_num)
      have a := vadd M G G1 m1 (bnd_neg m2) (by norm_num) (by norm_num) (c₃ := 79 * 10 ^ 39) (by norm_num)
        (by norm_num)
      have m3 := smul M G G1 hik c1 N0 NT' (by norm_num) (by norm_num) (c₃ := 21 * 10 ^ 35) (by linarith)
      have b := vadd M G G1 (bnd_neg a) (bnd_neg m3) (by norm_num) (by norm_num) (c₃ := 9 * 10 ^ 40) (by norm_num)
        (by norm_num)
      exact b
    have g1 : Bnd (curl2 M q x qinv ik v 1) (67 * 10 ^ 45 * σ) := by
      have m1 := smul M G G1 hqi c0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c₃ := 16 * 10 ^ 42)
        (by norm_num)
      have m2 := smul M G G1 hik m1 N0 NT' (by norm_num) (by norm_num) (c₃ := 66 * 10 ^ 45) (by linarith)
      have a := vadd M G G1 m2 (bnd_neg c2D) (by norm_num) (by norm_num) (c₃ := 67 * 10 ^ 45) (by norm_num)
        (by norm_num)
      exact a
    have g2 : Bnd (curl2 M q x qinv ik v 2) (42 * 10 ^ 40 * σ) := by
      have a := vadd M G G1 c1D c0x (by norm_num) (by norm_num) (c₃ := 42 * 10 ^ 40) (by norm_num) (by norm_num)
      exact a
    fin_cases i
    · exact Bnd.up g0 (by norm_num) s0
    · exact Bnd.up g1 (by norm_num) s0
    · exact Bnd.up g2 (by norm_num) s0
  have rr : Bnd (BallOf.mul M rinv rinv) (92 * 10 ^ 13) :=
    nmul M hri hri (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have dP : ∀ i, Bnd (pressure M qinv ik P00 P10 P01 i) (10 ^ 31 * σ) := by
    intro i
    have p2 : Bnd (BallOf.mul M ik (BallOf.mul M qinv P00)) (10 ^ 31 * σ) := by
      have m1 := smul M G G1 hqi p00 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c₃ := 23 * 10 ^ 26)
        (by norm_num)
      exact smul M G G1 hik m1 N0 NT' (by norm_num) (by norm_num) (by linarith)
    fin_cases i
    · exact Bnd.up p10 (by norm_num) s0
    · exact Bnd.up (bnd_neg p01) (by norm_num) s0
    · exact p2
  have timed : ∀ i : Fin 3, Bnd (![v.t0, v.t1, v.t2] i) (4 * 10 ^ 32 * σ) := by
    intro i
    fin_cases i
    · exact Bnd.up h.t0 (by norm_num) s0
    · exact Bnd.up h.t1 (by norm_num) s0
    · exact Bnd.up h.t2 (by norm_num) s0
  have vel : ∀ i, Bnd (velocity v i) (3 * 10 ^ 26 * σ) := by
    intro i
    fin_cases i
    · exact Bnd.up h.U00 (AT.trans (by norm_num)) s0
    · exact Bnd.up h.V00 (by norm_num) s0
    · exact h.W00
  refine ⟨vel i, hcurl i, ?_⟩
  have m1 := smul M G G1 rr (g i) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c₃ := 66 * 10 ^ 60)
    (by norm_num)
  have a1 := vadd M G G1 (timed i) m1 (by norm_num) (by norm_num) (c₃ := 68 * 10 ^ 60) (by norm_num) (by norm_num)
  have m2 := smul M G G1 hri (dP i) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c₃ := 4 * 10 ^ 38)
    (by norm_num)
  have a2 := vadd M G G1 a1 m2 (by norm_num) (by norm_num) (c₃ := 10 ^ 62) (by norm_num) (by norm_num)
  exact a2

/-! ### The theorem -/

/-- The statement of `values_of_one_key`. -/
def ValuesStatement : Prop :=
  ∀ (M : ArithModel) (kl : Bool) (C : Cell) (it : Fin C.Nt) (ix : Fin C.Nx) (K : Key C.Nt C.Nx),
    KeyData M C it ix K →
    K.scalars.length ≤ 682 ∧ ∀ i : Fin 3,
      Bnd (K.vel M kl it ix i) (3 * 10 ^ 26 * sig C it K.e) ∧
      Bnd (K.rcurl M kl it ix i) (2 * 10 ^ 34 * sig C it K.e) ∧
      Bnd (K.slot M kl it ix i) (10 ^ 62 * sig C it K.e) ∧
      Bnd (K.kslot M kl it ix i) (10 ^ 29 * sig C it K.e)

/-- **The values of one key.** The sizes of the velocity, of `R·curl`, of the slots 12 to 14 and of their `κ`-part, from
the coefficients and the tests; and at most 682 scalars have one key. -/
theorem values_of_one_key : ValuesStatement := by
  intro M kl C it ix K H
  have card : K.scalars.length ≤ 682 := by have := H.argument; omega
  refine ⟨card, fun i => ?_⟩
  obtain ⟨b1, ratio, tmem⟩ := C.cell_facts
  obtain ⟨t0, s5, s1, Rpos, Rinv, Rle⟩ := C.t_facts it
  obtain ⟨x0, x1, qpos, qinvle⟩ := C.x_facts ix
  set s := 1 - C.t it with hs
  have s0 : 0 < s := lt_of_lt_of_le (by norm_num) s5
  obtain ⟨σlo, σ1⟩ := sig_range C it H.e
  set σ := sig C it K.e with hσ
  have G : 1 / 10 ^ 30 ≤ σ := le_trans (by norm_num) σlo
  have σ0 : 0 ≤ σ := le_trans (by norm_num) G
  -- the node
  have n := H.node
  have β0 := C.β_lo
  have β1 := C.β_hi
  have den : 0 < C.R it ^ 2 + C.rc ^ 2 := by
    have := C.rc_lo
    have h : (0 : ℝ) < C.rc ^ 2 := pow_pos (by linarith) 2
    have := sq_nonneg (C.R it)
    linarith
  have c0 : 0 ≤ C.cc it := div_nonneg (sq_nonneg _) den.le
  have e0 : 0 ≤ C.ee it := div_nonneg (sq_nonneg _) den.le
  have ce : C.cc it + C.ee it = 1 := by
    unfold Cell.cc Cell.ee; rw [← add_div, div_self den.ne']
  have prod : C.cc it * C.ee it ≤ 1 / 4 := by
    have h := sq_nonneg (C.cc it - C.ee it)
    have : (C.cc it + C.ee it) ^ 2 = 1 := by rw [ce]; norm_num
    linarith [show (C.cc it - C.ee it) ^ 2 = (C.cc it + C.ee it) ^ 2 - 4 * (C.cc it * C.ee it) by ring]
  have c1 : C.cc it ≤ 1 := by linarith
  have e1 : C.ee it ≤ 1 := by linarith
  have x2 : C.x ix ^ 2 ≤ 1 := pow_le_one₀ x0 x1.le
  have hq : Bnd (k := .real) K.node.q (105 / 100) :=
    n.q.size (V := 1) (by rw [abs_of_pos qpos]; have := sq_nonneg (C.x ix); linarith) (by norm_num)
  have hx : Bnd (k := .real) K.node.x (105 / 100) :=
    n.x.size (V := 1) (by rw [abs_of_nonneg x0]; exact x1.le) (by norm_num)
  have hr : Bnd (k := .real) K.node.r (105 / s) := by
    refine n.r.size (V := 100 / s) (by rw [abs_of_pos Rpos]; exact Rle) ?_
    have h1 : (100 : ℝ) ≤ 100 / s := by rw [le_div_iff₀ s0]; linarith
    have e : (105 : ℝ) / s = 103 / 100 * (100 / s) + 2 * (100 / s) / 100 := by ring
    have e2 : (1 : ℝ) / 10 ^ 190 ≤ 1 := by norm_num
    rw [e]; linarith
  have abs_le' : ∀ y z : ℝ, -z ≤ y → y ≤ z → |y| ≤ z := fun y z h1 h2 => abs_le.2 ⟨h1, h2⟩
  have hK : Bnd (k := .real) K.node.K 42 := by
    refine n.K.size (V := 40) ?_ (by norm_num)
    rw [abs_of_nonneg (mul_nonneg β0.le c0)]
    exact (mul_le_mul β1 c1 c0 (by norm_num)).trans (by norm_num)
  have ce0 := mul_nonneg c0 e0
  have hK1 : Bnd (k := .real) K.node.K1 21 := by
    refine n.K1.size (V := 20) ?_ (by norm_num)
    have e : 2 * C.β * C.cc it * C.ee it = 2 * C.β * (C.cc it * C.ee it) := by ring
    rw [e, abs_of_nonneg (mul_nonneg (by linarith) ce0)]
    exact (mul_le_mul (show 2 * C.β ≤ 80 by linarith) prod ce0 (by norm_num)).trans (by norm_num)
  have hK2 : Bnd (k := .real) K.node.K2 42 := by
    refine n.K2.size (V := 40) ?_ (by norm_num)
    have e : 4 * C.β * (C.ee it - C.cc it) * C.cc it * C.ee it =
        (4 * C.β) * ((C.ee it - C.cc it) * (C.cc it * C.ee it)) := by ring
    rw [e, abs_mul, abs_mul (C.ee it - C.cc it), abs_of_nonneg (show 0 ≤ 4 * C.β by linarith), abs_of_nonneg ce0]
    have d : |C.ee it - C.cc it| ≤ 1 := abs_le' _ _ (by linarith) (by linarith)
    have h := mul_le_mul d prod ce0 (by norm_num : (0 : ℝ) ≤ 1)
    exact (mul_le_mul (show 4 * C.β ≤ 160 by linarith) h (mul_nonneg (abs_nonneg _) ce0) (by norm_num)).trans
      (by norm_num)
  have hZ0 : Bnd (k := .real) K.node.Z0 42 := by
    refine n.Z0.size (V := 40) ?_ (by norm_num)
    rw [abs_of_nonneg (mul_nonneg β0.le e0)]
    exact (mul_le_mul β1 e1 e0 (by norm_num)).trans (by norm_num)
  have j1 : |(K.j1 : ℝ)| ≤ 100 := by exact_mod_cast H.j1
  have j2 : |(K.j2 : ℝ)| ≤ 100 := by exact_mod_cast H.j2
  have mlo : (3 : ℝ) ≤ K.mm := by exact_mod_cast H.m_lo
  have mhi : (K.mm : ℝ) ≤ 20 := by exact_mod_cast H.m_hi
  have hwb : Bnd (K.wb M) 203 := by
    refine numb M (X := 200) ?_ (by norm_num) (by norm_num)
    exact (abs_sub _ _).trans (by linarith)
  have sumj : |(K.j1 : ℝ) + K.j2| ≤ 200 := (abs_add_le _ _).trans (by linarith)
  have hkb : Bnd (K.kb M) 4050 := by
    refine numb M (X := 4000) ?_ (by norm_num) (by norm_num)
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ K.mm by linarith)]
    exact (mul_le_mul mhi sumj (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hqi : Bnd (k := .real) (ball_inv M K.node.q) (10 ^ 9) := by
    have enc : Encloses K.node.q (1 - C.x ix ^ 2) :=
      Encloses.of_finite n.q.1 n.q.2.1 n.q.2.2.1 n.q.2.2.2.2.2.1 n.q.2.2.2.2.2.2
    refine Bnd.mono (k := .real) (inv_size M enc n.qinv).2 ?_
    rw [abs_of_pos qpos, div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left qinvle (by norm_num)).trans (by norm_num)
  have hri : Bnd (k := .real) (ball_inv M K.node.r) (3 * 10 ^ 7) := by
    have enc : Encloses K.node.r (C.R it) :=
      Encloses.of_finite n.r.1 n.r.2.1 n.r.2.2.1 n.r.2.2.2.2.2.1 n.r.2.2.2.2.2.2
    refine Bnd.mono (k := .real) (inv_size M enc n.rinv).2 ?_
    rw [abs_of_pos Rpos, div_eq_mul_one_div]
    have h : 1 / C.R it ≤ 84 * 10 ^ 5 := Rinv.trans (mul_le_of_le_one_right (by norm_num) s1)
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num)
  -- the phase
  have sn : ∀ (a : BallOf .real) (A : ℝ), Bnd a A → 0 ≤ A → A ≤ 42 →
      Bnd (BallOf.timesI (BallOf.mul M a (K.wb M))) (10 ^ 4) := by
    intro a A ha A0 AT
    refine bnd_timesI (nmul M ha hwb A0 (by norm_num) (AT.trans (by norm_num)) (by norm_num) ?_)
    have e : (1 : ℝ) / 10 ^ 100 ≤ 1 := by norm_num
    linarith
  have hs0 : Bnd (K.s0 M) (10 ^ 4) := sn _ _ hK (by norm_num) le_rfl
  have hs1 : Bnd (K.s1 M) (10 ^ 4) := sn _ _ hK1 (by norm_num) (by norm_num)
  have hs2 : Bnd (K.s2 M) (10 ^ 4) := sn _ _ hK2 (by norm_num) le_rfl
  have hz : Bnd (K.z M kl) (10 ^ 4) := by
    refine bnd_neg (nhalf M kl (sn _ _ hZ0 (by norm_num) le_rfl) (by norm_num) (by norm_num) ?_)
    have e : (1 : ℝ) / 10 ^ 100 ≤ 1 := by norm_num
    linarith
  have hzk : Bnd (K.zk M kl) 105 := by
    refine bnd_neg (nhalf M kl (bnd_timesI hwb) (by norm_num) (by norm_num) ?_)
    have e : (1 : ℝ) / 10 ^ 100 ≤ 1 := by norm_num
    linarith
  -- the jets
  have τ : ∀ sc ∈ K.scalars, ∀ d : ℕ, d ≤ 1 → (d = 1 → sc.name = .omega) →
      (1 + K.e ≤ sc.e1 ∧ (sc.name = .omega → 2 + K.e ≤ sc.e1)) → (1 - C.t it) ^ sc.e1 ≤ σ * s ^ d := by
    intro sc hsc d d1 hd h
    have le : 1 + K.e + d ≤ sc.e1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 d1 with rfl | rfl
      · have := h.1; omega
      · have := h.2 (hd rfl); omega
    rw [← hs]
    refine (pow_le_pow_of_le_one s0.le s1 le).trans (le_of_eq ?_)
    rw [hσ, sig, ← hs, pow_add]
  have range : ∀ d : ℕ, d ≤ 1 → 1 / 10 ^ 30 ≤ σ * s ^ d ∧ σ * s ^ d ≤ 1 := by
    intro d d1
    have h1 : 1 / 10 ^ 5 ≤ s ^ d := by
      refine le_trans ?_ (pow_le_pow_of_le_one s0.le s1 d1)
      rw [pow_one]; exact s5
    refine ⟨?_, mul_le_one₀ σ1 (pow_nonneg s0.le _) (pow_le_one₀ s0.le s1)⟩
    have := mul_le_mul σlo h1 (by norm_num) σ0
    exact le_trans (by norm_num) this
  have jets : ∀ sc ∈ K.scalars, ∀ d : ℕ, d ≤ 1 → (d = 1 → sc.name = .omega) → ∀ (b : Fin 4) (a : Fin 7),
      Bnd (jet M sc it ix a b) (31 * 10 ^ 14 * 1250000 ^ rowOrder a * 25000000 ^ (b : ℕ) * (σ * s ^ d)) := by
    intro sc hsc d d1 hd b a
    have h := H.scalars sc hsc
    have big : 1 / 10 ^ 100 ≤ 31 * 10 ^ 14 * 1250000 ^ rowOrder a * 25000000 ^ (b : ℕ) * (σ * s ^ d) := by
      have h1 : (1 : ℝ) ≤ 1250000 ^ rowOrder a := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ 25000000 ^ (b : ℕ) := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℝ) ≤ 31 * 10 ^ 14 * 1250000 ^ rowOrder a * 25000000 ^ (b : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h1) h2
      have h4 := (range d d1).1
      exact (le_trans (by norm_num) h4).trans (le_mul_of_one_le_left (le_trans (by norm_num) h4) h3)
    rcases h.low with zero | low
    · have j := jet_size_zero M sc it ix a b h.nt0 h.nx0 h.ttable h.xtable b1 ratio h.high tmem t0 s5 zero
      exact Bnd.mono (k := .complex) j big
    have j := jet_size M sc it ix a b h.nt0 h.nx0 h.ttable h.xtable b1 ratio h.high tmem t0 s5 h.coeff
    exact Bnd.mono (k := .complex) j (mul_le_mul_of_nonneg_left (τ sc hsc d d1 hd low) (by positivity))
  have Bb : ∀ b : Fin 4, 1 ≤ (25000000 : ℝ) ^ (b : ℕ) ∧ (25000000 : ℝ) ^ (b : ℕ) ≤ 10 ^ 23 := by
    intro b
    refine ⟨one_le_pow₀ (by norm_num), ?_⟩
    refine (pow_le_pow_right₀ (by norm_num) (show (b : ℕ) ≤ 3 by omega)).trans (by norm_num)
  have Fa1 : ∀ a, 1 ≤ Fa a / 683 ∧ Fa a / 683 ≤ 10 ^ 34 := by
    intro a
    unfold Fa
    split <;> norm_num
  have len : ∀ nm, (K.named nm).length ≤ 682 := fun nm => le_trans (List.length_filter_le _ _) card
  have mem : ∀ nm, ∀ sc ∈ K.named nm, sc ∈ K.scalars ∧ sc.name = nm := by
    intro nm sc h
    obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    exact ⟨h1, of_decide_eq_true h2⟩
  have F : ∀ (nm : Name) (d : ℕ), d ≤ 1 → (d = 1 → nm = .omega) → ∀ a < 7, ∀ b < 4,
      Bnd (K.F M kl it ix nm a b) (fb a b * (σ * s ^ d)) := by
    intro nm d d1 hd a ha b hb
    obtain ⟨g1, g2⟩ := range d d1
    have B := Bb ⟨b, hb⟩
    have fa := Fa1 a
    rw [Key.F, dif_pos ⟨ha, hb⟩]
    refine fsum_size M g1 g2 (c := Fa a / 683 * 25000000 ^ b) (fun y hy => ?_) (by rw [List.length_map]; exact len nm)
      (one_le_mul_of_one_le_of_one_le fa.1 B.1) ?_ (le_of_eq (by unfold fb; ring))
    · obtain ⟨sc, hsc, rfl⟩ := List.mem_map.1 hy
      obtain ⟨m1, m2⟩ := mem nm sc hsc
      exact phased_size M kl g1 g2 hs0 hs1 hs2 hz B.1 B.2
        (fun a' => jets sc m1 d d1 (fun h => m2.trans (hd h)) ⟨b, hb⟩ a') ⟨a, ha⟩
    · exact (mul_le_mul fa.2 B.2 (le_trans zero_le_one B.1) (by norm_num)).trans (by norm_num)
  have Fσ : ∀ (nm : Name), ∀ a < 7, ∀ b < 4, Bnd (K.F M kl it ix nm a b) (fb a b * σ) := by
    intro nm a ha b hb
    have h := F nm 0 (by norm_num) (by norm_num) a ha b hb
    rwa [pow_zero, mul_one] at h
  have Fω : ∀ a < 7, ∀ b < 4, Bnd (K.F M kl it ix .omega a b) (fb a b * (σ * s)) := by
    intro a ha b hb
    have h := F .omega 1 le_rfl (fun _ => rfl) a ha b hb
    rwa [pow_one] at h
  have P00 : Bnd (K.F M kl it ix .pres 0 0) (22 * 10 ^ 17 * σ) :=
    (Fσ .pres 0 (by norm_num) 0 (by norm_num)).up (by simp only [fb, Fa]; norm_num) σ0
  have P10 : Bnd (K.F M kl it ix .pres 1 0) (3 * 10 ^ 24 * σ) :=
    (Fσ .pres 1 (by norm_num) 0 (by norm_num)).up (by simp only [fb, Fa]; norm_num) σ0
  have P01 : Bnd (K.F M kl it ix .pres 0 1) (56 * 10 ^ 24 * σ) :=
    (Fσ .pres 0 (by norm_num) 1 (by norm_num)).up (by simp only [fb, Fa]; norm_num) σ0
  -- the velocity and the slots
  have main : Bnd (K.vel M kl it ix i) (3 * 10 ^ 26 * σ) ∧ Bnd (K.rcurl M kl it ix i) (2 * 10 ^ 34 * σ) ∧
      Bnd (K.slot M kl it ix i) (10 ^ 62 * σ) := by
    unfold Key.vel Key.rcurl Key.slot Key.ik Key.values
    by_cases k : K.j1 + K.j2 = 0
    · rw [if_pos k, if_pos k]
      have V := values0_size M kl G σ1 s5 s1 hq hx hr (Fσ .psi) (Fσ .swirl) Fω
      exact slots_size M G σ1 hq hx hqi hri (N := 0) zeroC_size le_rfl (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) V P00 P10 P01 i
    · rw [if_neg k, if_neg k]
      have hk : Bnd (k := .real) K.node.ki 2 := by
        refine (n.ki k).size (V := 1) ?_ (by norm_num)
        have k' : (1 : ℝ) ≤ |(K.j1 : ℝ) + K.j2| := by
          have : (1 : ℤ) ≤ |K.j1 + K.j2| := Int.one_le_abs k
          exact_mod_cast this
        have h : (1 : ℝ) ≤ |(K.mm : ℝ) * ((K.j1 : ℝ) + K.j2)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ K.mm by linarith)]
          exact one_le_mul_of_one_le_of_one_le (by linarith) k'
        rw [abs_div, abs_one, div_le_one (lt_of_lt_of_le one_pos h)]
        exact h
      have V := values1_size M kl G σ1 hq hx hk (Fσ .ur) (Fσ .utheta)
      exact slots_size M G σ1 hq hx hqi hri (N := 4050) (bnd_timesI hkb) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) V P00 P10 P01 i
  refine ⟨main.1, main.2.1, main.2.2, ?_⟩
  -- the coefficient of `κ`
  have Gk : ∀ (nm : Name) (d : ℕ), d ≤ 1 → (d = 1 → nm = .omega) → ∀ a, 4 ≤ a → a < 7 → ∀ b < 4,
      Bnd (K.G M kl it ix nm a b) (gb a b * (σ * s ^ d)) := by
    intro nm d d1 hd a a4 ha b hb
    obtain ⟨g1, g2⟩ := range d d1
    have B := Bb ⟨b, hb⟩
    rw [Key.G, dif_pos ⟨⟨a4, ha⟩, hb⟩]
    set i3 : Fin 3 := ⟨a - 4, by omega⟩ with hi3
    have e : ((if i3 = 1 then 45 * 10 ^ 22 else 33 * 10 ^ 16 : ℝ)) * 683 ≤
        (if a = 5 then 31 * 10 ^ 25 else 23 * 10 ^ 19) := by
      have : (i3 = 1) ↔ a = 5 := by
        rw [hi3, Fin.ext_iff]; simp only [Fin.val_one]; omega
      by_cases h : a = 5
      · rw [if_pos (this.2 h), if_pos h]; norm_num
      · rw [if_neg (mt this.1 h), if_neg h]; norm_num
    set c : ℝ := if i3 = 1 then 45 * 10 ^ 22 else 33 * 10 ^ 16 with hc
    have c1 : 1 ≤ c ∧ c ≤ 10 ^ 30 := by rw [hc]; split <;> norm_num
    refine fsum_size M g1 g2 (c := c * 25000000 ^ b) (fun y hy => ?_) (by rw [List.length_map]; exact len nm)
      (one_le_mul_of_one_le_of_one_le c1.1 B.1) ?_ ?_
    · obtain ⟨sc, hsc, rfl⟩ := List.mem_map.1 hy
      obtain ⟨m1, m2⟩ := mem nm sc hsc
      exact phasedK_size M g1 g2 hs0 hzk B.1 B.2
        (fun a' => jets sc m1 d d1 (fun h => m2.trans (hd h)) ⟨b, hb⟩ a') i3
    · exact (mul_le_mul c1.2 B.2 (le_trans zero_le_one B.1) (by norm_num)).trans (by norm_num)
    · unfold gb
      rw [show 683 * (c * 25000000 ^ b) = c * 683 * 25000000 ^ b by ring]
      exact mul_le_mul_of_nonneg_right e (by positivity)
  have Gσ : ∀ (nm : Name) a, 4 ≤ a → a < 7 → ∀ b < 4, Bnd (K.G M kl it ix nm a b) (gb a b * σ) := by
    intro nm a a4 ha b hb
    have h := Gk nm 0 (by norm_num) (by norm_num) a a4 ha b hb
    rwa [pow_zero, mul_one] at h
  have gv : ∀ (nm : Name) a b (c : ℝ), 4 ≤ a → a < 7 → b < 4 → gb a b ≤ c → Bnd (K.G M kl it ix nm a b) (c * σ) :=
    fun nm a b c a4 ha hb h => (Gσ nm a a4 ha b hb).up h σ0
  have gb1 : ∀ a b, 1 ≤ gb a b ∧ (b ≤ 1 → gb a b ≤ 10 ^ 34) := by
    intro a b
    have h : (1 : ℝ) ≤ (if a = 5 then 31 * 10 ^ 25 else 23 * 10 ^ 19) ∧
        (if a = 5 then 31 * 10 ^ 25 else 23 * 10 ^ 19 : ℝ) ≤ 31 * 10 ^ 25 := by split <;> norm_num
    refine ⟨one_le_mul_of_one_le_of_one_le h.1 (one_le_pow₀ (by norm_num)), fun hb => ?_⟩
    exact (mul_le_mul h.2 (pow_le_pow_right₀ (by norm_num) hb) (by positivity) (by positivity)).trans (by norm_num)
  have dqG : ∀ nm, Bnd (dq M K.node.q K.node.x (K.G M kl it ix nm 4) 1) (12 * 10 ^ 27 * σ) := by
    intro nm
    refine dq_size M (c := gb 4) (by norm_num) G σ1 hq hx
      (fun j hj => Gσ nm 4 le_rfl (by norm_num) j (by omega)) (fun j _ => (gb1 _ _).1)
      (fun j hj => ((gb1 4 j).2 hj).trans (by norm_num)) ?_ (by norm_num)
    simp only [gb]; norm_num
  unfold Key.kslot
  by_cases k : K.j1 + K.j2 = 0
  · rw [if_pos k]
    have G40 : Bnd (BallOf.mul M K.node.r (K.G M kl it ix .omega 6 0)) (3 * 10 ^ 22 * σ) := by
      have h := Gk .omega 1 le_rfl (fun _ => rfl) 6 (by norm_num) (by norm_num) 0 (by norm_num)
      rw [pow_one] at h
      have e : gb 6 0 = 23 * 10 ^ 19 := by simp only [gb]; norm_num
      rw [e] at h
      exact rmul M G σ1 s5 s1 hr h (by norm_num) (by norm_num) (by norm_num)
    fin_cases i
    · exact Bnd.up (bnd_neg (dqG .psi)) (by norm_num) σ0
    · have t := vtwo M kl G σ1 (gv .psi 4 0 (23 * 10 ^ 19) le_rfl (by norm_num) (by norm_num)
        (by simp only [gb]; norm_num)) (by norm_num) (by norm_num) (c₃ := 47 * 10 ^ 19) (by norm_num)
      have a := vadd M G σ1 (gv .psi 5 0 (31 * 10 ^ 25) (by norm_num) (by norm_num) (by norm_num)
        (by simp only [gb]; norm_num)) t (by norm_num) (by norm_num) (c₃ := 32 * 10 ^ 25) (by norm_num) (by norm_num)
      exact Bnd.up (bnd_neg a) (by norm_num) σ0
    · have a := vadd M G σ1 G40 (gv .swirl 4 0 (23 * 10 ^ 19) le_rfl (by norm_num) (by norm_num)
        (by simp only [gb]; norm_num)) (by norm_num) (by norm_num) (c₃ := 4 * 10 ^ 22) (by norm_num) (by norm_num)
      exact Bnd.up a (by norm_num) σ0
  · rw [if_neg k]
    have hk : Bnd (k := .real) K.node.ki 2 := by
      refine (n.ki k).size (V := 1) ?_ (by norm_num)
      have k' : (1 : ℝ) ≤ |(K.j1 : ℝ) + K.j2| := by
        have : (1 : ℤ) ≤ |K.j1 + K.j2| := Int.one_le_abs k
        exact_mod_cast this
      have h : (1 : ℝ) ≤ |(K.mm : ℝ) * ((K.j1 : ℝ) + K.j2)| := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ K.mm by linarith)]
        exact one_le_mul_of_one_le_of_one_le (by linarith) k'
      rw [abs_div, abs_one, div_le_one (lt_of_lt_of_le one_pos h)]
      exact h
    fin_cases i
    · exact gv .ur 4 0 _ le_rfl (by norm_num) (by norm_num) (by simp only [gb]; norm_num)
    · exact gv .utheta 4 0 _ le_rfl (by norm_num) (by norm_num) (by simp only [gb]; norm_num)
    · refine azim1_size M kl (by norm_num : 0 ≤ 2) (cv := gb 4) (c0 := gb 4 0) (c1 := gb 5 0) G σ1 hq hx hk
        (Gσ .ur 5 (by norm_num) (by norm_num) 0 (by norm_num)) (Gσ .ur 4 le_rfl (by norm_num) 0 (by norm_num))
        (fun j hj => Gσ .utheta 4 le_rfl (by norm_num) j (by omega)) (gb1 _ _).1 (gb1 _ _).1
        (fun j _ => (gb1 _ _).1) (((gb1 4 0).2 (by norm_num)).trans (by norm_num))
        (((gb1 5 0).2 (by norm_num)).trans (by norm_num))
        (fun j hj => ((gb1 4 j).2 hj).trans (by norm_num)) ?_ (by norm_num)
      simp only [gb]; norm_num

end Common.Lengths
