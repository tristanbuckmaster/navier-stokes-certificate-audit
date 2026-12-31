import Audit.defect.ProjectedBoundRun
import Audit.defect.projected_stage

/-!
# `projected_bound`: the steps of the merge and the program

`defect/projected.py:817-891`. Page: `projected.md`. The definition follows the program: the sums of the 8 parts
(lines 824-829, `em` with its allowance), skipped cells (849), `gram_factors`, `deriv @ gram` and the constraint matrices
(852-856, 862), one call of `pairKept` for each pair (cell, label) (857-870), the weights and the long sum (873-876),
the other three sums (877-878) and `hypot` with `min` (879). Only `xN` is returned: the other entries are records
that nobody uses.

Outside the definition (loops, files, shapes): the `Store`, the test that each polar cell is there exactly once (822),
`np.kron` and the reshapes (an index pair here), `float()` of the stored squared sums, `mesh_norm`.
`B` = the pairs (cell, label of `rows`) with their data; `act b` is `n <= n_max(K)`.
The contract is in `ProjectedBoundMain.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (SumTree)
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)
open scoped ComplexConjugate

namespace defect.projected.Bound

/-! ### Library steps of the merge -/

/-- `sum(...)` of Python: from left to right, starting at 0. -/
noncomputable def seqsum (M : ArithModel) (l : List Float64Val) : Float64Val := l.foldl M.add_rn float64Zero

/-- Modulus of a complex number (NumPy). -/
def npAbs (z : CF) : Prog Float64Val := Prog.any fun f =>
  f.IsFin → CFin z ∧ 0 ≤ f.val ∧ |f.val - ‖cv z‖| ≤ 10 * u * ‖cv z‖ + 1 / (10 ^ 150) ^ 2

/-- `max` of an array; it passes "not a number" on. -/
def npMax {ι : Type} (x : ι → Float64Val) : Prog Float64Val := Prog.any fun f =>
  f.IsFin → 0 ≤ f.val ∧ ∀ j, (x j).IsFin ∧ (x j).val ≤ f.val

/-- `math.hypot`, within one unit in the last place (L10). -/
def libHypot (a b : Float64Val) : Prog Float64Val := Prog.any fun f =>
  f.IsFin → (a.IsFin ∧ b.IsFin) ∧ 0 ≤ f.val ∧ |f.val - Real.sqrt (a.val ^ 2 + b.val ^ 2)|
    ≤ 4 * u * Real.sqrt (a.val ^ 2 + b.val ^ 2) + 1 / (10 ^ 150) ^ 2

/-- `min(a, b)` of Python: `b` if `b < a`, else `a`. -/
noncomputable def pyMin (a b : Float64Val) : Float64Val :=
  open Classical in if Float64Val.lt b a then b else a

lemma pyMin_mem (a b : Float64Val) : pyMin a b = a ∨ pyMin a b = b := by
  unfold pyMin
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-! ### The program -/

abbrev Ent (q : ℕ) : Type := Fin 3 × Fin (q + 1) × Fin (q + 1)

def emb (q : ℕ) (s : Al q) : Ent q :=
  (s.1, s.2.1.castLE (gOrd_le q s.1), s.2.2.castLE (bOrder_le q s.1))

/-- The data of the call: the pairs `B`, their cells and labels, the boxes, the weights and the table. -/
structure Cells (ι Λ B : Type) where
  cell : B → ι
  lab : B → Λ
  nm : B → ℕ
  mult : B → ℕ
  act : B → Prop
  r0 : ι → Float64Val
  r1 : ι → Float64Val
  z0 : ι → Float64Val
  z1 : ι → Float64Val
  f : ι → Float64Val
  T : Λ → Float64Val

/-- What the 8 parts hold. -/
structure Parts (q : ℕ) (B : Type) where
  m : Fin 8 → B → Ent q → CF
  em : Fin 8 → B → Float64Val
  fit : Fin 8 → Float64Val
  other : Fin 8 → Float64Val
  unfit : Fin 8 → Float64Val
  torus : Fin 8 → Float64Val

/-- The proposals of NumPy: the inverse factors, their norm and defect, the least-squares vectors. -/
structure Proposals (ι B : Type) (q : ℕ) where
  L : ι → (i : Fin 3) → Fin (gOrd q i) → Fin (gOrd q i) → Float64Val
  n2 : ι → Float64Val
  ndef : ι → Float64Val
  y : B → Jc q → CF

noncomputable def mhat (M : ArithModel) {q : ℕ} {B : Type} (p : Parts q B) (b : B) (e : Ent q) : CF :=
  (seqsum M (List.ofFn fun k => (p.m k b e).1), seqsum M (List.ofFn fun k => (p.m k b e).2))

noncomputable def emFull (M : ArithModel) {q : ℕ} {B : Type} (p : Parts q B) (b : B) (mx : Float64Val) :
    Float64Val :=
  M.add_rn (seqsum M (List.ofFn fun k => p.em k b)) (M.mul_rn (lit M (1 / 10 ^ 12)) mx)

/-- The test `not em[K].any()`. -/
def Skip {ι B : Type} (cell : B → ι) (em : B → Float64Val) (K : ι) : Prop :=
  ∀ b, cell b = K → (em b).IsFin ∧ (em b).val = 0

noncomputable def fourPi (M : ArithModel) : Float64Val :=
  M.mul_rn (M.mul_rn (lit M 4) (lit M Real.pi)) (M.add_rn float64One (lit M (1 / 10 ^ 9)))

noncomputable def root (M : ArithModel) (s : Float64Val) : Float64Val := M.sqrt_rn (M.mul_rn (fourPi M) s)

noncomputable def weightB (M : ArithModel) {ι Λ B : Type} (c : Cells ι Λ B) (b : B) : Float64Val :=
  M.mul_rn (M.mul_rn (M.mul_rn (c.T (c.lab b)) (defect.projected_stage._cells M (c.f (c.cell b))))
      (lit M (c.mult b : ℝ)))
    (open Classical in if c.act b then float64One else float64Zero)

/-! ### Sums -/

lemma foldl_add_close (M : ArithModel) : ∀ (l : List Float64Val) (a : Float64Val), (l.foldl M.add_rn a).IsFin →
    a.IsFin ∧ (∀ x ∈ l, x.IsFin) ∧
    |(l.foldl M.add_rn a).val - (a.val + (l.map Float64Val.val).sum)|
      ≤ ((1 + u) ^ l.length - 1) * (|a.val| + (l.map fun x => |x.val|).sum)
  | [], a, h => ⟨h, by simp, by simp⟩
  | x :: l, a, h => by
    obtain ⟨hb, hl, e⟩ := foldl_add_close M l (M.add_rn a x) h
    have hab := add_rn_isFin_args M hb
    refine ⟨hab.1, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hab.2) (hl y), ?_⟩
    have u0 := u_nonneg
    have r := add_rn_rel_err M hb
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
    set b := (M.add_rn a x).val with hbv
    set S := (l.map fun x => |x.val|).sum with hS
    set sml := (l.map Float64Val.val).sum
    set g := (1 + u) ^ l.length - 1 with hg
    have S0 : 0 ≤ S := List.sum_nonneg fun y hy => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
      exact abs_nonneg _
    have g0 : 0 ≤ g := by
      have := one_le_pow₀ (show (1 : ℝ) ≤ 1 + u by linarith) (n := l.length)
      linarith
    have ax : |a.val + x.val| ≤ |a.val| + |x.val| := abs_add_le _ _
    have r' : |b - (a.val + x.val)| ≤ u * (|a.val| + |x.val|) := r.trans (mul_le_mul_of_nonneg_left ax u0)
    have bb : |b| ≤ (1 + u) * (|a.val| + |x.val|) := by
      have t := abs_sub_abs_le_abs_sub b (a.val + x.val)
      have e2 : (1 + u) * (|a.val| + |x.val|) = |a.val| + |x.val| + u * (|a.val| + |x.val|) := by ring
      linarith only [t, r', ax, e2]
    have e3 : (1 + u) ^ (l.length + 1) - 1 = g * (1 + u) + u := by rw [hg, pow_succ]; ring
    rw [e3]
    have tri := abs_sub_le (l.foldl M.add_rn (M.add_rn a x)).val (b + sml) (a.val + (x.val + sml))
    have e4 : b + sml - (a.val + (x.val + sml)) = b - (a.val + x.val) := by ring
    rw [e4] at tri
    refine tri.trans ((add_le_add e r').trans ?_)
    have m := mul_le_mul_of_nonneg_left (add_le_add bb (le_refl S)) g0
    refine (add_le_add m (le_refl _)).trans ?_
    have z : 0 ≤ (g * u + u) * S := mul_nonneg (add_nonneg (mul_nonneg g0 u0) u0) S0
    have e5 : (g * (1 + u) + u) * (|a.val| + (|x.val| + S))
        = g * ((1 + u) * (|a.val| + |x.val|) + S) + u * (|a.val| + |x.val|) + (g * u + u) * S := by ring
    linarith only [e5, z]

lemma seqsum_close (M : ArithModel) (x : Fin 8 → Float64Val) (h : (seqsum M (List.ofFn x)).IsFin) :
    (∀ k, (x k).IsFin) ∧
    |(seqsum M (List.ofFn x)).val - ∑ k, (x k).val| ≤ 10 * u * ∑ k, |(x k).val| := by
  obtain ⟨-, hl, e⟩ := foldl_add_close M (List.ofFn x) float64Zero h
  refine ⟨fun k => hl _ (List.mem_ofFn.2 ⟨k, rfl⟩), ?_⟩
  simp only [val_float64Zero, abs_zero, zero_add, List.map_ofFn, List.sum_ofFn, List.length_ofFn,
    Function.comp_def] at e
  refine e.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  rw [u_eq]; norm_num

lemma seqsum_low (M : ArithModel) (x : Fin 8 → Float64Val) (h : (seqsum M (List.ofFn x)).IsFin)
    (x0 : ∀ k, (x k).IsFin → 0 ≤ (x k).val) :
    (∀ k, (x k).IsFin ∧ 0 ≤ (x k).val) ∧
    (1 - 10 * u) * ∑ k, (x k).val ≤ (seqsum M (List.ofFn x)).val ∧ 0 ≤ (seqsum M (List.ofFn x)).val := by
  obtain ⟨f, e⟩ := seqsum_close M x h
  have p : ∀ k, 0 ≤ (x k).val := fun k => x0 k (f k)
  have a : ∑ k, |(x k).val| = ∑ k, (x k).val := Finset.sum_congr rfl fun k _ => abs_of_nonneg (p k)
  rw [a] at e
  have S0 : 0 ≤ ∑ k, (x k).val := Finset.sum_nonneg fun k _ => p k
  have l := (abs_le.1 e).1
  have l2 : (1 - 10 * u) * ∑ k, (x k).val ≤ (seqsum M (List.ofFn x)).val := by
    have e : (1 - 10 * u) * ∑ k, (x k).val = ∑ k, (x k).val - 10 * u * ∑ k, (x k).val := by ring
    linarith only [l, e]
  refine ⟨fun k => ⟨f k, p k⟩, l2, le_trans (mul_nonneg ?_ S0) l2⟩
  rw [u_eq]; norm_num

lemma tree_fin (M : ArithModel) {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val} (h : IsSumTreeResult M x r)
    (fin : r.IsFin) (i : Fin n) : (x i).IsFin := by
  obtain ⟨T, hp, e⟩ := h
  have tree : ∀ T : SumTree, (T.evalRN M).IsFin → ∀ v ∈ T.leafVals, v.IsFin := by
    intro T
    induction T with
    | leaf v => intro h w hw; simp only [SumTree.leafVals, List.mem_singleton] at hw; rw [hw]; exact h
    | add a b iha ihb =>
      intro h w hw
      have hab := add_rn_isFin_args M h
      simp only [SumTree.leafVals, List.mem_append] at hw
      exact hw.elim (iha hab.1 w) (ihb hab.2 w)
  exact tree T (e ▸ fin) _ (hp.mem_iff.2 (List.mem_ofFn.2 ⟨i, rfl⟩))

/-! ### `sqrt(four_pi * s)` -/

lemma fourPi_facts (M : ArithModel) : (fourPi M).IsFin ∧ 4 * Real.pi * (1 + 8 / 10 ^ 10) ≤ (fourPi M).val := by
  have um := u_num
  have u0 := u_nonneg
  have pi0 := Real.pi_pos
  have pi4 := Real.pi_le_four
  have pi3 := Real.pi_gt_three
  obtain ⟨upf, uplo, uphi⟩ := up_facts M
  have l4 := Rel.natLit M (n := 4) (by norm_num)
  have c4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [c4] at l4
  have ompi : |Real.pi| ≤ omegaMax := by
    rw [abs_of_pos pi0]
    exact pi4.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax)
  obtain ⟨pf, pv⟩ := lit_val M ompi
  have n2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := le_trans (zpow_le_zpow_right₀ one_le_two
    (by norm_num : (-1022 : ℤ) ≤ 0)) (le_of_eq (zpow_zero _))
  have pl : (1 - u) * Real.pi ≤ (lit M Real.pi).val := by
    rw [pv]; exact rn_ge_of_normal M (n2.trans (by linarith only [pi3]))
  have ph : (lit M Real.pi).val ≤ 5 := by
    rw [pv]
    refine rn_le_of_le M (f := 5) ⟨5, 0, by norm_num, by norm_num, by norm_num⟩ (by linarith only [pi4])
  have pl0 : 0 ≤ (lit M Real.pi).val := le_trans (mul_nonneg (by rw [u_eq]; norm_num) pi0.le) pl
  have om4 : |4 * (lit M Real.pi).val| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith only [pl0])]
    exact (by linarith only [ph] : 4 * (lit M Real.pi).val ≤ 20).trans
      (le_trans (by norm_num) ten_pow_100_le_omegaMax)
  have e1 : M.mul_rn (lit M 4) (lit M Real.pi) = lit M (4 * (lit M Real.pi).val) := by
    rw [mul_rn_finite M l4.1 pf, l4.2]; rfl
  obtain ⟨af, av⟩ := lit_val M om4
  have al : (1 - u) * (4 * ((1 - u) * Real.pi)) ≤ M.rn (4 * (lit M Real.pi).val) := by
    have h : 1 ≤ 4 * (lit M Real.pi).val := by
      have : (1 : ℝ) / 2 ≤ 1 - u := by rw [u_eq]; norm_num
      have := mul_le_mul this pi3.le (by norm_num) (by rw [u_eq]; norm_num)
      linarith only [this, pl]
    refine le_trans ?_ (rn_ge_of_normal M (n2.trans h))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pl (by norm_num)) (by rw [u_eq]; norm_num)
  have ah : M.rn (4 * (lit M Real.pi).val) ≤ 20 :=
    rn_le_of_le M (f := 20) ⟨20, 0, by norm_num, by norm_num, by norm_num⟩ (by linarith only [ph])
  have al0 : 0 ≤ M.rn (4 * (lit M Real.pi).val) := rn_nonneg M (by linarith only [pl0])
  set up := M.add_rn float64One (lit M (1 / 10 ^ 9)) with hup
  set a := M.mul_rn (lit M 4) (lit M Real.pi) with ha
  have avf : a.IsFin ∧ a.val = M.rn (4 * (lit M Real.pi).val) := by rw [e1]; exact ⟨af, av⟩
  have up0 : 0 ≤ up.val := le_trans (by positivity) uplo
  have om : |a.val * up.val| ≤ omegaMax := by
    rw [abs_of_nonneg (mul_nonneg (avf.2 ▸ al0) up0)]
    refine (mul_le_mul (avf.2 ▸ ah) uphi up0 (by norm_num)).trans ?_
    exact le_trans (by norm_num) ten_pow_100_le_omegaMax
  have e2 : fourPi M = lit M (a.val * up.val) := by
    unfold fourPi
    rw [← ha, ← hup, mul_rn_finite M avf.1 upf]; rfl
  obtain ⟨ff, fv⟩ := lit_val M om
  rw [e2]
  refine ⟨ff, ?_⟩
  rw [fv]
  have x : (1 - u) * (4 * ((1 - u) * Real.pi)) * (1 + 9 / 10 ^ 10) ≤ a.val * up.val :=
    mul_le_mul (avf.2 ▸ al) uplo (by positivity) (avf.2 ▸ al0)
  have k : 4 * Real.pi * (1 + 85 / 10 ^ 11) ≤ a.val * up.val := by
    refine le_trans ?_ x
    have n : (1 + 85 / 10 ^ 11 : ℝ) ≤ (1 - u) * (1 - u) * (1 + 9 / 10 ^ 10) := by rw [u_eq]; norm_num
    have := mul_le_mul_of_nonneg_left n (show (0 : ℝ) ≤ 4 * Real.pi by positivity)
    refine this.trans (le_of_eq ?_)
    ring
  have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val * up.val := by
    refine n2.trans (le_trans ?_ k)
    have := mul_le_mul (show (1 : ℝ) ≤ 4 * Real.pi by linarith only [pi3])
      (show (1 : ℝ) ≤ 1 + 85 / 10 ^ 11 by norm_num) zero_le_one (by positivity)
    simpa using this
  refine le_trans ?_ (rn_ge_of_normal M big)
  have n : (1 + 8 / 10 ^ 10 : ℝ) ≤ (1 - u) * (1 + 85 / 10 ^ 11) := by rw [u_eq]; norm_num
  have := mul_le_mul_of_nonneg_left n (show (0 : ℝ) ≤ 4 * Real.pi by positivity)
  refine this.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left k (by rw [u_eq]; norm_num)))

lemma root_low (M : ArithModel) {s : Float64Val} (s0 : 0 ≤ s.val) (h : (root M s).IsFin) :
    0 ≤ (root M s).val ∧ (1 + 1 / 10 ^ 10) * Real.sqrt (4 * Real.pi * s.val) - 1 / 10 ^ 149 ≤ (root M s).val := by
  have um := u_num
  have u0 := u_nonneg
  have pi0 := Real.pi_pos
  obtain ⟨ff, fl⟩ := fourPi_facts M
  unfold root at h ⊢
  have mf := (sqrt_rn_isFin_args M h).1
  have f0 : 0 ≤ (fourPi M).val := le_trans (by positivity) fl
  obtain ⟨ml, m0⟩ := mul_low M mf f0 s0
  set m := (M.mul_rn (fourPi M) s).val with hm
  rw [sqrt_rn_val M h, ← hm]
  refine ⟨rn_nonneg M (Real.sqrt_nonneg _), le_trans ?_ (rn_low M (Real.sqrt_nonneg _))⟩
  set Q := 4 * Real.pi * s.val with hQ
  have Q0 : 0 ≤ Q := mul_nonneg (by positivity) s0
  set k : ℝ := (1 - u) * (1 + 8 / 10 ^ 10) with hk
  have u1 : (0 : ℝ) ≤ 1 - u := by rw [u_eq]; norm_num
  have k0 : 0 ≤ k := mul_nonneg u1 (by positivity)
  have low : k * Q ≤ m + 1 / (10 ^ 150) ^ 2 := by
    have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fl s0) u1
    have e : k * Q = (1 - u) * (4 * Real.pi * (1 + 8 / 10 ^ 10) * s.val) := by rw [hk, hQ]; ring
    linarith only [a, e, ml]
  have r : Real.sqrt k * Real.sqrt Q ≤ Real.sqrt m + 1 / 10 ^ 150 := by
    rw [← Real.sqrt_mul k0]
    refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (by positivity), low.trans ?_⟩
    rw [add_sq, Real.sq_sqrt m0]
    have z : 0 ≤ 2 * Real.sqrt m * (1 / 10 ^ 150) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by positivity)
    have t : (1 / 10 ^ 150 : ℝ) ^ 2 = 1 / (10 ^ 150) ^ 2 := by norm_num
    linarith only [z, t]
  have kk : (1 + 1 / 10 ^ 10) ≤ (1 - u) * Real.sqrt k := by
    have c : (1 + 3 / 10 ^ 10 : ℝ) ≤ Real.sqrt k := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [hk, u_eq]; norm_num
    refine le_trans ?_ (mul_le_mul_of_nonneg_left c u1)
    rw [u_eq]; norm_num
  have a := mul_le_mul_of_nonneg_right kk (Real.sqrt_nonneg Q)
  have b := mul_le_mul_of_nonneg_left r u1
  have c : (1 - u) * (1 / 10 ^ 150) + 1 / (10 ^ 150) ^ 2 ≤ 1 / 10 ^ 149 := by
    have h1 : (1 - u) * (1 / 10 ^ 150) ≤ 1 / 10 ^ 150 := mul_le_of_le_one_left (by positivity) (by linarith only [u0])
    have h2 : (1 : ℝ) / 10 ^ 150 + 1 / (10 ^ 150) ^ 2 ≤ 1 / 10 ^ 149 := by norm_num
    linarith only [h1, h2]
  have e1 : (1 - u) * Real.sqrt k * Real.sqrt Q = (1 - u) * (Real.sqrt k * Real.sqrt Q) := mul_assoc _ _ _
  have e2 : (1 - u) * (Real.sqrt m + 1 / 10 ^ 150) = (1 - u) * Real.sqrt m + (1 - u) * (1 / 10 ^ 150) := by ring
  linarith only [a, b, c, e1, e2]

/-- One of the sums of the 8 stored squared sums, its root. -/
lemma root_sum (M : ArithModel) (x : Fin 8 → Float64Val) (x0 : ∀ k, (x k).IsFin → 0 ≤ (x k).val)
    (h : (root M (seqsum M (List.ofFn x))).IsFin) :
    (∀ k, (x k).IsFin) ∧ 0 ≤ (root M (seqsum M (List.ofFn x))).val ∧
      Real.sqrt (4 * Real.pi * ∑ k, (x k).val) ≤ (root M (seqsum M (List.ofFn x))).val + 1 / 10 ^ 149 := by
  have h' := h
  unfold root at h'
  have sf := (mul_rn_isFin_args M (sqrt_rn_isFin_args M h').1).2
  obtain ⟨p, low, s0⟩ := seqsum_low M x sf x0
  obtain ⟨r0, rl⟩ := root_low M s0 h
  refine ⟨fun k => (p k).1, r0, ?_⟩
  set s := (seqsum M (List.ofFn x)).val with hs
  set smx := ∑ k, (x k).val with hsm
  have smn : 0 ≤ smx := Finset.sum_nonneg fun k _ => (p k).2
  have pi0 := Real.pi_pos
  have k : Real.sqrt (4 * Real.pi * smx) ≤ (1 + 1 / 10 ^ 10) * Real.sqrt (4 * Real.pi * s) := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity) (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) s0)]
    have c : (1 : ℝ) ≤ (1 + 1 / 10 ^ 10) ^ 2 * (1 - 10 * u) := by rw [u_eq]; norm_num
    have a := mul_le_mul_of_nonneg_left low
      (show (0 : ℝ) ≤ (1 + 1 / 10 ^ 10) ^ 2 * (4 * Real.pi) by positivity)
    have b := mul_le_mul_of_nonneg_right c (mul_nonneg (show (0 : ℝ) ≤ 4 * Real.pi by positivity) smn)
    rw [one_mul] at b
    refine b.trans (le_trans (le_of_eq (by ring)) (a.trans (le_of_eq (by ring))))
  linarith only [k, rl]

end defect.projected.Bound
