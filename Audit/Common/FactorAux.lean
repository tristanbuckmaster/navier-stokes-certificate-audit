import Audit.arith.front
import Audit.arith.kernels.front_kernels
import Audit.arith.residue_product
import Audit.elimination.stored_forms
import NSOrbit.Proofs.LapRnd121Sums
import Audit.elimination.kernels.factor

/-!
# `elimination/factor.py`: helper definitions and lemmas

The contracts and the definitions of the functions of the program are in `factor.lean`. Page: `factor.md`.
Here: what they are built from and what does not depend on a definition of a function.
-/

namespace elimination.factor

section Lists

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.Rnd2aDefs (cutRange middleOf ceilDiv)
open scoped BigOperators ComplexConjugate


open elimination.stored_forms (SUM_FACTOR UNDERFLOW_FLOOR)

open arith.residue_product (exact_pow2)

open arith.kernels.front_kernels (diag_add_kernel)

open arith.kernels.balls (Memory)

/-! ## `pending_surplus`, lines 560-566 -/

/-- One term of line 564: the loss times `4^(expo - e)`, the power made by `exact_pow2`. -/
noncomputable def pending_term (M : ArithModel) (e : ℤ) (t : Float64Val × ℤ) : Float64Val :=
  M.mul_rn t.1 (exact_pow2 (2 * (t.2 - e)))

lemma fold_parts {α β γ : Type} (f : α → Option β) (F : γ → β → γ) (l : List α) (init : γ) :
    l.foldl (fun acc S => (f S).elim acc fun t => F acc t) init = (l.filterMap f).foldl F init := by
  induction l generalizing init with
  | nil => rfl
  | cons S l ih => cases h : f S <;> simp [h, ih]

lemma sum_lower_shift {α : Type*} (f g : α → ℝ) (a c : ℝ) (l : List α) (h : ∀ t ∈ l, a * f t - c ≤ g t) :
    a * (l.map f).sum - l.length * c ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih fun t ht => h t (by simp [ht])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-! ## `PackedFront.diag_shift`, lines 723-735 -/

/-- Line 726: the rows of the pair whose diagonal place lies in its columns `c0 ≤ j < c0 + width`. -/
def diag_rows (m c0 width : ℕ) (pos : ℕ → ℕ) : List ℕ :=
  (List.range m).filter fun a => decide (c0 ≤ pos a ∧ pos a < c0 + width)

/-! ## Tiles: which places the loops of `_Sweep.update` and `_dense_schur` visit -/

private lemma chain_mem : ∀ {l : List (ℕ × ℕ)} {lo hi}, NSOrbit.LapRnd121Sums.Chain l lo hi →
    ∀ q ∈ l, lo ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ hi
  | [], _, _, _, q, h => absurd h (List.not_mem_nil)
  | b :: l, lo, hi, ⟨e, le, rest⟩, q, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨by omega, by omega, NSOrbit.LapRnd121Sums.chain_le rest⟩
    · have := chain_mem rest q h
      exact ⟨by omega, this.2⟩

private lemma chain_cover : ∀ {l : List (ℕ × ℕ)} {lo hi}, NSOrbit.LapRnd121Sums.Chain l lo hi →
    ∀ x, lo ≤ x → x < hi → ∃ q ∈ l, q.1 ≤ x ∧ x < q.2
  | [], lo, hi, h, x, h1, h2 => by
    have : lo = hi := h
    omega
  | b :: l, lo, hi, ⟨e, le, rest⟩, x, h1, h2 => by
    by_cases hx : x < b.2
    · exact ⟨b, List.mem_cons_self, by omega, hx⟩
    · obtain ⟨q, hq, h⟩ := chain_cover rest x (by omega) h2
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

private lemma chain_pairwise : ∀ {l : List (ℕ × ℕ)} {lo hi}, NSOrbit.LapRnd121Sums.Chain l lo hi →
    l.Pairwise fun q r => q.2 ≤ r.1
  | [], _, _, _ => List.Pairwise.nil
  | _ :: _, _, _, ⟨_, _, rest⟩ =>
    List.pairwise_cons.2 ⟨fun r hr => (chain_mem rest r hr).1, chain_pairwise rest⟩

lemma chain_sum_list (f : ℕ → ℂ) : ∀ {l : List (ℕ × ℕ)} {lo hi}, NSOrbit.LapRnd121Sums.Chain l lo hi →
    (l.map fun q => ∑ c ∈ Finset.Ico q.1 q.2, f c).sum = ∑ c ∈ Finset.Ico lo hi, f c
  | [], lo, hi, h => by
    have : lo = hi := h
    simp [this]
  | b :: l, lo, hi, ⟨e, le, rest⟩ => by
    rw [List.map_cons, List.sum_cons, chain_sum_list f rest, ← e,
      Finset.sum_Ico_consecutive _ (e ▸ le) (NSOrbit.LapRnd121Sums.chain_le rest)]

/-- The pieces `range(a, b, w)`, each `[x, min(b, x + w))`, with `0 < w`; none if `b ≤ a`. -/
private lemma pieces (a b w : ℕ) (hw : 0 < w) :
    (∀ q ∈ cutRange a b w, a ≤ q.1 ∧ q.2 ≤ b) ∧
    (∀ x, (∃ q ∈ cutRange a b w, q.1 ≤ x ∧ x < q.2) ↔ a ≤ x ∧ x < b) ∧
    (cutRange a b w).Pairwise fun q r => q.2 ≤ r.1 := by
  by_cases hab : a ≤ b
  · have ch := NSOrbit.LapRnd121Sums.cutRange_chain a b w hw hab
    refine ⟨fun q hq => ⟨(chain_mem ch q hq).1, (chain_mem ch q hq).2.2⟩, fun x => ⟨?_, fun h =>
      chain_cover ch x h.1 h.2⟩, chain_pairwise ch⟩
    rintro ⟨q, hq, h1, h2⟩
    have := chain_mem ch q hq
    omega
  · have e : cutRange a b w = [] := by
      have : ceilDiv (b - a) w = 0 := by
        unfold ceilDiv
        rw [Nat.sub_eq_zero_of_le (le_of_lt (not_le.1 hab))]
        exact Nat.div_eq_of_lt (by omega)
      unfold cutRange; rw [this]; rfl
    rw [e]
    exact ⟨fun q h => absurd h List.not_mem_nil, fun x => ⟨fun ⟨q, h, _⟩ => absurd h List.not_mem_nil,
      fun h => absurd (h.1.trans h.2.le) hab⟩, List.Pairwise.nil⟩

/-- The places that one `crt_tile` writes: the rows `r`, the columns `s`; with `lower` only on and below the diagonal
(the number of the corner that the tile gets). -/
def tile (r s : ℕ × ℕ) (lower : Bool) : Finset (ℕ × ℕ) :=
  (Finset.Ico r.1 r.2 ×ˢ Finset.Ico s.1 s.2).filter fun p => lower = true → p.2 ≤ p.1

lemma mem_tile {r s : ℕ × ℕ} {lower : Bool} {p : ℕ × ℕ} :
    p ∈ tile r s lower ↔ (r.1 ≤ p.1 ∧ p.1 < r.2) ∧ (s.1 ≤ p.2 ∧ p.2 < s.2) ∧ (lower = true → p.2 ≤ p.1) := by
  simp [tile, and_assoc]

/-- The two inner loops: rows `r0 ≤ i < r1` in pieces of `tm`, and for each the columns from `c0` on in pieces of `tn`,
up to `cend`; with `lower` also not past the last row of the piece (lines 222-227; lines 1318-1322). -/
def tiles (r0 r1 c0 cend tm tn : ℕ) (lower : Bool) : List (Finset (ℕ × ℕ)) :=
  (cutRange r0 r1 tm).flatMap fun r =>
    (cutRange c0 (if lower then min cend r.2 else cend) tn).map fun s => tile r s lower

private lemma tiles_spec (r0 r1 c0 cend tm tn : ℕ) (lower : Bool) (hm : 0 < tm) (hn : 0 < tn) :
    (∀ p, (∃ W ∈ tiles r0 r1 c0 cend tm tn lower, p ∈ W) ↔
      (r0 ≤ p.1 ∧ p.1 < r1) ∧ (c0 ≤ p.2 ∧ p.2 < cend) ∧ (lower = true → p.2 ≤ p.1)) ∧
    (tiles r0 r1 c0 cend tm tn lower).Pairwise Disjoint := by
  obtain ⟨rin, rcov, rpw⟩ := pieces r0 r1 tm hm
  constructor
  · intro p
    constructor
    · rintro ⟨W, hW, hp⟩
      obtain ⟨r, hr, hW⟩ := List.mem_flatMap.1 hW
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hW
      obtain ⟨h1, h2, h3⟩ := mem_tile.1 hp
      have c := ((pieces c0 (if lower then min cend r.2 else cend) tn hn).2.1 p.2).1 ⟨s, hs, h2⟩
      refine ⟨(rcov p.1).1 ⟨r, hr, h1⟩, ⟨c.1, ?_⟩, h3⟩
      have := c.2
      split at this <;> omega
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨r, hr, a⟩ := (rcov p.1).2 h1
      have c : p.2 < (if lower then min cend r.2 else cend) := by
        split
        · rename_i l
          have := h3 l
          omega
        · exact h2.2
      obtain ⟨s, hs, b⟩ := ((pieces c0 (if lower then min cend r.2 else cend) tn hn).2.1 p.2).2 ⟨h2.1, c⟩
      exact ⟨tile r s lower, List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨s, hs, rfl⟩⟩, mem_tile.2 ⟨a, b, h3⟩⟩
  · refine List.pairwise_flatMap.2 ⟨fun r _ => ?_, rpw.imp fun {r r'} h => ?_⟩
    · refine List.pairwise_map.2 (((pieces c0 (if lower then min cend r.2 else cend) tn hn).2.2).imp fun {s s'} h => ?_)
      refine Finset.disjoint_left.2 fun p h1 h2 => ?_
      have := (mem_tile.1 h1).2.1
      have := (mem_tile.1 h2).2.1
      omega
    · intro x hx y hy
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨s', -, rfl⟩ := List.mem_map.1 hy
      refine Finset.disjoint_left.2 fun p h1 h2 => ?_
      have := (mem_tile.1 h1).1
      have := (mem_tile.1 h2).1
      omega

/-- One call of `crt_tile` with the factor `-1`: at each place of `W` one subtraction of `Z p`. -/
def subtract_tile {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (Z : ℕ × ℕ → ℂ) (W : Finset (ℕ × ℕ))
    (V : ℕ × ℕ → PairOf k) : Prog (ℕ × ℕ → PairOf k) :=
  Prog.each fun p => if p ∈ W then sub (Z p) (V p) else pure (V p)

lemma exists_tiles {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (Z : ℕ × ℕ → ℂ)
    (h : ∀ z v, ∃ w, w ∈ sub z v) (l : List (Finset (ℕ × ℕ))) (V : ℕ × ℕ → PairOf k) :
    ∃ r, r ∈ l.foldlM (fun V W => subtract_tile sub Z W V) V := by
  induction l generalizing V with
  | nil => exact Prog.exists_pure _
  | cons W l ih =>
    rw [List.foldlM_cons]
    refine Prog.exists_bind (Prog.exists_each fun p => ?_) fun a _ => ih a
    split
    · exact h _ _
    · exact Prog.exists_pure _

/-- Tiles that do not overlap: each place of a tile gets one subtraction, the others stay. -/
lemma run_tiles {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (Z : ℕ × ℕ → ℂ) :
    ∀ (l : List (Finset (ℕ × ℕ))), l.Pairwise Disjoint → ∀ V r, r ∈ l.foldlM (fun V W => subtract_tile sub Z W V) V →
      ∀ p, ((∃ W ∈ l, p ∈ W) → r p ∈ sub (Z p) (V p)) ∧ ((∀ W ∈ l, p ∉ W) → r p = V p) := by
  intro l
  induction l with
  | nil =>
    intro _ V r hr p
    obtain rfl : r = V := hr
    exact ⟨fun ⟨W, h, _⟩ => absurd h List.not_mem_nil, fun _ => rfl⟩
  | cons W l ih =>
    intro pw V r hr p
    rw [List.foldlM_cons] at hr
    obtain ⟨V1, h1, hr⟩ := hr
    obtain ⟨d, pw⟩ := List.pairwise_cons.1 pw
    have step : V1 p ∈ (if p ∈ W then sub (Z p) (V p) else pure (V p)) := h1 p
    have rest := ih pw V1 r hr p
    by_cases hp : p ∈ W
    · rw [if_pos hp] at step
      have no : ∀ W' ∈ l, p ∉ W' := fun W' h => Finset.disjoint_left.1 (d W' h) hp
      refine ⟨fun _ => ?_, fun h => absurd hp (h W List.mem_cons_self)⟩
      rw [rest.2 no]; exact step
    · rw [if_neg hp] at step
      have e : V1 p = V p := step
      refine ⟨fun ⟨W', h, hW'⟩ => ?_, fun h => ?_⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact absurd hW' hp
        · rw [← e]; exact rest.1 ⟨W', h, hW'⟩
      · rw [rest.2 fun W' hW' => h W' (List.mem_cons_of_mem _ hW'), e]

/-- Cauchy and Schwarz for two rows of norm at most 1, with signs of modulus at most 1. -/
lemma norm_signed_le_one (S : Finset ℕ) (a b s : ℕ → ℂ) (hs : ∀ c, ‖s c‖ ≤ 1)
    (ha : ∑ c ∈ S, ‖a c‖ ^ 2 ≤ 1) (hb : ∑ c ∈ S, ‖b c‖ ^ 2 ≤ 1) :
    ‖∑ c ∈ S, a c * s c * conj (b c)‖ ≤ 1 := by
  refine le_trans (norm_sum_le _ _) ?_
  have h : ∀ c ∈ S, ‖a c * s c * conj (b c)‖ ≤ (‖a c‖ ^ 2 + ‖b c‖ ^ 2) / 2 := by
    intro c _
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have h1 : ‖a c‖ * ‖s c‖ * ‖b c‖ ≤ ‖a c‖ * ‖b c‖ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hs c)) (norm_nonneg _)
    have := two_mul_le_add_sq ‖a c‖ ‖b c‖
    linarith
  refine le_trans (Finset.sum_le_sum h) ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith

/-! ## `_Sweep.update`, lines 214-233 -/

/-- `ROW_CHUNK` (line 38). -/
def ROW_CHUNK : ℕ := 16384

/-- The tiles of lines 220-227, in order: strips of rows from `jm` (first pass) or `0` to `m`, and in each the tiles of
`SUPER_TILE` rows and columns (`(4096, 8192)`, the second halved for complex numbers). -/
def update_tiles (cx first : Bool) (jm j1 m : ℕ) : List (Finset (ℕ × ℕ)) :=
  (cutRange (if first then jm else 0) m ROW_CHUNK).flatMap fun a =>
    tiles a.1 a.2 jm (if first then min j1 a.2 else j1) 4096 (8192 / (1 + cx.toNat)) first

/-- The number that `update` takes off at the place `p`: `Σ F_im s_m conj(G_jm)` over `j0 ≤ m < jm`. -/
noncomputable def update_Z (F G : ℕ → ℕ → ℂ) (s : ℕ → ℂ) (j0 jm : ℕ) (p : ℕ × ℕ) : ℂ :=
  ∑ c ∈ Finset.Ico j0 jm, F p.1 c * s c * conj (G p.2 c)

lemma update_tiles_spec (cx first : Bool) (jm j1 m : ℕ) :
    (∀ p, (∃ W ∈ update_tiles cx first jm j1 m, p ∈ W) ↔ p ∈ arith.front.places jm j1 0 m first) ∧
    (update_tiles cx first jm j1 m).Pairwise Disjoint := by
  have tn : 0 < 8192 / (1 + cx.toNat) := by cases cx <;> decide
  obtain ⟨rin, rcov, rpw⟩ := pieces (if first then jm else 0) m ROW_CHUNK (by decide)
  have T := fun a : ℕ × ℕ => tiles_spec a.1 a.2 jm (if first then min j1 a.2 else j1) 4096
    (8192 / (1 + cx.toNat)) first (by decide) tn
  constructor
  · intro p
    rw [arith.front.mem_places]
    constructor
    · rintro ⟨W, hW, hp⟩
      obtain ⟨a, ha, hW⟩ := List.mem_flatMap.1 hW
      obtain ⟨h1, h2, h3⟩ := ((T a).1 p).1 ⟨W, hW, hp⟩
      have row := (rcov p.1).1 ⟨a, ha, h1⟩
      refine ⟨⟨row.2, h2.1, ?_⟩, ?_⟩
      · have := h2.2
        split at this <;> omega
      · cases first
        · exact Nat.zero_le _
        · exact h3 rfl
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have row : (if first then jm else 0) ≤ p.1 := by
        cases first
        · exact Nat.zero_le _
        · exact h2.trans h4
      obtain ⟨a, ha, r⟩ := (rcov p.1).2 ⟨row, h1⟩
      have low : first = true → p.2 ≤ p.1 := by
        intro e; simpa [e] using h4
      have col : p.2 < (if first then min j1 a.2 else j1) := by
        split
        · rename_i e
          have := low e
          omega
        · exact h3
      obtain ⟨W, hW, hp⟩ := ((T a).1 p).2 ⟨r, ⟨h2, col⟩, low⟩
      exact ⟨W, List.mem_flatMap.2 ⟨a, ha, hW⟩, hp⟩
  · refine List.pairwise_flatMap.2 ⟨fun a _ => (T a).2, rpw.imp fun {a a'} h => ?_⟩
    intro x hx y hy
    refine Finset.disjoint_left.2 fun p h1 h2 => ?_
    have r1 := (((T a).1 p).1 ⟨x, hx, h1⟩).1
    have r2 := (((T a').1 p).1 ⟨y, hy, h2⟩).1
    omega

/-! ## `_dense_schur`, lines 1304-1327 -/

/-- Line 1308: the width of a piece of columns of the factor. It is only a choice; the contract needs that it is not
0. -/
def schur_width (block nChan k n : ℕ) : ℕ := max block (min k (6000000000 / (nChan * (n - k)) / 128 * 128))

/-- The tiles of one piece of columns (lines 1315-1322): the columns of `R` in ranges of 32768, and for each the rows
from there on. -/
def schur_tiles (cx : Bool) (k n : ℕ) : List (Finset (ℕ × ℕ)) :=
  (cutRange k n 32768).flatMap fun j => tiles j.1 n j.1 j.2 4096 (8192 / (1 + cx.toNat)) true

lemma schur_tiles_spec (cx : Bool) (k n : ℕ) :
    (∀ p, (∃ W ∈ schur_tiles cx k n, p ∈ W) ↔ p ∈ arith.front.places k n 0 n true) ∧
    (schur_tiles cx k n).Pairwise Disjoint := by
  have tn : 0 < 8192 / (1 + cx.toNat) := by cases cx <;> decide
  obtain ⟨jin, jcov, jpw⟩ := pieces k n 32768 (by decide)
  have T := fun j : ℕ × ℕ => tiles_spec j.1 n j.1 j.2 4096 (8192 / (1 + cx.toNat)) true (by decide) tn
  constructor
  · intro p
    rw [arith.front.mem_places]
    constructor
    · rintro ⟨W, hW, hp⟩
      obtain ⟨j, hj, hW⟩ := List.mem_flatMap.1 hW
      obtain ⟨h1, h2, h3⟩ := ((T j).1 p).1 ⟨W, hW, hp⟩
      have col := (jcov p.2).1 ⟨j, hj, h2⟩
      exact ⟨⟨h1.2, col⟩, h3 rfl⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have h4' : p.2 ≤ p.1 := by simpa using h4
      obtain ⟨j, hj, c⟩ := (jcov p.2).2 ⟨h2, h3⟩
      obtain ⟨W, hW, hp⟩ := ((T j).1 p).2 ⟨⟨c.1.trans h4', h1⟩, c, fun _ => h4'⟩
      exact ⟨W, List.mem_flatMap.2 ⟨j, hj, hW⟩, hp⟩
  · refine List.pairwise_flatMap.2 ⟨fun j _ => (T j).2, jpw.imp fun {j j'} h => ?_⟩
    intro x hx y hy
    refine Finset.disjoint_left.2 fun p h1 h2 => ?_
    have c1 := (((T j).1 p).1 ⟨x, hx, h1⟩).2.1
    have c2 := (((T j').1 p).1 ⟨y, hy, h2⟩).2.1
    omega

/-- `|Re z| + |Im z|`. -/
def abs1 (z : ℂ) : ℝ := |z.re| + |z.im|

/-- What the proof about `recurse` looks at in a state. `hist s p`: the numbers subtracted so far at the place `p`;
`last s p`: the value and the high word of the last pair there (the factor is written over it afterwards); `rD`, `rB`,
`rC`: the sums of lines 263-266 and 291-294; `sq s i`: the norms whose squares have been added to `qB_i`; `F s`, `G s`:
the factor in the rows of `M` and in the rows of `D` (in the first pass the same); `sg s`: the signs. -/
structure Seen (σ : Type) where
  hist : σ → ℕ × ℕ → List ℂ
  last : σ → ℕ × ℕ → ℂ × ℂ
  rD : σ → ℕ → ℝ
  rB : σ → ℕ → ℝ
  rC : σ → ℕ → ℝ
  sq : σ → ℕ → List ℝ
  F : σ → ℕ → ℕ → ℂ
  G : σ → ℕ → ℕ → ℂ
  sg : σ → ℕ → ℂ

/-- Conclusions 1 to 4 of `eliminate` (page) for one call on the columns `[j0, j1)` of a pass with `m` rows, between
the states `s` and `t`, with the returned number `ρ`. `e j` is the end of the block of columns that contains `j`;
`good` is what an entry of the factor is (a grid number). -/
structure Treated {σ : Type} (O : Seen σ) (first : Bool) (m : ℕ) (e : ℕ → ℕ) (good : ℂ → Prop) (j0 j1 ρ : ℕ)
    (s t : σ) : Prop where
  subtracted : ∀ p ∈ arith.front.places j0 j1 0 m first, ∃ cuts : List (ℕ × ℕ),
    NSOrbit.LapRnd121Sums.Chain cuts j0 (e p.2) ∧
    O.hist t p = O.hist s p ++ cuts.map (fun q => update_Z (O.F t) (O.G t) (O.sg t) q.1 q.2 p) ∧
    1 ≤ cuts.length ∧ cuts.length ≤ ρ ∧ ∀ q ∈ cuts, ‖update_Z (O.F t) (O.G t) (O.sg t) q.1 q.2 p‖ ≤ 1
  low : ∀ p ∈ arith.front.places j0 j1 0 m first, abs1 (O.last t p).1 ≤ (1 + u) * abs1 (O.last t p).2
  sumsD : first = true → ∀ a, O.rD s a +
    ∑ p ∈ (arith.front.places j0 j1 0 m first).filter (fun p => p.1 = a ∨ p.2 = a), abs1 (O.last t p).2 ≤ O.rD t a
  sumsB : first = false → ∀ i, O.rB s i +
    ∑ p ∈ (arith.front.places j0 j1 0 m first).filter (fun p => p.1 = i), abs1 (O.last t p).2 ≤ O.rB t i
  sumsC : first = false → ∀ j, O.rC s j +
    ∑ p ∈ (arith.front.places j0 j1 0 m first).filter (fun p => p.2 = j), abs1 (O.last t p).2 ≤ O.rC t j
  squares : ∀ i < m, ∃ N, O.sq t i = O.sq s i ++ N ∧ ∑ c ∈ Finset.Ico j0 j1, ‖O.F t i c‖ ^ 2 ≤ (N.map (· ^ 2)).sum
  norms : ∀ i, ∀ j ∈ Finset.Ico j0 j1, ∑ c ∈ (Finset.Ico j0 j1).filter (fun c => e c = e j), ‖O.F t i c‖ ^ 2 ≤ 1 ∧
    ∑ c ∈ (Finset.Ico j0 j1).filter (fun c => e c = e j), ‖O.G t i c‖ ^ 2 ≤ 1
  grid : ∀ i, ∀ c ∈ Finset.Ico j0 j1, good (O.F t i c) ∧ good (O.G t i c)
  frame : ∀ p, p ∉ arith.front.places j0 j1 0 m first → O.hist t p = O.hist s p ∧ O.last t p = O.last s p
  left : ∀ i c, c < j0 → O.F t i c = O.F s i c ∧ O.G t i c = O.G s i c ∧ O.sg t c = O.sg s c

/-- The numbers subtracted at a place add up to the whole inner product; and each of them is the part of it over its own
run of columns, one run after the other (page, `eliminate`, conclusion 2). -/
lemma Treated.total {σ : Type} {O : Seen σ} {first : Bool} {m : ℕ} {e : ℕ → ℕ} {good : ℂ → Prop} {j0 j1 ρ : ℕ}
    {s t : σ} (h : Treated O first m e good j0 j1 ρ s t) :
    ∀ p ∈ arith.front.places j0 j1 0 m first, ∃ Z, O.hist t p = O.hist s p ++ Z ∧ 1 ≤ Z.length ∧ Z.length ≤ ρ ∧
      (∀ z ∈ Z, ‖z‖ ≤ 1) ∧ Z.sum = update_Z (O.F t) (O.G t) (O.sg t) j0 (e p.2) p := by
  intro p hp
  obtain ⟨cuts, ch, eq, a1, a2, a3⟩ := h.subtracted p hp
  refine ⟨_, eq, by rwa [List.length_map], by rwa [List.length_map], fun z hz => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    exact a3 q hq
  · exact chain_sum_list (fun c => O.F t p.1 c * O.sg t c * conj (O.G t p.2 c)) ch

/-- What `update j0 jm j1` does, in these words: `_Sweep.update.contract` (one subtraction at each of its places, with
`|Z| ≤ 1`); it changes neither the sums nor the factor. -/
structure Updated {σ : Type} (O : Seen σ) (first : Bool) (m j0 jm j1 : ℕ) (s t : σ) : Prop where
  subtracted : ∀ p ∈ arith.front.places jm j1 0 m first, ∃ z, O.hist t p = O.hist s p ++ [z] ∧ ‖z‖ ≤ 1 ∧
    z = update_Z (O.F s) (O.G s) (O.sg s) j0 jm p
  frame : ∀ p, p ∉ arith.front.places jm j1 0 m first → O.hist t p = O.hist s p ∧ O.last t p = O.last s p
  same : O.F t = O.F s ∧ O.G t = O.G s ∧ O.sg t = O.sg s
  sums : O.rD t = O.rD s ∧ O.rB t = O.rB s ∧ O.rC t = O.rC s ∧ O.sq t = O.sq s

private lemma update_Z_congr {F F' G G' : ℕ → ℕ → ℂ} {s s' : ℕ → ℂ} {a b : ℕ} {p : ℕ × ℕ}
    (h : ∀ i c, c < b → F i c = F' i c ∧ G i c = G' i c ∧ s c = s' c) :
    update_Z F G s a b p = update_Z F' G' s' a b p := by
  unfold update_Z
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := (Finset.mem_Ico.1 hc).2
  rw [(h p.1 c hc').1, (h p.2 c hc').2.1, (h p.1 c hc').2.2]

lemma Treated.ends {σ : Type} {O : Seen σ} {first : Bool} {m : ℕ} {e e' : ℕ → ℕ} {good : ℂ → Prop}
    {j0 j1 ρ : ℕ} {s t : σ} (h : Treated O first m e good j0 j1 ρ s t) (ee : ∀ j, j0 ≤ j → j < j1 → e j = e' j) :
    Treated O first m e' good j0 j1 ρ s t := by
  have f : ∀ j ∈ Finset.Ico j0 j1, (Finset.Ico j0 j1).filter (fun c => e' c = e' j) =
      (Finset.Ico j0 j1).filter (fun c => e c = e j) := by
    intro j hj
    refine Finset.filter_congr fun c hc => ?_
    rw [Finset.mem_Ico] at hc hj
    rw [ee c hc.1 hc.2, ee j hj.1 hj.2]
  refine ⟨fun p hp => ?_, h.low, h.sumsD, h.sumsB, h.sumsC, h.squares, fun i j hj => ?_, h.grid, h.frame, h.left⟩
  · have q := (arith.front.mem_places.1 hp).1
    rw [← ee p.2 q.2.1 q.2.2]
    exact h.subtracted p hp
  · rw [f j hj]; exact h.norms i j hj

/-- The end of the block of columns that contains `j`, for `K` columns. -/
def blockEnd (block K j : ℕ) : ℕ := min K (j / block * block + block)

/-- One split step: the two halves and the update between them. -/
lemma step {σ : Type} {O : Seen σ} {first : Bool} {m : ℕ} {e : ℕ → ℕ} {good : ℂ → Prop}
    {j0 mid j1 ρ1 ρ2 : ℕ} {s a t r : σ} (h0 : j0 ≤ mid) (h1 : mid ≤ j1)
    (eL : ∀ j, j < mid → e j ≤ mid) (eR : ∀ j, mid ≤ j → j < j1 → mid < e j) (eself : ∀ j, j < j1 → j < e j)
    (L : Treated O first m e good j0 mid ρ1 s a) (U : Updated O first m j0 mid j1 a t)
    (R : Treated O first m e good mid j1 ρ2 t r) :
    Treated O first m e good j0 j1 (max ρ1 (1 + ρ2)) s r := by
  set QL := arith.front.places j0 mid 0 m first with hQL
  set QR := arith.front.places mid j1 0 m first with hQR
  have union : arith.front.places j0 j1 0 m first = QL ∪ QR := by
    ext p
    rw [Finset.mem_union, hQL, hQR, arith.front.mem_places, arith.front.mem_places, arith.front.mem_places]
    constructor
    · rintro ⟨⟨a1, a2, a3⟩, a4⟩
      by_cases hp : p.2 < mid
      · exact Or.inl ⟨⟨a1, a2, hp⟩, a4⟩
      · exact Or.inr ⟨⟨a1, by omega, a3⟩, a4⟩
    · rintro (⟨⟨a1, a2, a3⟩, a4⟩ | ⟨⟨a1, a2, a3⟩, a4⟩)
      · exact ⟨⟨a1, a2, by omega⟩, a4⟩
      · exact ⟨⟨a1, by omega, a3⟩, a4⟩
  have disj : Disjoint QL QR := by
    refine Finset.disjoint_left.mpr fun p a1 a2 => ?_
    rw [hQL, arith.front.mem_places] at a1
    rw [hQR, arith.front.mem_places] at a2
    omega
  have notR : ∀ p ∈ QL, p ∉ QR := fun p h => Finset.disjoint_left.mp disj h
  have notL : ∀ p ∈ QR, p ∉ QL := fun p h => Finset.disjoint_right.mp disj h
  obtain ⟨UF, UG, Us⟩ := U.same
  obtain ⟨UD, UB, UC, Uq⟩ := U.sums
  have old : ∀ i c, c < mid → O.F r i c = O.F a i c ∧ O.G r i c = O.G a i c ∧ O.sg r c = O.sg a c := by
    intro i c h
    obtain ⟨a1, a2, a3⟩ := R.left i c h
    exact ⟨by rw [a1, UF], by rw [a2, UG], by rw [a3, Us]⟩
  have lastL : ∀ p ∈ QL, O.last r p = O.last a p := fun p hp => by
    rw [(R.frame p (notR p hp)).2, (U.frame p (notR p hp)).2]
  have sums : ∀ (P : ℕ × ℕ → Prop) [DecidablePred P] (f : σ → ℝ), f t = f a →
      f s + ∑ p ∈ QL.filter P, abs1 (O.last a p).2 ≤ f a → f t + ∑ p ∈ QR.filter P, abs1 (O.last r p).2 ≤ f r →
      f s + ∑ p ∈ (arith.front.places j0 j1 0 m first).filter P, abs1 (O.last r p).2 ≤ f r := by
    intro P _ f same hl hr
    rw [union, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter disj)]
    have el : ∑ p ∈ QL.filter P, abs1 (O.last r p).2 = ∑ p ∈ QL.filter P, abs1 (O.last a p).2 :=
      Finset.sum_congr rfl fun p hp => by rw [lastL p (Finset.mem_filter.mp hp).1]
    rw [el]
    linarith
  have split : ∀ f : ℕ → ℝ, ∑ c ∈ Finset.Ico j0 j1, f c = ∑ c ∈ Finset.Ico j0 mid, f c + ∑ c ∈ Finset.Ico mid j1, f c :=
    fun f => (Finset.sum_Ico_consecutive _ h0 h1).symm
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun f x => ?_, fun f x => ?_, fun f x => ?_, fun i hi => ?_,
    fun i j hj => ?_, fun i c hc => ?_, fun p hp => ?_, fun i c hc => ?_⟩
  · rw [union, Finset.mem_union] at hp
    rcases hp with hl | hq
    · obtain ⟨cuts, ch, ez, a1, a2, a3⟩ := L.subtracted p hl
      have nr := notR p hl
      have he := eL p.2 (arith.front.mem_places.mp hl).1.2.2
      have same : ∀ q ∈ cuts, update_Z (O.F r) (O.G r) (O.sg r) q.1 q.2 p
          = update_Z (O.F a) (O.G a) (O.sg a) q.1 q.2 p := fun q hq =>
        update_Z_congr fun i c h => old i c (lt_of_lt_of_le h (le_trans (chain_mem ch q hq).2.2 he))
      refine ⟨cuts, ch, ?_, a1, le_trans a2 (le_max_left _ _), fun q hq => ?_⟩
      · rw [(R.frame p nr).1, (U.frame p nr).1, ez, List.map_congr_left same]
      · rw [same q hq]; exact a3 q hq
    · obtain ⟨z, e1, z1, z2⟩ := U.subtracted p hq
      obtain ⟨cuts, ch, e2, g1, g2, g3⟩ := R.subtracted p hq
      have zz : z = update_Z (O.F r) (O.G r) (O.sg r) j0 mid p := by
        rw [z2]
        refine update_Z_congr fun i c h => ?_
        obtain ⟨b1, b2, b3⟩ := old i c h
        exact ⟨b1.symm, b2.symm, b3.symm⟩
      refine ⟨(j0, mid) :: cuts, ⟨rfl, h0, ch⟩, ?_, by simp, ?_, fun q hq' => ?_⟩
      · rw [e2, e1, (L.frame p (notL p hq)).1, List.map_cons, ← zz, List.append_assoc]
        rfl
      · rw [List.length_cons]
        exact le_trans (by omega) (le_max_right _ _)
      · rcases List.mem_cons.1 hq' with rfl | h
        · dsimp only; rw [← zz]; exact z1
        · exact g3 q h
  · rw [union, Finset.mem_union] at hp
    rcases hp with hl | hq
    · rw [lastL p hl]; exact L.low p hl
    · exact R.low p hq
  · exact sums _ (fun w => O.rD w x) (by rw [UD]) (L.sumsD f x) (R.sumsD f x)
  · exact sums _ (fun w => O.rB w x) (by rw [UB]) (L.sumsB f x) (R.sumsB f x)
  · exact sums _ (fun w => O.rC w x) (by rw [UC]) (L.sumsC f x) (R.sumsC f x)
  · obtain ⟨N1, n1, q1⟩ := L.squares i hi
    obtain ⟨N2, n2, q2⟩ := R.squares i hi
    refine ⟨N1 ++ N2, by rw [n2, Uq, n1, List.append_assoc], ?_⟩
    rw [split, List.map_append, List.sum_append]
    refine add_le_add (le_trans (le_of_eq ?_) q1) q2
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [(old i c (Finset.mem_Ico.1 hc).2).1]
  · rw [Finset.mem_Ico] at hj
    by_cases hm : j < mid
    · have f : (Finset.Ico j0 j1).filter (fun c => e c = e j) = (Finset.Ico j0 mid).filter (fun c => e c = e j) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨c1, c2⟩, c3⟩
          refine ⟨⟨c1, ?_⟩, c3⟩
          have := eself c c2
          have := eL j hm
          omega
        · rintro ⟨⟨c1, c2⟩, c3⟩
          exact ⟨⟨c1, by omega⟩, c3⟩
      have g := L.norms i j (Finset.mem_Ico.2 ⟨hj.1, hm⟩)
      have eq : ∀ c ∈ (Finset.Ico j0 mid).filter (fun c => e c = e j),
          O.F r i c = O.F a i c ∧ O.G r i c = O.G a i c := fun c hc =>
        have h := (Finset.mem_Ico.1 (Finset.mem_filter.1 hc).1).2
        ⟨(old i c h).1, (old i c h).2.1⟩
      rw [f]
      exact ⟨le_trans (le_of_eq (Finset.sum_congr rfl fun c hc => by rw [(eq c hc).1])) g.1,
        le_trans (le_of_eq (Finset.sum_congr rfl fun c hc => by rw [(eq c hc).2])) g.2⟩
    · have f : (Finset.Ico j0 j1).filter (fun c => e c = e j) = (Finset.Ico mid j1).filter (fun c => e c = e j) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨c1, c2⟩, c3⟩
          refine ⟨⟨?_, c2⟩, c3⟩
          by_contra hc
          have := eL c (by omega)
          have := eR j (by omega) hj.2
          omega
        · rintro ⟨⟨c1, c2⟩, c3⟩
          exact ⟨⟨by omega, c2⟩, c3⟩
      rw [f]
      exact R.norms i j (Finset.mem_Ico.2 ⟨by omega, hj.2⟩)
  · rw [Finset.mem_Ico] at hc
    by_cases hm : c < mid
    · obtain ⟨b1, b2, -⟩ := old i c hm
      rw [b1, b2]
      exact L.grid i c (Finset.mem_Ico.2 ⟨hc.1, hm⟩)
    · exact R.grid i c (Finset.mem_Ico.2 ⟨by omega, hc.2⟩)
  · rw [union, Finset.mem_union, not_or] at hp
    exact ⟨by rw [(R.frame p hp.2).1, (U.frame p hp.2).1, (L.frame p hp.1).1],
      by rw [(R.frame p hp.2).2, (U.frame p hp.2).2, (L.frame p hp.1).2]⟩
  · obtain ⟨a1, a2, a3⟩ := old i c (lt_of_lt_of_le hc h0)
    obtain ⟨b1, b2, b3⟩ := L.left i c hc
    exact ⟨a1.trans b1, a2.trans b2, a3.trans b3⟩

/-! ## `TileElimination.residues_of`, lines 165-175 -/

open arith.kernels.residue_product (Rows RestOk)

/-! ## Forms: what `conclude` and the steps after it use (page, Lemma 3) -/

open scoped Matrix

open Cells (qf herm scatter sel ElimIneq)

/-- `y* (B* A B) y = (B y)* A (B y)`. -/
lemma qf_conj {p n : ℕ} (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin p) (Fin n) ℂ) (y : Fin n → ℂ) :
    qf (Bᴴ * A * B) y = qf A (B *ᵥ y) := by
  unfold Cells.qf
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

lemma qf_diag {n : ℕ} (a : Fin n → ℝ) (y : Fin n → ℂ) :
    qf (Matrix.diagonal fun i => (a i : ℂ)) y = ∑ i, a i * ‖y i‖ ^ 2 := by
  unfold Cells.qf dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal, Pi.star_apply, Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma qf_add' {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) : qf (A + B) y = qf A y + qf B y := by
  unfold Cells.qf
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma qf_sub' {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℂ) : qf (A - B) y = qf A y - qf B y := by
  unfold Cells.qf
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

/-- A Hermitian matrix whose rows have sums of moduli at most `loss` lies between `-diag loss` and `diag loss`. -/
lemma abs_qf_le_rows {n : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (he : E.IsHermitian) (loss : Fin n → ℝ)
    (rows : ∀ i, ∑ j, ‖E i j‖ ≤ loss i) (y : Fin n → ℂ) : |qf E y| ≤ ∑ i, loss i * ‖y i‖ ^ 2 := by
  have h1 : |qf E y| ≤ ∑ i, ∑ j, ‖y i‖ * ‖E i j‖ * ‖y j‖ := by
    unfold Cells.qf dotProduct
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    rw [norm_mul, Pi.star_apply, norm_star]
    unfold Matrix.mulVec dotProduct
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, mul_assoc]
  have h2 : ∀ i j, ‖y i‖ * ‖E i j‖ * ‖y j‖ ≤ (‖E i j‖ * ‖y i‖ ^ 2) / 2 + (‖E i j‖ * ‖y j‖ ^ 2) / 2 := by
    intro i j
    have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖y i‖ ‖y j‖) (norm_nonneg (E i j))
    linarith
  have sym : ∀ i j, ‖E i j‖ = ‖E j i‖ := fun i j => by rw [← he.apply i j, norm_star]
  have h3 : ∑ i, ∑ j, (‖E i j‖ * ‖y i‖ ^ 2) / 2 = ∑ i, ((∑ j, ‖E i j‖) * ‖y i‖ ^ 2) / 2 :=
    Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul, Finset.sum_div]
  have h4 : ∑ i, ∑ j, (‖E i j‖ * ‖y j‖ ^ 2) / 2 = ∑ i, ((∑ j, ‖E i j‖) * ‖y i‖ ^ 2) / 2 := by
    rw [Finset.sum_comm, ← h3]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym j i]
  refine h1.trans ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h2 i j).trans ?_)
  simp only [Finset.sum_add_distrib]
  rw [h3, h4, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_right (rows i) (sq_nonneg ‖y i‖)
  linarith

/-! ## `PackedFront.conclude`, lines 1130-1175 -/

open elimination.stored_forms (grid)

lemma dyadic (m : ℕ) (e : ℤ) (h : m < 2 ^ 53) (lo : -1074 ≤ e) (hi : e ≤ 971) :
    IsFloat64 ((m : ℝ) * (2 : ℝ) ^ e) := by
  have h' : |(m : ℤ)| ≤ 2 ^ 53 - 1 := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have : (m : ℤ) < 2 ^ 53 := by exact_mod_cast h
    omega
  simpa using isFloat64_dyadic h' lo hi

lemma lit_exact (M : ArithModel) {x : ℝ} (h : IsFloat64 x) : (lit M x).IsFin ∧ (lit M x).val = x := by
  have e : lit M x = .finite x h := roundRNVal_eq_self M h
  rw [e]; exact ⟨trivial, rfl⟩

private lemma le_finite_of_nonneg {x y : Float64Val} (hx : NonNegOrInf x) (hy : y.IsFin) (h : Float64Val.le x y) :
    x.IsFin ∧ x.val ≤ y.val := by
  obtain ⟨b, hb, rfl⟩ := exists_finite_of_isFin hy
  cases x with
  | finite a ha => exact ⟨trivial, h⟩
  | posInf => simp [Float64Val.le] at h
  | negInf => exact absurd rfl hx.1
  | nan => simp [Float64Val.le] at h

lemma lt_val {x y : Float64Val} (hx : x.IsFin) (hy : y.IsFin) (h : Float64Val.lt x y) : x.val < y.val := by
  obtain ⟨a, ha, rfl⟩ := exists_finite_of_isFin hx
  obtain ⟨b, hb, rfl⟩ := exists_finite_of_isFin hy
  exact h

/-- Line 1134: if `q SF ≤ 4^90`, then the exact sum of the squares is at most `4^90`. -/
lemma squares_le (M : ArithModel) (l : List Float64Val) (len : l.length ≤ 2 ^ 20)
    (vnn : ∀ ν ∈ l, NonNegOrInf ν)
    (test : Float64Val.le (M.mul_rn (l.foldl (fun a ν => M.add_rn a (M.mul_rn ν ν)) float64Zero) SUM_FACTOR)
      (lit M (4 ^ 90))) : (l.map fun ν => ν.val ^ 2).sum ≤ (4 : ℝ) ^ 90 := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, etaMin = 2 * η := ⟨etaMin / 2, by ring⟩
  have ηh : etaMin / 2 = η := by rw [hη]; ring
  have η0 : 0 ≤ η := by rw [← ηh]; unfold etaMin; positivity
  set q := l.foldl (fun a ν => M.add_rn a (M.mul_rn ν ν)) float64Zero with hq
  have four : IsFloat64 ((4 : ℝ) ^ 90) := by
    have e : (4 : ℝ) ^ 90 = (2 : ℝ) ^ (180 : ℤ) := by norm_num
    rw [e]; exact isFloat64_zpow (by norm_num) (by norm_num)
  have l4 := lit_exact M four
  have sq_nni : ∀ ν : Float64Val, (M.mul_rn ν ν).IsFin → 0 ≤ (M.mul_rn ν ν).val := by
    intro ν h
    rw [mul_rn_val M h]
    exact rn_nonneg M (mul_self_nonneg _)
  have nni : NonNegOrInf (M.mul_rn q SUM_FACTOR) → (M.mul_rn q SUM_FACTOR).IsFin ∧
      (M.mul_rn q SUM_FACTOR).val ≤ (4 : ℝ) ^ 90 := fun h => by
    have := le_finite_of_nonneg h l4.1 test
    rwa [l4.2] at this
  have qn : NonNegOrInf q := by
    have h : ∀ (l : List Float64Val) (a : Float64Val), (∀ ν ∈ l, NonNegOrInf ν) → NonNegOrInf a →
        NonNegOrInf (l.foldl (fun a ν => M.add_rn a (M.mul_rn ν ν)) a) := by
      intro l
      induction l with
      | nil => exact fun a _ h => h
      | cons ν l ih =>
        intro a hv h
        exact ih _ (fun w hw => hv w (List.mem_cons_of_mem _ hw))
          (nonNegOrInf_add_rn M h (Common.nonNegOrInf_mul_rn M (hv ν List.mem_cons_self) (hv ν List.mem_cons_self)))
    exact h l _ vnn nonNegOrInf_zero
  have sfn : NonNegOrInf SUM_FACTOR := nonNegOrInf_of_fin trivial (by
    rw [show SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) from rfl]; norm_num)
  obtain ⟨pf, ple⟩ := nni (Common.nonNegOrInf_mul_rn M qn sfn)
  have qf := (mul_rn_isFin_args M pf).1
  have fin := (foldl_add_rn_isFin_args M l (fun ν => M.mul_rn ν ν) float64Zero (hq ▸ qf)).2
  have lower := (foldl_add_rn_bounds M l (fun ν => M.mul_rn ν ν) float64Zero (hq ▸ qf)
    (by rw [val_float64Zero]) (fun ν h => sq_nni ν (fin ν h))).1
  rw [val_float64Zero, zero_add, ← hq] at lower
  set S := (l.map fun ν => ν.val ^ 2).sum with hS
  have S0 : 0 ≤ S := List.sum_nonneg fun x hx => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx; positivity
  have terms : (1 - u) * S - l.length * η ≤ (l.map fun ν => (M.mul_rn ν ν).val).sum := by
    refine sum_lower_shift _ _ _ _ l fun ν h => ?_
    rw [mul_rn_val M (fin ν h), sq, ← ηh]
    exact rn_ge M (mul_self_nonneg _)
  set T := (l.map fun ν => (M.mul_rn ν ν).val).sum with hT
  have T0 : 0 ≤ T := List.sum_nonneg fun x hx => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx; exact sq_nni v (fin v hv)
  have pow33 : 1 - (2 : ℝ) ^ (-33 : ℤ) ≤ (1 - u) ^ l.length := by
    refine le_trans ?_ (bernoulli_one_sub_u l.length)
    have h1 : (l.length : ℝ) ≤ (2 : ℝ) ^ 20 := by exact_mod_cast len
    have h2 : (l.length : ℝ) * u ≤ (2 : ℝ) ^ 20 * u := mul_le_mul_of_nonneg_right h1 u_nonneg
    have h3 : (2 : ℝ) ^ 20 * u = (2 : ℝ) ^ (-33 : ℤ) := by unfold u; norm_num
    linarith
  have qlow : (1 - (2 : ℝ) ^ (-33 : ℤ)) * T ≤ q.val := (mul_le_mul_of_nonneg_right pow33 T0).trans lower
  have q0 : 0 ≤ q.val := qn.2 qf
  have sf : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  have slow : (1 - u) * (q.val * (1 + 2 ^ (-30 : ℤ))) - η ≤ (M.mul_rn q SUM_FACTOR).val := by
    rw [mul_rn_val M pf, sf, ← ηh]
    exact rn_ge M (mul_nonneg q0 (by norm_num))
  by_contra big
  push Not at big
  have small : etaMin ≤ (2 : ℝ) ^ (-20 : ℤ) := by
    unfold etaMin; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e0 : (0 : ℝ) ≤ etaMin := by unfold etaMin; positivity
  have eta : (l.length : ℝ) * η ≤ 1 := by
    have h1 : (l.length : ℝ) ≤ (2 : ℝ) ^ 20 := by exact_mod_cast len
    have h2 : η ≤ (2 : ℝ) ^ (-20 : ℤ) := by linarith only [small, e0, hη, η0]
    refine (mul_le_mul h1 h2 η0 (by positivity)).trans_eq ?_
    norm_num
  set k := (1 - u) * (1 + (2 : ℝ) ^ (-30 : ℤ)) * (1 - (2 : ℝ) ^ (-33 : ℤ)) with hk
  have c33 : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-33 : ℤ) := by norm_num
  have sf0 : (0 : ℝ) ≤ 1 + 2 ^ (-30 : ℤ) := by norm_num
  have k0 : 0 ≤ k := mul_nonneg (mul_nonneg one_sub_u_nonneg sf0) c33
  have k2 : k ≤ 2 := by rw [hk]; unfold u; norm_num
  have main : 1 + (2 : ℝ) ^ (-31 : ℤ) ≤ k * (1 - u) := by rw [hk]; unfold u; norm_num
  have h1 : k * T ≤ (1 - u) * (q.val * (1 + 2 ^ (-30 : ℤ))) := by
    have h := mul_le_mul_of_nonneg_left qlow (mul_nonneg one_sub_u_nonneg sf0)
    have e : (1 - u) * (1 + (2 : ℝ) ^ (-30 : ℤ)) * q.val = (1 - u) * (q.val * (1 + 2 ^ (-30 : ℤ))) := by ring
    rw [e, ← mul_assoc, ← hk] at h
    exact h
  have h2 := mul_le_mul_of_nonneg_left terms k0
  have h3 := mul_le_mul_of_nonneg_right main S0
  have h4 : k * (l.length * η) ≤ 2 := by
    have c : (0 : ℝ) ≤ l.length * η := mul_nonneg (Nat.cast_nonneg _) η0
    exact (mul_le_mul_of_nonneg_right k2 c).trans (by linarith only [eta])
  have e : k * ((1 - u) * S - l.length * η) = k * (1 - u) * S - k * (l.length * η) := by ring
  have h5 : (8 : ℝ) ≤ (2 : ℝ) ^ (-31 : ℤ) * S := by
    have a : (8 : ℝ) ≤ (2 : ℝ) ^ (-31 : ℤ) * 4 ^ 90 := by norm_num
    exact a.trans (mul_le_mul_of_nonneg_left big.le (by positivity))
  have c : η ≤ 1 := by
    have : (2 : ℝ) ^ (-20 : ℤ) ≤ 1 := by norm_num
    linarith only [this, small, e0, hη, η0]
  linarith only [big, ple, slow, h1, h2, h3, h4, h5, e, c]

/-- Two 64-bit numbers `a < b`, `b` not tiny: `a ≤ (1 - u) b`. -/
private lemma float_gap {a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (big : (2 : ℝ) ^ (-1000 : ℤ) ≤ b) (lt : a < b) : a ≤ (1 - u) * b := by
  obtain ⟨Ma, ea, hMa, -, rfl⟩ := ha
  obtain ⟨Mb, eb, hMb, -, rfl⟩ := hb
  have pos : (0 : ℝ) < (Mb : ℝ) * 2 ^ eb := lt_of_lt_of_le (by positivity) big
  have Mpos : 0 < Mb := by
    have h : (0 : ℝ) < (Mb : ℝ) := pos_of_mul_pos_left pos (by positivity)
    exact_mod_cast h
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, Mb = n := ⟨Mb.toNat, (Int.toNat_of_nonneg Mpos.le).symm⟩
  have n0 : n ≠ 0 := by omega
  have n53 : n < 2 ^ 53 := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)] at hMb
    omega
  -- the leading bit at place 52
  set L := Nat.log2 n with hL
  have L52 : L ≤ 52 := by
    have : L < 53 := (Nat.log2_lt n0).2 n53
    omega
  set j := 52 - L with hj
  set N : ℕ := n * 2 ^ j with hN
  have N1 : 2 ^ 52 ≤ N := by
    have h := Nat.mul_le_mul_right (2 ^ j) (Nat.log2_self_le n0)
    rwa [← hL, ← pow_add, show L + j = 52 by omega] at h
  have N2 : N < 2 ^ 53 := by
    have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := n)) (Nat.two_pow_pos j)
    rwa [← hL, ← pow_add, show L + 1 + j = 53 by omega] at h
  set f : ℤ := eb - j with hf
  set X : ℝ := (2 : ℝ) ^ f with hX
  have X0 : 0 < X := by positivity
  have beq : ((n : ℤ) : ℝ) * 2 ^ eb = (N : ℝ) * X := by
    have e : (2 : ℝ) ^ eb = 2 ^ j * X := by
      rw [hX, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    rw [e, hN]; push_cast; ring
  rw [beq] at lt ⊢
  have uv : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have ub : u * ((N : ℝ) * X) ≤ X := by
    have h : (N : ℝ) ≤ 2 ^ 53 := by exact_mod_cast N2.le
    have h' : u * (N : ℝ) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left h u_nonneg).trans_eq ?_
      rw [uv]; norm_num
    rw [← mul_assoc]
    exact mul_le_of_le_one_left X0.le h'
  have goal : (1 - u) * ((N : ℝ) * X) = (N : ℝ) * X - u * ((N : ℝ) * X) := by ring
  rw [goal]
  rcases le_or_gt f ea with c | c
  · have e : (2 : ℝ) ^ ea = (2 : ℝ) ^ (ea - f).toNat * X := by
      rw [hX, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    set K : ℤ := Ma * 2 ^ (ea - f).toNat with hK
    have aeq : (Ma : ℝ) * 2 ^ ea = (K : ℝ) * X := by rw [e, hK]; push_cast; ring
    rw [aeq] at lt ⊢
    have h : (K : ℝ) < ((N : ℤ) : ℝ) := by
      have := lt_of_mul_lt_mul_right lt X0.le
      exact_mod_cast this
    have h' : K ≤ (N : ℤ) - 1 := Int.le_sub_one_of_lt (by exact_mod_cast h)
    have h2 : (K : ℝ) ≤ (N : ℝ) - 1 := by exact_mod_cast h'
    have h3 := mul_le_mul_of_nonneg_right h2 X0.le
    rw [sub_mul, one_mul] at h3
    linarith
  · have a1 : (Ma : ℝ) * 2 ^ ea ≤ (2 ^ 53 - 1) * (X / 2) := by
      have h1 : (Ma : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast (le_abs_self _).trans hMa
      have h2 : (2 : ℝ) ^ ea ≤ X / 2 := by
        have e : X / 2 = (2 : ℝ) ^ (f - 1) := by rw [hX, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
        rw [e]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact mul_le_mul h1 h2 (by positivity) (by norm_num)
    rcases N1.eq_or_lt with c1 | c1
    · have v : (N : ℝ) = 2 ^ 52 := by rw [← c1]; norm_num
      have w : u * ((N : ℝ) * X) = X / 2 := by rw [v, uv]; ring
      rw [w, v]
      linarith
    · have v : (2 : ℝ) ^ 52 + 1 ≤ (N : ℝ) := by exact_mod_cast c1
      have w := mul_le_mul_of_nonneg_right v X0.le
      linarith

/-- The shift on a pivot (lines 773, 796): `RN(pending + delta) - p` is above every 64-bit number below `delta`, if
`pending ≥ (1 + 2^-31) p` (page, `pending_surplus`, "the factor 1 + 2^-31"). It need not be at least `delta`. -/
lemma shift_above (M : ArithModel) {pend delta x : Float64Val} {p t : ℝ} (df : delta.IsFin)
    (af : (M.add_rn pend delta).IsFin) (p0 : 0 ≤ p) (hp : (1 + 2 ^ (-31 : ℤ)) * p ≤ pend.val)
    (dbig : (2 : ℝ) ^ (-1000 : ℤ) ≤ delta.val) (xf : x.IsFin) (lt : x.val < delta.val)
    (ht : (M.add_rn pend delta).val - p ≤ t) : x.val < t := by
  have gap := float_gap (isFloat64Unbounded_val xf) (isFloat64Unbounded_val df) dbig lt
  have pend0 : 0 ≤ pend.val := le_trans (mul_nonneg (by positivity) p0) hp
  have s := add_rn_val M af
  have sd : delta.val ≤ (M.add_rn pend delta).val := by
    rw [s]
    exact le_rn_of_le M (isFloat64Unbounded_val df) (le_add_of_nonneg_left pend0)
  rcases p0.eq_or_lt with h | h
  · rw [← h, sub_zero] at ht
    exact lt.trans_le (sd.trans ht)
  have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ pend.val + delta.val :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (dbig.trans (le_add_of_nonneg_left pend0))
  have low : (1 - u) * (pend.val + delta.val) ≤ (M.add_rn pend delta).val := by
    rw [s]; exact rn_ge_of_normal M big
  have k : 0 < (1 - u) * (1 + 2 ^ (-31 : ℤ)) - 1 := by unfold u; norm_num
  have h1 := mul_le_mul_of_nonneg_left hp (one_sub_u_nonneg)
  have h2 := mul_pos k h
  linarith

/-- The algebra of `conclude` (page, Lemma 3 and Why, step 5): the elimination inequality from the matrix identity,
a bound `lo` on the row sums of the errors, and stored losses `st ≥ lo + m d 2^-92`. -/
lemma conclude_algebra {k m K d : ℕ} (Mx E : Matrix (Fin (k + m)) (Fin (k + m)) ℂ)
    (F : Matrix (Fin (k + m)) (Fin K) ℂ) (σ : Fin K → ℝ) (C : Matrix (Fin m) (Fin m) ℂ) (t lo : Fin (k + m) → ℝ)
    (e : Fin (k + m) → ℤ) (ids : Fin m → ℕ) (Ns : Fin m → Fin m → ℤ × ℤ) (st : Fin m → Float64Val)
    (signs : ∀ c, σ c = 1 ∨ σ c = -1) (Eh : E.IsHermitian) (Ch : C.IsHermitian)
    (eq : Matrix.diagonal (fun i => (2 : ℂ) ^ (-e i)) * Mx * Matrix.diagonal (fun i => (2 : ℂ) ^ (-e i)) =
      F * Matrix.diagonal (fun c => (σ c : ℂ)) * Fᴴ + scatter (Fin.natAdd k) (Fin.natAdd k) C
        + Matrix.diagonal (fun i => (t i : ℂ)) + E)
    (Erow : ∀ i, ∑ j, ‖E i j‖ ≤ lo i)
    (packC : ∀ i j, ‖C i j - herm (fun i j => (2 : ℂ) ^ (-92 : ℤ) * ⟨(Ns i j).1, (Ns i j).2⟩) i j‖
      ≤ (d : ℕ) * 2 ^ (-92 : ℤ))
    (sge : ∀ i : Fin m, lo (Fin.natAdd k i) + (m * d : ℕ) * 2 ^ (-92 : ℤ) ≤ (st i).val)
    (below : ∀ i : Fin (k + m), (i : ℕ) < k → lo i < t i) (tR : ∀ i : Fin m, 0 ≤ t (Fin.natAdd k i))
    (lo0 : ∀ i, 0 < lo i) :
    (∀ i : Fin m, 0 < (st i).val) ∧
    ElimIneq Mx (fun c i => if σ c < 0 then F i c * (2 : ℂ) ^ (e i) else 0)
      (fun p => (t p - lo p) * (4 : ℝ) ^ (e p)) (Fin.natAdd k)
      (Cells.StoredForm.value ⟨ids, Ns, fun i => e (Fin.natAdd k i), st⟩) := by
  have spos : ∀ i : Fin m, 0 < (st i).val := by
    intro i
    refine lt_of_lt_of_le ?_ (sge i)
    exact add_pos_of_pos_of_nonneg (lo0 _) (by positivity)
  refine ⟨spos, fun p hp => ?_, fun x => ?_⟩
  · have pk : (p : ℕ) < k := by
      by_contra h
      have hp' : (p : ℕ) - k < m := by have := p.isLt; omega
      refine hp (Finset.mem_image.2 ⟨⟨(p : ℕ) - k, hp'⟩, Finset.mem_univ _, ?_⟩)
      exact Fin.ext (by simp; omega)
    exact mul_pos (sub_pos.2 (below p pk)) (zpow_pos (by norm_num) _)
  set y : Fin (k + m) → ℂ := fun i => (2 : ℂ) ^ (e i) * x i with hy
  set w : Fin m → ℂ := fun i => y (Fin.natAdd k i) with hw
  set D : Matrix (Fin (k + m)) (Fin (k + m)) ℂ := Matrix.diagonal (fun i => (2 : ℂ) ^ (-e i)) with hD
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  have star2 : ∀ z : ℤ, star ((2 : ℂ) ^ z) = (2 : ℂ) ^ z := fun z => by
    rw [star_zpow₀]; congr 1; exact Complex.conj_ofNat 2
  have Dh : Dᴴ = D := by
    rw [hD, Matrix.diagonal_conjTranspose]
    congr 1; funext i; exact star2 _
  have Dy : D *ᵥ y = x := by
    funext i
    rw [hD, Matrix.mulVec_diagonal, hy]
    simp only
    rw [← mul_assoc, ← zpow_add₀ two, neg_add_cancel, zpow_zero, one_mul]
  -- the form of `Mx`, term by term
  have lhs : qf Mx x = ∑ c, σ c * ‖(Fᴴ *ᵥ y) c‖ ^ 2 + qf C w + ∑ i, t i * ‖y i‖ ^ 2 + qf E y := by
    rw [← Dy, ← qf_conj, Dh, eq, qf_add', qf_add', qf_add', qf_diag]
    have a : qf (F * Matrix.diagonal (fun c => (σ c : ℂ)) * Fᴴ) y = ∑ c, σ c * ‖(Fᴴ *ᵥ y) c‖ ^ 2 := by
      have := qf_conj (Matrix.diagonal fun c => (σ c : ℂ)) Fᴴ y
      rw [Matrix.conjTranspose_conjTranspose] at this
      rw [this, qf_diag]
    have b : qf (scatter (Fin.natAdd k) (Fin.natAdd k) C) y = qf C w := by
      unfold Cells.scatter
      rw [qf_conj, Cells.sel_mulVec]
      rfl
    rw [a, b]
  -- the negative signs
  have neg : ∀ c, 0 ≤ σ c * ‖(Fᴴ *ᵥ y) c‖ ^ 2
      + ‖star (fun i => if σ c < 0 then F i c * (2 : ℂ) ^ (e i) else 0) ⬝ᵥ x‖ ^ 2 := by
    intro c
    rcases signs c with h | h
    · rw [h, one_mul]; positivity
    · have n : σ c < 0 := by rw [h]; norm_num
      have eqf : star (fun i => if σ c < 0 then F i c * (2 : ℂ) ^ (e i) else 0) ⬝ᵥ x = (Fᴴ *ᵥ y) c := by
        unfold dotProduct Matrix.mulVec dotProduct
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, if_pos n, star_mul', star2]
        simp only [Matrix.conjTranspose_apply, hy]
        ring
      rw [eqf, h]
      linarith
  have Eb := abs_le.1 (abs_qf_le_rows E Eh lo Erow y)
  -- the stored form
  set H : Matrix (Fin m) (Fin m) ℂ := herm (fun i j => (2 : ℂ) ^ (-92 : ℤ) * ⟨(Ns i j).1, (Ns i j).2⟩) with hH
  have Sq : qf (Cells.StoredForm.value ⟨ids, Ns, fun i => e (Fin.natAdd k i), st⟩) (x ∘ Fin.natAdd k)
      = qf H w - ∑ i, (st i).val * ‖w i‖ ^ 2 := by
    unfold Cells.StoredForm.value
    dsimp only
    set D2 : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun i => (2 : ℂ) ^ (e (Fin.natAdd k i))) with hD2
    have h2 : D2ᴴ = D2 := by
      rw [hD2, Matrix.diagonal_conjTranspose]
      congr 1; funext i; exact star2 _
    have v : D2 *ᵥ (x ∘ Fin.natAdd k) = w := by
      funext i
      rw [hD2, Matrix.mulVec_diagonal]
      rfl
    have := qf_conj (H - Matrix.diagonal (fun i =>
      (((st i).val : ℝ) : ℂ))) D2 (x ∘ Fin.natAdd k)
    rw [h2, v, qf_sub', qf_diag] at this
    exact this
  have HC : qf H w ≤ qf C w + ∑ i, ((m * d : ℕ) * (2 : ℝ) ^ (-92 : ℤ)) * ‖w i‖ ^ 2 := by
    have herm' : (H - C).IsHermitian := (Cells.herm_isHermitian _).sub Ch
    have rows : ∀ i, ∑ j, ‖(H - C) i j‖ ≤ (m * d : ℕ) * (2 : ℝ) ^ (-92 : ℤ) := by
      intro i
      have h : ∀ j ∈ Finset.univ, ‖(H - C) i j‖ ≤ (d : ℝ) * 2 ^ (-92 : ℤ) := fun j _ => by
        rw [Matrix.sub_apply, norm_sub_rev]; exact packC i j
      refine (Finset.sum_le_sum h).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have b := (abs_le.1 (abs_qf_le_rows (H - C) herm' _ rows w)).2
    rw [qf_sub'] at b
    linarith
  have Sle : qf (Cells.StoredForm.value ⟨ids, Ns, fun i => e (Fin.natAdd k i), st⟩) (x ∘ Fin.natAdd k)
      ≤ qf C w - ∑ i, lo (Fin.natAdd k i) * ‖w i‖ ^ 2 := by
    rw [Sq]
    have h : ∑ i, lo (Fin.natAdd k i) * ‖w i‖ ^ 2 + ∑ i, ((m * d : ℕ) * (2 : ℝ) ^ (-92 : ℤ)) * ‖w i‖ ^ 2
        ≤ ∑ i, (st i).val * ‖w i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (sge i) (sq_nonneg _)
    linarith
  have ynorm : ∀ i, ‖y i‖ ^ 2 = (4 : ℝ) ^ (e i) * ‖x i‖ ^ 2 := by
    intro i
    rw [hy]
    simp only
    rw [norm_mul, norm_zpow, mul_pow, Complex.norm_two, ← zpow_natCast ((2 : ℝ) ^ (e i)), ← zpow_mul,
      show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_mul, mul_comm (e i)]
    norm_num
  -- the sum over the places outside `R` is the sum over the pivots
  have inj : Set.InjOn (Fin.natAdd k : Fin m → Fin (k + m)) (Finset.univ : Finset (Fin m)) :=
    fun a _ b _ h => Fin.natAdd_injective m k h
  have compl : ∀ f : Fin (k + m) → ℝ, ∑ p ∈ (Finset.univ.image (Fin.natAdd k : Fin m → Fin (k + m)))ᶜ, f p
      = ∑ i : Fin k, f (Fin.castAdd m i) := by
    intro f
    have h1 := Finset.sum_compl_add_sum (Finset.univ.image (Fin.natAdd k : Fin m → Fin (k + m))) f
    rw [Finset.sum_image inj, Fin.sum_univ_add f] at h1
    linarith
  rw [compl]
  have split : ∑ i, t i * ‖y i‖ ^ 2 - ∑ i, lo i * ‖y i‖ ^ 2
      ≥ ∑ i : Fin k, (t (Fin.castAdd m i) - lo (Fin.castAdd m i)) * (4 : ℝ) ^ (e (Fin.castAdd m i))
          * ‖x (Fin.castAdd m i)‖ ^ 2 - ∑ i, lo (Fin.natAdd k i) * ‖w i‖ ^ 2 := by
    rw [ge_iff_le, ← Finset.sum_sub_distrib, Fin.sum_univ_add (fun i => t i * ‖y i‖ ^ 2 - lo i * ‖y i‖ ^ 2),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (Finset.sum_le_sum fun i _ => ?_)
    · rw [ynorm]; ring
    · have := mul_nonneg (tR i) (sq_nonneg ‖y (Fin.natAdd k i)‖)
      rw [hw]
      simp only
      linarith
  have negs : -(∑ c, σ c * ‖(Fᴴ *ᵥ y) c‖ ^ 2)
      ≤ ∑ c, ‖star (fun i => if σ c < 0 then F i c * (2 : ℂ) ^ (e i) else 0) ⬝ᵥ x‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun c _ => by have := neg c; linarith
  have E1 := Eb.1
  rw [lhs]
  linarith

end Lists

section Dense

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.Rnd2aDefs (cutRange middleOf ceilDiv)
open scoped BigOperators ComplexConjugate Matrix


open elimination.stored_forms (SUM_FACTOR UNDERFLOW_FLOOR)

open arith.residue_product (exact_pow2)

open arith.front (places mem_places Subtracted)

open Cells (qf herm ElimIneq)

/-! ## `|Re z| + |Im z|` -/

lemma abs1_nonneg (z : ℂ) : 0 ≤ abs1 z := add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma abs1_add_le (x y : ℂ) : abs1 (x + y) ≤ abs1 x + abs1 y := by
  unfold abs1
  rw [Complex.add_re, Complex.add_im]
  have h1 := abs_add_le x.re y.re
  have h2 := abs_add_le x.im y.im
  linarith

lemma abs1_neg (x : ℂ) : abs1 (-x) = abs1 x := by
  unfold abs1; rw [Complex.neg_re, Complex.neg_im, abs_neg, abs_neg]

lemma abs1_sub_le (x y : ℂ) : abs1 (x - y) ≤ abs1 x + abs1 y := by
  rw [sub_eq_add_neg, ← abs1_neg y]; exact abs1_add_le _ _

lemma abs1_conj (x : ℂ) : abs1 (conj x) = abs1 x := by
  unfold abs1; rw [Complex.conj_re, Complex.conj_im, abs_neg]

lemma abs1_le_norm (z : ℂ) : abs1 z ≤ 2 * ‖z‖ := by
  have h1 := Complex.abs_re_le_norm z
  have h2 := Complex.abs_im_le_norm z
  unfold abs1; linarith

lemma norm_le_abs1 (z : ℂ) : ‖z‖ ≤ abs1 z := Complex.norm_le_abs_re_add_abs_im z

lemma size_eq_abs1 {k : Kind} (x : NumOf k) : NumOf.size x = abs1 (NumOf.val x) := by
  cases k
  · simp [NumOf.size, NumOf.val, abs1]
  · rfl

/-- What `Low u` says of a pair with a finite high word. -/
lemma low_abs1 {k : Kind} (W : PairOf k) (h : W.Low u) (hf : W.hi.IsFin) :
    W.lo.IsFin ∧ abs1 (NumOf.val W.lo) ≤ u * abs1 (NumOf.val W.hi) := by
  obtain ⟨hi, lo⟩ := W
  cases k
  · obtain ⟨f, b⟩ := h hf
    refine ⟨f, ?_⟩
    rw [← size_eq_abs1, ← size_eq_abs1]
    exact b
  · obtain ⟨f1, b1⟩ := h.1 hf.1
    obtain ⟨f2, b2⟩ := h.2 hf.2
    refine ⟨⟨f1, f2⟩, ?_⟩
    rw [← size_eq_abs1, ← size_eq_abs1]
    refine (add_le_add b1 b2).trans_eq ?_
    exact (mul_add _ _ _).symm

lemma low_val {k : Kind} (W : PairOf k) (h : W.Low u) (hf : W.hi.IsFin) :
    abs1 W.val ≤ (1 + u) * abs1 (NumOf.val W.hi) := by
  have b := (low_abs1 W h hf).2
  refine (abs1_add_le _ _).trans ?_
  linarith

/-! ## The calls of other functions -/

/-- One subtraction of `crt_tile` (`arith/residue_product.py:443-464`, conclusions 1 and 2 of its section). -/
def OneSub {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) : Prop :=
  ∀ Z V, ‖Z‖ ≤ 1 → ∀ W ∈ sub Z V, W.Low u ∧ (W.hi.IsFin → V.IsFin ∧
    abs1 (W.val - (V.val - Z)) ≤ 6 / 5 * u ^ 2 * NumOf.size W.hi +
      (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 * abs1 Z + NumOf.size V.hi + NumOf.size V.lo))

/-- `abs_sums` on the lower triangle of the square block `[a, b)`, `diag = 0`, with one vector for rows and columns
(`arith/front.py:34-46`; kernel `fk_abs_sums`, last conclusion). -/
def AbsSame {α : Type} (size : α → ℝ) (fin : α → Prop)
    (call : ℕ → ℕ → (ℕ → ℕ → α) → (ℕ → Float64Val) → Prog (ℕ → Float64Val)) : Prop :=
  ∀ a b X old, (∀ i, NonNegOrInf (old i)) → ∀ new ∈ call a b X old,
    (∀ i, NonNegOrInf (new i)) ∧ (∀ i, i ∉ Finset.Ico a b → new i = old i) ∧
    ∀ i ∈ Finset.Ico a b, (new i).IsFin → (old i).IsFin ∧ (∀ j ∈ Finset.Ico a b, fin (X (max i j) (min i j))) ∧
      (old i).val + ∑ j ∈ Finset.Ico a b, size (X (max i j) (min i j)) ≤ (new i).val

/-- `abs_sums` on the rows `[i0, i1)` and columns `[a, b)` of a matrix: the row sums are added to the first vector, the
column sums to the second (`arith/front.py:34-46`; kernel `fk_abs_sums`). -/
def AbsRect {α : Type} (size : α → ℝ) (fin : α → Prop)
    (call : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → α) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))) : Prop :=
  ∀ i0 i1 a b X oldR oldC, (∀ i, NonNegOrInf (oldR i)) → (∀ j, NonNegOrInf (oldC j)) →
    ∀ out ∈ call i0 i1 a b X oldR oldC,
    (∀ i, NonNegOrInf (out.1 i)) ∧ (∀ j, NonNegOrInf (out.2 j)) ∧
    (∀ i, i ∉ Finset.Ico i0 i1 → out.1 i = oldR i) ∧ (∀ j, j ∉ Finset.Ico a b → out.2 j = oldC j) ∧
    (∀ i ∈ Finset.Ico i0 i1, (out.1 i).IsFin → (oldR i).IsFin ∧ (∀ j ∈ Finset.Ico a b, fin (X i j)) ∧
      (oldR i).val + ∑ j ∈ Finset.Ico a b, size (X i j) ≤ (out.1 i).val) ∧
    (∀ j ∈ Finset.Ico a b, (out.2 j).IsFin → (oldC j).IsFin ∧ (∀ i ∈ Finset.Ico i0 i1, fin (X i j)) ∧
      (oldC j).val + ∑ i ∈ Finset.Ico i0 i1, size (X i j) ≤ (out.2 j).val)

/-- `quant i0 i1 a b`: the rows `[i0, i1)` of a candidate of the factor in the columns `[a, b)`, put on the grid by
`to_integers` with `quantise` and then read without a report, with the norms `int_norm` of the rows (`bits = 90`). Which
candidate it was does not matter. -/
def Quantised (good : ℂ → Prop) (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) : Prop :=
  ∀ i0 i1 a b, ∀ q ∈ quant i0 i1 a b, ∀ i ∈ Finset.Ico i0 i1, (∀ c ∈ Finset.Ico a b, good (q.1 i c)) ∧
    ∑ c ∈ Finset.Ico a b, ‖q.1 i c‖ ^ 2 ≤ 1 ∧ (q.2 i).IsFin ∧ 0 ≤ (q.2 i).val ∧
    ∑ c ∈ Finset.Ico a b, ‖q.1 i c‖ ^ 2 ≤ ((q.2 i).val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2

/-! ## The state of a pass -/

/-- What `_Sweep.diagonal` and `_Sweep.panel` read and write. Places are `(row, column)`. `neg c`: column `c` has the
sign `-1`. `sq i`: the norms whose squares have been added to `qB_i`. `hist`, `gD`, `gB`, `gC` are for the proof. -/
structure DenseState (k : Kind) where
  F : ℕ → ℕ → ℂ
  neg : ℕ → Bool
  work : ℕ × ℕ → PairOf k
  rD : ℕ → Float64Val
  rB : ℕ → Float64Val
  rC : ℕ → Float64Val
  sq : ℕ → List Float64Val
  hist : ℕ × ℕ → List ℂ
  gD : ℕ → ℝ
  gB : ℕ → ℝ
  gC : ℕ → ℝ

/-- The signs `±1`. -/
def signOf (neg : ℕ → Bool) (c : ℕ) : ℂ := if neg c then -1 else 1

lemma norm_signOf (neg : ℕ → Bool) (c : ℕ) : ‖signOf neg c‖ ≤ 1 := by
  unfold signOf; split <;> simp

lemma dense_inner_le (S : Finset ℕ) (x y s : ℕ → ℂ) (hs : ∀ c, ‖s c‖ ≤ 1)
    (hx : ∑ c ∈ S, ‖x c‖ ^ 2 ≤ 1) (hy : ∑ c ∈ S, ‖y c‖ ^ 2 ≤ 1) : ‖∑ c ∈ S, x c * s c * conj (y c)‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ c ∈ S, ‖x c * s c * conj (y c)‖ ≤ (‖x c‖ ^ 2 + ‖y c‖ ^ 2) / 2 := by
    intro c _
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have h1 : ‖x c‖ * ‖s c‖ ≤ ‖x c‖ := mul_le_of_le_one_right (norm_nonneg _) (hs c)
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (y c))
    have h3 := two_mul_le_add_sq ‖x c‖ ‖y c‖
    linarith
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith

/-! ## `_Sweep.panel`, lines 272-295 -/

/-- Lines 283-295 for the strip of rows `[i0, i1)` and the columns `[a, b)`. `G`: the factor of the block (`rb`), `neg`
its signs. The rows on the grid are a proposal made with the stored inverse (lines 276-288). `first`: the first pass,
where both kinds of sums go into `rD`. -/
noncomputable def dense_strip {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (first : Bool) (G : ℕ → ℕ → ℂ) (neg : ℕ → Bool) (a b i0 i1 : ℕ) (s : DenseState k) : Prog (DenseState k) := do
  let q ← quant i0 i1 a b
  let F : ℕ → ℕ → ℂ := fun i c => if i ∈ Finset.Ico i0 i1 ∧ c ∈ Finset.Ico a b then q.1 i c else s.F i c
  let W ← Prog.each fun p : ℕ × ℕ =>
    if p ∈ places a b i0 i1 false then sub (update_Z F G (signOf neg) a b p) (s.work p) else pure (s.work p)
  let r ← absRect i0 i1 a b (fun i j => (W (i, j)).hi) (if first then s.rD else s.rB) (if first then s.rD else s.rC)
  pure { s with
    F := F, work := W
    sq := fun i => if i ∈ Finset.Ico i0 i1 then s.sq i ++ [q.2 i] else s.sq i
    rD := if first then fun i => if i ∈ Finset.Ico i0 i1 then r.1 i else r.2 i else s.rD
    rB := if first then s.rB else r.1
    rC := if first then s.rC else r.2 }

/-- What the rows `[i0, i1)` of a panel do, without the sums. -/
structure Panelled {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (good : ℂ → Prop) (G : ℕ → ℕ → ℂ)
    (neg : ℕ → Bool) (a b i0 i1 : ℕ) (s t : DenseState k) : Prop where
  signs : t.neg = s.neg
  ghosts : t.hist = s.hist ∧ t.gD = s.gD ∧ t.gB = s.gB ∧ t.gC = s.gC
  keep : ∀ i c, ¬ (i ∈ Finset.Ico i0 i1 ∧ c ∈ Finset.Ico a b) → t.F i c = s.F i c
  rows : ∀ i ∈ Finset.Ico i0 i1, (∀ c ∈ Finset.Ico a b, good (t.F i c)) ∧ ∑ c ∈ Finset.Ico a b, ‖t.F i c‖ ^ 2 ≤ 1
  one : ∀ p ∈ places a b i0 i1 false, ‖update_Z t.F G (signOf neg) a b p‖ ≤ 1 ∧
    t.work p ∈ sub (update_Z t.F G (signOf neg) a b p) (s.work p) ∧ (t.work p).Low u
  same : ∀ p, p ∉ places a b i0 i1 false → t.work p = s.work p
  squares : ∀ i, ∃ N, t.sq i = s.sq i ++ N ∧ N.length ≤ (if i ∈ Finset.Ico i0 i1 then 1 else 0) ∧
    (∀ ν ∈ N, ν.IsFin ∧ 0 ≤ ν.val) ∧
    (i ∈ Finset.Ico i0 i1 → ∑ c ∈ Finset.Ico a b, ‖t.F i c‖ ^ 2 ≤
      (N.map fun ν => (ν.val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2).sum)

/-- A sum after calls: never negative and never `-∞`; if it is finite, then the old one was, and it has grown by at
least `g`. -/
def DenseGain (old new : Float64Val) (g : ℝ) : Prop := NonNegOrInf new ∧ (new.IsFin → old.IsFin ∧ old.val + g ≤ new.val)

lemma DenseGain.refl {x : Float64Val} (h : NonNegOrInf x) : DenseGain x x 0 :=
  ⟨h, fun f => ⟨f, (add_zero _).le⟩⟩

lemma DenseGain.trans {x y z : Float64Val} {g h : ℝ} (p : DenseGain x y g) (q : DenseGain y z h) :
    DenseGain x z (g + h) := by
  refine ⟨q.1, fun f => ?_⟩
  obtain ⟨fy, ly⟩ := q.2 f
  obtain ⟨fx, lx⟩ := p.2 fy
  exact ⟨fx, by linarith⟩

lemma DenseGain.mono {x y : Float64Val} {g h : ℝ} (p : DenseGain x y g) (le : h ≤ g) : DenseGain x y h :=
  ⟨p.1, fun f => ⟨(p.2 f).1, by have := (p.2 f).2; linarith⟩⟩

/-- What the rows `[i0, i1)` of a panel do to the sums. -/
structure PanelSums {k : Kind} (first : Bool) (a b i0 i1 : ℕ) (s t : DenseState k) : Prop where
  d : first = true →
    (∀ i, DenseGain (s.rD i) (t.rD i)
      ((if i ∈ Finset.Ico i0 i1 then ∑ j ∈ Finset.Ico a b, NumOf.size (t.work (i, j)).hi else 0) +
        (if i ∈ Finset.Ico a b then ∑ i' ∈ Finset.Ico i0 i1, NumOf.size (t.work (i', i)).hi else 0))) ∧
    (∀ p ∈ places a b i0 i1 false, (t.rD p.1).IsFin ∨ (t.rD p.2).IsFin → (t.work p).hi.IsFin) ∧
    t.rB = s.rB ∧ t.rC = s.rC
  r : first = false →
    (∀ i, DenseGain (s.rB i) (t.rB i)
      (if i ∈ Finset.Ico i0 i1 then ∑ j ∈ Finset.Ico a b, NumOf.size (t.work (i, j)).hi else 0)) ∧
    (∀ j, DenseGain (s.rC j) (t.rC j)
      (if j ∈ Finset.Ico a b then ∑ i ∈ Finset.Ico i0 i1, NumOf.size (t.work (i, j)).hi else 0)) ∧
    (∀ p ∈ places a b i0 i1 false, (t.rB p.1).IsFin ∨ (t.rC p.2).IsFin → (t.work p).hi.IsFin) ∧
    t.rD = s.rD

lemma mem_panel {a b i0 i1 : ℕ} {p : ℕ × ℕ} :
    p ∈ places a b i0 i1 false ↔ p.1 ∈ Finset.Ico i0 i1 ∧ p.2 ∈ Finset.Ico a b := by
  rw [mem_places, Finset.mem_Ico, Finset.mem_Ico]
  simp only [Bool.false_eq_true, if_false]
  omega

/-- Sums that are never negative. -/
def SumsStart {k : Kind} (s : DenseState k) : Prop :=
  (∀ i, NonNegOrInf (s.rD i)) ∧ (∀ i, NonNegOrInf (s.rB i)) ∧ (∀ i, NonNegOrInf (s.rC i))

lemma strip_spec {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absRect : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))) (good : ℂ → Prop)
    (hsub : OneSub sub) (hq : Quantised good quant) (first : Bool) (G : ℕ → ℕ → ℂ) (neg : ℕ → Bool) (a b i0 i1 : ℕ)
    (sep : first = true → b ≤ i0) (rowsG : ∀ j ∈ Finset.Ico a b, ∑ c ∈ Finset.Ico a b, ‖G j c‖ ^ 2 ≤ 1)
    (s t : DenseState k) (out : t ∈ dense_strip sub absRect quant first G neg a b i0 i1 s) (hneg : s.neg = neg) :
    Panelled sub good G neg a b i0 i1 s t ∧
      (AbsRect NumOf.size NumOf.IsFin absRect → SumsStart s → SumsStart t ∧ PanelSums first a b i0 i1 s t) := by
  unfold dense_strip at out
  obtain ⟨q, hqm, W, hW, r, hr, e⟩ := out
  obtain rfl := Prog.mem_pure.1 e
  set F : ℕ → ℕ → ℂ := fun i c => if i ∈ Finset.Ico i0 i1 ∧ c ∈ Finset.Ico a b then q.1 i c else s.F i c with hF
  have rows := hq i0 i1 a b q hqm
  have Fin : ∀ i ∈ Finset.Ico i0 i1, ∀ c ∈ Finset.Ico a b, F i c = q.1 i c := fun i hi c hc => by
    simp only [hF, if_pos (And.intro hi hc)]
  have Fsum : ∀ i ∈ Finset.Ico i0 i1, ∑ c ∈ Finset.Ico a b, ‖F i c‖ ^ 2 = ∑ c ∈ Finset.Ico a b, ‖q.1 i c‖ ^ 2 :=
    fun i hi => Finset.sum_congr rfl fun c hc => by rw [Fin i hi c hc]
  have one : ∀ p ∈ places a b i0 i1 false, ‖update_Z F G (signOf neg) a b p‖ ≤ 1 ∧
      W p ∈ sub (update_Z F G (signOf neg) a b p) (s.work p) ∧ (W p).Low u := by
    intro p hp
    have h := mem_panel.1 hp
    have z : ‖update_Z F G (signOf neg) a b p‖ ≤ 1 := by
      refine dense_inner_le _ _ _ _ (norm_signOf neg) ?_ (rowsG _ h.2)
      rw [Fsum _ h.1]; exact (rows _ h.1).2.1
    have m := hW p
    dsimp only at m
    rw [if_pos hp] at m
    exact ⟨z, m, (hsub _ _ z _ m).1⟩
  have P : Panelled sub good G neg a b i0 i1 s
      { s with
        F := F, work := W
        sq := fun i => if i ∈ Finset.Ico i0 i1 then s.sq i ++ [q.2 i] else s.sq i
        rD := if first then fun i => if i ∈ Finset.Ico i0 i1 then r.1 i else r.2 i else s.rD
        rB := if first then s.rB else r.1
        rC := if first then s.rC else r.2 } := by
    refine ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, fun i c h => ?_, fun i hi => ?_, one, fun p hp => ?_, fun i => ?_⟩
    · exact if_neg h
    · refine ⟨fun c hc => ?_, ?_⟩
      · change good (F i c)
        rw [Fin i hi c hc]; exact (rows i hi).1 c hc
      · change ∑ c ∈ Finset.Ico a b, ‖F i c‖ ^ 2 ≤ 1
        rw [Fsum i hi]; exact (rows i hi).2.1
    · have m := hW p
      dsimp only at m
      rwa [if_neg hp] at m
    · dsimp only
      by_cases hi : i ∈ Finset.Ico i0 i1
      · simp only [if_pos hi]
        obtain ⟨-, -, fin, pos, norm⟩ := rows i hi
        refine ⟨[q.2 i], rfl, le_rfl, fun ν hν => ?_, fun _ => ?_⟩
        · obtain rfl := List.mem_singleton.1 hν
          exact ⟨fin, pos⟩
        · change ∑ c ∈ Finset.Ico a b, ‖F i c‖ ^ 2 ≤ _
          rw [Fsum i hi]
          simpa using norm
      · simp only [if_neg hi]
        exact ⟨[], (List.append_nil _).symm, le_rfl, fun ν hν => absurd hν List.not_mem_nil, fun h => absurd h hi⟩
  refine ⟨P, fun habs start => ?_⟩
  obtain ⟨sD, sB, sC⟩ := start
  cases first with
  | true =>
    simp only [if_true] at hr ⊢
    obtain ⟨n1, n2, k1, k2, g1, g2⟩ := habs i0 i1 a b _ _ _ sD sD r hr
    have disj : ∀ i ∈ Finset.Ico i0 i1, i ∉ Finset.Ico a b := by
      intro i hi h
      have := sep rfl
      rw [Finset.mem_Ico] at hi h
      omega
    refine ⟨⟨fun i => ?_, sB, sC⟩, ⟨fun _ => ⟨fun i => ?_, fun p hp fin => ?_, rfl, rfl⟩,
      fun h => absurd h (by simp)⟩⟩
    · change NonNegOrInf (if i ∈ Finset.Ico i0 i1 then r.1 i else r.2 i)
      split
      · exact n1 i
      · exact n2 i
    · change DenseGain (s.rD i) (if i ∈ Finset.Ico i0 i1 then r.1 i else r.2 i)
        ((if i ∈ Finset.Ico i0 i1 then ∑ j ∈ Finset.Ico a b, NumOf.size (W (i, j)).hi else 0) +
          (if i ∈ Finset.Ico a b then ∑ i' ∈ Finset.Ico i0 i1, NumOf.size (W (i', i)).hi else 0))
      by_cases hi : i ∈ Finset.Ico i0 i1
      · rw [if_pos hi, if_pos hi, if_neg (disj i hi), add_zero]
        exact ⟨n1 i, fun f => ⟨(g1 i hi f).1, (g1 i hi f).2.2⟩⟩
      · rw [if_neg hi, if_neg hi, zero_add]
        by_cases hj : i ∈ Finset.Ico a b
        · rw [if_pos hj]
          exact ⟨n2 i, fun f => ⟨(g2 i hj f).1, (g2 i hj f).2.2⟩⟩
        · rw [if_neg hj, k2 i hj]
          exact DenseGain.refl (sD i)
    · have h := mem_panel.1 hp
      change (W p).hi.IsFin
      rcases fin with fin | fin
      · have f : (r.1 p.1).IsFin := by
          have e : (if p.1 ∈ Finset.Ico i0 i1 then r.1 p.1 else r.2 p.1) = r.1 p.1 := if_pos h.1
          exact e ▸ fin
        exact (g1 p.1 h.1 f).2.1 p.2 h.2
      · have f : (r.2 p.2).IsFin := by
          have no : p.2 ∉ Finset.Ico i0 i1 := fun c => disj _ c h.2
          have e : (if p.2 ∈ Finset.Ico i0 i1 then r.1 p.2 else r.2 p.2) = r.2 p.2 := if_neg no
          exact e ▸ fin
        exact (g2 p.2 h.2 f).2.1 p.1 h.1
  | false =>
    simp only [Bool.false_eq_true, if_false] at hr ⊢
    obtain ⟨n1, n2, k1, k2, g1, g2⟩ := habs i0 i1 a b _ _ _ sB sC r hr
    refine ⟨⟨sD, n1, n2⟩, ⟨fun h => absurd h (by simp), fun _ => ⟨fun i => ?_, fun j => ?_, fun p hp fin => ?_, rfl⟩⟩⟩
    · change DenseGain (s.rB i) (r.1 i)
        (if i ∈ Finset.Ico i0 i1 then ∑ j ∈ Finset.Ico a b, NumOf.size (W (i, j)).hi else 0)
      by_cases hi : i ∈ Finset.Ico i0 i1
      · rw [if_pos hi]
        exact ⟨n1 i, fun f => ⟨(g1 i hi f).1, (g1 i hi f).2.2⟩⟩
      · rw [if_neg hi, k1 i hi]
        exact DenseGain.refl (sB i)
    · change DenseGain (s.rC j) (r.2 j)
        (if j ∈ Finset.Ico a b then ∑ i ∈ Finset.Ico i0 i1, NumOf.size (W (i, j)).hi else 0)
      by_cases hj : j ∈ Finset.Ico a b
      · rw [if_pos hj]
        exact ⟨n2 j, fun f => ⟨(g2 j hj f).1, (g2 j hj f).2.2⟩⟩
      · rw [if_neg hj, k2 j hj]
        exact DenseGain.refl (sC j)
    · have h := mem_panel.1 hp
      rcases fin with fin | fin
      · exact (g1 p.1 h.1 fin).2.1 p.2 h.2
      · exact (g2 p.2 h.2 fin).2.1 p.1 h.1

private lemma ico_split (f : ℕ → ℝ) {i0 x i1 : ℕ} (h0 : i0 ≤ x) (h1 : x ≤ i1) (i : ℕ) :
    (if i ∈ Finset.Ico i0 i1 then f i else 0) =
      (if i ∈ Finset.Ico i0 x then f i else 0) + (if i ∈ Finset.Ico x i1 then f i else 0) := by
  simp only [Finset.mem_Ico]
  split_ifs <;> first | (exfalso; omega) | simp

lemma panel_compose {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)} {good : ℂ → Prop} {G : ℕ → ℕ → ℂ}
    {neg : ℕ → Bool} {first : Bool} {a b i0 x i1 : ℕ} (h0 : i0 ≤ x) (h1 : x ≤ i1) {s m t : DenseState k}
    (L : Panelled sub good G neg a b i0 x s m) (R : Panelled sub good G neg a b x i1 m t) :
    Panelled sub good G neg a b i0 i1 s t ∧
      (PanelSums first a b i0 x s m → PanelSums first a b x i1 m t → PanelSums first a b i0 i1 s t) := by
  have FL : ∀ i ∈ Finset.Ico i0 x, ∀ c, t.F i c = m.F i c := fun i hi c => by
    refine R.keep i c fun h => ?_
    have a1 := Finset.mem_Ico.1 hi
    have a2 := Finset.mem_Ico.1 h.1
    omega
  have WL : ∀ p : ℕ × ℕ, p.1 ∈ Finset.Ico i0 x → t.work p = m.work p := fun p hp => by
    refine R.same p fun h => ?_
    have a1 := Finset.mem_Ico.1 hp
    have a2 := Finset.mem_Ico.1 (mem_panel.1 h).1
    omega
  have WR : ∀ p : ℕ × ℕ, p.1 ∈ Finset.Ico x i1 → m.work p = s.work p := fun p hp => by
    refine L.same p fun h => ?_
    have a1 := Finset.mem_Ico.1 hp
    have a2 := Finset.mem_Ico.1 (mem_panel.1 h).1
    omega
  have mem : ∀ i, i ∈ Finset.Ico i0 i1 → i ∈ Finset.Ico i0 x ∨ i ∈ Finset.Ico x i1 := fun i hi => by
    simp only [Finset.mem_Ico] at hi ⊢; omega
  have zL : ∀ p : ℕ × ℕ, p.1 ∈ Finset.Ico i0 x → update_Z t.F G (signOf neg) a b p = update_Z m.F G (signOf neg) a b p := by
    intro p hp
    unfold update_Z
    exact Finset.sum_congr rfl fun c _ => by rw [FL p.1 hp c]
  refine ⟨⟨R.signs.trans L.signs, ?_, fun i c h => ?_, fun i hi => ?_, fun p hp => ?_, fun p hp => ?_,
    fun i => ?_⟩, fun sL sR => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := L.ghosts
    obtain ⟨b1, b2, b3, b4⟩ := R.ghosts
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩
  · have n1 : ¬ (i ∈ Finset.Ico i0 x ∧ c ∈ Finset.Ico a b) := fun c' => h
      ⟨by have := Finset.mem_Ico.1 c'.1; rw [Finset.mem_Ico]; omega, c'.2⟩
    have n2 : ¬ (i ∈ Finset.Ico x i1 ∧ c ∈ Finset.Ico a b) := fun c' => h
      ⟨by have := Finset.mem_Ico.1 c'.1; rw [Finset.mem_Ico]; omega, c'.2⟩
    rw [R.keep i c n2, L.keep i c n1]
  · rcases mem i hi with h | h
    · refine ⟨fun c hc => by rw [FL i h c]; exact (L.rows i h).1 c hc, ?_⟩
      rw [Finset.sum_congr rfl fun c _ => by rw [FL i h c]]
      exact (L.rows i h).2
    · exact R.rows i h
  · have h := mem_panel.1 hp
    rcases mem _ h.1 with c | c
    · have q := L.one p (mem_panel.2 ⟨c, h.2⟩)
      rw [zL p c, WL p c]
      exact q
    · have q := R.one p (mem_panel.2 ⟨c, h.2⟩)
      rw [WR p c] at q
      exact q
  · have n1 : p ∉ places a b i0 x false := fun c => hp (by
      have h := mem_panel.1 c
      exact mem_panel.2 ⟨by have := Finset.mem_Ico.1 h.1; rw [Finset.mem_Ico]; omega, h.2⟩)
    have n2 : p ∉ places a b x i1 false := fun c => hp (by
      have h := mem_panel.1 c
      exact mem_panel.2 ⟨by have := Finset.mem_Ico.1 h.1; rw [Finset.mem_Ico]; omega, h.2⟩)
    rw [R.same p n2, L.same p n1]
  · obtain ⟨N1, e1, l1, v1, q1⟩ := L.squares i
    obtain ⟨N2, e2, l2, v2, q2⟩ := R.squares i
    refine ⟨N1 ++ N2, by rw [e2, e1, List.append_assoc], ?_, fun ν hν => ?_, fun hi => ?_⟩
    · rw [List.length_append]
      refine (Nat.add_le_add l1 l2).trans ?_
      simp only [Finset.mem_Ico]
      split_ifs <;> omega
    · rcases List.mem_append.1 hν with h | h
      · exact v1 ν h
      · exact v2 ν h
    · have nn : ∀ N : List Float64Val, 0 ≤ (N.map fun ν => (ν.val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2).sum := fun N =>
        List.sum_nonneg fun y hy => by
          obtain ⟨ν, -, rfl⟩ := List.mem_map.1 hy; exact sq_nonneg _
      rw [List.map_append, List.sum_append]
      rcases mem i hi with h | h
      · rw [Finset.sum_congr rfl fun c _ => by rw [FL i h c]]
        have := nn N2
        have := q1 h
        linarith
      · have := nn N1
        have := q2 h
        linarith
  · have rowL : ∀ i ∈ Finset.Ico i0 x, (∑ j ∈ Finset.Ico a b, NumOf.size (t.work (i, j)).hi) =
        ∑ j ∈ Finset.Ico a b, NumOf.size (m.work (i, j)).hi := fun i hi =>
      Finset.sum_congr rfl fun j _ => by rw [WL (i, j) hi]
    have colsplit : ∀ j, (∑ i ∈ Finset.Ico i0 i1, NumOf.size (t.work (i, j)).hi) =
        (∑ i ∈ Finset.Ico i0 x, NumOf.size (m.work (i, j)).hi) +
          ∑ i ∈ Finset.Ico x i1, NumOf.size (t.work (i, j)).hi := fun j => by
      rw [← Finset.sum_Ico_consecutive _ h0 h1]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [WL (i, j) hi]
    have rowsplit : ∀ i, (if i ∈ Finset.Ico i0 i1 then ∑ j ∈ Finset.Ico a b, NumOf.size (t.work (i, j)).hi else 0) =
        (if i ∈ Finset.Ico i0 x then ∑ j ∈ Finset.Ico a b, NumOf.size (m.work (i, j)).hi else 0) +
          (if i ∈ Finset.Ico x i1 then ∑ j ∈ Finset.Ico a b, NumOf.size (t.work (i, j)).hi else 0) := fun i => by
      rw [ico_split (fun i => ∑ j ∈ Finset.Ico a b, NumOf.size (t.work (i, j)).hi) h0 h1 i]
      congr 1
      split
      · next h => exact rowL i h
      · rfl
    constructor
    · intro f
      obtain ⟨g1, f1, b1, c1⟩ := sL.d f
      obtain ⟨g2, f2, b2, c2⟩ := sR.d f
      refine ⟨fun i => ?_, fun p hp fin => ?_, b2.trans b1, c2.trans c1⟩
      · refine ((g1 i).trans (g2 i)).mono (le_of_eq ?_)
        rw [rowsplit i]
        by_cases hj : i ∈ Finset.Ico a b
        · simp only [if_pos hj]
          rw [colsplit i]; ring
        · simp only [if_neg hj, add_zero]
      · have h := mem_panel.1 hp
        rcases mem _ h.1 with c | c
        · rw [WL p c]
          refine f1 p (mem_panel.2 ⟨c, h.2⟩) (fin.imp (fun f => ?_) fun f => ?_)
          · exact ((g2 p.1).2 f).1
          · exact ((g2 p.2).2 f).1
        · exact f2 p (mem_panel.2 ⟨c, h.2⟩) fin
    · intro f
      obtain ⟨g1, k1, f1, d1⟩ := sL.r f
      obtain ⟨g2, k2, f2, d2⟩ := sR.r f
      refine ⟨fun i => ?_, fun j => ?_, fun p hp fin => ?_, d2.trans d1⟩
      · refine ((g1 i).trans (g2 i)).mono (le_of_eq ?_)
        rw [rowsplit i]
      · refine ((k1 j).trans (k2 j)).mono (le_of_eq ?_)
        by_cases hj : j ∈ Finset.Ico a b
        · simp only [if_pos hj]
          rw [colsplit j]
        · simp only [if_neg hj, add_zero]
      · have h := mem_panel.1 hp
        rcases mem _ h.1 with c | c
        · rw [WL p c]
          refine f1 p (mem_panel.2 ⟨c, h.2⟩) (fin.imp (fun f => ?_) fun f => ?_)
          · exact ((g2 p.1).2 f).1
          · exact ((k2 p.2).2 f).1
        · exact f2 p (mem_panel.2 ⟨c, h.2⟩) fin

/-! ## One call of `recurse` on a block: `diagonal` or the stored factor, then `panel` (lines 299-307) -/

open Classical in
/-- What the proof keeps of the last pair at a place: its value and its high word. A high word that is not finite counts
as a number that is larger than every finite sum. -/
noncomputable def lastOf {k : Kind} (V : PairOf k) : ℂ × ℂ :=
  if V.hi.IsFin then (V.val, NumOf.val V.hi) else (0, (2 : ℂ) ^ 1100)

lemma lastOf_fin {k : Kind} {V : PairOf k} (h : V.hi.IsFin) : lastOf V = (V.val, NumOf.val V.hi) := by
  unfold lastOf; rw [if_pos h]

lemma lastOf_low {k : Kind} (V : PairOf k) (h : V.Low u) : abs1 (lastOf V).1 ≤ (1 + u) * abs1 (lastOf V).2 := by
  unfold lastOf
  split
  · next f => exact low_val V h f
  · have : abs1 (0 : ℂ) = 0 := by simp [abs1]
    rw [this]
    exact mul_nonneg (by linarith [u_nonneg]) (abs1_nonneg _)

/-- The record of the proof after a block: at the places `Q` one more subtraction, of `Z`, and the exact sums. -/
noncomputable def dense_ghost {k : Kind} (Q : Finset (ℕ × ℕ)) (first : Bool) (Z : ℕ × ℕ → ℂ)
    (s t : DenseState k) : DenseState k :=
  { t with
    hist := fun p => if p ∈ Q then s.hist p ++ [Z p] else s.hist p
    gD := fun a => if first then s.gD a + ∑ p ∈ Q.filter (fun p => p.1 = a ∨ p.2 = a), abs1 (lastOf (t.work p)).2
      else s.gD a
    gB := fun i => if first then s.gB i else s.gB i + ∑ p ∈ Q.filter (fun p => p.1 = i), abs1 (lastOf (t.work p)).2
    gC := fun j => if first then s.gC j else s.gC j + ∑ p ∈ Q.filter (fun p => p.2 = j), abs1 (lastOf (t.work p)).2 }

/-- What the proof about `recurse` looks at, for one pass. In the first pass the factor of `D` is the factor itself. -/
noncomputable def dense_seen {k : Kind} (first : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) : Seen (DenseState k) where
  hist s := s.hist
  last s p := lastOf (s.work p)
  rD s := s.gD
  rB s := s.gB
  rC s := s.gC
  sq s i := (s.sq i).map fun ν => ν.val * (2 : ℝ) ^ (-90 : ℤ)
  F s := s.F
  G s := if first then s.F else G0
  sg s := signOf (if first then s.neg else neg0)

lemma first_places {a b m : ℕ} (ab : a ≤ b) (bm : b ≤ m) {p : ℕ × ℕ} :
    p ∈ places a b 0 m true ↔ p ∈ places a b a b true ∨ p ∈ places a b b m false := by
  rw [mem_panel, mem_places, mem_places]
  simp only [if_true, Finset.mem_Ico]
  omega

/-- The sum over the whole Hermitian row `x` of the rows from `x` on that a leaf of the first pass writes. -/
lemma rowcol_sum (f : ℕ × ℕ → ℝ) {a b m : ℕ} (ab : a ≤ b) (bm : b ≤ m) (x : ℕ) :
    ∑ p ∈ (places a b 0 m true).filter (fun p => p.1 = x ∨ p.2 = x), f p =
      (if x ∈ Finset.Ico a b then ∑ j ∈ Finset.Ico a b, f (max x j, min x j) else 0) +
      (if x ∈ Finset.Ico b m then ∑ j ∈ Finset.Ico a b, f (x, j) else 0) +
      (if x ∈ Finset.Ico a b then ∑ i ∈ Finset.Ico b m, f (i, x) else 0) := by
  have mem : ∀ p : ℕ × ℕ, p ∈ places a b 0 m true ↔ p.1 < m ∧ a ≤ p.2 ∧ p.2 < b ∧ p.2 ≤ p.1 := fun p => by
    rw [mem_places]; simp only [if_true, and_assoc]
  by_cases h1 : x ∈ Finset.Ico a b
  · have h1' := Finset.mem_Ico.1 h1
    have n2 : x ∉ Finset.Ico b m := by rw [Finset.mem_Ico]; omega
    simp only [if_pos h1, if_neg n2, add_zero]
    have e : (places a b 0 m true).filter (fun p => p.1 = x ∨ p.2 = x) =
        (Finset.Ico a b).image (fun j => (max x j, min x j)) ∪ (Finset.Ico b m).image (fun i => (i, x)) := by
      ext ⟨i, j⟩
      rw [Finset.mem_filter, mem, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      simp only [Finset.mem_Ico, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, ha, hb, hle⟩, h | h⟩
        · left; refine ⟨j, ⟨ha, hb⟩, ?_, ?_⟩ <;> omega
        · rcases Nat.lt_or_ge i b with h' | h'
          · left; refine ⟨i, ⟨by omega, h'⟩, ?_, ?_⟩ <;> omega
          · right; exact ⟨i, ⟨h', hi⟩, rfl, by omega⟩
      · rintro (⟨c, ⟨ca, cb⟩, e1, e2⟩ | ⟨c, ⟨cb, cm⟩, e1, e2⟩)
        · exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
    have I1 : Set.InjOn (fun j => (max x j, min x j)) (Finset.Ico a b : Set ℕ) := fun i _ j _ h => by
      have h' := Prod.mk.inj h
      omega
    have I2 : Set.InjOn (fun i => (i, x)) (Finset.Ico b m : Set ℕ) := fun i _ j _ h => (Prod.mk.inj h).1
    have D : Disjoint ((Finset.Ico a b).image (fun j => (max x j, min x j)))
        ((Finset.Ico b m).image (fun i => (i, x))) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hq
      have := (Prod.mk.inj e).1
      rw [Finset.mem_Ico] at hi hj
      omega
    rw [e, Finset.sum_union D, Finset.sum_image I1, Finset.sum_image I2]
  by_cases h2 : x ∈ Finset.Ico b m
  · simp only [if_neg h1, if_pos h2, zero_add, add_zero]
    have h2' := Finset.mem_Ico.1 h2
    have e : (places a b 0 m true).filter (fun p => p.1 = x ∨ p.2 = x) =
        (Finset.Ico a b).image (fun j => (x, j)) := by
      ext ⟨i, j⟩
      rw [Finset.mem_filter, mem, Finset.mem_image]
      simp only [Finset.mem_Ico, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, ha, hb, hle⟩, h | h⟩
        · exact ⟨j, ⟨ha, hb⟩, h.symm, rfl⟩
        · rw [Finset.mem_Ico] at h1; omega
      · rintro ⟨c, ⟨ca, cb⟩, e1, e2⟩
        exact ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl e1.symm⟩
    have I : Set.InjOn (fun j => (x, j)) (Finset.Ico a b : Set ℕ) := fun i _ j _ h => (Prod.mk.inj h).2
    rw [e, Finset.sum_image I]
  simp only [if_neg h1, if_neg h2, add_zero]
  refine Finset.sum_eq_zero fun p hp => ?_
  exfalso
  rw [Finset.mem_filter, mem] at hp
  rw [Finset.mem_Ico] at h1 h2
  omega

private lemma subtracted_append {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) :
    ∀ (l1 l2 : List ℂ) (V W X : PairOf k), Subtracted sub l1 V W → Subtracted sub l2 W X →
      Subtracted sub (l1 ++ l2) V X
  | [], l2, V, W, X, h1, h2 => by
    have e : W = V := h1
    subst e; exact h2
  | z :: l1, l2, V, W, X, h1, h2 => by
    obtain ⟨V', hV, h⟩ := h1
    exact ⟨V', hV, subtracted_append sub l1 l2 V' W X h h2⟩

/-! ## `eliminate_front_dense`, lines 1178-1301: what is called -/

/-- Both imaginary words of a complex pair are 0. -/
def ImZero : {k : Kind} → PairOf k → Prop
  | .real, _ => True
  | .complex, w => (w.hi : ComplexF).2 = float64Zero ∧ (w.lo : ComplexF).2 = float64Zero

/-- `|h|` + `|l|`, both parts: what `abs_sums` adds for a pair. -/
noncomputable def pairSize {k : Kind} (w : PairOf k) : ℝ := NumOf.size w.hi + NumOf.size w.lo

/-- `crt_tile`, conclusion 3: a real number is subtracted from a pair whose imaginary words are 0: they stay 0. -/
def OneSubReal {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) : Prop :=
  ∀ Z V, Z.im = 0 → ImZero V → ∀ W ∈ sub Z V, ImZero W

/-- All words of the pair are 0. -/
def ZeroPair : {k : Kind} → PairOf k → Prop
  | .real, w => (w.hi : Float64Val) = float64Zero ∧ (w.lo : Float64Val) = float64Zero
  | .complex, w => (w.hi : ComplexF) = (float64Zero, float64Zero) ∧ (w.lo : ComplexF) = (float64Zero, float64Zero)

/-- `scale_pow2` of the rows `[n0, n)` by `2^-(e_i + e_j)`, then no report (kernel `scale_pow2_kernel`; in the second
scaling two calls, the columns left of `k`, where `e_j = 0`, and `R × R`). The entries on and below the diagonal are
scaled. Above the diagonal only zeros are known to stay: a call with more than 32,768 rows scales entries there too
(`front.md`, section `scale_pow2`), and a dense front can have 42,000 rows. -/
def Scales {k : Kind} (scale : (ℕ → ℤ) → ℕ → ℕ → (ℕ × ℕ → PairOf k) → Prog (ℕ × ℕ → PairOf k)) : Prop :=
  ∀ e n0 n V, ∀ W ∈ scale e n0 n V, (∀ i, n0 ≤ i → i < n → |2 * e i| ≤ 900) ∧
    (∀ p, ¬ (n0 ≤ p.1 ∧ p.1 < n) → W p = V p) ∧ (∀ p, p.1 < p.2 → ZeroPair (V p) → W p = V p) ∧
    ∀ i j, n0 ≤ i → i < n → j ≤ i → (ImZero (V (i, j)) → ImZero (W (i, j))) ∧
      ((W (i, j)).IsFin → (V (i, j)).IsFin ∧
        abs1 ((W (i, j)).val - ((2 : ℝ) ^ (-(e i + e j)) : ℝ) * (V (i, j)).val) ≤ (2 : ℝ) ^ (-1073 : ℤ))

/-- `add_to_diagonal` with the sign `-1` on the diagonal places `[n0, n)` (kernel `diag_add_kernel`): the new value is
the old one minus a real number that is at least `d_i`, if the new words are finite; then `|l| ≤ u |h|` if the old
entry had imaginary words 0 (the kernel does not touch the imaginary words). -/
def Shifts {k : Kind} (shift : ℕ → ℕ → (ℕ → Float64Val) → (ℕ × ℕ → PairOf k) → Prog (ℕ × ℕ → PairOf k)) : Prop :=
  ∀ n0 n d V, ∀ W ∈ shift n0 n d V, (∀ p, ¬ (p.1 = p.2 ∧ n0 ≤ p.1 ∧ p.1 < n) → W p = V p) ∧
    ∀ i, n0 ≤ i → i < n → (ImZero (V (i, i)) → ImZero (W (i, i))) ∧
      ((W (i, i)).IsFin → (V (i, i)).IsFin ∧ (∃ t : ℝ, (d i).val ≤ t ∧ (W (i, i)).val = (V (i, i)).val - t) ∧
        (ImZero (V (i, i)) → (W (i, i)).Low u))

/-! ## The first and second pass in one relation -/

/-- What `recurse` does to a state: at each place the listed numbers have been subtracted, one after the other; a row
has got at most one square for each column; the sums have grown by at least what the exact sums have. -/
def DenseStep {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (a b : ℕ) (s t : DenseState k) : Prop :=
  (∀ p, ∃ zs, t.hist p = s.hist p ++ zs ∧ Subtracted sub zs (s.work p) (t.work p)) ∧
  (∀ i, (t.sq i).length ≤ (s.sq i).length + (b - a)) ∧
  (∀ i, (∀ ν ∈ s.sq i, NonNegOrInf ν) → ∀ ν ∈ t.sq i, NonNegOrInf ν) ∧
  (SumsStart s → SumsStart t ∧ ∀ x, DenseGain (s.rD x) (t.rD x) (t.gD x - s.gD x) ∧
    DenseGain (s.rB x) (t.rB x) (t.gB x - s.gB x) ∧ DenseGain (s.rC x) (t.rC x) (t.gC x - s.gC x))

lemma dense_step_trans {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) {a b c : ℕ} {x y z : DenseState k}
    (ab : a ≤ b) (bc : b ≤ c) (h1 : DenseStep sub a b x y) (h2 : DenseStep sub b c y z) : DenseStep sub a c x z := by
  obtain ⟨p1, l1, n1, g1⟩ := h1
  obtain ⟨p2, l2, n2, g2⟩ := h2
  refine ⟨fun p => ?_, fun i => ?_, fun i h => n2 i (n1 i h), fun start => ?_⟩
  · obtain ⟨z1, e1, s1⟩ := p1 p
    obtain ⟨z2, e2, s2⟩ := p2 p
    exact ⟨z1 ++ z2, by rw [e2, e1, List.append_assoc], subtracted_append sub _ _ _ _ _ s1 s2⟩
  · have := l1 i
    have := l2 i
    omega
  · obtain ⟨sy, q1⟩ := g1 start
    obtain ⟨sz, q2⟩ := g2 sy
    refine ⟨sz, fun w => ⟨?_, ?_, ?_⟩⟩
    · exact ((q1 w).1.trans (q2 w).1).mono (le_of_eq (by ring))
    · exact ((q1 w).2.1.trans (q2 w).2.1).mono (le_of_eq (by ring))
    · exact ((q1 w).2.2.trans (q2 w).2.2).mono (le_of_eq (by ring))

lemma panel_row_sum (f : ℕ × ℕ → ℝ) (a b m i : ℕ) :
    ∑ p ∈ (places a b 0 m false).filter (fun p => p.1 = i), f p =
      if i < m then ∑ j ∈ Finset.Ico a b, f (i, j) else 0 := by
  split
  · next h =>
    have e : (places a b 0 m false).filter (fun p => p.1 = i) = (Finset.Ico a b).image (fun j => (i, j)) := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, mem_panel, Finset.mem_image]
      simp only [Finset.mem_Ico, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨-, hy⟩, rfl⟩; exact ⟨y, hy, rfl, rfl⟩
      · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨⟨⟨Nat.zero_le _, h⟩, hj⟩, rfl⟩
    rw [e, Finset.sum_image fun x _ y _ q => (Prod.mk.inj q).2]
  · next h =>
    refine Finset.sum_eq_zero fun p hp => absurd ?_ h
    rw [Finset.mem_filter, mem_panel, Finset.mem_Ico] at hp
    omega

lemma panel_col_sum (f : ℕ × ℕ → ℝ) (a b m j : ℕ) :
    ∑ p ∈ (places a b 0 m false).filter (fun p => p.2 = j), f p =
      if j ∈ Finset.Ico a b then ∑ i ∈ Finset.Ico 0 m, f (i, j) else 0 := by
  split
  · next h =>
    have e : (places a b 0 m false).filter (fun p => p.2 = j) = (Finset.Ico 0 m).image (fun i => (i, j)) := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, mem_panel, Finset.mem_image]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, -⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
      · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨⟨hi, h⟩, rfl⟩
    rw [e, Finset.sum_image fun x _ y _ q => (Prod.mk.inj q).1]
  · next h =>
    refine Finset.sum_eq_zero fun p hp => absurd ?_ h
    rw [Finset.mem_filter, mem_panel] at hp
    exact hp.2 ▸ hp.1.2

/-! ## The state of the front and its second pass -/

/-- The factor, the pair, the sums `r`, the norms behind `q`, and `rounds`, in the numbering of the whole front. -/
structure FrontState (κ : Kind) where
  F : ℕ → ℕ → ℂ
  work : ℕ × ℕ → PairOf κ
  r : ℕ → Float64Val
  sq : ℕ → List Float64Val
  T : ℕ

/-- A state of a pass before its first call. -/
def dense_zero {κ : Kind} (work : ℕ × ℕ → PairOf κ) : DenseState κ where
  F := fun _ _ => 0
  neg := fun _ => false
  work := work
  rD := fun _ => float64Zero
  rB := fun _ => float64Zero
  rC := fun _ => float64Zero
  sq := fun _ => []
  hist := fun _ => []
  gD := fun _ => 0
  gB := fun _ => 0
  gC := fun _ => 0

/-- The front after `eliminate` on `P × P` (`s1`, with `rounds`); `V` is the pair in the rows of `R`. -/
def dense_start {κ : Kind} (s1 : DenseState κ) (rounds : ℕ) (V : ℕ × ℕ → PairOf κ) (k : ℕ) : FrontState κ where
  F := fun i j => if i < k then s1.F i j else 0
  work := fun p => if p.1 < k then s1.work p else V p
  r := fun i => if i < k then s1.rD i else float64Zero
  sq := fun i => if i < k then s1.sq i else []
  T := rounds

/-- What the rows `[k, x)` of `R` have had. -/
structure DenseInv {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (good : ℂ → Prop) (k : ℕ) (s1 : DenseState κ)
    (rounds : ℕ) (V : ℕ × ℕ → PairOf κ) (x : ℕ) (st : FrontState κ) : Prop where
  chain : ∀ i j, k ≤ i → i < x → j < k → ∃ zs, Subtracted sub zs (V (i, j)) (st.work (i, j)) ∧ 1 ≤ zs.length ∧
    zs.length ≤ st.T ∧ (∀ z ∈ zs, ‖z‖ ≤ 1) ∧
    zs.sum = ∑ c ∈ Finset.Ico 0 k, st.F i c * signOf s1.neg c * conj (st.F j c)
  rows : ∀ i, k ≤ i → i < x → (∀ c ∈ Finset.Ico 0 k, good (st.F i c)) ∧
    ∑ c ∈ Finset.Ico 0 k, ‖st.F i c‖ ^ 2 ≤ ((st.sq i).map fun ν => (ν.val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2).sum ∧
    (st.sq i).length ≤ k ∧ ∀ ν ∈ st.sq i, NonNegOrInf ν
  rnn : ∀ i, NonNegOrInf (st.r i)
  rR : ∀ i, k ≤ i → i < x → (st.r i).IsFin → ∑ j ∈ Finset.Ico 0 k, abs1 (lastOf (st.work (i, j))).2 ≤ (st.r i).val
  rP : ∀ i < k, (st.r i).IsFin → (s1.rD i).IsFin ∧
    (s1.rD i).val + ∑ i' ∈ Finset.Ico k x, abs1 (lastOf (st.work (i', i))).2 ≤ (st.r i).val
  work : ∀ p, ¬ (k ≤ p.1 ∧ p.1 < x ∧ p.2 < k) → st.work p = (dense_start s1 rounds V k).work p
  old : ∀ i, ¬ (k ≤ i ∧ i < x) → (∀ j, st.F i j = (dense_start s1 rounds V k).F i j) ∧
    st.sq i = (dense_start s1 rounds V k).sq i ∧ (k ≤ i → st.r i = float64Zero)
  T : rounds ≤ st.T ∧ st.T ≤ k

lemma dense_nn_zero : NonNegOrInf float64Zero :=
  nonNegOrInf_of_fin trivial (le_of_eq val_float64Zero.symm)

lemma dense_shift_sum (h : ℕ → ℝ) (a c : ℕ) (ac : a ≤ c) :
    ∑ i ∈ Finset.Ico 0 (c - a), h (a + i) = ∑ i ∈ Finset.Ico a c, h i := by
  rw [Finset.sum_Ico_add h 0 (c - a) a, zero_add, Nat.sub_add_cancel ac]

/-! ## The error of the subtractions at one place -/

private lemma dense_one_step {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (hsub : OneSub sub) (z : ℂ)
    (hz : ‖z‖ ≤ 1) (V X : PairOf κ) (h : X ∈ sub z V) (fin : X.hi.IsFin) (B : ℝ) (hB : pairSize V ≤ B) :
    abs1 (X.val - (V.val - z)) ≤ 13 / 10 * u ^ 2 * (B + 3) ∧ pairSize X ≤ (1 + 4 * u) * (B + 2) := by
  obtain ⟨low, h'⟩ := hsub z V hz X h
  obtain ⟨-, e⟩ := h' fin
  set s := NumOf.size X.hi with hs
  have s0 : 0 ≤ s := by rw [hs, size_eq_abs1]; exact abs1_nonneg _
  have lo : NumOf.size X.lo ≤ u * s := by
    rw [hs, size_eq_abs1, size_eq_abs1]; exact (low_abs1 X low fin).2
  have z2 : abs1 z ≤ 2 := (abs1_le_norm z).trans (by linarith)
  have V0 : 0 ≤ NumOf.size V.hi := by rw [size_eq_abs1]; exact abs1_nonneg _
  have V1 : 0 ≤ NumOf.size V.lo := by rw [size_eq_abs1]; exact abs1_nonneg _
  have B0 : 0 ≤ B := le_trans (add_nonneg V0 V1) hB
  have Vv : abs1 V.val ≤ B := by
    refine (abs1_add_le _ _).trans ?_
    rw [← size_eq_abs1, ← size_eq_abs1]; exact hB
  set err := abs1 (X.val - (V.val - z)) with herr
  have e' : err ≤ 6 / 5 * u ^ 2 * s + (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 * 2 + B) := by
    refine e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (by norm_num) _)))
    have hB' : NumOf.size V.hi + NumOf.size V.lo ≤ B := hB
    have := mul_le_mul_of_nonneg_left z2 (show (0 : ℝ) ≤ 201 / 100 by norm_num)
    linarith
  have t : (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 * 2 + B) ≤ (3 * (2 : ℝ) ^ (-151 : ℤ)) * (B + 2) := by
    have p : (0 : ℝ) ≤ (2 : ℝ) ^ (-151 : ℤ) := zpow_nonneg (by norm_num) _
    have : 201 / 100 * 2 + B ≤ 3 * (B + 2) := by linarith
    have := mul_le_mul_of_nonneg_left this p
    linarith
  have down : (1 - u) * s ≤ abs1 X.val := by
    have h1 : abs1 (NumOf.val X.hi) ≤ abs1 X.val + abs1 (NumOf.val X.lo) := by
      have : NumOf.val X.hi = X.val - NumOf.val X.lo := by unfold PairOf.val; ring
      rw [this]; exact abs1_sub_le _ _
    rw [← size_eq_abs1, ← size_eq_abs1, ← hs] at h1
    linarith
  have up : abs1 X.val ≤ B + 2 + err := by
    have : X.val = (V.val - z) + (X.val - (V.val - z)) := by ring
    have h1 := abs1_add_le (V.val - z) (X.val - (V.val - z))
    rw [← this, ← herr] at h1
    have h2 := abs1_sub_le V.val z
    linarith
  have c : (0 : ℝ) < 1 - u - 6 / 5 * u ^ 2 := by unfold u; norm_num
  have key : s ≤ (1 + 2 * u) * (B + 2) := by
    refine le_of_mul_le_mul_left ?_ c
    have h1 : (1 - u - 6 / 5 * u ^ 2) * s ≤ (1 + 3 * (2 : ℝ) ^ (-151 : ℤ)) * (B + 2) := by
      nlinarith [down, up, e', t]
    have h2 : (1 + 3 * (2 : ℝ) ^ (-151 : ℤ)) ≤ (1 - u - 6 / 5 * u ^ 2) * (1 + 2 * u) := by unfold u; norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ B + 2 by linarith)
    exact h1.trans (h3.trans_eq (by ring))
  have u0 := u_nonneg
  constructor
  · have h1 : err ≤ (6 / 5 * u ^ 2 * (1 + 2 * u) + 3 * (2 : ℝ) ^ (-151 : ℤ)) * (B + 2) := by
      have := mul_le_mul_of_nonneg_left key (show 0 ≤ 6 / 5 * u ^ 2 by positivity)
      nlinarith [e', t]
    have h2 : 6 / 5 * u ^ 2 * (1 + 2 * u) + 3 * (2 : ℝ) ^ (-151 : ℤ) ≤ 13 / 10 * u ^ 2 := by unfold u; norm_num
    exact h1.trans (mul_le_mul h2 (by linarith) (by linarith) (by positivity))
  · have h1 : pairSize X ≤ (1 + u) * s := by
      change NumOf.size X.hi + NumOf.size X.lo ≤ _
      rw [← hs]; linarith
    have h2 := mul_le_mul_of_nonneg_left key (show 0 ≤ 1 + u by linarith)
    have h3 : (1 + u) * (1 + 2 * u) ≤ 1 + 4 * u := by unfold u; norm_num
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ B + 2 by linarith)
    exact h1.trans (h2.trans (le_trans (le_of_eq (by ring)) h4))

private lemma dense_chain_fin {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (hsub : OneSub sub) :
    ∀ (zs : List ℂ) (V W : PairOf κ), (∀ z ∈ zs, ‖z‖ ≤ 1) → Subtracted sub zs V W → zs ≠ [] → W.hi.IsFin → V.IsFin
  | [], _, _, _, _, ne, _ => absurd rfl ne
  | z :: l, V, W, hz, h, _, fin => by
    obtain ⟨X, hX, hl⟩ := h
    have Xf : X.hi.IsFin := by
      cases l with
      | nil =>
        have e : W = X := hl
        exact e ▸ fin
      | cons y l =>
        exact (dense_chain_fin sub hsub (y :: l) X W (fun w hw => hz w (List.mem_cons_of_mem _ hw)) hl
          (List.cons_ne_nil _ _) fin).1
    exact ((hsub z V (hz z List.mem_cons_self) X hX).2 Xf).1

private lemma dense_chain_bound {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (hsub : OneSub sub) :
    ∀ (zs : List ℂ) (V W : PairOf κ), (∀ z ∈ zs, ‖z‖ ≤ 1) → Subtracted sub zs V W → W.hi.IsFin →
      ∀ B, 0 ≤ B → pairSize V ≤ B → abs1 (W.val - (V.val - zs.sum)) ≤
        zs.length * (13 / 10 * u ^ 2 * ((1 + 4 * u) ^ zs.length * (B + 2 * zs.length + 1)))
  | [], V, W, _, h, _, B, _, _ => by
    have e : W = V := h
    subst e
    simp [abs1]
  | z :: l, V, W, hz, h, fin, B, B0, hB => by
    obtain ⟨X, hX, hl⟩ := h
    have hzl : ∀ w ∈ l, ‖w‖ ≤ 1 := fun w hw => hz w (List.mem_cons_of_mem _ hw)
    have Xf : X.hi.IsFin := by
      cases l with
      | nil =>
        have e : W = X := hl
        exact e ▸ fin
      | cons y l => exact (dense_chain_fin sub hsub (y :: l) X W hzl hl (List.cons_ne_nil _ _) fin).1
    obtain ⟨e1, sz⟩ := dense_one_step sub hsub z (hz z List.mem_cons_self) V X hX Xf B hB
    have u0 := u_nonneg
    set g := 1 + 4 * u with hg
    have g1 : 1 ≤ g := by rw [hg]; linarith
    have B' : 0 ≤ g * (B + 2) := mul_nonneg (le_trans zero_le_one g1) (by linarith)
    have ih := dense_chain_bound sub hsub l X W hzl hl fin (g * (B + 2)) B' sz
    set n := l.length with hn
    have len : (z :: l).length = n + 1 := by rw [List.length_cons]
    rw [len, List.sum_cons]
    set G := g ^ (n + 1) with hG
    have G1 : 1 ≤ G := one_le_pow₀ g1
    set T := B + 2 * ((n : ℝ) + 1) + 1 with hT
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have inner : g ^ n * (g * (B + 2) + 2 * n + 1) ≤ G * T := by
      have h1 : g * (B + 2) + 2 * n + 1 ≤ g * T := by
        have a : 2 * (n : ℝ) + 1 ≤ g * (2 * n + 1) := le_mul_of_one_le_left (by linarith) g1
        have e : g * T = g * (B + 2) + g * (2 * n + 1) := by rw [hT]; ring
        linarith
      refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_trans zero_le_one g1) _)).trans_eq ?_
      rw [hG, pow_succ]; ring
    have first : B + 3 ≤ G * T := by
      have : B + 3 ≤ T := by rw [hT]; linarith
      exact this.trans (le_mul_of_one_le_left (by linarith) G1)
    have split : W.val - (V.val - (z + l.sum)) = (W.val - (X.val - l.sum)) + (X.val - (V.val - z)) := by ring
    rw [split]
    refine (abs1_add_le _ _).trans ?_
    have c : (0 : ℝ) ≤ 13 / 10 * u ^ 2 := by positivity
    have a1 := ih.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inner c) n0)
    have a2 := e1.trans (mul_le_mul_of_nonneg_left first c)
    push_cast
    rw [← hT]
    linarith

/-- All the subtractions at one place together. -/
lemma dense_chain_total {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (hsub : OneSub sub) (zs : List ℂ)
    (V W : PairOf κ) (hz : ∀ z ∈ zs, ‖z‖ ≤ 1) (h : Subtracted sub zs V W) (fin : W.hi.IsFin) (T : ℕ)
    (len : zs.length ≤ T) (T16 : T ≤ 65536) :
    abs1 (W.val - (V.val - zs.sum)) ≤ 14 / 10 * u ^ 2 * T * (pairSize V + 2 * T + 1) := by
  have P0 : 0 ≤ pairSize V := by
    unfold pairSize
    rw [size_eq_abs1, size_eq_abs1]
    exact add_nonneg (abs1_nonneg _) (abs1_nonneg _)
  refine (dense_chain_bound sub hsub zs V W hz h fin _ P0 le_rfl).trans ?_
  have u0 := u_nonneg
  have L : (zs.length : ℝ) ≤ T := by exact_mod_cast len
  have L16 : (zs.length : ℝ) ≤ 65536 := by exact_mod_cast len.trans T16
  have pow : (1 + 4 * u) ^ zs.length ≤ 101 / 100 := by
    have h1 : (1 + 4 * u) ^ zs.length * (1 - 4 * u) ^ zs.length ≤ 1 := by
      rw [← mul_pow]
      refine pow_le_one₀ ?_ ?_ <;> unfold u <;> norm_num
    have h2 : 1 - (zs.length : ℝ) * (4 * u) ≤ (1 - 4 * u) ^ zs.length := by
      have := one_add_mul_le_pow (a := -(4 * u)) (by unfold u; norm_num) zs.length
      rw [← sub_eq_add_neg] at this
      refine le_trans (le_of_eq ?_) this
      ring
    have h3 : (100 / 101 : ℝ) ≤ 1 - (zs.length : ℝ) * (4 * u) := by
      have := mul_le_mul_of_nonneg_right L16 (show 0 ≤ 4 * u by linarith)
      have e : (65536 : ℝ) * (4 * u) ≤ 1 / 101 := by unfold u; norm_num
      linarith
    have h4 : (1 + 4 * u) ^ zs.length * (100 / 101) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (h3.trans h2) (pow_nonneg (by linarith) _)) h1
    linarith
  have n0 : (0 : ℝ) ≤ zs.length := Nat.cast_nonneg _
  have T0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have b1 : pairSize V + 2 * zs.length + 1 ≤ pairSize V + 2 * T + 1 := by linarith
  have X0 : 0 ≤ pairSize V + 2 * zs.length + 1 := by linarith
  have Y0 : 0 ≤ pairSize V + 2 * T + 1 := by linarith
  have h5 := mul_le_mul pow b1 X0 (by norm_num : (0 : ℝ) ≤ 101 / 100)
  have c : (0 : ℝ) ≤ 13 / 10 * u ^ 2 := by positivity
  have h6 := mul_le_mul L (mul_le_mul_of_nonneg_left h5 c)
    (mul_nonneg c (mul_nonneg (pow_nonneg (by linarith) _) X0)) T0
  refine h6.trans ?_
  have : 0 ≤ u ^ 2 * T * (pairSize V + 2 * T + 1) := mul_nonneg (mul_nonneg (sq_nonneg _) T0) Y0
  nlinarith [this]

/-! ## The loss, lines 1274-1281 -/

/-- The loss of one row. `T` is `rounds`, `n` the order, `(a, N)` = `assembly_term`, `w` = `exact_pow2(-e_i)`, `S1`,
`S2` the two sums of torch. -/
noncomputable def dense_loss (M : ArithModel) (T n N : ℕ) (r r0 a w S1 S2 : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn (M.add_rn
      (M.add_rn (M.mul_rn r (lit M (1 + (2 : ℝ) ^ (-51 : ℤ))))
        (M.mul_rn (M.mul_rn (lit M ((2 : ℝ) ^ (-104 : ℤ))) (lit M T)) (M.add_rn r0 (lit M ((T + 1) * n : ℕ)))))
      (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (lit M ((2 : ℝ) ^ (-104 : ℤ))) (lit M N)) w)
        (M.add_rn (M.mul_rn a S1) S2)) SUM_FACTOR)) UNDERFLOW_FLOOR) SUM_FACTOR

lemma dense_lit_exact (M : ArithModel) {x : ℝ} (h : IsFloat64 x) : (lit M x).IsFin ∧ (lit M x).val = x := by
  have e : lit M x = .finite x h := roundRNVal_eq_self M h
  rw [e]; exact ⟨trivial, rfl⟩

lemma dense_lit_nat (M : ArithModel) (m : ℕ) (e : ℤ) (h : m < 2 ^ 53) (lo : -1074 ≤ e) (hi : e ≤ 971) :
    (lit M ((m : ℝ) * 2 ^ e)).IsFin ∧ (lit M ((m : ℝ) * 2 ^ e)).val = (m : ℝ) * 2 ^ e := by
  refine dense_lit_exact M ?_
  have := isFloat64_dyadic (m := (m : ℤ)) (e := e) (by rw [Nat.abs_cast]; omega) lo hi
  simpa using this

/-! ## The first pass as a whole -/

lemma dense_low {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (hsub : OneSub sub) :
    ∀ (zs : List ℂ) (V W : PairOf κ), (∀ z ∈ zs, ‖z‖ ≤ 1) → Subtracted sub zs V W → zs ≠ [] → W.Low u
  | [], _, _, _, _, ne => absurd rfl ne
  | z :: l, V, W, hz, h, _ => by
    obtain ⟨X, hX, hl⟩ := h
    cases l with
    | nil =>
      have e : W = X := hl
      exact e ▸ (hsub z V (hz z List.mem_cons_self) X hX).1
    | cons y l =>
      exact dense_low sub hsub (y :: l) X W (fun w hw => hz w (List.mem_cons_of_mem _ hw)) hl (List.cons_ne_nil _ _)

/-- What `eliminate` on `P × P` gives, from the pair `U` to the state `s` with the returned number `T`. -/
structure DenseFirst {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (good : ℂ → Prop) (block k : ℕ)
    (U : ℕ × ℕ → PairOf κ) (s : DenseState κ) (T : ℕ) : Prop where
  zeroF : ∀ j c, blockEnd block k j ≤ c → s.F j c = 0
  gridF : ∀ i, ∀ c < k, good (s.F i c)
  blockF : ∀ a b, block ∣ a → a < b → b - a ≤ block → b ≤ k → ∀ j, ∑ c ∈ Finset.Ico a b, ‖s.F j c‖ ^ 2 ≤ 1
  chain : ∀ i j, j ≤ i → i < k → ∃ zs, Subtracted sub zs (U (i, j)) (s.work (i, j)) ∧ 1 ≤ zs.length ∧
    zs.length ≤ T ∧ (∀ z ∈ zs, ‖z‖ ≤ 1) ∧ zs.sum = ∑ c ∈ Finset.Ico 0 k, s.F i c * signOf s.neg c * conj (s.F j c)
  rows : ∀ i < k, ∑ c ∈ Finset.Ico 0 k, ‖s.F i c‖ ^ 2 ≤
      ((s.sq i).map fun ν => (ν.val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2).sum ∧
    (s.sq i).length ≤ k ∧ ∀ ν ∈ s.sq i, NonNegOrInf ν
  rnn : ∀ i, NonNegOrInf (s.rD i)
  r : ∀ x < k, (s.rD x).IsFin →
    ∑ j ∈ Finset.Ico 0 k, abs1 (lastOf (s.work (max x j, min x j))).2 ≤ (s.rD x).val
  T : 1 ≤ T ∧ T ≤ k
  real : ∀ i, ImZero (U (i, i)) → ImZero (s.work (i, i))

/-! ## The second pass as a whole: lines 1222-1272 -/

/-- What the branch `n2 > 0` leaves: the exponents `e2`, the pair `V` after the second scaling, `r0`, and the front. -/
structure DenseRest (κ : Kind) where
  e2 : ℕ → ℤ
  V : ℕ × ℕ → PairOf κ
  r0 : ℕ → Float64Val
  st : FrontState κ

/-- What lines 1222-1272 leave, or the state at line 1221 if `k = n`. -/
structure DenseFinal {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (good : ℂ → Prop) (k n : ℕ)
    (s1 : DenseState κ) (rounds : ℕ) (U : ℕ × ℕ → PairOf κ) (R : DenseRest κ) : Prop where
  e2P : ∀ i < k, R.e2 i = 0
  e2small : ∀ i < n, 0 ≤ R.e2 i ∧ |2 * R.e2 i| ≤ 900
  keepV : ∀ p, ¬ (k ≤ p.1 ∧ p.1 < n) → R.V p = U p
  aboveV : ∀ i j, i < j → ZeroPair (U (i, j)) → R.V (i, j) = U (i, j)
  scaled : ∀ i j, k ≤ i → i < n → j ≤ i → (ImZero (U (i, j)) → ImZero (R.V (i, j))) ∧
    ((R.V (i, j)).IsFin → (U (i, j)).IsFin ∧
      abs1 ((R.V (i, j)).val - ((2 : ℝ) ^ (-(R.e2 i + R.e2 j)) : ℝ) * (U (i, j)).val) ≤ (2 : ℝ) ^ (-1073 : ℤ))
  r0 : ∀ i < n, NonNegOrInf (R.r0 i) ∧ ((R.r0 i).IsFin → (∀ j < n, (R.V (max i j, min i j)).IsFin) ∧
    ∑ j ∈ Finset.Ico 0 n, pairSize (R.V (max i j, min i j)) ≤ (R.r0 i).val)
  chain : ∀ i j, j ≤ i → i < n → k ≤ i → ∃ zs, Subtracted sub zs (R.V (i, j)) (R.st.work (i, j)) ∧ 1 ≤ zs.length ∧
    zs.length ≤ R.st.T ∧ (∀ z ∈ zs, ‖z‖ ≤ 1) ∧
    zs.sum = ∑ c ∈ Finset.Ico 0 k, R.st.F i c * signOf s1.neg c * conj (R.st.F j c)
  real : ∀ i, k ≤ i → i < n → ImZero (R.V (i, i)) → ImZero (R.st.work (i, i))
  above : ∀ i j, k ≤ i → i < j → R.st.work (i, j) = R.V (i, j)
  old : ∀ i < k, (∀ j, R.st.F i j = s1.F i j ∧ R.st.work (i, j) = s1.work (i, j)) ∧ R.st.sq i = s1.sq i
  rows : ∀ i, k ≤ i → i < n → (∀ c ∈ Finset.Ico 0 k, good (R.st.F i c)) ∧
    ∑ c ∈ Finset.Ico 0 k, ‖R.st.F i c‖ ^ 2 ≤ ((R.st.sq i).map fun ν => (ν.val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2).sum ∧
    (R.st.sq i).length ≤ k ∧ ∀ ν ∈ R.st.sq i, NonNegOrInf ν
  rnn : ∀ i, NonNegOrInf (R.st.r i)
  rR : ∀ i, k ≤ i → i < n → (R.st.r i).IsFin →
    ∑ j ∈ Finset.Ico 0 k, abs1 (lastOf (R.st.work (i, j))).2 ≤ (R.st.r i).val
  rP : ∀ i < k, (R.st.r i).IsFin → (s1.rD i).IsFin ∧
    (s1.rD i).val + ∑ i' ∈ Finset.Ico k n, abs1 (lastOf (R.st.work (i', i))).2 ≤ (R.st.r i).val
  T : rounds ≤ R.st.T ∧ R.st.T ≤ k

lemma dense_inv_start {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (good : ℂ → Prop) (block k : ℕ)
    (U : ℕ × ℕ → PairOf κ) (s1 : DenseState κ) (rounds : ℕ) (first : DenseFirst sub good block k U s1 rounds)
    (V : ℕ × ℕ → PairOf κ) : DenseInv sub good k s1 rounds V k (dense_start s1 rounds V k) := by
  refine ⟨fun i j a b _ => absurd a (by omega), fun i a b => absurd a (by omega), fun i => ?_,
    fun i a b => absurd a (by omega), fun i ik f => ?_, fun _ _ => rfl, fun i _ => ⟨fun _ => rfl, rfl, fun ki => ?_⟩,
    ⟨le_rfl, first.T.2⟩⟩
  · change NonNegOrInf (if i < k then s1.rD i else float64Zero)
    split
    · exact first.rnn i
    · exact dense_nn_zero
  · change (if i < k then s1.rD i else float64Zero).IsFin at f
    change (s1.rD i).IsFin ∧ (s1.rD i).val + _ ≤ (if i < k then s1.rD i else float64Zero).val
    rw [if_pos ik] at f ⊢
    exact ⟨f, by simp⟩
  · change (if i < k then s1.rD i else float64Zero) = float64Zero
    rw [if_neg (by omega)]

lemma dense_final_none {κ : Kind} (sub : ℂ → PairOf κ → Prog (PairOf κ)) (good : ℂ → Prop) (block k : ℕ)
    (s1 : DenseState κ) (rounds : ℕ) (U : ℕ × ℕ → PairOf κ) (first : DenseFirst sub good block k U s1 rounds)
    (r0a : ℕ → Float64Val) (nn0 : ∀ i, NonNegOrInf (r0a i))
    (sum0 : ∀ i < k, (r0a i).IsFin → (∀ j < k, (U (max i j, min i j)).IsFin) ∧
      ∑ j ∈ Finset.Ico 0 k, pairSize (U (max i j, min i j)) ≤ (r0a i).val) :
    DenseFinal sub good k k s1 rounds U
      { e2 := fun _ => 0, V := U, r0 := r0a, st := dense_start s1 rounds U k } := by
  have inv := dense_inv_start sub good block k U s1 rounds first U
  exact
    { e2P := fun _ _ => rfl
      e2small := fun _ _ => by norm_num
      keepV := fun _ _ => rfl
      aboveV := fun _ _ _ _ => rfl
      scaled := fun i j a b _ => absurd a (by omega)
      r0 := fun i h => ⟨nn0 i, sum0 i h⟩
      chain := fun i j _ a b => absurd a (by omega)
      real := fun i a b => absurd a (by omega)
      above := fun i j ki _ => if_neg (show ¬ i < k by omega)
      old := fun i ik => ⟨fun j => ⟨if_pos ik, if_pos ik⟩, if_pos ik⟩
      rows := fun i a b => absurd a (by omega)
      rnn := inv.rnn
      rR := fun i a b => absurd a (by omega)
      rP := inv.rP
      T := ⟨le_rfl, first.T.2⟩ }

/-! ## The test of line 1291 -/

/-- `sum_i c_i` over a list, from below (a copy of the step in `factor.lean`, where it is private). -/
private lemma dense_sum_shift {α : Type*} (f g : α → ℝ) (a c : ℝ) (l : List α) (h : ∀ t ∈ l, a * f t - c ≤ g t) :
    a * (l.map f).sum - l.length * c ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have h1 := h t List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    nlinarith

private lemma dense_squares_le (M : ArithModel) (l : List Float64Val) (len : l.length ≤ 2 ^ 20)
    (vnn : ∀ ν ∈ l, NonNegOrInf ν)
    (test : Float64Val.le (M.mul_rn (l.foldl (fun a ν => M.add_rn a (M.mul_rn ν ν)) float64Zero) SUM_FACTOR)
      (lit M (4 ^ 90))) : (l.map fun ν => ν.val ^ 2).sum ≤ (4 : ℝ) ^ 90 := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, etaMin = 2 * η := ⟨etaMin / 2, by ring⟩
  have ηh : etaMin / 2 = η := by rw [hη]; ring
  have η0 : 0 ≤ η := by rw [← ηh]; unfold etaMin; positivity
  set q := l.foldl (fun a ν => M.add_rn a (M.mul_rn ν ν)) float64Zero with hq
  have four : IsFloat64 ((4 : ℝ) ^ 90) := by
    have e : (4 : ℝ) ^ 90 = (2 : ℝ) ^ (180 : ℤ) := by norm_num
    rw [e]; exact isFloat64_zpow (by norm_num) (by norm_num)
  have l4 := dense_lit_exact M four
  have sq_nni : ∀ ν : Float64Val, (M.mul_rn ν ν).IsFin → 0 ≤ (M.mul_rn ν ν).val := by
    intro ν h
    rw [mul_rn_val M h]
    exact rn_nonneg M (mul_self_nonneg _)
  have nni : NonNegOrInf (M.mul_rn q SUM_FACTOR) → (M.mul_rn q SUM_FACTOR).IsFin ∧
      (M.mul_rn q SUM_FACTOR).val ≤ (4 : ℝ) ^ 90 := fun h => by
    have key : ∀ y : Float64Val, NonNegOrInf y → Float64Val.le y (lit M (4 ^ 90)) → y.IsFin ∧ y.val ≤ (4 : ℝ) ^ 90 := by
      intro y hy le
      have e : lit M (4 ^ 90) = .finite (4 ^ 90) four := roundRNVal_eq_self M four
      rw [e] at le
      cases y with
      | finite v hv => exact ⟨trivial, le⟩
      | posInf => exact absurd le (by simp [Float64Val.le])
      | negInf => exact absurd rfl hy.1
      | nan => exact absurd le (by simp [Float64Val.le])
    exact key _ h test
  have qn : NonNegOrInf q := by
    have h : ∀ (l : List Float64Val) (a : Float64Val), (∀ ν ∈ l, NonNegOrInf ν) → NonNegOrInf a →
        NonNegOrInf (l.foldl (fun a ν => M.add_rn a (M.mul_rn ν ν)) a) := by
      intro l
      induction l with
      | nil => exact fun a _ h => h
      | cons ν l ih =>
        intro a hv h
        exact ih _ (fun w hw => hv w (List.mem_cons_of_mem _ hw))
          (nonNegOrInf_add_rn M h (Common.nonNegOrInf_mul_rn M (hv ν List.mem_cons_self) (hv ν List.mem_cons_self)))
    exact h l _ vnn dense_nn_zero
  have sfn : NonNegOrInf SUM_FACTOR := nonNegOrInf_of_fin trivial (by
    rw [show SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) from rfl]; positivity)
  obtain ⟨pf, ple⟩ := nni (Common.nonNegOrInf_mul_rn M qn sfn)
  have qf := (mul_rn_isFin_args M pf).1
  have fin := (foldl_add_rn_isFin_args M l (fun ν => M.mul_rn ν ν) float64Zero (hq ▸ qf)).2
  have lower := (foldl_add_rn_bounds M l (fun ν => M.mul_rn ν ν) float64Zero (hq ▸ qf)
    (by rw [val_float64Zero]) (fun ν h => sq_nni ν (fin ν h))).1
  rw [val_float64Zero, zero_add, ← hq] at lower
  set S := (l.map fun ν => ν.val ^ 2).sum with hS
  have S0 : 0 ≤ S := List.sum_nonneg fun x hx => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx; positivity
  have terms : (1 - u) * S - l.length * η ≤ (l.map fun ν => (M.mul_rn ν ν).val).sum := by
    refine dense_sum_shift _ _ _ _ l fun ν h => ?_
    rw [mul_rn_val M (fin ν h), sq, ← ηh]
    exact rn_ge M (mul_self_nonneg _)
  set T := (l.map fun ν => (M.mul_rn ν ν).val).sum with hT
  have T0 : 0 ≤ T := List.sum_nonneg fun x hx => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx; exact sq_nni v (fin v hv)
  have pow33 : 1 - (2 : ℝ) ^ (-33 : ℤ) ≤ (1 - u) ^ l.length := by
    refine le_trans ?_ (bernoulli_one_sub_u l.length)
    have h1 : (l.length : ℝ) ≤ (2 : ℝ) ^ 20 := by exact_mod_cast len
    have h2 : (l.length : ℝ) * u ≤ (2 : ℝ) ^ 20 * u := mul_le_mul_of_nonneg_right h1 u_nonneg
    have h3 : (2 : ℝ) ^ 20 * u = (2 : ℝ) ^ (-33 : ℤ) := by unfold u; norm_num
    linarith
  have qlow : (1 - (2 : ℝ) ^ (-33 : ℤ)) * T ≤ q.val := (mul_le_mul_of_nonneg_right pow33 T0).trans lower
  have q0 : 0 ≤ q.val := qn.2 qf
  have sf : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  have slow : (1 - u) * (q.val * (1 + 2 ^ (-30 : ℤ))) - η ≤ (M.mul_rn q SUM_FACTOR).val := by
    rw [mul_rn_val M pf, sf, ← ηh]
    exact rn_ge M (mul_nonneg q0 (by positivity))
  by_contra big
  push Not at big
  have small : etaMin ≤ (2 : ℝ) ^ (-20 : ℤ) := by
    unfold etaMin; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e0 : (0 : ℝ) ≤ etaMin := by unfold etaMin; positivity
  have eta : (l.length : ℝ) * η ≤ 1 := by
    have h1 : (l.length : ℝ) ≤ (2 : ℝ) ^ 20 := by exact_mod_cast len
    have h2 : η ≤ (2 : ℝ) ^ (-20 : ℤ) := by linarith only [small, e0, hη, η0]
    refine (mul_le_mul h1 h2 η0 (by positivity)).trans_eq ?_
    norm_num
  set k := (1 - u) * (1 + (2 : ℝ) ^ (-30 : ℤ)) * (1 - (2 : ℝ) ^ (-33 : ℤ)) with hk
  have c33 : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-33 : ℤ) := by norm_num
  have sf0 : (0 : ℝ) ≤ 1 + 2 ^ (-30 : ℤ) := by positivity
  have k0 : 0 ≤ k := mul_nonneg (mul_nonneg one_sub_u_nonneg sf0) c33
  have k2 : k ≤ 2 := by rw [hk]; unfold u; norm_num
  have main : 1 + (2 : ℝ) ^ (-31 : ℤ) ≤ k * (1 - u) := by rw [hk]; unfold u; norm_num
  have h1 : k * T ≤ (1 - u) * (q.val * (1 + 2 ^ (-30 : ℤ))) := by
    have h := mul_le_mul_of_nonneg_left qlow (mul_nonneg one_sub_u_nonneg sf0)
    have e : (1 - u) * (1 + (2 : ℝ) ^ (-30 : ℤ)) * q.val = (1 - u) * (q.val * (1 + 2 ^ (-30 : ℤ))) := by ring
    rw [e, ← mul_assoc, ← hk] at h
    exact h
  have h2 := mul_le_mul_of_nonneg_left terms k0
  have h3 := mul_le_mul_of_nonneg_right main S0
  have h4 : k * (l.length * η) ≤ 2 := by
    have c : (0 : ℝ) ≤ l.length * η := mul_nonneg (Nat.cast_nonneg _) η0
    exact (mul_le_mul_of_nonneg_right k2 c).trans (by linarith only [eta])
  have e : k * ((1 - u) * S - l.length * η) = k * (1 - u) * S - k * (l.length * η) := by ring
  have h5 : (8 : ℝ) ≤ (2 : ℝ) ^ (-31 : ℤ) * S := by
    have a : (8 : ℝ) ≤ (2 : ℝ) ^ (-31 : ℤ) * 4 ^ 90 := by norm_num
    exact a.trans (mul_le_mul_of_nonneg_left big.le (by positivity))
  have c : η ≤ 1 := by
    have : (2 : ℝ) ^ (-20 : ℤ) ≤ 1 := by norm_num
    linarith only [this, small, e0, hη, η0]
  linarith only [big, ple, slow, h1, h2, h3, h4, h5, e, c]

/-- A row of the factor whose norms pass line 1291 has norm at most 1. -/
lemma dense_row_norm (M : ArithModel) (l : List Float64Val) (len : l.length ≤ 2 ^ 20)
    (vnn : ∀ ν ∈ l, NonNegOrInf ν)
    (test : Float64Val.le (M.mul_rn (l.foldl (fun a ν => M.add_rn a (M.mul_rn ν ν)) float64Zero) SUM_FACTOR)
      (lit M (4 ^ 90))) : (l.map fun ν => (ν.val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2).sum ≤ 1 := by
  have h := dense_squares_le M l len vnn test
  have e : (l.map fun ν => (ν.val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2) =
      l.map fun ν => ν.val ^ 2 * ((2 : ℝ) ^ (-90 : ℤ)) ^ 2 := List.map_congr_left fun ν _ => mul_pow _ _ _
  rw [e, List.sum_map_mul_right]
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  norm_num

/-! ## `eliminate_front_dense` -/

/-- What the call leaves: the factor, the signs, `expo`, `sur`, and the pair. -/
structure DenseOut (κ : Kind) where
  F : ℕ → ℕ → ℂ
  neg : ℕ → Bool
  e : ℕ → ℤ
  sur : ℕ → Float64Val
  pair : ℕ × ℕ → PairOf κ

lemma dense_embed (k m : ℕ) (Cm : Matrix (Fin m) (Fin m) ℂ) (i j : Fin (k + m)) :
    let B : Matrix (Fin m) (Fin (k + m)) ℂ := Matrix.of fun a b => if b = Fin.natAdd k a then (1 : ℂ) else 0
    (j.val < k → (Bᴴ * Cm * B) i j = 0) ∧
    ∀ a b : Fin m, i = Fin.natAdd k a → j = Fin.natAdd k b → (Bᴴ * Cm * B) i j = Cm a b := by
  intro B
  constructor
  · intro jk
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : B b j = 0 := by
      refine if_neg fun h => ?_
      have := congrArg Fin.val h
      rw [Fin.val_natAdd] at this
      omega
    rw [this, mul_zero]
  · intro a b ha hb
    have inj : ∀ x y : Fin m, (Fin.natAdd k x = Fin.natAdd k y) = (x = y) := fun x y =>
      propext (Fin.natAdd_inj k)
    have c1 : ∀ x : Fin m, Bᴴ i x = if x = a then 1 else 0 := by
      intro x
      rw [Matrix.conjTranspose_apply]
      change star (if i = Fin.natAdd k x then (1 : ℂ) else 0) = _
      simp only [ha, Fin.natAdd_inj]
      by_cases h : x = a
      · rw [if_pos h, if_pos h.symm, star_one]
      · rw [if_neg h, if_neg (Ne.symm h), star_zero]
    have c2 : ∀ x : Fin m, B x j = if x = b then 1 else 0 := by
      intro x
      change (if j = Fin.natAdd k x then (1 : ℂ) else 0) = _
      simp only [hb, Fin.natAdd_inj]
      by_cases h : x = b
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [c2 b, if_pos rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single a]
      · rw [c1 a, if_pos rfl, one_mul]
      · intro x _ h; rw [c1 x, if_neg h, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro x _ h; rw [c2 x, if_neg h, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

/-! ## The assumptions of `eliminate_front_dense.contract` can be met -/

lemma dense_ex_mul (M : ArithModel) (x y z : Float64Val) (hx : x.IsFin) (hy : y.IsFin) (hz : z.IsFin)
    (e : x.val * y.val = z.val) : M.mul_rn x y = z := by
  cases z with
  | finite v hv => rw [mul_rn_finite M hx hy, e]; exact roundRNVal_eq_self M hv
  | posInf => exact absurd hz (by simp [Float64Val.IsFin])
  | negInf => exact absurd hz (by simp [Float64Val.IsFin])
  | nan => exact absurd hz (by simp [Float64Val.IsFin])

lemma dense_ex_add (M : ArithModel) (x y z : Float64Val) (hx : x.IsFin) (hy : y.IsFin) (hz : z.IsFin)
    (e : x.val + y.val = z.val) : M.add_rn x y = z := by
  cases z with
  | finite v hv => rw [add_rn_finite M hx hy, e]; exact roundRNVal_eq_self M hv
  | posInf => exact absurd hz (by simp [Float64Val.IsFin])
  | negInf => exact absurd hz (by simp [Float64Val.IsFin])
  | nan => exact absurd hz (by simp [Float64Val.IsFin])

private lemma dense_ex_tiny (M : ArithModel) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    (lit M s).IsFin ∧ 0 ≤ (lit M s).val ∧ (lit M s).val ≤ 2 * s + etaMin := by
  have big : (1 : ℝ) ≤ omegaMax := by
    have h := (show IsFloat64 (1 : ℝ) from RoundingBallsAux.isFloat64_one).2
    rwa [abs_one] at h
  obtain ⟨f, v⟩ := Common.lit_val M (x := s) (by rw [abs_of_nonneg s0]; exact s1.trans big)
  refine ⟨f, by rw [v]; exact rn_nonneg M s0, ?_⟩
  rw [v]
  have h := rn_le M s0
  have u1 : u ≤ 1 := by unfold u; norm_num
  have e0 : (0 : ℝ) ≤ etaMin := by unfold etaMin; positivity
  have := mul_le_mul_of_nonneg_right u1 s0
  linarith

/-- The loss of the small example below: the shift is 1, the loss is far below 1. -/
lemma dense_ex_loss (M : ArithModel) (S1 S2 w : Float64Val) (h1 : S1 = float64One) (h2 : S2 = float64Zero)
    (hw : w = float64One) :
    (dense_loss M 1 1 0 float64Zero float64Zero float64Zero w S1 S2).IsFin ∧
      (dense_loss M 1 1 0 float64Zero float64Zero float64Zero w S1 S2).val < 1 := by
  subst h1 h2 hw
  have f0 : float64Zero.IsFin := trivial
  have f1 : float64One.IsFin := trivial
  have f2 : float64Two.IsFin := trivial
  have v0 : float64Zero.val = 0 := rfl
  have v1 : float64One.val = 1 := rfl
  have v2 : float64Two.val = 2 := rfl
  set p104 : Float64Val := .finite ((2 : ℝ) ^ (-104 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num)) with h104
  set p103 : Float64Val := .finite ((2 : ℝ) ^ (-103 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num)) with h103
  have fp4 : p104.IsFin := trivial
  have fp3 : p103.IsFin := trivial
  have l104 : lit M ((2 : ℝ) ^ (-104 : ℤ)) = p104 := roundRNVal_eq_self M _
  have l1 : lit M ((1 : ℕ) : ℝ) = float64One := by
    rw [Nat.cast_one]; exact roundRNVal_eq_self M RoundingBallsAux.isFloat64_one
  have l2 : lit M (((1 + 1) * 1 : ℕ) : ℝ) = float64Two := by
    rw [show (((1 + 1) * 1 : ℕ) : ℝ) = 2 by norm_num]
    exact roundRNVal_eq_self M RoundingBallsAux.isFloat64_two
  have l0 : lit M ((0 : ℕ) : ℝ) = float64Zero := by
    rw [Nat.cast_zero]; exact roundRNVal_eq_self M RoundingBallsAux.isFloat64_zero
  have lc : (lit M (1 + (2 : ℝ) ^ (-51 : ℤ))).IsFin :=
    (dense_lit_exact M (show IsFloat64 (1 + (2 : ℝ) ^ (-51 : ℤ)) from
      RoundingProductsAux.isFloat64_one_add_pow2_neg51)).1
  have sfin : SUM_FACTOR.IsFin := trivial
  have m1 : M.mul_rn float64Zero (lit M (1 + (2 : ℝ) ^ (-51 : ℤ))) = float64Zero :=
    dense_ex_mul M _ _ _ f0 lc f0 (by rw [v0, zero_mul])
  have m2 : M.mul_rn p104 float64One = p104 := dense_ex_mul M _ _ _ fp4 f1 fp4 (by rw [v1, mul_one])
  have m3 : M.add_rn float64Zero float64Two = float64Two := dense_ex_add M _ _ _ f0 f2 f2 (by rw [v0, zero_add])
  have m4 : M.mul_rn p104 float64Two = p103 := dense_ex_mul M _ _ _ fp4 f2 fp3 (by
    rw [v2]
    change (2 : ℝ) ^ (-104 : ℤ) * 2 = 2 ^ (-103 : ℤ)
    rw [show (-103 : ℤ) = -104 + 1 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one])
  have m5 : M.add_rn float64Zero p103 = p103 := dense_ex_add M _ _ _ f0 fp3 fp3 (by rw [v0, zero_add])
  have m6 : M.mul_rn p104 float64Zero = float64Zero := dense_ex_mul M _ _ _ fp4 f0 f0 (by rw [v0, mul_zero])
  have m7 : M.mul_rn float64Zero float64One = float64Zero := dense_ex_mul M _ _ _ f0 f1 f0 (by rw [v0, zero_mul])
  have m8 : M.add_rn float64Zero float64Zero = float64Zero := dense_ex_add M _ _ _ f0 f0 f0 (by rw [v0, zero_add])
  have m9 : M.mul_rn float64Zero float64Zero = float64Zero := dense_ex_mul M _ _ _ f0 f0 f0 (by rw [v0, zero_mul])
  have m10 : M.mul_rn float64Zero SUM_FACTOR = float64Zero := dense_ex_mul M _ _ _ f0 sfin f0 (by rw [v0, zero_mul])
  have m11 : M.add_rn p103 float64Zero = p103 := dense_ex_add M _ _ _ fp3 f0 fp3 (by rw [v0, add_zero])
  have e : dense_loss M 1 1 0 float64Zero float64Zero float64Zero float64One float64One float64Zero =
      M.mul_rn (M.add_rn p103 UNDERFLOW_FLOOR) SUM_FACTOR := by
    unfold dense_loss
    simp only [l104, l1, l2, l0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11]
  rw [e]
  have ufin : UNDERFLOW_FLOOR.IsFin := trivial
  have a1 : M.add_rn p103 UNDERFLOW_FLOOR = lit M ((2 : ℝ) ^ (-103 : ℤ) + 2 ^ (-900 : ℤ)) := by
    rw [add_rn_finite M fp3 ufin]; rfl
  have small1 : (2 : ℝ) ^ (-103 : ℤ) + 2 ^ (-900 : ℤ) ≤ 2 ^ (-102 : ℤ) := by
    have h : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-103 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    have d : (2 : ℝ) ^ (-102 : ℤ) = 2 ^ (-103 : ℤ) * 2 := by
      rw [show (-102 : ℤ) = -103 + 1 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]
    linarith
  have tiny : etaMin ≤ (2 : ℝ) ^ (-102 : ℤ) := by
    unfold etaMin; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have p102 : (2 : ℝ) ^ (-102 : ℤ) ≤ 1 / 1000 := by norm_num
  obtain ⟨fa, a0, ale⟩ := dense_ex_tiny M (s := (2 : ℝ) ^ (-103 : ℤ) + 2 ^ (-900 : ℤ))
    (by positivity) (small1.trans (p102.trans (by norm_num)))
  rw [a1]
  set t := lit M ((2 : ℝ) ^ (-103 : ℤ) + 2 ^ (-900 : ℤ)) with ht
  have t8 : t.val ≤ 1 / 8 := by
    have h := add_le_add (mul_le_mul_of_nonneg_left small1 (zero_le_two (α := ℝ))) tiny
    refine ale.trans (h.trans ?_)
    refine (add_le_add (mul_le_mul_of_nonneg_left p102 (zero_le_two (α := ℝ))) p102).trans (by norm_num)
  have t1 : t.val ≤ 1 / 4 := t8.trans (by norm_num)
  have sf : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  have sf2 : SUM_FACTOR.val ≤ 2 := by rw [sf]; norm_num
  have sf0 : 0 ≤ SUM_FACTOR.val := by rw [sf]; positivity
  have pr : t.val * SUM_FACTOR.val ≤ 1 / 2 := by
    have := mul_le_mul t1 sf2 sf0 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    linarith
  rw [mul_rn_finite M fa sfin]
  obtain ⟨fb, -, ble⟩ := dense_ex_tiny M (s := t.val * SUM_FACTOR.val) (mul_nonneg a0 sf0) (pr.trans (by norm_num))
  change (lit M (t.val * SUM_FACTOR.val)).IsFin ∧ (lit M (t.val * SUM_FACTOR.val)).val < 1 at ⊢
  refine ⟨fb, lt_of_le_of_lt ble ?_⟩
  have e1 : etaMin ≤ 1 / 16 := (tiny.trans p102).trans (by norm_num)
  have pr2 : t.val * SUM_FACTOR.val ≤ 1 / 4 := by
    have := mul_le_mul t8 sf2 sf0 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    linarith
  linarith

lemma dense_ex_step {α β : Type} {x : Prog α} {f : α → Prog β} (a : α) (h : a ∈ x) (t : ∃ b, b ∈ f a) :
    ∃ b, b ∈ x >>= f := t.elim fun b hb => ⟨b, Prog.mem_bind.2 ⟨a, h, hb⟩⟩

end Dense

section Packed

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators ComplexConjugate Matrix
open Cells (qf herm scatter sel ElimIneq)


open elimination.stored_forms (SUM_FACTOR)

open arith.residue_product (exact_pow2)

open arith.kernels.residue_product (parts pow2i pow2i_val rintZ word_int nearest_int128 ModPlan CrtTables BytesGood
  plan_product digit38 exactly)

open elimination.kernels.factor (reconstruct pack_rows)

open arith.kernels.front_kernels (Scaled)

open NSOrbit.LapRnd121Sums (Chain chain_le chain_sum)

/-! ## Pairs and chains of subtractions -/

/-- The pairs of one entry: high and low word of every real part (`d = cx + 1` parts). -/
abbrev DPair (d : ℕ) := Fin d → Float64Val × Float64Val

/-- The number that a pair stands for. -/
def val2 (p : Float64Val × Float64Val) : ℝ := p.1.val + p.2.val

/-- Real part for part 0, imaginary part for part 1. -/
def part {d : ℕ} (c : Fin d) (z : ℂ) : ℝ := if c.val = 0 then z.re else z.im

/-- `|W.hi|_1` of one entry: what `abs_sums` adds up. -/
def absHi {d : ℕ} (W : DPair d) : ℝ := ∑ c, |(W c).1.val|

/-- One subtraction of `Z` from one real pair (page, "Words used": conclusion 1 of `crt_tile`, conclusions 1 and 2 of
`reconstruct`). -/
def Sub1 (Z : ℝ) (v w : Float64Val × Float64Val) : Prop :=
  (w.1.IsFin → v.1.IsFin ∧ v.2.IsFin ∧ w.2.IsFin ∧
    |w.1.val + w.2.val - (v.1.val + v.2.val - Z)|
      ≤ 6 / 5 * u ^ 2 * |w.1.val| + (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 * |Z| + |v.1.val| + |v.2.val|) ∧
    |w.2.val| ≤ u * |w.1.val|) ∧
  (Z = 0 → v = (float64Zero, float64Zero) → w = (float64Zero, float64Zero))

def Subs1 : List ℝ → Float64Val × Float64Val → Float64Val × Float64Val → Prop
  | [], v, w => w = v
  | z :: zs, v, w => ∃ v', Sub1 z v v' ∧ Subs1 zs v' w

/-- The subtractions of `zs` from the pairs `V`, one after the other, give `W`. -/
def Subs {d : ℕ} : List ℂ → DPair d → DPair d → Prop
  | [], V, W => W = V
  | z :: zs, V, W => ∃ V' : DPair d, (∀ c, Sub1 (part c z) (V c) (V' c)) ∧ Subs zs V' W

lemma Subs.parts {d : ℕ} : ∀ {zs : List ℂ} {V W : DPair d}, Subs zs V W → ∀ c, Subs1 (zs.map (part c)) (V c) (W c)
  | [], V, W, h, c => congrFun h c
  | _ :: _, _, _, ⟨V', s, r⟩, c => ⟨V' c, s c, Subs.parts r c⟩

lemma Subs1.start {w : Float64Val × Float64Val} (wf : w.1.IsFin) :
    ∀ {zs : List ℝ} {v}, Subs1 zs v w → v.1.IsFin
  | [], v, h => by
    have e : w = v := h
    exact e ▸ wf
  | _ :: _, _, ⟨_, s, r⟩ => (s.1 (Subs1.start wf r)).1

lemma Subs1.ends {w : Float64Val × Float64Val} (wf : w.1.IsFin) :
    ∀ {zs : List ℝ} {v}, zs ≠ [] → Subs1 zs v w →
      v.1.IsFin ∧ v.2.IsFin ∧ w.2.IsFin ∧ |w.2.val| ≤ u * |w.1.val| := by
  intro zs
  induction zs with
  | nil => intro v ne; exact absurd rfl ne
  | cons z zs ih =>
    intro v _ ⟨v', s, r⟩
    obtain ⟨a, b, c, -, e⟩ := s.1 (Subs1.start wf r)
    refine ⟨a, b, ?_⟩
    cases zs with
    | nil =>
      have h : w = v' := r
      subst h
      exact ⟨c, e⟩
    | cons y ys => exact (ih (by simp) r).2.2

lemma Subs1.zero : ∀ {zs : List ℝ} {w}, (∀ z ∈ zs, z = 0) → Subs1 zs (float64Zero, float64Zero) w →
    w = (float64Zero, float64Zero)
  | [], _, _, h => h
  | z :: zs, w, hz, ⟨v', s, r⟩ => by
    have e := s.2 (hz z (by simp)) rfl
    rw [e] at r
    exact Subs1.zero (fun y hy => hz y (List.mem_cons_of_mem _ hy)) r

private lemma hi_le {h l : ℝ} (low : |l| ≤ u * |h|) :
    |h| ≤ (1 + 2 * u) * |h + l| ∧ |h| + |l| ≤ (1 + 4 * u) * |h + l| := by
  have s := abs_sub_abs_le_abs_add h l
  have u0 : (0 : ℝ) ≤ u := u_nonneg
  have u1 : u ≤ 1 / 2 := by unfold u; norm_num
  have t0 := abs_nonneg h
  have P := abs_nonneg (h + l)
  have s' : (1 - u) * |h| ≤ |h + l| := by linarith
  have h1 : |h| ≤ (1 + 2 * u) * |h + l| := by
    have a := mul_le_mul_of_nonneg_left s' (show (0 : ℝ) ≤ 1 + 2 * u by linarith)
    have b := mul_nonneg (mul_nonneg u0 (show (0 : ℝ) ≤ 1 - 2 * u by linarith)) t0
    nlinarith
  refine ⟨h1, ?_⟩
  have a := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + u by linarith)
  have b := mul_nonneg (mul_nonneg u0 (show (0 : ℝ) ≤ 1 - 2 * u by linarith)) P
  nlinarith

/-- **Lemma 1** of the page, one real part. -/
private lemma sub_many {K A : ℝ} (hK : 1 ≤ K) (hA : |A| + 1 ≤ K) {w : Float64Val × Float64Val} (wf : w.1.IsFin) :
    ∀ (zs : List ℝ) (v : Float64Val × Float64Val) (S : ℝ) (m : ℕ), Subs1 zs v w → |v.1.val| + |v.2.val| ≤ 2 * K →
      |val2 v - (A - S)| ≤ m * (121 / 100 * u ^ 2 * K) → (∀ n ≤ zs.length, |S + (zs.take n).sum| ≤ 1) →
      (∀ z ∈ zs, |z| ≤ 1) → m + zs.length ≤ 2 ^ 22 →
      |val2 w - (A - (S + zs.sum))| ≤ ((m + zs.length : ℕ) : ℝ) * (121 / 100 * u ^ 2 * K) := by
  intro zs
  induction zs with
  | nil =>
    intro v S m h _ inv _ _ _
    have e : w = v := h
    subst e
    simpa using inv
  | cons z zs ih =>
    intro v S m h words inv pre el count
    obtain ⟨v', s, rest⟩ := h
    have vf' : v'.1.IsFin := Subs1.start wf rest
    obtain ⟨-, -, -, err, low⟩ := s.1 vf'
    have K0 : (0 : ℝ) ≤ K := by linarith
    have hz : |z| ≤ 1 := el z (by simp)
    have hSz : |S + z| ≤ 1 := by simpa using pre 1 (by simp)
    rw [List.length_cons] at count
    have e0 : (0 : ℝ) ≤ 121 / 100 * u ^ 2 * K := by positivity
    have hm : (m : ℝ) * (121 / 100 * u ^ 2 * K) ≤ K / 2 ^ 83 := by
      have mm : (m : ℝ) ≤ 2 ^ 22 := by exact_mod_cast (show m ≤ 2 ^ 22 by omega)
      refine le_trans (mul_le_mul_of_nonneg_right mm e0) ?_
      norm_num [u]; linarith
    obtain ⟨a, ha⟩ : ∃ a, a = |val2 v' - (val2 v - z)| := ⟨_, rfl⟩
    have err' : a ≤ 6 / 5 * u ^ 2 * |v'.1.val|
        + (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 * |z| + |v.1.val| + |v.2.val|) := by rw [ha]; exact err
    have sum : |val2 v'| ≤ K + K / 2 ^ 83 + a := by
      have e : val2 v' = (val2 v - (A - S)) + (A - (S + z)) + (val2 v' - (val2 v - z)) := by ring
      have t := abs_add_three (val2 v - (A - S)) (A - (S + z)) (val2 v' - (val2 v - z))
      rw [← e, ← ha] at t
      have t2 : |A - (S + z)| ≤ K := by
        have := abs_sub A (S + z)
        linarith
      linarith
    have hi := hi_le low
    have bound : a ≤ 6 / 5 * u ^ 2 * ((1 + 2 * u) * (K + K / 2 ^ 83 + a))
        + (2 : ℝ) ^ (-151 : ℤ) * (401 / 100 * K) := by
      refine err'.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
      exact hi.1.trans (mul_le_mul_of_nonneg_left sum (by have := u_nonneg; linarith))
    have small : a ≤ 121 / 100 * u ^ 2 * K := by
      norm_num [u] at bound ⊢; linarith
    have words' : |v'.1.val| + |v'.2.val| ≤ 2 * K := by
      refine hi.2.trans ?_
      have h1 : |val2 v'| ≤ K + K / 2 ^ 83 + 121 / 100 * u ^ 2 * K := by linarith
      refine (mul_le_mul_of_nonneg_left h1 (by have := u_nonneg; linarith)).trans ?_
      norm_num [u]; linarith
    have inv' : |val2 v' - (A - (S + z))| ≤ ((m + 1 : ℕ) : ℝ) * (121 / 100 * u ^ 2 * K) := by
      have e : val2 v' - (A - (S + z)) = (val2 v - (A - S)) + (val2 v' - (val2 v - z)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [← ha]
      push_cast
      linarith
    have pre' : ∀ n ≤ zs.length, |S + z + (zs.take n).sum| ≤ 1 := by
      intro n hn
      have := pre (n + 1) (by simpa using hn)
      simpa [List.take_succ_cons, add_assoc] using this
    have r := ih v' (S + z) (m + 1) rest words' inv' pre' (fun y hy => el y (List.mem_cons_of_mem _ hy)) (by omega)
    rw [List.sum_cons, ← add_assoc, List.length_cons, show m + (zs.length + 1) = m + 1 + zs.length by omega]
    exact r

/-- **Lemma 2** of the page, one real part: from the end, for the diagonal. -/
private lemma sub_diag {w : Float64Val × Float64Val} (wf : w.1.IsFin) (wb : |val2 w| ≤ 401 / 100) :
    ∀ (zs : List ℝ) (v : Float64Val × Float64Val), Subs1 zs v w → |v.2.val| ≤ u * |v.1.val| →
      (∀ n, |(zs.drop n).sum| ≤ 1) → (∀ z ∈ zs, |z| ≤ 1) → zs.length ≤ 2 ^ 22 →
      |val2 v - (val2 w + zs.sum)| ≤ (zs.length : ℝ) * (73 / 10 * u ^ 2) := by
  intro zs
  induction zs with
  | nil =>
    intro v h _ _ _ _
    have e : w = v := h
    subst e
    simp
  | cons z zs ih =>
    intro v h vlow suf el count
    obtain ⟨v', s, rest⟩ := h
    have vf' : v'.1.IsFin := Subs1.start wf rest
    obtain ⟨-, -, -, err, low⟩ := s.1 vf'
    rw [List.length_cons] at count
    have IH := ih v' rest low (fun n => by simpa using suf (n + 1)) (fun y hy => el y (List.mem_cons_of_mem _ hy))
      (by omega)
    have tail : |zs.sum| ≤ 1 := by simpa using suf 1
    have hz : |z| ≤ 1 := el z (by simp)
    have le80 : (zs.length : ℝ) * (73 / 10 * u ^ 2) ≤ 1 / 2 ^ 80 := by
      have mm : (zs.length : ℝ) ≤ 2 ^ 22 := by exact_mod_cast (show zs.length ≤ 2 ^ 22 by omega)
      refine le_trans (mul_le_mul_of_nonneg_right mm (by positivity)) ?_
      norm_num [u]
    have P : |val2 v'| ≤ 502 / 100 := by
      have e : val2 v' = (val2 v' - (val2 w + zs.sum)) + val2 w + zs.sum := by ring
      have t := abs_add_three (val2 v' - (val2 w + zs.sum)) (val2 w) zs.sum
      rw [← e] at t
      have : (1 : ℝ) / 2 ^ 80 ≤ 1 / 100 := by norm_num
      linarith
    obtain ⟨a, ha⟩ : ∃ a, a = |val2 v' - (val2 v - z)| := ⟨_, rfl⟩
    have err' : a ≤ 6 / 5 * u ^ 2 * |v'.1.val|
        + (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 * |z| + |v.1.val| + |v.2.val|) := by rw [ha]; exact err
    have vsum : |val2 v| ≤ 602 / 100 + a := by
      have e : val2 v = val2 v' - (val2 v' - (val2 v - z)) + z := by ring
      have t := abs_add_le (val2 v' - (val2 v' - (val2 v - z))) z
      rw [← e] at t
      have t2 := abs_sub (val2 v') (val2 v' - (val2 v - z))
      rw [← ha] at t2
      linarith
    have hi := hi_le low
    have hv := hi_le vlow
    have u0 : (0 : ℝ) ≤ u := u_nonneg
    have bound : a ≤ 6 / 5 * u ^ 2 * ((1 + 2 * u) * (502 / 100))
        + (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 + (1 + 4 * u) * (602 / 100 + a)) := by
      refine err'.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      · exact hi.1.trans (mul_le_mul_of_nonneg_left P (by linarith))
      · have h2 : |v.1.val| + |v.2.val| ≤ (1 + 4 * u) * (602 / 100 + a) :=
          hv.2.trans (mul_le_mul_of_nonneg_left vsum (by linarith))
        linarith
    have small : a ≤ 73 / 10 * u ^ 2 := by
      norm_num [u] at bound ⊢; linarith
    have e : val2 v - (val2 w + (z :: zs).sum)
        = (val2 v' - (val2 w + zs.sum)) - (val2 v' - (val2 v - z)) := by rw [List.sum_cons]; ring
    rw [e, List.length_cons]
    refine (abs_sub _ _).trans ?_
    rw [← ha]
    push_cast
    linarith

/-! ## The sums of the subtracted numbers are at most 1 -/

/-- Every run of consecutive numbers of `zs` has a sum of modulus at most 1. -/
def Small (zs : List ℂ) : Prop := ∀ a b : ℕ, ‖((zs.drop a).take b).sum‖ ≤ 1

private lemma Small.take {zs : List ℂ} (h : Small zs) (n : ℕ) : ‖(zs.take n).sum‖ ≤ 1 := by simpa using h 0 n

private lemma Small.drop {zs : List ℂ} (h : Small zs) (n : ℕ) : ‖(zs.drop n).sum‖ ≤ 1 := by
  have := h n (zs.drop n).length
  rwa [List.take_length] at this

private lemma Small.elem {zs : List ℂ} (h : Small zs) : ∀ z ∈ zs, ‖z‖ ≤ 1 := by
  intro z hz
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hz
  have := h n 1
  rwa [List.drop_eq_getElem_cons hn, List.take_succ_cons, List.take_zero, List.sum_singleton] at this

lemma Small.single {z : ℂ} (h : ‖z‖ ≤ 1) : Small [z] := by
  intro a b
  cases a <;> cases b <;> simp [h]

private lemma chain_take : ∀ {l : List (ℕ × ℕ)} {lo hi : ℕ}, Chain l lo hi → ∀ n, ∃ x, Chain (l.take n) lo x ∧ x ≤ hi
  | [], lo, hi, h, n => by
    have e : lo = hi := h
    exact ⟨lo, by rw [List.take_nil]; exact rfl, e.le⟩
  | b :: l, lo, hi, h, 0 => ⟨lo, by rw [List.take_zero]; exact rfl, chain_le h⟩
  | b :: l, lo, hi, h, n + 1 => by
    obtain ⟨x, c, le⟩ := chain_take h.2.2 n
    exact ⟨x, ⟨h.1, h.2.1, c⟩, le⟩

private lemma chain_drop : ∀ {l : List (ℕ × ℕ)} {lo hi : ℕ}, Chain l lo hi → ∀ n, ∃ x, Chain (l.drop n) x hi
  | l, lo, _, h, 0 => ⟨lo, h⟩
  | [], _, hi, _, _ + 1 => ⟨hi, by rw [List.drop_nil]; exact rfl⟩
  | _ :: _, _, _, h, n + 1 => chain_drop h.2.2 n

lemma chain_mem_le : ∀ {l : List (ℕ × ℕ)} {lo hi : ℕ}, Chain l lo hi → ∀ b ∈ l, b.2 ≤ hi
  | [], _, _, _, b, hb => by simp at hb
  | a :: l, _, _, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact chain_le h.2.2
    · exact chain_mem_le h.2.2 b hb

lemma update_norm {F : ℕ → ℕ → ℂ} {σ : ℕ → ℂ} {i j K : ℕ} (signs : ∀ c, ‖σ c‖ ≤ 1)
    (hi : ∑ c ∈ Finset.range K, ‖F i c‖ ^ 2 ≤ 1) (hj : ∑ c ∈ Finset.range K, ‖F j c‖ ^ 2 ≤ 1)
    (x y : ℕ) (yK : y ≤ K) : ‖update_Z F F σ x y (i, j)‖ ≤ 1 := by
  have sub : Finset.Ico x y ⊆ Finset.range K := fun c hc =>
    Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_Ico.1 hc).2 yK)
  have le : ∀ c, ‖F i c * σ c * conj (F j c)‖ ≤ (‖F i c‖ ^ 2 + ‖F j c‖ ^ 2) / 2 := by
    intro c
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have h := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg (F i c)) (signs c))
      (norm_nonneg (F j c))
    nlinarith [sq_nonneg (‖F i c‖ - ‖F j c‖)]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun c _ _ => norm_nonneg _).trans ?_
  refine (Finset.sum_le_sum fun c _ => le c).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith

lemma small_update {F : ℕ → ℕ → ℂ} {σ : ℕ → ℂ} {i j K e : ℕ} (signs : ∀ c, ‖σ c‖ ≤ 1)
    (hi : ∑ c ∈ Finset.range K, ‖F i c‖ ^ 2 ≤ 1) (hj : ∑ c ∈ Finset.range K, ‖F j c‖ ^ 2 ≤ 1)
    (eK : e ≤ K) {cuts : List (ℕ × ℕ)} (ch : Chain cuts 0 e) :
    Small (cuts.map fun q => update_Z F F σ q.1 q.2 (i, j)) := by
  intro a b
  obtain ⟨x, c1⟩ := chain_drop ch a
  obtain ⟨y, c2, ye⟩ := chain_take c1 b
  have s := chain_sum (fun c => F i c * σ c * conj (F j c)) c2
  rw [← List.map_drop, ← List.map_take]
  unfold update_Z
  rw [s]
  exact update_norm signs hi hj x y (ye.trans eK)

lemma update_sum {F : ℕ → ℕ → ℂ} {σ : ℕ → ℂ} {p : ℕ × ℕ} {e : ℕ} {cuts : List (ℕ × ℕ)} (ch : Chain cuts 0 e) :
    (cuts.map fun q => update_Z F F σ q.1 q.2 p).sum = update_Z F F σ 0 e p := by
  unfold update_Z
  exact chain_sum (fun c => F p.1 c * σ c * conj (F p.2 c)) ch

lemma update_im {F : ℕ → ℕ → ℂ} {σ : ℕ → ℂ} {i : ℕ} (real : ∀ c, (σ c).im = 0) (x y : ℕ) :
    (update_Z F F σ x y (i, i)).im = 0 := by
  unfold update_Z
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp [Complex.mul_im, Complex.mul_re, real c]
  ring

/-! ## One place -/

private lemma part_sum {d : ℕ} (c : Fin d) : ∀ l : List ℂ, (l.map (part c)).sum = part c l.sum
  | [] => by simp [part]
  | z :: l => by
    rw [List.map_cons, List.sum_cons, List.sum_cons, part_sum c l]
    unfold part; split_ifs <;> simp

private lemma part_le {d : ℕ} (c : Fin d) (z : ℂ) : |part c z| ≤ ‖z‖ := by
  unfold part
  split_ifs
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

private lemma parts_le {d : ℕ} (d2 : d ≤ 2) (z : ℂ) : ∑ c : Fin d, |part c z| ≤ 3 / 2 * ‖z‖ := by
  have two : |z.re| + |z.im| ≤ 3 / 2 * ‖z‖ := by
    have h : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
    have a := sq_abs z.re
    have b := sq_abs z.im
    nlinarith [sq_nonneg (|z.re| - |z.im|), norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]
  have i0 := abs_nonneg z.im
  interval_cases d
  · simp
  · simp [part]; linarith
  · simpa [Fin.sum_univ_two, part] using two

/-- What one place off the diagonal gives: `x` the exact entry, `z` the subtracted numbers, `W` the last pair. -/
def OffPlace {d : ℕ} (x : Fin d → ℝ) (z : ℂ) (W : DPair d) (B : ℝ) : Prop :=
  ∑ c, |x c - part c z - val2 (W c)| ≤ B ∧ ∑ c, |val2 (W c)| ≤ (1 + u) * absHi W ∧ absHi W ≤ 19

/-- The same for a diagonal place, with the amount `v'` really taken off; `s` is the shift asked for. -/
def DiagPlace {d : ℕ} (x : Fin d → ℝ) (z : ℂ) (s : Float64Val) (W : DPair d) (B : ℝ) : Prop :=
  ∃ v' : ℝ, s.IsFin ∧ s.val ≤ v' ∧ ∑ c, |val2 (W c)| ≤ (1 + u) * absHi W ∧
    ((∀ c : Fin d, c.val = 0 → |val2 (W c)| ≤ 401 / 100) →
      ∑ c, |x c - part c z - (if c.val = 0 then v' else 0) - val2 (W c)| ≤ B)

private lemma low_sum {d : ℕ} {W : DPair d} (low : ∀ c, |(W c).2.val| ≤ u * |(W c).1.val|) :
    ∑ c, |val2 (W c)| ≤ (1 + u) * absHi W := by
  unfold absHi
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => (abs_add_le _ _).trans ?_
  have := low c
  linarith

lemma place_off {d : ℕ} (d1 : 1 ≤ d) (d2 : d ≤ 2) {zs : List ℂ} {V W : DPair d} (S : Subs zs V W)
    (ne : zs ≠ []) (small : Small zs) (len : zs.length ≤ 2 ^ 22) (wf : ∀ c, (W c).1.IsFin)
    (words : ∑ c, (|(V c).1.val| + |(V c).2.val|) ≤ 8 * d * (1 + 2 ^ (-50 : ℤ))) (x : Fin d → ℝ) {L B : ℝ}
    (load : ∑ c, |x c - val2 (V c)| ≤ L) (hB : L + d * u ^ 2 * (11 * zs.length) ≤ B) :
    OffPlace x zs.sum W B := by
  have ne' : ∀ c : Fin d, zs.map (part c) ≠ [] := fun c => by simpa using ne
  have ends := fun c => Subs1.ends (wf c) (ne' c) (S.parts c)
  have low : ∀ c, |(W c).2.val| ≤ u * |(W c).1.val| := fun c => (ends c).2.2.2
  obtain ⟨K, hKdef⟩ : ∃ K : Fin d → ℝ, K = fun c => |(V c).1.val| + |(V c).2.val| + 1 := ⟨_, rfl⟩
  have each : ∀ c, |val2 (W c) - (val2 (V c) - part c zs.sum)| ≤ (zs.length : ℝ) * (121 / 100 * u ^ 2 * K c) := by
    intro c
    have K1 : 1 ≤ K c := by
      rw [hKdef]; exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hA : |val2 (V c)| + 1 ≤ K c := by
      rw [hKdef]; exact add_le_add (abs_add_le _ _) le_rfl
    have w : |(V c).1.val| + |(V c).2.val| ≤ 2 * K c := by
      have : |(V c).1.val| + |(V c).2.val| + 1 = K c := by rw [hKdef]
      linarith
    have h := sub_many K1 hA (wf c) (zs.map (part c)) (V c) 0 0 (S.parts c) w (by simp)
      (fun n _ => by
        rw [zero_add, ← List.map_take, part_sum]
        exact (part_le _ _).trans (small.take n))
      (fun z hz => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
        exact (part_le _ _).trans (small.elem y hy))
      (by rw [List.length_map]; omega)
    rwa [zero_add, zero_add, part_sum, List.length_map] at h
  have sumK : ∑ c, K c ≤ d * (9 + 8 * 2 ^ (-50 : ℤ)) := by
    rw [hKdef, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  have dr1 : (1 : ℝ) ≤ d := by exact_mod_cast d1
  have dr2 : (d : ℝ) ≤ 2 := by exact_mod_cast d2
  have ln : (0 : ℝ) ≤ (zs.length : ℝ) := Nat.cast_nonneg _
  have E : ∑ c, (zs.length : ℝ) * (121 / 100 * u ^ 2 * K c) ≤ d * u ^ 2 * (11 * zs.length) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h : 121 / 100 * u ^ 2 * ∑ c, K c ≤ d * u ^ 2 * 11 := by
      refine (mul_le_mul_of_nonneg_left sumK (by positivity)).trans ?_
      have : (121 / 100 : ℝ) * (9 + 8 * 2 ^ (-50 : ℤ)) ≤ 11 := by norm_num
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ d * u ^ 2 by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left h ln
    linarith
  refine ⟨?_, low_sum low, ?_⟩
  · refine le_trans ?_ hB
    have t : ∀ c, |x c - part c zs.sum - val2 (W c)|
        ≤ |x c - val2 (V c)| + (zs.length : ℝ) * (121 / 100 * u ^ 2 * K c) := by
      intro c
      have e : x c - part c zs.sum - val2 (W c)
          = (x c - val2 (V c)) - (val2 (W c) - (val2 (V c) - part c zs.sum)) := by ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add le_rfl (each c))
    refine (Finset.sum_le_sum fun c _ => t c).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add load E
  · have u0 : (0 : ℝ) ≤ u := u_nonneg
    have t : ∀ c, |(W c).1.val| ≤ (1 + 2 * u) * ((|(V c).1.val| + |(V c).2.val|) + |part c zs.sum|
        + (zs.length : ℝ) * (121 / 100 * u ^ 2 * K c)) := by
      intro c
      refine (hi_le (low c)).1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have e : (W c).1.val + (W c).2.val
          = (val2 (W c) - (val2 (V c) - part c zs.sum)) + val2 (V c) - part c zs.sum := by unfold val2; ring
      rw [e]
      have h1 := abs_sub ((val2 (W c) - (val2 (V c) - part c zs.sum)) + val2 (V c)) (part c zs.sum)
      have h2 := abs_add_le (val2 (W c) - (val2 (V c) - part c zs.sum)) (val2 (V c))
      have h3 : |val2 (V c)| ≤ |(V c).1.val| + |(V c).2.val| := abs_add_le _ _
      have h4 := each c
      linarith
    unfold absHi
    refine (Finset.sum_le_sum fun c _ => t c).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have p : ∑ c : Fin d, |part c zs.sum| ≤ 3 / 2 := by
      refine (parts_le d2 _).trans ?_
      have := small.take zs.length
      rw [List.take_length] at this
      linarith
    have l22 : (zs.length : ℝ) ≤ 2 ^ 22 := by exact_mod_cast len
    have E2 : d * u ^ 2 * (11 * zs.length) ≤ 1 / 2 ^ 70 := by
      have h : d * u ^ 2 * (11 * (zs.length : ℝ)) ≤ 2 * u ^ 2 * (11 * 2 ^ 22) :=
        mul_le_mul (mul_le_mul_of_nonneg_right dr2 (sq_nonneg _)) (mul_le_mul_of_nonneg_left l22 (by norm_num))
          (by positivity) (by positivity)
      refine h.trans ?_
      norm_num [u]
    have w16 : 8 * (d : ℝ) * (1 + 2 ^ (-50 : ℤ)) ≤ 161 / 10 := by
      have h : (1 : ℝ) + 2 ^ (-50 : ℤ) ≤ 161 / 160 := by norm_num
      have := mul_le_mul (mul_le_mul_of_nonneg_left dr2 (show (0 : ℝ) ≤ 8 by norm_num)) h (by positivity)
        (by norm_num)
      linarith
    have all : (∑ c, (|(V c).1.val| + |(V c).2.val|)) + (∑ c : Fin d, |part c zs.sum|)
        + (∑ c, (zs.length : ℝ) * (121 / 100 * u ^ 2 * K c)) ≤ 18 := by
      have tiny : (1 : ℝ) / 2 ^ 70 ≤ 1 / 10 := by norm_num
      exact (add_le_add (add_le_add (words.trans w16) p) ((E.trans E2).trans tiny)).trans (by norm_num)
    refine (mul_le_mul_of_nonneg_left all (by linarith)).trans ?_
    norm_num [u]

lemma place_diag {d : ℕ} (d1 : 1 ≤ d) (d2 : d ≤ 2) {zs : List ℂ} {V0 V1 W : DPair d} (S : Subs zs V1 W)
    (ne : zs ≠ []) (small : Small zs) (len : zs.length ≤ 2 ^ 22) (wf : ∀ c, (W c).1.IsFin) (s : Float64Val)
    (shift : ∀ c : Fin d, c.val = 0 → (V1 c).2.IsFin →
      s.IsFin ∧ val2 (V1 c) ≤ val2 (V0 c) - s.val ∧ |(V1 c).2.val| ≤ u * |(V1 c).1.val|)
    (rest : ∀ c : Fin d, c.val ≠ 0 → V1 c = V0 c) (x : Fin d → ℝ)
    (imag : ∀ c : Fin d, c.val ≠ 0 → V0 c = (float64Zero, float64Zero) ∧ x c = 0) (zim : ∀ z ∈ zs, z.im = 0)
    {L B : ℝ} (load : ∑ c, |x c - val2 (V0 c)| ≤ L) (hB : L + d * u ^ 2 * (11 * zs.length) ≤ B) :
    DiagPlace x zs.sum s W B := by
  have ne' : ∀ c : Fin d, zs.map (part c) ≠ [] := fun c => by simpa using ne
  have ends := fun c => Subs1.ends (wf c) (ne' c) (S.parts c)
  have low : ∀ c, |(W c).2.val| ≤ u * |(W c).1.val| := fun c => (ends c).2.2.2
  obtain ⟨c0, hc0⟩ : ∃ c0 : Fin d, c0.val = 0 := ⟨⟨0, d1⟩, rfl⟩
  obtain ⟨sf, le, vlow⟩ := shift c0 hc0 (ends c0).2.1
  refine ⟨val2 (V0 c0) - val2 (V1 c0), sf, by linarith, low_sum low, fun wb => ?_⟩
  have h := sub_diag (wf c0) (wb c0 hc0) (zs.map (part c0)) (V1 c0) (S.parts c0) vlow
    (fun n => by rw [← List.map_drop, part_sum]; exact (part_le _ _).trans (small.drop n))
    (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      exact (part_le _ _).trans (small.elem y hy))
    (by rw [List.length_map]; omega)
  rw [part_sum, List.length_map] at h
  have other : ∀ c : Fin d, c ≠ c0 →
      |x c - part c zs.sum - (if c.val = 0 then val2 (V0 c0) - val2 (V1 c0) else 0) - val2 (W c)| = 0 := by
    intro c hc
    have c1 : c.val ≠ 0 := fun h => hc (Fin.ext (h.trans hc0.symm))
    obtain ⟨v0, x0⟩ := imag c c1
    have pz : ∀ z ∈ zs.map (part c), z = 0 := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      simp [part, c1, zim y hy]
    have S' := S.parts c
    rw [rest c c1, v0] at S'
    have w0 := Subs1.zero pz S'
    have p0 : part c zs.sum = 0 := by
      rw [← part_sum]; exact List.sum_eq_zero pz
    simp [x0, p0, c1, w0, val2, val_float64Zero]
  rw [Finset.sum_eq_single c0 (fun c _ hc => other c hc) (by simp), if_pos hc0]
  have e : x c0 - part c0 zs.sum - (val2 (V0 c0) - val2 (V1 c0)) - val2 (W c0)
      = (x c0 - val2 (V0 c0)) + (val2 (V1 c0) - (val2 (W c0) + part c0 zs.sum)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ h) (le_trans (add_le_add le_rfl ?_) hB))
  · exact (Finset.single_le_sum (f := fun c => |x c - val2 (V0 c)|) (fun c _ => abs_nonneg _)
      (Finset.mem_univ c0)).trans load
  · have dr1 : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have ln : (0 : ℝ) ≤ (zs.length : ℝ) := Nat.cast_nonneg _
    have h1 : (zs.length : ℝ) * (73 / 10 * u ^ 2) ≤ u ^ 2 * (11 * zs.length) := by
      have := mul_nonneg ln (sq_nonneg u)
      linarith
    have h2 : u ^ 2 * (11 * (zs.length : ℝ)) ≤ d * u ^ 2 * (11 * zs.length) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) dr1) (by positivity)
    exact h1.trans h2

/-! ## The sums `r` and `q` -/

/-- A sum of numbers `>= 0` with `n` roundings to nearest (and any number of upward roundings) that stands for the exact
sum `S`, with `l` numbers lost below the range. -/
def Low (n l : ℕ) (S : ℝ) (v : Float64Val) : Prop :=
  NonNegOrInf v ∧ 0 ≤ S ∧ (v.IsFin → (1 - u) ^ n * S - l * etaMin ≤ v.val)

/-- The other side: at most `a` additions, each of which grows by at most the factor `1 + 2u`. -/
def Up (a : ℕ) (S : ℝ) (v : Float64Val) : Prop := v.IsFin → v.val ≤ (1 + 2 * u) ^ a * S

theorem Low.zero : Low 0 0 0 float64Zero :=
  ⟨nonNegOrInf_zero, le_rfl, fun _ => by simp [val_float64Zero]⟩

theorem Up.zero : Up 0 0 float64Zero := fun _ => by simp [val_float64Zero]

theorem Low.mono {n l n' l' : ℕ} {S : ℝ} {v : Float64Val} (h : Low n l S v) (hn : n ≤ n') (hl : l ≤ l') :
    Low n' l' S v := by
  refine ⟨h.1, h.2.1, fun f => le_trans (sub_le_sub ?_ ?_) (h.2.2 f)⟩
  · have u1 : u ≤ 1 := by unfold u; norm_num
    have u0 : (0 : ℝ) ≤ u := u_nonneg
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by linarith) (by linarith) hn) h.2.1
  · have e0 : (0 : ℝ) ≤ etaMin := by unfold etaMin; positivity
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) e0

theorem Up.mono {a a' : ℕ} {S : ℝ} {v : Float64Val} (h : Up a S v) (ha : a ≤ a') (S0 : 0 ≤ S) : Up a' S v := by
  intro f
  refine (h f).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ?_ ha) S0)
  have u0 : (0 : ℝ) ≤ u := u_nonneg
  linarith

theorem Low.add_rn (M : ArithModel) {n l n' l' : ℕ} {S T : ℝ} {x y : Float64Val} (hx : Low n l S x)
    (hy : Low n' l' T y) : Low (n + n' + 1) (l + l') (S + T) (M.add_rn x y) := by
  refine ⟨nonNegOrInf_add_rn M hx.1 hy.1, add_nonneg hx.2.1 hy.2.1, fun f => ?_⟩
  obtain ⟨xf, yf⟩ := add_rn_isFin_args M f
  rw [add_rn_val M f]
  have h := rn_add_ge M (isFloat64Unbounded_val xf) (isFloat64Unbounded_val yf) (add_nonneg (hx.1.2 xf) (hy.1.2 yf))
  refine le_trans ?_ h
  have u1 : u ≤ 1 := by unfold u; norm_num
  have u0 : (0 : ℝ) ≤ u := u_nonneg
  have q0 : (0 : ℝ) ≤ 1 - u := by linarith
  have q1 : (1 : ℝ) - u ≤ 1 := by linarith
  have e0 : (0 : ℝ) ≤ etaMin := by unfold etaMin; positivity
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q0 q1 (show n ≤ n + n' by omega)) hx.2.1
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q0 q1 (show n' ≤ n + n' by omega)) hy.2.1
  have c : (1 - u) ^ (n + n') * (S + T) - ((l + l' : ℕ) : ℝ) * etaMin ≤ x.val + y.val := by
    have h1 := hx.2.2 xf
    have h2 := hy.2.2 yf
    push_cast
    linarith
  have d := mul_le_mul_of_nonneg_left c q0
  have l0 : (0 : ℝ) ≤ ((l + l' : ℕ) : ℝ) * etaMin := mul_nonneg (Nat.cast_nonneg _) e0
  have g := mul_le_of_le_one_left l0 q1
  rw [pow_succ']
  linarith

theorem Low.add_ru (M : ArithModel) {n l n' l' : ℕ} {S T : ℝ} {x y : Float64Val} (hx : Low n l S x)
    (hy : Low n' l' T y) : Low (n + n') (l + l') (S + T) (M.add_ru x y) := by
  refine ⟨nonNegOrInf_add_ru M hx.1 hy.1, add_nonneg hx.2.1 hy.2.1, fun f => ?_⟩
  obtain ⟨xf, yf⟩ := add_ru_isFin_args M f
  refine le_trans ?_ (le_add_ru_val M f)
  have u1 : u ≤ 1 := by unfold u; norm_num
  have u0 : (0 : ℝ) ≤ u := u_nonneg
  have q0 : (0 : ℝ) ≤ 1 - u := by linarith
  have q1 : (1 : ℝ) - u ≤ 1 := by linarith
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q0 q1 (show n ≤ n + n' by omega)) hx.2.1
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one q0 q1 (show n' ≤ n + n' by omega)) hy.2.1
  have h1 := hx.2.2 xf
  have h2 := hy.2.2 yf
  push_cast
  linarith

theorem Up.add_rn (M : ArithModel) {a a' : ℕ} {S T : ℝ} {x y : Float64Val} (xn : NonNegOrInf x) (yn : NonNegOrInf y)
    (S0 : 0 ≤ S) (T0 : 0 ≤ T) (hx : Up a S x) (hy : Up a' T y) : Up (a + a' + 1) (S + T) (M.add_rn x y) := by
  intro f
  obtain ⟨xf, yf⟩ := add_rn_isFin_args M f
  rw [add_rn_val M f]
  have x0 := xn.2 xf
  have y0 := yn.2 yf
  have h := rn_add_le M (isFloat64Unbounded_val xf) (isFloat64Unbounded_val yf) (add_nonneg x0 y0)
  have u0 : (0 : ℝ) ≤ u := u_nonneg
  have q1 : (1 : ℝ) ≤ 1 + 2 * u := by linarith
  have h1 := (hx xf).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1 (show a ≤ a + a' by omega)) S0)
  have h2 := (hy yf).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1 (show a' ≤ a + a' by omega)) T0)
  have h3 : x.val + y.val ≤ (1 + 2 * u) ^ (a + a') * (S + T) := by rw [mul_add]; linarith
  have c1 : (1 : ℝ) + u ≤ 1 + 2 * u := by linarith
  have c2 : (0 : ℝ) ≤ 1 + 2 * u := by linarith
  refine h.trans (le_trans (mul_le_mul c1 h3 (add_nonneg x0 y0) c2) ?_)
  rw [pow_succ', mul_assoc]

/-- `r >= (1 - 2^-33) r*`: at most `2^20` roundings to nearest. -/
theorem Low.held {n : ℕ} {S : ℝ} {v : Float64Val} (h : Low n 0 S v) (few : n ≤ 2 ^ 20) (f : v.IsFin) :
    (1 - 2 ^ (-33 : ℤ)) * S ≤ v.val := by
  have a := h.2.2 f
  rw [Nat.cast_zero, zero_mul, sub_zero] at a
  refine le_trans (mul_le_mul_of_nonneg_right ?_ h.2.1) a
  refine le_trans ?_ (bernoulli_one_sub_u n)
  have nn : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast few
  have := mul_le_mul_of_nonneg_right nn (u_nonneg)
  have e : (2 : ℝ) ^ 20 * u = 2 ^ (-33 : ℤ) := by unfold u; norm_num
  linarith

theorem Up.three {a : ℕ} {S : ℝ} {v : Float64Val} (h : Up a S v) (few : a ≤ 2 ^ 52) (S0 : 0 ≤ S) (f : v.IsFin) :
    v.val ≤ 3 * S := by
  refine (h f).trans (mul_le_mul_of_nonneg_right ?_ S0)
  have u0 : (0 : ℝ) ≤ u := u_nonneg
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by
    have := Real.add_one_le_exp (2 * u)
    linarith
  refine (pow_le_pow_left₀ (by linarith) h1 a).trans ?_
  rw [← Real.exp_nat_mul]
  have h2 : (a : ℝ) * (2 * u) ≤ 1 := by
    have aa : (a : ℝ) ≤ 2 ^ 52 := by exact_mod_cast few
    refine (mul_le_mul_of_nonneg_right aa (by linarith)).trans ?_
    norm_num [u]
  refine (Real.exp_le_exp.2 h2).trans ?_
  have := Real.exp_one_lt_d9
  linarith

lemma le_fin {x y : Float64Val} (h : Float64Val.le x y) (y_fin : y.IsFin) (x0 : NonNegOrInf x) :
    x.IsFin ∧ x.val ≤ y.val := by
  obtain ⟨b, hb, rfl⟩ := exists_finite_of_isFin y_fin
  cases x with
  | finite a ha => exact ⟨trivial, h⟩
  | posInf => exact h.elim
  | negInf => exact absurd rfl x0.1
  | nan => exact h.elim

/-- The norm test of lines 847 and 968. -/
private lemma norm_test (M : ArithModel) {n l : ℕ} {S : ℝ} {q : Float64Val} (h : Low n l S q) (nn : n ≤ 2 ^ 20)
    (ll : l ≤ 2 ^ 20) (test : Float64Val.le (M.mul_rn q SUM_FACTOR) (lit M (4 ^ 90))) : S ≤ (4 : ℝ) ^ 90 := by
  have big : IsFloat64 ((4 : ℝ) ^ 90) := by
    have e : (4 : ℝ) ^ 90 = 2 ^ (180 : ℤ) := by norm_num
    rw [e]; exact isFloat64_zpow (by norm_num) (by norm_num)
  have lv : lit M (4 ^ 90) = .finite ((4 : ℝ) ^ 90) big := roundRNVal_eq_self M big
  have sf : SUM_FACTOR.IsFin ∧ SUM_FACTOR.val = 1 + (2 : ℝ) ^ (-30 : ℤ) := ⟨trivial, rfl⟩
  have pn : NonNegOrInf (M.mul_rn q SUM_FACTOR) :=
    nonNegOrInf_mul_rn M h.1 (nonNegOrInf_of_fin sf.1 (by rw [sf.2]; positivity))
  rw [lv] at test
  obtain ⟨pf, pv⟩ := le_fin test trivial pn
  have pv' : (M.mul_rn q SUM_FACTOR).val ≤ (4 : ℝ) ^ 90 := pv
  have qf := (mul_rn_isFin_args M pf).1
  have q0 := h.1.2 qf
  rw [mul_rn_val M pf, sf.2] at pv'
  have r := rn_ge M (show 0 ≤ q.val * (1 + (2 : ℝ) ^ (-30 : ℤ)) from mul_nonneg q0 (by positivity))
  have e0 : (0 : ℝ) ≤ etaMin := by unfold etaMin; positivity
  have e1 : etaMin ≤ 1 := by
    unfold etaMin
    exact le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-1074 : ℤ) ≤ 0 by norm_num))
      (le_of_eq (zpow_zero _))
  have low := h.2.2 qf
  have b := bernoulli_one_sub_u n
  have nr : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast nn
  have lr : (l : ℝ) ≤ 2 ^ 20 := by exact_mod_cast ll
  have nu : (n : ℝ) * u ≤ 2 ^ 20 * u := mul_le_mul_of_nonneg_right nr u_nonneg
  have S0 := h.2.1
  have h1 : (1 - 2 ^ 20 * u) * S ≤ (1 - u) ^ n * S := mul_le_mul_of_nonneg_right (by linarith) S0
  have h2 : (l : ℝ) * etaMin ≤ 2 ^ 20 := le_trans (mul_le_mul lr e1 e0 (by positivity)) (by norm_num)
  have h3 : (1 - 2 ^ 20 * u) * S - 2 ^ 20 ≤ q.val := by linarith
  have h4 : (1 - u) * (q.val * (1 + (2 : ℝ) ^ (-30 : ℤ))) - 1 ≤ (4 : ℝ) ^ 90 := by
    obtain ⟨η, hη⟩ : ∃ η : ℝ, η = etaMin / 2 := ⟨_, rfl⟩
    rw [← hη] at r
    have : η ≤ 1 := by rw [hη]; linarith
    linarith
  norm_num [u] at h3 h4 ⊢
  linarith

/-! ## `pivot_tiles`, lines 761-848 -/

/-- What one call of `eliminate` does with one own row of `nj` places: the last pairs, the new `r` of the row (in the
tile) or the new running sum `rl` (below), the squares `qd` (in the tile) or the new `q` (below), and the returned
`rho`. -/
structure Elim (d nj : ℕ) where
  W : Fin nj → DPair d
  r : Float64Val
  q : Float64Val
  rho : ℕ

/-- One chunk of the columns of `P`, as one own row sees it. -/
structure RowChunk (d : ℕ) where
  j0 : ℕ
  j1 : ℕ
  /-- Blocks of the chunk: the number of squares added into `q`. -/
  nb : ℕ
  /-- Places of the row in the columns of the chunk. -/
  nj : ℕ
  col : Fin nj → ℕ
  /-- The end of the block of columns of a place. -/
  eb : Fin nj → ℕ
  /-- The diagonal place, if the chunk holds it. -/
  diag : Option (Fin nj)
  /-- The row is a row of the tile (first pass). -/
  tile : Bool
  loaded : Fin nj → DPair d
  /-- Lines 809-814 at one place. -/
  sub : Fin nj → DPair d → Prog (DPair d)
  /-- Line 828 or line 838. -/
  elim : (Fin nj → DPair d) → Float64Val → Float64Val → Prog (Elim d nj)
  /-- The exact amount that the later rows of the same tile add into `r` of this row inside the call of `elim` (first
  pass: the column of the tile below the diagonal). 0 for a row below the tile. -/
  inT : ℝ
  /-- The column sums that rows further down add into `r` of this row, and the exact amount `colT` of them. -/
  cols : Float64Val → Prog Float64Val
  colT : ℝ

structure RowSums where
  r : Float64Val
  q : Float64Val
  rounds : ℕ

/-- The sum of the squares of the block norms of row `i` in the columns `[j0, j1)`, in units of `4^-90`. -/
noncomputable def chunkSq (F : ℕ → ℕ → ℂ) (i j0 j1 : ℕ) : ℝ := ∑ c ∈ Finset.Ico j0 j1, ((2 : ℝ) ^ 90 * ‖F i c‖) ^ 2

/-- What the callees of one chunk guarantee for row `i`. `sub`: `reconstruct_sub`. `rho`, `subtracted`, `finite`,
`sums`, `tileSq`, `restSq`: conclusions of `TileElimination.eliminate` (page). `sums`: the new `r` holds the old sum,
the `|W.hi|_1` of the row and `inT`; in the first pass `abs_sums` gets `rD` for the rows and for the columns
(`factor.py:266, 279-280, 293`), so a tile row also gets its column below the diagonal. `inRest`: a row below the tile
gets its row sum only. `columns`: the sums of the passes below the tile. `Low`: `abs_sums` and the squares give lower
bounds; `Up`: their upward roundings. -/
structure Callees (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (i : ℕ) {d : ℕ} (C : RowChunk d) : Prop where
  sub : 0 < C.j0 → ∀ j V W, W ∈ C.sub j V → ∀ c, Sub1 (part c (update_Z F F σ 0 C.j0 (i, C.col j))) (V c) (W c)
  rho : ∀ V r q o, o ∈ C.elim V r q → o.rho ≤ 2 ^ 20
  subtracted : ∀ V r q o, o ∈ C.elim V r q → ∀ j, ∃ cuts : List (ℕ × ℕ), Chain cuts C.j0 (C.eb j) ∧
    1 ≤ cuts.length ∧ cuts.length ≤ o.rho ∧
    Subs (cuts.map fun x => update_Z F F σ x.1 x.2 (i, C.col j)) (V j) (o.W j)
  finite : ∀ V r q o, o ∈ C.elim V r q → o.r.IsFin → (∀ j c, (o.W j c).1.IsFin) ∧ r.IsFin
  inRest : C.tile = false → C.inT = 0
  sums : ∀ V r q o, o ∈ C.elim V r q → ∀ n a S, Low n 0 S r → Up a S r →
    Low n 0 (S + ((∑ j, absHi (o.W j)) + C.inT)) o.r ∧ Up (a + 2 ^ 24) (S + ((∑ j, absHi (o.W j)) + C.inT)) o.r
  tileSq : C.tile = true → ∀ V r q o, o ∈ C.elim V r q → Low C.nb C.nb (chunkSq F i C.j0 C.j1) o.q
  restSq : C.tile = false → ∀ V r q o, o ∈ C.elim V r q → ∀ n l S, Low n l S q →
    Low (n + C.nb) (l + C.nb) (S + chunkSq F i C.j0 C.j1) o.q
  columns : ∀ r r', r' ∈ C.cols r → (r'.IsFin → r.IsFin) ∧ ∀ n a S, Low n 0 S r → Up a S r →
    Low n 0 (S + C.colT) r' ∧ Up (a + 2 ^ 31) (S + C.colT) r'
  ends : ∀ j, C.eb j ≤ C.j1

/-- The exact sum that the chunks of a row add into `r`. -/
def rowSum {d : ℕ} (res : List ((C : RowChunk d) × (Fin C.nj → DPair d))) : ℝ :=
  (res.map fun e => (∑ j, absHi (e.2 j)) + e.1.inT + e.1.colT).sum

/-- The norm of row `i` from the sum `q` and the test. -/
lemma row_norm (M : ArithModel) {d : ℕ} {F : ℕ → ℕ → ℂ} {i K : ℕ} {Cs : List (RowChunk d)} {q : Float64Val}
    {n0 l0 : ℕ} {Q : ℝ} (cover : Chain (Cs.map fun C => (C.j0, C.j1)) 0 K) (Q0 : 0 ≤ Q)
    (h : Low (n0 + (Cs.map fun C => C.nb + 1).sum) (l0 + (Cs.map fun C => C.nb).sum)
      (Q + (Cs.map fun C => chunkSq F i C.j0 C.j1).sum) q)
    (ncount : n0 + (Cs.map fun C => C.nb + 1).sum ≤ 2 ^ 20) (lcount : l0 + (Cs.map fun C => C.nb).sum ≤ 2 ^ 20)
    (test : Float64Val.le (M.mul_rn q SUM_FACTOR) (lit M (4 ^ 90))) :
    ∑ c ∈ Finset.range K, ‖F i c‖ ^ 2 ≤ 1 := by
  have all := norm_test M h ncount lcount test
  have s := chain_sum (fun c => ((2 : ℝ) ^ 90 * ‖F i c‖) ^ 2) cover
  rw [List.map_map] at s
  have e : (Cs.map fun C => chunkSq F i C.j0 C.j1).sum = (4 : ℝ) ^ 90 * ∑ c ∈ Finset.range K, ‖F i c‖ ^ 2 := by
    refine Eq.trans s ?_
    rw [Finset.range_eq_Ico, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [e] at all
  have h1 : (4 : ℝ) ^ 90 * ∑ c ∈ Finset.range K, ‖F i c‖ ^ 2 ≤ (4 : ℝ) ^ 90 * 1 := by
    rw [mul_one]; linarith
  exact le_of_mul_le_mul_left h1 (by positivity)

structure XOut (d : ℕ) where
  sums : RowSums
  res : List ((C : RowChunk d) × (Fin C.nj → DPair d))
  amax : Float64Val
  e : ℤ
  pending : Float64Val
  /-- `col_exp` of the parts (`Addend.set_units`, line 966). -/
  units : List (ℕ → ℤ)

/-! ## The three results are the hypotheses of `PackedFront.conclude.contract` -/

/-- `|z|_1` is the sum over the parts that the matrix has. -/
lemma abs1_parts {d : ℕ} (d1 : 1 ≤ d) (d2 : d ≤ 2) (z : ℂ) (re : d = 1 → z.im = 0) :
    abs1 z = ∑ c : Fin d, |part c z| := by
  have : d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl
  · simp [abs1, part, re rfl]
  · simp [abs1, part, Fin.sum_univ_two]

lemma scatter_in {p n : ℕ} {a : Fin p → Fin n} (inj : Function.Injective a) (X : Matrix (Fin p) (Fin p) ℂ)
    (i j : Fin p) : scatter a a X (a i) (a j) = X i j := by
  simp [scatter, sel, Matrix.mul_apply, Matrix.one_apply, inj.eq_iff, apply_ite (star : ℂ → ℂ)]

lemma scatter_out {p n : ℕ} (a : Fin p → Fin n) (X : Matrix (Fin p) (Fin p) ℂ) {i j : Fin n}
    (h : (∀ q, a q ≠ i) ∨ (∀ q, a q ≠ j)) : scatter a a X i j = 0 := by
  rcases h with h | h
  · have h' : ∀ q, i ≠ a q := fun q e => h q e.symm
    simp [scatter, sel, Matrix.mul_apply, Matrix.one_apply, h, h']
  · have h' : ∀ q, j ≠ a q := fun q e => h q e.symm
    simp [scatter, sel, Matrix.mul_apply, Matrix.one_apply, h, h']

end Packed

end elimination.factor
