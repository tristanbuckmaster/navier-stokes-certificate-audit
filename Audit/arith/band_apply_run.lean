import Audit.arith.balls
import Batteries.Tactic.OpenPrivate

/-!
# `arith/balls.py`: `band_apply` as a whole, with `band_kernel`

Page: `balls.md`, `band_apply`. `balls.lean` has the three constants (`band_apply.contract`); here the call itself:
the test of the sizes (lines 772-773), the arrays in a memory, the launch of `band_kernel` with these constants
(line 782-789) and the balls read back (line 790). `band_apply_run.contract` composes `band_apply.contract` with
`band_kernel.contract` and concludes conclusions 1, 2 and 4 of the page: the enclosure, the normal words, and the floor
`2^-1000` of a finite radius.

Modelled: complex coefficients (real tables), both axes (`rows_fast`), arrays without gaps (the coefficients as line 270
of `Ball.from_data` or a kernel stores them), one block of memory in which no two arrays overlap. Not modelled: real
coefficients, the report of an error at the start of the kernel.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common
open arith.kernels.balls
open private band_thread_eq bandBall_congr from Audit.arith.kernels.balls

namespace arith.balls

variable {ntab d N K G : ℕ}

/-- The arguments of a call: the table (`hi`, `lo` as `t, k, i`), the first column of each node, the two constants of
the table, the coefficients (column `p` along the band, other index `j`), and the axis (`rows_fast` is `axis = 1`). -/
structure BandArgs (ntab d N K G : ℕ) where
  th : Fin ntab → Fin d → Fin N → Float64Val
  tl : Fin ntab → Fin d → Fin N → Float64Val
  first : Fin N → ℕ
  kappa : Float64Val
  eta : Float64Val
  coeffs : Fin G → Fin K → ComplexBall
  rows_fast : Bool

namespace BandArgs
variable (A : BandArgs ntab d N K G)

/-- The places of one table array. -/
def L (_ : BandArgs ntab d N K G) : ℕ := ntab * d * N
/-- The number of coefficients. -/
def Q (_ : BandArgs ntab d N K G) : ℕ := G * K
/-- The address of the first output array. -/
def base : ℕ := 2 * A.L + 5 * A.Q
/-- The stride along the band and along the other index. -/
def sk : ℕ := if A.rows_fast then 1 else K
def sj : ℕ := if A.rows_fast then G else 1

/-- The entry of a table array at place `n`; 0 outside. -/
def readTab (f : Fin ntab → Fin d → Fin N → Float64Val) (n : ℕ) : Float64Val :=
  if h : n / N / d < ntab ∧ 0 < d ∧ 0 < N then
    f ⟨n / N / d, h.1⟩ ⟨n / N % d, Nat.mod_lt _ h.2.1⟩ ⟨n % N, Nat.mod_lt _ h.2.2⟩
  else float64Zero

/-- A word of the coefficient at place `n`; 0 outside. -/
def readCoef (f : ComplexBall → Float64Val) (n : ℕ) : Float64Val :=
  let p := if A.rows_fast then n % G else n / K
  let j := if A.rows_fast then n / G else n % K
  if h : p < G ∧ j < K then f (A.coeffs ⟨p, h.1⟩ ⟨j, h.2⟩) else float64Zero

/-- The memory with the input arrays: high and low words of the table, then high words, low words and radii of the
coefficients. -/
def memory : Memory := fun a =>
  let n := a.toNat
  if a < 0 then float64Zero
  else if n < A.L then readTab A.th n
  else if n < 2 * A.L then readTab A.tl (n - A.L)
  else if n < 2 * A.L + 2 * A.Q then
    A.readCoef (fun c => if (n - 2 * A.L) % 2 = 0 then c.hi else c.ihi) ((n - 2 * A.L) / 2)
  else if n < 2 * A.L + 4 * A.Q then
    A.readCoef (fun c => if (n - (2 * A.L + 2 * A.Q)) % 2 = 0 then c.lo else c.ilo) ((n - (2 * A.L + 2 * A.Q)) / 2)
  else if n < 2 * A.L + 5 * A.Q then A.readCoef (fun c => c.rad) (n - (2 * A.L + 4 * A.Q))
  else float64Zero

/-- The arguments of the kernel, lines 782-789. -/
noncomputable def call (M : ArithModel) : BandCall where
  ntab := ntab
  klen := d
  cplx := true
  tab_h := 0
  tab_l := A.L
  first := fun i => if h : i < N then (A.first ⟨i, h⟩ : ℤ) else 0
  ncol := N
  n_cols := K
  rows_fast := A.rows_fast
  coeff := ⟨((2 * A.L : ℕ) : ℤ), some ((2 * A.L + 2 * A.Q : ℕ) : ℤ), some ((2 * A.L + 4 * A.Q : ℕ) : ℤ)⟩
  sk := A.sk
  sj := A.sj
  c_rel := (band_apply M d A.kappa A.eta).1
  c_rad := (band_apply M d A.kappa A.eta).2.1
  eta := (band_apply M d A.kappa A.eta).2.2
  out := ⟨(A.base : ℤ), ((A.base + 2 * (ntab * (N * K)) : ℕ) : ℤ), ((A.base + 4 * (ntab * (N * K)) : ℕ) : ℤ)⟩

/-- The place of `(t, i, j)` in the output. -/
noncomputable def outPlace (M : ArithModel) (t i j : ℕ) : ℤ := ((t * N * K + (A.call M).threadOf i j : ℕ) : ℤ)

end BandArgs

/-- `band_apply`, lines 767-790: the test of the sizes, the kernel with `(n_nodes * n_other + 127) / 128` blocks, the
balls of the output. -/
noncomputable def band_apply_run (M : ArithModel) (A : BandArgs ntab d N K G) :
    Prog (Fin ntab → Fin N → Fin K → ComplexBall) := do
  Prog.require ((∀ i, A.first i + d ≤ G) ∧ d < 4096 ∧ A.kappa.val < 2 ^ (-60 : ℤ))
  let after ← band_kernel M (A.call M) ((N * K + 127) / 128) A.memory
  pure fun t i j => load_cball after (A.call M).out.toRead (A.outPlace M t.val i.val j.val)

/-! ## The memory holds the arguments -/

namespace BandArgs
variable (A : BandArgs ntab d N K G)

lemma tab_index {t k i : ℕ} (ht : t < ntab) (hk : k < d) (hi : i < N) :
    (t * d + k) * N + i < ntab * d * N ∧ ((t * d + k) * N + i) / N / d = t ∧
    ((t * d + k) * N + i) / N % d = k ∧ ((t * d + k) * N + i) % N = i := by
  have h1 : t * d + k < ntab * d := place_lt hk ht
  have e1 : ((t * d + k) * N + i) / N = t * d + k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
  have e2 : ((t * d + k) * N + i) % N = i := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  refine ⟨place_lt hi h1, ?_, ?_, e2⟩
  · rw [e1, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  · rw [e1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

lemma readTab_at (f : Fin ntab → Fin d → Fin N → Float64Val) (t : Fin ntab) (k : Fin d) (i : Fin N) :
    readTab f ((t.val * d + k.val) * N + i.val) = f t k i := by
  obtain ⟨-, e1, e2, e3⟩ := tab_index (ntab := ntab) t.2 k.2 i.2
  have h : ((t.val * d + k.val) * N + i.val) / N / d < ntab ∧ 0 < d ∧ 0 < N :=
    ⟨by rw [e1]; exact t.2, by have := k.2; omega, by have := i.2; omega⟩
  unfold readTab
  rw [dif_pos h]
  congr 1
  · exact Fin.ext e1
  · exact Fin.ext e2
  · exact Fin.ext e3

lemma memory_th (M : ArithModel) (t : Fin ntab) (k : Fin d) (i : Fin N) :
    A.memory ((A.call M).tab_h + (A.call M).tablePlace t.val i.val k.val) = A.th t k i := by
  have h := (tab_index (ntab := ntab) t.2 k.2 i.2).1
  change A.memory (0 + (((t.val * d + k.val) * N + i.val : ℕ) : ℤ)) = _
  rw [zero_add]
  unfold memory
  simp only [Int.toNat_natCast]
  rw [if_neg (by omega), if_pos (show _ < A.L from h), readTab_at]

lemma memory_tl (M : ArithModel) (t : Fin ntab) (k : Fin d) (i : Fin N) :
    A.memory ((A.call M).tab_l + (A.call M).tablePlace t.val i.val k.val) = A.tl t k i := by
  have h : (t.val * d + k.val) * N + i.val < A.L := (tab_index (ntab := ntab) t.2 k.2 i.2).1
  change A.memory ((A.L : ℤ) + (((t.val * d + k.val) * N + i.val : ℕ) : ℤ)) = _
  rw [← Nat.cast_add]
  unfold memory
  simp only [Int.toNat_natCast]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show A.L + ((t.val * d + k.val) * N + i.val) - A.L = (t.val * d + k.val) * N + i.val by omega, readTab_at]

/-- The number of the coefficient `(p, j)`. -/
def idx (p j : ℕ) : ℕ := p * A.sk + j * A.sj

lemma idx_facts (p : Fin G) (j : Fin K) :
    A.idx p.val j.val < A.Q ∧ ∀ f, A.readCoef f (A.idx p.val j.val) = f (A.coeffs p j) := by
  unfold idx sk sj Q
  have e : ∀ f : ComplexBall → Float64Val, ∀ a b : ℕ, a = p.val → b = j.val →
      (if h : a < G ∧ b < K then f (A.coeffs ⟨a, h.1⟩ ⟨b, h.2⟩) else float64Zero) = f (A.coeffs p j) := by
    rintro f a b rfl rfl
    rw [dif_pos ⟨p.2, j.2⟩]
  unfold readCoef
  by_cases hr : A.rows_fast = true
  swap
  · simp only [if_neg hr, mul_one]
    refine ⟨place_lt j.2 p.2, fun f => e f _ _ ?_ ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := j.2; omega), Nat.div_eq_of_lt j.2, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  · simp only [if_pos hr, mul_one]
    refine ⟨?_, fun f => e f _ _ ?_ ?_⟩
    · rw [Nat.add_comm, Nat.mul_comm G K]; exact place_lt p.2 j.2
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2]
    · rw [Nat.add_mul_div_right _ _ (by have := p.2; omega), Nat.div_eq_of_lt p.2, Nat.zero_add]

/-- The kernel loads the coefficient `(p, j)` from its place. -/
lemma load_coeff (M : ArithModel) (p : Fin G) (j : Fin K) :
    load_cball A.memory (A.call M).coeff (A.idx p.val j.val) = A.coeffs p j := by
  obtain ⟨lt, rd⟩ := A.idx_facts p j
  set n := A.idx p.val j.val with hn
  have hi0 : A.memory (((2 * A.L : ℕ) : ℤ) + 2 * (n : ℤ)) = (A.coeffs p j).hi := by
    rw [show ((2 * A.L : ℕ) : ℤ) + 2 * (n : ℤ) = ((2 * A.L + 2 * n : ℕ) : ℤ) by push_cast; ring]
    unfold memory
    simp only [Int.toNat_natCast]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show (2 * A.L + 2 * n - 2 * A.L) / 2 = n by omega, rd, if_pos (by omega)]
  have hi1 : A.memory (((2 * A.L : ℕ) : ℤ) + (2 * (n : ℤ) + 1)) = (A.coeffs p j).ihi := by
    rw [show ((2 * A.L : ℕ) : ℤ) + (2 * (n : ℤ) + 1) = ((2 * A.L + 2 * n + 1 : ℕ) : ℤ) by push_cast; ring]
    unfold memory
    simp only [Int.toNat_natCast]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show (2 * A.L + 2 * n + 1 - 2 * A.L) / 2 = n by omega, rd, if_neg (by omega)]
  have lo0 : A.memory (((2 * A.L + 2 * A.Q : ℕ) : ℤ) + 2 * (n : ℤ)) = (A.coeffs p j).lo := by
    rw [show ((2 * A.L + 2 * A.Q : ℕ) : ℤ) + 2 * (n : ℤ) = ((2 * A.L + 2 * A.Q + 2 * n : ℕ) : ℤ) by push_cast; ring]
    unfold memory
    simp only [Int.toNat_natCast]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show (2 * A.L + 2 * A.Q + 2 * n - (2 * A.L + 2 * A.Q)) / 2 = n by omega, rd, if_pos (by omega)]
  have lo1 : A.memory (((2 * A.L + 2 * A.Q : ℕ) : ℤ) + (2 * (n : ℤ) + 1)) = (A.coeffs p j).ilo := by
    rw [show ((2 * A.L + 2 * A.Q : ℕ) : ℤ) + (2 * (n : ℤ) + 1) = ((2 * A.L + 2 * A.Q + 2 * n + 1 : ℕ) : ℤ) by
      push_cast; ring]
    unfold memory
    simp only [Int.toNat_natCast]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show (2 * A.L + 2 * A.Q + 2 * n + 1 - (2 * A.L + 2 * A.Q)) / 2 = n by omega, rd, if_neg (by omega)]
  have rd0 : A.memory (((2 * A.L + 4 * A.Q : ℕ) : ℤ) + (n : ℤ)) = (A.coeffs p j).rad := by
    rw [← Nat.cast_add]
    unfold memory
    simp only [Int.toNat_natCast]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), show 2 * A.L + 4 * A.Q + n - (2 * A.L + 4 * A.Q) = n by omega, rd]
  rw [load_cball_def]
  change ComplexBall.mk (A.memory (((2 * A.L : ℕ) : ℤ) + 2 * (n : ℤ)))
    (A.memory (((2 * A.L + 2 * A.Q : ℕ) : ℤ) + 2 * (n : ℤ)))
    (A.memory (((2 * A.L : ℕ) : ℤ) + (2 * (n : ℤ) + 1)))
    (A.memory (((2 * A.L + 2 * A.Q : ℕ) : ℤ) + (2 * (n : ℤ) + 1)))
    (A.memory (((2 * A.L + 4 * A.Q : ℕ) : ℤ) + (n : ℤ))) = _
  rw [hi0, hi1, lo0, lo1, rd0]

end BandArgs

/-! ## The floor of a radius -/

private lemma fold_nni {f : Float64Val → ℕ → Float64Val} :
    ∀ (l : List ℕ) (s : Float64Val), (∀ k ∈ l, ∀ s, NonNegOrInf s → NonNegOrInf (f s k)) → NonNegOrInf s →
      NonNegOrInf (l.foldl f s)
  | [], _, _, hs => hs
  | k :: l, s, h, hs => fold_nni l _ (fun x hx => h x (List.mem_cons_of_mem _ hx)) (h k List.mem_cons_self s hs)

/-- The radius of one ball of `band_kernel`, if finite, is at least `2^-1000` (conclusion 4 of `band_apply`). -/
lemma bandBall_floor (M : ArithModel) {n : ℕ} {th tl : ℕ → Float64Val} {c : ℕ → ComplexBall}
    {c_rel c_rad eta : Float64Val} (rads : ∀ k < n, NonNegOrInf (c k).rad) (h1 : NonNegOrInf c_rel)
    (h2 : NonNegOrInf c_rad) (h3 : NonNegOrInf eta) :
    (bandBall M n th tl c c_rel c_rad eta).rad.IsFin →
      (2 : ℝ) ^ (-1000 : ℤ) ≤ (bandBall M n th tl c c_rel c_rad eta).rad.val := by
  have zero : NonNegOrInf float64Zero := nonNegOrInf_of_fin trivial le_rfl
  have tiny : NonNegOrInf float64Pow2Neg1000 := nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)
  have mags : NonNegOrInf ((List.range n).foldl (fun s k => M.fma_ru (th k).abs (mag_C M (c k)) s) float64Zero) :=
    fold_nni _ _ (fun k _ s hs => nonNegOrInf_fma_ru M (nonNegOrInf_abs _) (mag_C.contract M (c k)).1 hs) zero
  have rs : NonNegOrInf ((List.range n).foldl (fun s k => M.fma_ru (th k).abs (c k).rad s) float64Zero) :=
    fold_nni _ _ (fun k hk s hs => nonNegOrInf_fma_ru M (nonNegOrInf_abs _) (rads k (List.mem_range.1 hk)) hs) zero
  have size : NonNegOrInf
      ((List.range n).foldl (fun s k => M.add_ru s (M.add_ru (mag_C M (c k)) (c k).rad)) float64Zero) :=
    fold_nni _ _ (fun k hk s hs => nonNegOrInf_add_ru M hs
      (nonNegOrInf_add_ru M (mag_C.contract M (c k)).1 (rads k (List.mem_range.1 hk)))) zero
  show (M.fma_ru _ c_rel (M.fma_ru _ c_rad (M.fma_ru _ eta float64Pow2Neg1000))).IsFin →
    _ ≤ (M.fma_ru _ c_rel (M.fma_ru _ c_rad (M.fma_ru _ eta float64Pow2Neg1000))).val
  intro fin
  have step : ∀ a b x : Float64Val, NonNegOrInf a → NonNegOrInf b → (M.fma_ru a b x).IsFin →
      x.IsFin ∧ x.val ≤ (M.fma_ru a b x).val := by
    intro a b x ha hb f
    have args := fma_ru_isFin_args M f
    refine ⟨args.2.2, ?_⟩
    have le := le_fma_ru_val M f
    have := mul_nonneg (ha.2 args.1) (hb.2 args.2.1)
    linarith
  obtain ⟨f2, l1⟩ := step _ _ _ mags h1 fin
  obtain ⟨f3, l2⟩ := step _ _ _ rs h2 f2
  obtain ⟨-, l3⟩ := step _ _ _ size h3 f3
  exact le_trans (show (2 : ℝ) ^ (-1000 : ℤ) ≤ float64Pow2Neg1000.val from le_rfl) (l3.trans (l2.trans l1))

/-! ## The call -/

/-- What `band_kernel` leaves at the places of the output: the balls `BandCall.ball` of the memory before. -/
lemma band_placed (M : ArithModel) (B : BandCall) {blocks : ℕ} {before after : Memory}
    (result : after ∈ band_kernel M B blocks before) (grid : B.ncol * B.n_cols ≤ 128 * blocks)
    (apart : B.out.Apart B.cplx B.outSize)
    (table_apart : ∀ t < B.ntab, ∀ i < B.ncol, ∀ k < B.klen,
      B.out.Avoids B.cplx B.outSize (B.tab_h + B.tablePlace t i k) ∧
      B.out.Avoids B.cplx B.outSize (B.tab_l + B.tablePlace t i k))
    (coeff_apart : ∀ i < B.ncol, ∀ k < B.klen, ∀ j < B.n_cols,
      ∀ a ∈ B.coeff.addresses B.cplx (B.coeffPlace i k j), B.out.Avoids B.cplx B.outSize a) :
    ∀ t < B.ntab, ∀ i < B.ncol, ∀ j < B.n_cols,
      ∀ w ∈ storeAs B.cplx B.out ((t * B.ncol * B.n_cols + B.threadOf i j : ℕ) : ℤ) (B.ball M before t i j),
        after w.1 = w.2 := by
  rw [band_kernel_def] at result
  have node : ∀ {q : ℕ}, q < B.ncol * B.n_cols →
      (q % B.ncol < B.ncol ∧ q / B.ncol < B.n_cols) ∧ (q / B.n_cols < B.ncol ∧ q % B.n_cols < B.n_cols) := by
    intro q hq
    have h1 : 0 < B.ncol := Nat.pos_of_ne_zero fun h => by simp [h] at hq
    have h2 : 0 < B.n_cols := Nat.pos_of_ne_zero fun h => by simp [h] at hq
    exact ⟨⟨Nat.mod_lt _ h1, Nat.div_lt_of_lt_mul hq⟩, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ h2⟩
  have ball_same : ∀ (m : Memory), (∀ a, B.out.Avoids B.cplx B.outSize a → m a = before a) →
      ∀ t < B.ntab, ∀ i < B.ncol, ∀ j < B.n_cols, B.ball M m t i j = B.ball M before t i j := by
    intro m hm t ht i hi j hj
    exact bandBall_congr M fun k hk => ⟨hm _ (table_apart t ht i hi k hk).1, hm _ (table_apart t ht i hi k hk).2,
      load_congr fun a ha => hm a (coeff_apart i hi k hk j hj a ha)⟩
  let items := fun t : Fin blocks × Fin 128 => bandItems M B (t.1.val * 128 + t.2.val)
  let place : Fin blocks × Fin 128 → Set ℤ := fun t => {p | t.1.val * 128 + t.2.val < B.ncol * B.n_cols ∧
    ∃ τ < B.ntab, p = ((τ * (B.ncol * B.n_cols) + (t.1.val * 128 + t.2.val) : ℕ) : ℤ)}
  have own : ∀ t m, ∀ y ∈ items t m, y.1 ∈ place t ∧ 0 ≤ y.1 ∧ y.1 < B.outSize := by
    intro t m y hy
    change y ∈ bandItems _ _ _ _ at hy
    unfold bandItems at hy
    split_ifs at hy with hq
    · simp at hy
    all_goals
      obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hy
      dsimp only
      rw [Nat.mul_assoc]
      exact ⟨⟨not_le.1 hq, τ, τ.2, rfl⟩, by positivity, Int.ofNat_lt.2 (place_lt (not_le.1 hq) τ.2)⟩
  have different : ∀ s t i, i ∈ place s → i ∈ place t → s = t := by
    intro s t i hs ht
    obtain ⟨h1, τ, -, h2⟩ := hs
    obtain ⟨h3, σ, -, h4⟩ := ht
    have := (unique_div h1 h3 (Int.ofNat_inj.1 (h2.symm.trans h4))).2
    have := unique_div s.2.2 t.2.2 this
    exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
  have once : ∀ t, ∀ y ∈ items t before, ∀ z ∈ items t before, y.1 = z.1 → y = z := by
    intro t y hy z hz h
    change y ∈ bandItems _ _ _ _ at hy
    change z ∈ bandItems _ _ _ _ at hz
    unfold bandItems at hy hz
    split_ifs at hy hz with hq
    · simp at hy
    all_goals
      obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hy
      obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hz
      dsimp only at h
      rw [Nat.mul_assoc, Nat.mul_assoc] at h
      obtain rfl := Fin.ext (unique_div (not_le.1 hq) (not_le.1 hq) (Int.ofNat_inj.1 h)).1
      rfl
  have reads : ∀ t m, (∀ a, (∀ s, s ≠ t → ∀ i ∈ place s, 0 ≤ i → i < B.outSize →
      a ∉ B.out.toRead.addresses B.cplx i) → m a = before a) → items t m = items t before := by
    intro t m hm
    change bandItems _ _ _ _ = bandItems _ _ _ _
    have hm' : ∀ a, B.out.Avoids B.cplx B.outSize a → m a = before a :=
      fun a ha => hm a fun s _ i _ h0 h1 => ha i h0 h1
    unfold bandItems
    split_ifs with hq
    · rfl
    all_goals
      obtain ⟨⟨n1, n2⟩, n3, n4⟩ := node (not_le.1 hq)
      refine List.map_congr_left fun τ _ => ?_
      rw [ball_same m hm' τ τ.2 _ (by assumption) _ (by assumption)]
  obtain ⟨r1, -⟩ := run_separate apart (items := items) (fun t m => band_thread_eq M B _ m) own different once reads
    result
  intro t ht i hi j hj w hw
  have q1 : B.threadOf i j < B.ncol * B.n_cols := by
    unfold BandCall.threadOf
    split_ifs
    · rw [Nat.mul_comm B.ncol]; exact place_lt hi hj
    · exact place_lt hj hi
  obtain ⟨s, hs⟩ := thread_number (lt_of_lt_of_le q1 grid)
  have q2 : (if B.rows_fast then B.ball M before t (B.threadOf i j % B.ncol) (B.threadOf i j / B.ncol)
      else B.ball M before t (B.threadOf i j / B.n_cols) (B.threadOf i j % B.n_cols)) = B.ball M before t i j := by
    unfold BandCall.threadOf
    split_ifs with hr
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hi, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hj, Nat.zero_add]
  have mem : (((t * B.ncol * B.n_cols + B.threadOf i j : ℕ) : ℤ), B.ball M before t i j) ∈
      bandItems M B (s.1.val * 128 + s.2.val) before := by
    rw [hs, bandItems, if_neg (by omega), ← q2]
    exact List.mem_map.2 ⟨⟨t, ht⟩, List.mem_finRange _, rfl⟩
  exact r1 s _ mem w hw

/-- The facts about the table and the coefficients that `band_apply` uses: the tests and the accuracy of
`BandTable.__init__` (page: `T` is the exact table), and coefficients that enclose `x`. -/
structure BandFits (M : ArithModel) (A : BandArgs ntab d N K G) (T : Fin ntab → Fin d → Fin N → ℝ) (η₀ e : ℝ)
    (x : Fin G → Fin K → ℂ) : Prop where
  kappa_fin : A.kappa.IsFin
  kappa0 : 0 ≤ A.kappa.val
  eta0 : NonNegOrInf A.eta
  accuracy : A.eta.IsFin → (1 + 2 * u) * η₀ + e ≤ M.rn (A.eta.val * (1 + (2 : ℝ) ^ (-50 : ℤ)))
  η₀_nonneg : 0 ≤ η₀
  e_nonneg : 0 ≤ e
  table : ∀ t k i, (A.th t k i).IsFin ∧ (A.tl t k i).IsFin ∧ |(A.tl t k i).val| ≤ 2 * u * |(A.th t k i).val| ∧
    |(A.tl t k i).val| ≤ u * |(A.th t k i).val| + e ∧
    |T t k i - (A.th t k i).val - (A.tl t k i).val| ≤ A.kappa.val * |(A.th t k i).val| + η₀
  coeffs : ∀ p j, EnclosesC (A.coeffs p j) (x p j)

/-- **`band_apply`** (page, conclusions 1, 2 and 4). For a returned array: the ball of table `t`, node `i` and other
index `j` encloses `∑ k, T t k i * x (first i + k) j`, a finite radius is at least `2^-1000`, and with a finite radius
the words are normal. -/
theorem band_apply_run.contract (M : ArithModel) (A : BandArgs ntab d N K G) {T : Fin ntab → Fin d → Fin N → ℝ}
    {η₀ e : ℝ} {x : Fin G → Fin K → ℂ} (fits : BandFits M A T η₀ e x) {out : Fin ntab → Fin N → Fin K → ComplexBall}
    (ran : out ∈ band_apply_run M A) (t : Fin ntab) (i : Fin N) (j : Fin K) :
    ∃ sizes : ∀ k : Fin d, A.first i + k.val < G,
      EnclosesC (out t i j) (∑ k : Fin d, (T t k i : ℂ) * x ⟨A.first i + k.val, sizes k⟩ j) ∧
      ((out t i j).rad.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ (out t i j).rad.val) ∧
      ((out t i j).rad.IsFin → Normal (out t i j).hi (out t i j).lo ∧ Normal (out t i j).ihi (out t i j).ilo) := by
  unfold band_apply_run at ran
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at ran
  obtain ⟨-, ⟨stop, d4, k60⟩, after, run, rfl⟩ := ran
  have sizes : ∀ i : Fin N, ∀ k : Fin d, A.first i + k.val < G := fun i k => by
    have := stop i; have := k.2; omega
  refine ⟨sizes i, ?_⟩
  set B := A.call M with hB
  have d_le : d ≤ 4095 := by omega
  obtain ⟨rel, rad, abso⟩ := band_apply.contract M d_le (η₀ := η₀) (e := e) fits.kappa_fin fits.kappa0 k60 fits.eta0
    fits.accuracy
  have grid : B.ncol * B.n_cols ≤ 128 * ((N * K + 127) / 128) := by
    change N * K ≤ _
    omega
  have size : B.outSize = ((ntab * (N * K) : ℕ) : ℤ) := rfl
  have apart : B.out.Apart B.cplx B.outSize := by
    rw [size]
    change OutArray.Apart true ⟨_, _, _⟩ _
    simp only [OutArray.Apart, ApartRange, if_true]
    push_cast
    omega
  have low : ∀ a : ℤ, a < (A.base : ℤ) → B.out.Avoids B.cplx B.outSize a := by
    intro a ha q q0 q1 h
    rw [size] at q1
    change a ∈ BallArray.addresses true ⟨(A.base : ℤ), some ((A.base + 2 * (ntab * (N * K)) : ℕ) : ℤ),
      some ((A.base + 4 * (ntab * (N * K)) : ℕ) : ℤ)⟩ q at h
    simp only [BallArray.addresses, if_true, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left'] at h
    push_cast at h q1
    omega
  have tabplace : ∀ τ < ntab, ∀ a < N, ∀ k < d, (τ * d + k) * N + a < A.L := fun τ hτ a ha k hk =>
    (BandArgs.tab_index (ntab := ntab) hτ hk ha).1
  have table_apart : ∀ τ < B.ntab, ∀ a < B.ncol, ∀ k < B.klen,
      B.out.Avoids B.cplx B.outSize (B.tab_h + B.tablePlace τ a k) ∧
      B.out.Avoids B.cplx B.outSize (B.tab_l + B.tablePlace τ a k) := by
    intro τ hτ a ha k hk
    have h := tabplace τ hτ a ha k hk
    constructor
    · apply low
      change (0 : ℤ) + (((τ * d + k) * N + a : ℕ) : ℤ) < (A.base : ℤ)
      rw [zero_add, Int.ofNat_lt]
      unfold BandArgs.base; omega
    · apply low
      change (A.L : ℤ) + (((τ * d + k) * N + a : ℕ) : ℤ) < (A.base : ℤ)
      rw [← Nat.cast_add, Int.ofNat_lt]
      unfold BandArgs.base; omega
  have place : ∀ a : Fin N, ∀ k : Fin d, ∀ b : Fin K,
      B.coeffPlace a.val k.val b.val = (A.idx (A.first a + k.val) b.val : ℤ) := by
    intro a k b
    change ((if h : a.val < N then (A.first ⟨a.val, h⟩ : ℤ) else 0) + (k.val : ℤ)) * (A.sk : ℤ) +
      (b.val : ℤ) * (A.sj : ℤ) = _
    rw [dif_pos a.2]
    unfold BandArgs.idx
    push_cast
    rfl
  have coeff_apart : ∀ a < B.ncol, ∀ k < B.klen, ∀ b < B.n_cols,
      ∀ z ∈ B.coeff.addresses B.cplx (B.coeffPlace a k b), B.out.Avoids B.cplx B.outSize z := by
    intro a ha k hk b hb z hz
    apply low
    rw [place ⟨a, ha⟩ ⟨k, hk⟩ ⟨b, hb⟩] at hz
    have lt := (A.idx_facts ⟨_, sizes ⟨a, ha⟩ ⟨k, hk⟩⟩ ⟨b, hb⟩).1
    change z ∈ BallArray.addresses true ⟨((2 * A.L : ℕ) : ℤ), some ((2 * A.L + 2 * A.Q : ℕ) : ℤ),
      some ((2 * A.L + 4 * A.Q : ℕ) : ℤ)⟩ _ at hz
    simp only [BallArray.addresses, if_true, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left'] at hz
    unfold BandArgs.base
    push_cast at hz ⊢
    dsimp only at lt
    omega
  -- the exact table and coefficients in the numbering of the kernel
  classical
  let T' : ℕ → ℕ → ℕ → ℝ := fun τ a k =>
    if h : τ < ntab ∧ k < d ∧ a < N then T ⟨τ, h.1⟩ ⟨k, h.2.1⟩ ⟨a, h.2.2⟩ else 0
  let x' : ℤ → ℕ → ℂ := fun p b => if h : p.toNat < G ∧ b < K then x ⟨p.toNat, h.1⟩ ⟨b, h.2⟩ else 0
  have coeff_eq : ∀ a : Fin N, ∀ k : Fin d, ∀ b : Fin K,
      load_cball A.memory B.coeff (B.coeffPlace a.val k.val b.val) = A.coeffs ⟨_, sizes a k⟩ b ∧
      x' (B.first a.val + k.val) b.val = x ⟨_, sizes a k⟩ b := by
    intro a k b
    constructor
    · rw [place]; exact A.load_coeff M ⟨_, sizes a k⟩ b
    · have e1 : (B.first a.val + (k.val : ℤ)).toNat = A.first a + k.val := by
        change ((if h : a.val < N then (A.first ⟨a.val, h⟩ : ℤ) else 0) + (k.val : ℤ)).toNat = _
        rw [dif_pos a.2]; simp only [Fin.eta]; omega
      have h : (B.first a.val + (k.val : ℤ)).toNat < G ∧ b.val < K := ⟨e1 ▸ sizes a k, b.2⟩
      simp only [x', dif_pos h]
      congr 1
      exact Fin.ext e1
  have kern := band_kernel.contract M B run (T := T') (x := x') (κ := A.kappa.val) (η₀ := η₀) (e := e) d_le grid
    ⟨fits.kappa0, k60.le⟩ fits.η₀_nonneg fits.e_nonneg
    (fun τ hτ a ha k hk => by
      have h1 := A.memory_th M ⟨τ, hτ⟩ ⟨k, hk⟩ ⟨a, ha⟩
      have h2 := A.memory_tl M ⟨τ, hτ⟩ ⟨k, hk⟩ ⟨a, ha⟩
      dsimp only
      rw [show A.memory (B.tab_h + B.tablePlace τ a k) = _ from h1,
        show A.memory (B.tab_l + B.tablePlace τ a k) = _ from h2]
      have e : T' τ a k = T ⟨τ, hτ⟩ ⟨k, hk⟩ ⟨a, ha⟩ := dif_pos ⟨hτ, hk, ha⟩
      rw [e]
      exact fits.table _ _ _)
    (fun a ha k hk b hb => by
      obtain ⟨c1, c2⟩ := coeff_eq ⟨a, ha⟩ ⟨k, hk⟩ ⟨b, hb⟩
      change Stored true A.memory B.coeff _ _
      unfold Stored
      rw [if_pos rfl, c1, c2]
      exact fits.coeffs _ _)
    ⟨rel.1, fun _ => rel.2.2⟩ ⟨rad.1, fun _ => rad.2.2⟩ ⟨abso.1, fun h => (abso.2.1 h).2⟩ apart table_apart coeff_apart
  have stored := kern.1 t.val t.2 i.val i.2 j.val j.2
  have written := band_placed M B run grid apart table_apart coeff_apart t.val t.2 i.val i.2 j.val j.2
  -- the ball that is read is the ball of the kernel
  have value : load_cball after B.out.toRead (A.outPlace M t.val i.val j.val) = B.ball M A.memory t.val i.val j.val := by
    change load_cball after B.out.toRead ((t.val * B.ncol * B.n_cols + B.threadOf i.val j.val : ℕ) : ℤ) = _
    change ∀ w ∈ store_ball_C B.out _ _, after w.1 = w.2 at written
    rw [(store_ball_C.contract _ _ _).1] at written
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at written
    rw [load_cball_def]
    simp only [OutArray.toRead, readOr0, Option.elim_some, written]
  dsimp only
  rw [value]
  have sum : (∑ k ∈ Finset.range B.klen, (T' t.val i.val k : ℂ) * x' (B.first i.val + k) j.val) =
      ∑ k : Fin d, (T t k i : ℂ) * x ⟨A.first i + k.val, sizes i k⟩ j := by
    change (∑ k ∈ Finset.range d, _) = _
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(coeff_eq i k j).2, show T' t.val i.val k.val = T t k i from dif_pos ⟨t.2, k.2, i.2⟩]
  have enc : EnclosesC (B.ball M A.memory t.val i.val j.val)
        (∑ k ∈ Finset.range B.klen, (T' t.val i.val k : ℂ) * x' (B.first i.val + k) j.val) ∧
      ((B.ball M A.memory t.val i.val j.val).rad.IsFin →
        Normal (B.ball M A.memory t.val i.val j.val).hi (B.ball M A.memory t.val i.val j.val).lo ∧
        Normal (B.ball M A.memory t.val i.val j.val).ihi (B.ball M A.memory t.val i.val j.val).ilo) := by
    have e : load_as_complex B.cplx after B.out.toRead ((t.val * B.ncol * B.n_cols + B.threadOf i.val j.val : ℕ) : ℤ) =
        B.ball M A.memory t.val i.val j.val := by
      rw [load_as_complex_def]; exact value
    have h1 := stored.1
    change EnclosesC (load_cball after B.out.toRead _) _ at h1
    have h2 := stored.2
    rw [e] at h2
    change load_cball after B.out.toRead ((t.val * B.ncol * B.n_cols + B.threadOf i.val j.val : ℕ) : ℤ) = _ at value
    rw [value] at h1
    exact ⟨h1, h2⟩
  refine ⟨sum ▸ enc.1, ?_, enc.2⟩
  refine bandBall_floor M (fun k hk => ?_) rel.1 rad.1 abso.1
  have h := (coeff_eq i ⟨k, hk⟩ j).1
  change NonNegOrInf (load_as_complex true A.memory B.coeff (B.coeffPlace i.val k j.val)).rad
  rw [load_as_complex_def, if_pos rfl, h]
  exact (fits.coeffs _ _).1

/-- A result exists if the tests of lines 772-773 pass. -/
theorem band_apply_run.exists_result (M : ArithModel) (A : BandArgs ntab d N K G)
    (tests : (∀ i, A.first i + d ≤ G) ∧ d < 4096 ∧ A.kappa.val < 2 ^ (-60 : ℤ)) : ∃ out, out ∈ band_apply_run M A := by
  obtain ⟨after, h⟩ := exists_band_kernel M (A.call M) ((N * K + 127) / 128) A.memory
  refine ⟨fun t i j => load_cball after (A.call M).out.toRead (A.outPlace M t.val i.val j.val), ?_⟩
  unfold band_apply_run
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure]
  exact ⟨(), tests, after, h, rfl⟩

/-- The hypotheses of `band_apply_run.contract` can hold together with a run: all numbers 0, one node, `d = 1`. -/
example (M : ArithModel) : ∃ (A : BandArgs 1 1 1 1 1) (out : Fin 1 → Fin 1 → Fin 1 → ComplexBall),
    BandFits M A (fun _ _ _ => 0) 0 0 (fun _ _ => 0) ∧ out ∈ band_apply_run M A := by
  let z : ComplexBall := ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩
  let A : BandArgs 1 1 1 1 1 := ⟨fun _ _ _ => float64Zero, fun _ _ _ => float64Zero, fun _ => 0, float64Zero,
    float64Zero, fun _ _ => z, false⟩
  have zv : float64Zero.val = 0 := rfl
  have zfin : float64Zero.IsFin := trivial
  obtain ⟨out, h⟩ := band_apply_run.exists_result M A
    ⟨fun _ => le_rfl, by norm_num, show float64Zero.val < _ by rw [zv]; positivity⟩
  refine ⟨A, out, ⟨zfin, le_rfl, nonNegOrInf_of_fin zfin le_rfl, fun _ => ?_, le_rfl, le_rfl, fun _ _ _ => ?_,
    fun _ _ => ?_⟩, h⟩
  · change (1 + 2 * u) * 0 + 0 ≤ M.rn (float64Zero.val * _)
    simp [zv, rn_zero]
  · simp [A, zv, zfin]
  · have n : arith.kernels.balls.Normal float64Zero float64Zero :=
      ⟨fun _ => ⟨zfin, by simp [zv]⟩, fun _ => zfin⟩
    refine arith.kernels.balls.enclosesC_of_parts (a := z) (z := 0) (δ := 0) (e₁ := 0) (e₂ := 0) zfin n n
      (fun _ => ?_) (fun _ => ?_) le_rfl le_rfl ?_
    · simp [z, zv]
    · simp [z, zv]
    · simp [z, zv]

end arith.balls

#print axioms arith.balls.band_apply_run.contract
#print axioms arith.balls.band_apply_run.exists_result
