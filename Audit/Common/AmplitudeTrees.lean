import Audit.Common.DegreeCount

/-!
# The 24 amplitude expressions and the table of their degrees

`bounds/cell_polynomials.md`, `counted_degrees`, "The count in x", conclusion 1, and "The powers". The expression trees
of `amplitude_expressions` (`bounds/cell_polynomials.py:40-60`) are built here as the program builds them: the rows of
`mode_components` (`bounds/traced_modes.py:399-480`) and the calculus of `bounds/cylinder_jets.py`. An exact 0 is
`none`. Then the counts are finite computations on these trees.

* `AmplitudeTrees.total_count`: the number `n_x + 2 p_q` of the tuple of `count_degree` is the larger one in a sum and
  adds in a product (from `DegreeCount.total_join`, `total_mul`), for every tree.
* `AmplitudeTrees.count_table`: it is at most 44 for the velocity, 45 for the curl and the gradient, 46 for the
  gradient of the curl.
* `AmplitudeTrees.power_table`: the power `p_t` of `t` is not negative if every jet of a scalar has order 2
  (`omega`: 1), and at least -1 if `psi` has only order 1.

One symbol `J f a b` stands for the sum of the jets `D^a d_x^b` of all scalars with the name `f`.
-/

open DegreeCount

namespace AmplitudeTrees

/-- The names of the scalars. -/
inductive Fld | psi | omega | swirl | ur | uth
  deriving DecidableEq

/-- The symbols: `x`, `q`, `r`, `1/r`, `q^(1/2)`, `q^(-1/2)`, `K`, `DK`, `D^2 K`, and the jets. -/
inductive Sym | x | q | r | ri | sq | isq | K | K1 | K2
  | J (f : Fld) (a b : ℕ)

/-- An expression, or the exact number 0. -/
abbrev Ex := Option (Expr Sym)

def sym (s : Sym) : Ex := some (.sym s)

def add : Ex → Ex → Ex
  | none, b => b
  | a, none => a
  | some a, some b => some (.add a b)

def mul : Ex → Ex → Ex
  | some a, some b => some (.mul a b)
  | _, _ => none

/-- A constant factor that is not 0. -/
noncomputable def scale (c : ℂ) (a : Ex) : Ex := a.map (.keep (LinearMap.mulLeft ℝ c))

def sum (l : List Ex) : Ex := l.foldl add none

/-! ## `mode_components` -/

/-- A table of jets: first index `D`, second `d_x`. -/
abbrev Tab := ℕ → ℕ → Ex

/-- The jet of a scalar, or 0 if the harmonic has no scalar of this name. -/
def jet (has : Fld → Bool) (f : Fld) : Tab := fun a b => if has f then sym (.J f a b) else none

/-- A factor `w X` with the integer weight `w`: the exact 0 if `w = 0`. -/
noncomputable def wt (w : ℤ) (s : Sym) : Ex := if w = 0 then none else scale w (sym s)

/-- `_twisted` (lines 399-412). -/
noncomputable def twisted (w : ℤ) (F : Tab) : Tab := fun p m =>
  let kap := wt w .K
  let dk := wt w .K1
  let ddk := wt w .K2
  let kap2 := mul kap kap
  match p with
  | 0 => F 0 m
  | 1 => add (F 1 m) (mul (scale Complex.I kap) (F 0 m))
  | 2 => add (add (F 2 m) (mul (scale (2 * Complex.I) kap) (F 1 m)))
      (mul (add (scale Complex.I dk) (scale (-1) kap2)) (F 0 m))
  | _ => add (add (add (F 3 m) (mul (scale (3 * Complex.I) kap) (F 2 m)))
      (mul (add (scale (3 * Complex.I) dk) (scale (-3) kap2)) (F 1 m)))
      (mul (add (add (scale Complex.I ddk) (scale (-3) (mul kap dk))) (scale (-Complex.I) (mul kap2 kap))) (F 0 m))

/-- `dq = [q, -2 x, -2, 0]` (line 447). -/
noncomputable def dq : ℕ → Ex
  | 0 => sym .q
  | 1 => scale (-2) (sym .x)
  | 2 => some (.const (-2))
  | _ => none

/-- `_times_q` (lines 427-438). -/
noncomputable def timesQ (F : Tab) : Tab := fun p m =>
  sum ((List.range (min m 2 + 1)).map fun k => scale (m.choose k) (mul (dq k) (F p (m - k))))

/-- The three components of `mode_components` (lines 456-479). -/
structure Comp where
  u : Tab
  ut : Tab
  w : Tab

/-- `j = 0`, lines 456-470. `n` is the phase weight of the harmonic. -/
noncomputable def compZero (has : Fld → Bool) (n : ℤ) : Comp :=
  let Psi := twisted n (jet has .psi)
  let Om := twisted n (jet has .omega)
  let Sw := twisted n (jet has .swirl)
  let qPsi := timesQ Psi
  { u := fun p m => scale (-1) (qPsi p (m + 1))
    ut := fun p m => scale (-1) (add (Psi (p + 1) m) (scale 2 (Psi p m)))
    w := fun p m =>
      let o : Ex := match p with
        | 0 => Om 0 m
        | 1 => add (Om 1 m) (Om 0 m)
        | _ => add (add (Om 2 m) (scale 2 (Om 1 m))) (Om 0 m)
      add (mul (sym .r) o) (Sw p m) }

/-- `j != 0`, lines 472-479. `coef` is `1j / (j m)`. -/
noncomputable def compOther (has : Fld → Bool) (n : ℤ) (coef : ℂ) : Comp :=
  let Ur := twisted n (jet has .ur)
  let Uth := twisted n (jet has .uth)
  let qUth := timesQ Uth
  { u := Ur
    ut := Uth
    w := fun p m => scale coef (add (add (Ur (p + 1) m) (scale 2 (Ur p m))) (scale (-1) (qUth p (m + 1)))) }

/-! ## `bounds/cylinder_jets.py` -/

/-- `RhoJets`: `rho^p F`, with the table of the jets of `F` up to the order `ord`. -/
structure Rho where
  p : ℤ
  ord : ℕ
  F : Tab

noncomputable def timesX (f : Rho) : Tab := fun a b =>
  add (mul (sym .x) (f.F a b)) (if b = 0 then none else scale b (f.F a (b - 1)))

noncomputable def timesQq (f : Rho) : Tab := fun a b =>
  add (add (mul (sym .q) (f.F a b))
    (if b = 0 then none else scale (-(2 * b)) (mul (sym .x) (f.F a (b - 1)))))
    (if b ≤ 1 then none else scale (-(b * (b - 1))) (f.F a (b - 2)))

/-- `times_r_power(n, r_n)`. -/
noncomputable def timesR (n : ℤ) (rn : Ex) (f : Rho) : Tab := fun a b =>
  mul rn (sum ((List.range (a + 1)).map fun c => scale (a.choose c * (n : ℂ) ^ (a - c)) (f.F c b)))

def r1 : Ex := sym .r
def r2 : Ex := mul (sym .r) (sym .r)
def rm1 : Ex := sym .ri
def rm2 : Ex := mul (sym .ri) (sym .ri)

/-- One step of the loop of `add`: `rho^p f = rho^(p-2) r^2 q f`. -/
noncomputable def lower (f : Rho) : Rho := ⟨f.p - 2, f.ord, timesR 2 r2 ⟨f.p, f.ord, timesQq f⟩⟩

noncomputable def lowerN : ℕ → Rho → Rho
  | 0, f => f
  | k + 1, f => lowerN k (lower f)

/-- `CylinderCalculus.add(f, g, c)`. -/
noncomputable def cadd (f g : Rho) (c : ℂ) : Rho :=
  let f' := lowerN (((f.p - g.p) / 2).toNat) f
  let g' := lowerN (((g.p - f.p) / 2).toNat) g
  ⟨f'.p, min f'.ord g'.ord, fun a b => add (f'.F a b) (scale c (g'.F a b))⟩

def shiftD (f : Rho) : Rho := ⟨f.p, f.ord - 1, fun a b => f.F (a + 1) b⟩
def shiftX (f : Rho) : Rho := ⟨f.p, f.ord - 1, fun a b => f.F a (b + 1)⟩
noncomputable def scaled (c : ℂ) (f : Rho) : Rho := ⟨f.p, f.ord, fun a b => scale c (f.F a b)⟩

/-- `d_rho`. -/
noncomputable def dRho (f : Rho) : Rho :=
  let sx := shiftX f
  let g := cadd (shiftD f) ⟨sx.p, sx.ord, timesX sx⟩ (-1)
  let g' : Rho := ⟨f.p + 1, g.ord, timesR (-2) rm2 g⟩
  if f.p = 0 then g' else cadd g' ⟨f.p - 1, f.ord, (scaled f.p f).F⟩ 1

/-- `d_z`. -/
noncomputable def dZ (f : Rho) : Rho :=
  let sd := shiftD f
  let sx := shiftX f
  let h := cadd ⟨sd.p, sd.ord, timesX sd⟩ ⟨sx.p, sx.ord, timesQq sx⟩ 1
  ⟨h.p, h.ord, timesR (-1) rm1 h⟩

/-- `gradient(v, i_mu)`. `mu = none`: `i_mu` is the exact 0. -/
noncomputable def gradient (v : Fin 3 → Rho) (mu : Option ℂ) : Fin 3 → Fin 3 → Rho :=
  let az : Fin 3 → Rho := match mu with
    | some i => ![cadd (scaled i (v 0)) (v 1) (-1), cadd (scaled i (v 1)) (v 0) 1, scaled i (v 2)]
    | none => ![scaled (-1) (v 1), v 0, ⟨(v 2).p, (v 2).ord, fun _ _ => none⟩]
  fun a => ![dRho (v a), ⟨(az a).p - 1, (az a).ord, (az a).F⟩, dZ (v a)]

/-- `rho_power[1] = r q^(1/2)`, `rho_power[-1] = r^-1 q^(-1/2)`. -/
def rhoPow (p : ℤ) : Ex := if 0 ≤ p then mul (sym .r) (sym .sq) else mul (sym .ri) (sym .isq)

/-- `value(f)`. -/
def value (f : Rho) : Ex := Nat.rec (f.F 0 0) (fun _ v => mul v (rhoPow f.p)) f.p.natAbs

/-- Lines 48-54: the velocity `v` from the components. -/
noncomputable def velocity (c : Comp) : Fin 3 → Rho :=
  let u : Rho := ⟨0, 2, c.u⟩
  let ut : Rho := ⟨0, 2, c.ut⟩
  let w : Rho := ⟨0, 2, c.w⟩
  let a := cadd u ⟨ut.p, ut.ord, timesX ut⟩ 1
  ![⟨1, a.ord, timesR (-1) rm1 a⟩, ⟨1, w.ord, timesR (-1) rm1 w⟩,
    cadd ⟨u.p, u.ord, timesX u⟩ ⟨ut.p, ut.ord, timesQq ut⟩ (-1)]

/-- Lines 55-60: the 24 amplitudes. -/
noncomputable def amplitudes (c : Comp) (mu : Option ℂ) : List Ex :=
  let v := velocity c
  let g := gradient v mu
  let curl : Fin 3 → Rho := ![cadd (g 2 1) (g 1 2) (-1), cadd (g 0 2) (g 2 0) (-1), cadd (g 1 0) (g 0 1) (-1)]
  let G := gradient curl mu
  let three : List (Fin 3) := [0, 1, 2]
  three.map (fun a => value (v a)) ++ three.map (fun a => value (curl a))
    ++ three.flatMap (fun a => three.map fun b => value (g a b))
    ++ three.flatMap (fun a => three.map fun b => value (G a b))

/-! ## `count_degree` on a tree -/

/-- The larger number in a sum, the sum in a product. -/
def total (l : Sym → ℤ) : Expr Sym → ℤ
  | .sym s => l s
  | .const _ => 0
  | .add a b => max (total l a) (total l b)
  | .mul a b => total l a + total l b
  | .keep _ a => total l a
  | .inv s => -l s

/-- The smaller number in a sum, the sum in a product. -/
def least (l : Sym → ℤ) : Expr Sym → ℤ
  | .sym s => l s
  | .const _ => 0
  | .add a b => min (least l a) (least l b)
  | .mul a b => least l a + least l b
  | .keep _ a => least l a
  | .inv s => -l s

/-- No reciprocal in the tree (`1/r` is a symbol of its own). -/
def noInv : Expr Sym → Bool
  | .sym _ => true
  | .const _ => true
  | .add a b => noInv a && noInv b
  | .mul a b => noInv a && noInv b
  | .keep _ a => noInv a
  | .inv _ => false

/-- **`n_x + 2 p_q` of the counted tuple** is `total` of the numbers of the symbols. -/
theorem total_count (leaf : Sym → Tup) (e : Expr Sym) (tested : Tested leaf e) :
    (count leaf e).nx + (count leaf e).k = total (fun s => (leaf s).nx + (leaf s).k) e := by
  induction e with
  | sym s => rfl
  | const c => rfl
  | add a b iha ihb =>
    simp only [count, total]
    rw [total_join, iha tested.1, ihb tested.2.1]
  | mul a b iha ihb =>
    simp only [count, total]
    rw [total_mul, iha tested.1, ihb tested.2]
  | keep L a ih => exact ih tested
  | inv s =>
    have h : (leaf s).nx = 0 := tested.2.2
    simp [count, total, tinv, h]

/-- **`p_t` of the counted tuple** is `least` of the powers of the symbols. -/
theorem pt_count (leaf : Sym → Tup) (e : Expr Sym) : (count leaf e).pt = least (fun s => (leaf s).pt) e := by
  induction e with
  | sym s => rfl
  | const c => rfl
  | add a b iha ihb => simp only [count, least, join, iha, ihb]
  | mul a b iha ihb => simp only [count, least, tmul, iha, ihb]
  | keep L a ih => exact ih
  | inv s => rfl

lemma total_mono {l l' : Sym → ℤ} (h : ∀ s, l s ≤ l' s) (e : Expr Sym) (n : noInv e = true) :
    total l e ≤ total l' e := by
  induction e with
  | sym s => exact h s
  | const c => exact le_rfl
  | add a b iha ihb =>
    simp only [noInv, Bool.and_eq_true] at n
    exact max_le_max (iha n.1) (ihb n.2)
  | mul a b iha ihb =>
    simp only [noInv, Bool.and_eq_true] at n
    exact add_le_add (iha n.1) (ihb n.2)
  | keep L a ih => exact ih n
  | inv s => simp [noInv] at n

lemma least_mono {l l' : Sym → ℤ} (h : ∀ s, l s ≤ l' s) (e : Expr Sym) (n : noInv e = true) :
    least l e ≤ least l' e := by
  induction e with
  | sym s => exact h s
  | const c => exact le_rfl
  | add a b iha ihb =>
    simp only [noInv, Bool.and_eq_true] at n
    exact min_le_min (iha n.1) (ihb n.2)
  | mul a b iha ihb =>
    simp only [noInv, Bool.and_eq_true] at n
    exact add_le_add (iha n.1) (ihb n.2)
  | keep L a ih => exact ih n
  | inv s => simp [noInv] at n

/-! ## The tables -/

/-- `n_x + 2 p_q` of the symbols: `x`, `q`, `q^(1/2)`, `q^(-1/2)`, and for a jet with `b` derivatives in `x` of a
scalar of degree at most 36 with `kx, kq <= 2` at most `42 - b` (`leaf_degrees`). -/
def symTotal : Sym → ℤ
  | .x => 1
  | .q => 2
  | .sq => 1
  | .isq => -1
  | .J _ _ b => max (42 - (b : ℤ)) 0
  | _ => 0

/-- Lower bounds of `p_t` of the symbols: `r = L0 t / (1-t)`, `1/r`, `K`, `DK`, `D^2 K` (`NODE_DEGREES`), and `e f`
for a jet of the scalar `f`. -/
def symPower (e : Fld → ℤ) : Sym → ℤ
  | .r => 1
  | .ri => -1
  | .K => 2
  | .K1 => 2
  | .K2 => 2
  | .J f _ _ => e f
  | _ => 0

/-- The bound of the page for the amplitude number `i`. -/
def bound (i : ℕ) : ℤ := if i < 3 then 44 else if i < 15 then 45 else 46

def okTotal (i : ℕ) : Ex → Bool
  | none => true
  | some e => noInv e && decide (total symTotal e ≤ bound i)

def okPower (e : Fld → ℤ) (low : ℤ) : Ex → Bool
  | none => true
  | some t => noInv t && decide (low ≤ least (symPower e) t)

def allOk (f : ℕ → Ex → Bool) (l : List Ex) : Bool := (List.range l.length).all fun i => f i (l.getD i none)

lemma allOk_spec {f : ℕ → Ex → Bool} {l : List Ex} (h : allOk f l = true) (i : ℕ) (hi : i < l.length) :
    f i (l.getD i none) = true :=
  List.all_eq_true.1 h i (List.mem_range.2 hi)

/-- All scalars of the harmonic `j = 0`, and of a harmonic `j != 0`. -/
def hasZero : Fld → Bool
  | .psi => true
  | .omega => true
  | .swirl => true
  | _ => false

def hasOther : Fld → Bool
  | .ur => true
  | .uth => true
  | _ => false

/-- The orders `e0 + v` of the scalars: 2, and 1 for `omega` (`counted_degrees`, "Assumes"). -/
def order2 : Fld → ℤ
  | .omega => 1
  | _ => 2

/-- With the term `psi = x h(t)` the order of `psi` is 1. -/
def orderTerm : Fld → ℤ
  | .omega => 1
  | .psi => 1
  | _ => 2

lemma tableZero (n : ℤ) (hn : n = 0 ∨ n = 1) :
    allOk okTotal (amplitudes (compZero hasZero n) none) = true ∧
    allOk (fun _ => okPower order2 0) (amplitudes (compZero hasZero n) none) = true ∧
    allOk (fun _ => okPower orderTerm (-1)) (amplitudes (compZero hasZero n) none) = true := by
  rcases hn with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

lemma tableOther (n : ℤ) (hn : n = 0 ∨ n = 1) (coef mu : ℂ) :
    allOk okTotal (amplitudes (compOther hasOther n coef) (some mu)) = true ∧
    allOk (fun _ => okPower order2 0) (amplitudes (compOther hasOther n coef) (some mu)) = true := by
  rcases hn with rfl | rfl <;> refine ⟨?_, ?_⟩ <;> rfl

lemma ok_total {i : ℕ} {o : Ex} (h : okTotal i o = true) {e : Expr Sym} (eq : o = some e) (leaf : Sym → Tup)
    (leaves : ∀ s, (leaf s).nx + (leaf s).k ≤ symTotal s) (tested : Tested leaf e) :
    (count leaf e).nx + (count leaf e).k ≤ bound i := by
  subst eq
  simp only [okTotal, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [total_count leaf e tested]
  exact (total_mono leaves e h.1).trans h.2

lemma ok_power {f : Fld → ℤ} {low : ℤ} {o : Ex} (h : okPower f low o = true) {e : Expr Sym} (eq : o = some e)
    (leaf : Sym → Tup) (leaves : ∀ s, symPower f s ≤ (leaf s).pt) : low ≤ (count leaf e).pt := by
  subst eq
  simp only [okPower, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [pt_count]
  exact h.2.trans (least_mono leaves e h.1)

/-- **The count in `x`**, for the harmonic `j = 0` and for `j != 0`. `n = 0`, `1`: the phase weight is 0 or not (the
trees differ only in this, up to the constants). `leaf`: any tuples of the symbols within the bounds of the page. -/
theorem count_table (n : ℤ) (hn : n = 0 ∨ n = 1) (coef mu : ℂ) (leaf : Sym → Tup)
    (leaves : ∀ s, (leaf s).nx + (leaf s).k ≤ symTotal s) (i : ℕ) (e : Expr Sym) (tested : Tested leaf e) :
    (i < (amplitudes (compZero hasZero n) none).length →
      (amplitudes (compZero hasZero n) none).getD i none = some e →
      (count leaf e).nx + (count leaf e).k ≤ bound i) ∧
    (i < (amplitudes (compOther hasOther n coef) (some mu)).length →
      (amplitudes (compOther hasOther n coef) (some mu)).getD i none = some e →
      (count leaf e).nx + (count leaf e).k ≤ bound i) :=
  ⟨fun hi eq => ok_total (allOk_spec (tableZero n hn).1 i hi) eq leaf leaves tested,
    fun hi eq => ok_total (allOk_spec (tableOther n hn coef mu).1 i hi) eq leaf leaves tested⟩

/-- **The power of `t` at the origin**: not negative if the jets have the orders 2 (`omega`: 1); at least -1 with the
term `psi = x h(t)` of order 1. -/
theorem power_table (n : ℤ) (hn : n = 0 ∨ n = 1) (coef mu : ℂ) (leaf : Sym → Tup) (i : ℕ) (e : Expr Sym) :
    (i < (amplitudes (compZero hasZero n) none).length →
      (amplitudes (compZero hasZero n) none).getD i none = some e →
      ((∀ s, symPower order2 s ≤ (leaf s).pt) → 0 ≤ (count leaf e).pt) ∧
      ((∀ s, symPower orderTerm s ≤ (leaf s).pt) → -1 ≤ (count leaf e).pt)) ∧
    (i < (amplitudes (compOther hasOther n coef) (some mu)).length →
      (amplitudes (compOther hasOther n coef) (some mu)).getD i none = some e →
      (∀ s, symPower order2 s ≤ (leaf s).pt) → 0 ≤ (count leaf e).pt) :=
  ⟨fun hi eq => ⟨ok_power (allOk_spec (tableZero n hn).2.1 i hi) eq leaf,
      ok_power (allOk_spec (tableZero n hn).2.2 i hi) eq leaf⟩,
    fun hi eq => ok_power (allOk_spec (tableOther n hn coef mu).2 i hi) eq leaf⟩

/-! ### The assumptions can hold together -/

/-- Tuples of the symbols: those of `NODE_DEGREES` and of the three extra symbols; a jet with `p_t` as given. -/
def sample (e : Fld → ℤ) : Sym → Tup
  | .x => ⟨0, 0, 0, 0, 1, 0⟩
  | .q => ⟨0, 0, 0, 0, 0, 2⟩
  | .r => ⟨0, 1, -1, 0, 0, 0⟩
  | .ri => ⟨0, -1, 1, 0, 0, 0⟩
  | .sq => ⟨0, 0, 0, 0, 0, 1⟩
  | .isq => ⟨0, 0, 0, 0, 0, -1⟩
  | .K => ⟨0, 2, 0, 1, 0, 0⟩
  | .K1 => ⟨0, 2, 2, 2, 0, 0⟩
  | .K2 => ⟨2, 2, 2, 3, 0, 0⟩
  | .J f _ _ => ⟨0, e f, 0, 0, 0, 0⟩

/-- The test of line 108 (the powers of `q` in a sum differ by whole numbers), on a tree without reciprocals. -/
def testedB (k : Sym → ℤ) : Expr Sym → Bool
  | .sym _ => true
  | .const _ => true
  | .add a b => testedB k a && testedB k b && decide ((least k a - least k b) % 2 = 0)
  | .mul a b => testedB k a && testedB k b
  | .keep _ a => testedB k a
  | .inv _ => false

lemma k_count (leaf : Sym → Tup) (e : Expr Sym) (n : noInv e = true) :
    (count leaf e).k = least (fun s => (leaf s).k) e := by
  induction e with
  | sym s => rfl
  | const c => rfl
  | add a b iha ihb =>
    simp only [noInv, Bool.and_eq_true] at n
    simp only [count, least, join, iha n.1, ihb n.2]
  | mul a b iha ihb =>
    simp only [noInv, Bool.and_eq_true] at n
    simp only [count, least, tmul, iha n.1, ihb n.2]
  | keep L a ih => exact ih n
  | inv s => simp [noInv] at n

lemma tested_of (leaf : Sym → Tup) (e : Expr Sym) (n : noInv e = true)
    (h : testedB (fun s => (leaf s).k) e = true) : Tested leaf e := by
  induction e with
  | sym s => trivial
  | const c => trivial
  | add a b iha ihb =>
    simp only [noInv, Bool.and_eq_true] at n
    simp only [testedB, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨iha n.1 h.1.1, ihb n.2 h.1.2, ?_⟩
    rw [k_count leaf a n.1, k_count leaf b n.2]
    exact Int.dvd_of_emod_eq_zero h.2
  | mul a b iha ihb =>
    simp only [noInv, Bool.and_eq_true] at n
    simp only [testedB, Bool.and_eq_true] at h
    exact ⟨iha n.1 h.1, ihb n.2 h.2⟩
  | keep L a ih => exact ih n h
  | inv s => simp [noInv] at n

def okTested : Ex → Bool
  | none => true
  | some t => noInv t && testedB (fun s => (sample order2 s).k) t

/-- The tuples `sample order2` are within the bounds, and every amplitude passes the test of line 108 with them: the
hypotheses of `count_table` and `power_table` hold together. -/
example : (∀ s, (sample order2 s).nx + (sample order2 s).k ≤ symTotal s) ∧
    (∀ s, symPower order2 s ≤ (sample order2 s).pt) ∧
    allOk (fun _ => okTested) (amplitudes (compZero hasZero 1) none) = true ∧
    allOk (fun _ => okTested) (amplitudes (compOther hasOther 1 1) (some 1)) = true := by
  refine ⟨fun s => ?_, fun s => ?_, by decide +kernel, by rfl⟩
  · cases s <;> simp [sample, symTotal]
  · cases s <;> simp [sample, symPower]

/-- There are 24 amplitudes. -/
lemma length_amplitudes (c : Comp) (mu : Option ℂ) : (amplitudes c mu).length = 24 := rfl

end AmplitudeTrees

#print axioms AmplitudeTrees.count_table
#print axioms AmplitudeTrees.power_table
