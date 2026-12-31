import Audit.bounds.second_model_suprema
import Audit.Common.Assumptions
import Audit.Common.CheckedProduct

/-!
# `bounds/second_model_suprema.py`, `_sub_cell_suprema` (lines 249-725): definition

Page: `second_model_suprema.md`, section `_sub_cell_suprema`. The model is for **one sub-cell** `[ta,tb] × [ha,hb]`
of one mesh cell. The steps of rounded arithmetic are in the order of the program.

Outside the definition (named here):
- the loops and shapes over sub-cells, chunks and angle batches (a maximum over batches is a maximum over all angles);
- `_Cell.__init__` (the sub-cell is an argument) and the card moves;
- `leastT`, `leastX`: the least half widths over all sub-cells (line 412), arguments;
- the proposals `n_t`, `n_x` and the set `S` of sampled labels (lines 376-406, 439-448): arguments, any values;
- the means over the nodes (lines 554-558): any numbers;
- the degrees (output (V)) are arguments.

The other arrays, `ok` (`Ok`) and the branch without labels (`noLabel`) are in `SubCellRest.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

/-! ## Library operations -/

/-- The modulus of a complex number (`abs`). A finite result has finite parts, is `≥ 0` and, if the modulus is 0 or
a normal number, has a relative error of at most `900 u` (page: L1 gives `5 u`). -/
def cmod (z : ComplexF) : Prog Float64Val := Prog.any fun r =>
  r.IsFin → z.IsFin ∧ 0 ≤ r.val ∧
    ((‖z.val‖ = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ ‖z.val‖) → |r.val - ‖z.val‖| ≤ 900 * u * ‖z.val‖)

/-- A function of the card or of `math` with the exact value `y` and relative error `e`. `ok` says what a finite
result tells about the arguments. -/
def libf (ok : Prop) (e y : ℝ) : Prog Float64Val := Prog.any fun r =>
  r.IsFin → ok ∧ ((y = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |y|) → |r.val - y| ≤ e * |y|)

/-- `x ** p` on the card. `x ** 0 = 1` for every `x`. A finite result says that `x` is finite only for an exponent
`≥ 0`: `inf ** -1` is 0. -/
def powc (x p : Float64Val) : Prog Float64Val := Prog.any fun r =>
  (p.IsFin → p.val = 0 → r = float64One) ∧
  (p.IsFin → p.val ≠ 0 → r.IsFin → (0 ≤ p.val → x.IsFin) ∧
    ((x.val ^ p.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |x.val ^ p.val|) →
      |r.val - x.val ^ p.val| ≤ 5 * u * |x.val ^ p.val|))

/-- `exp` on the card. It differs from `libf` in one point: `exp (-inf)` is 0, a finite number. -/
def expc (y : Float64Val) : Prog Float64Val := Prog.any fun r =>
  r.IsFin → (y.IsFin ∨ y = .negInf) ∧ (y = .negInf → r.val = 0) ∧ (y.IsFin →
    ((Real.exp y.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |Real.exp y.val|) →
      |r.val - Real.exp y.val| ≤ 3 * u * |Real.exp y.val|))

/-- `amin` over an axis: one of the entries, not above any other; "not a number" is handed on. -/
def tmin {n : ℕ} (x : Fin n → Float64Val) : Prog Float64Val :=
  Prog.any fun r => (∃ i, r = x i) ∧ (r = .nan ∨ ∀ i, r.le (x i))

/-- `(v ** 2).sum().sqrt()`, lines 308-310. -/
noncomputable def rss (M : ArithModel) {n : ℕ} (x : Fin n → Float64Val) : Prog Float64Val := do
  let s ← Assume.torch.sum M fun i => M.mul_rn (x i) (x i)
  pure (M.sqrt_rn s)

/-- One entry of a product of cuBLAS (line 366) of one line `x` of a real factor, stored as complex, with a line `y`
of a complex factor. Assumed of it: `CheckedC true` (`Common/CheckedProduct.lean`; `Assumptions.md`, section 5, row
"Matrix products"; for the certified run it is tested number by number (`CUDA.md`, section (d))), and nothing more. Each part has `2 n` real products; those
with the imaginary part 0 of `x` are 0. -/
def CEntry {n : ℕ} (x : Fin n → Float64Val) (y : Fin n → ComplexF) (z : ComplexF) : Prop :=
  CheckedC true (fun k => (x k, float64Zero)) y z

/-- A complex number times a real one (part by part). -/
noncomputable def cscale (M : ArithModel) (z : ComplexF) (f : Float64Val) : ComplexF :=
  (M.mul_rn z.1 f, M.mul_rn z.2 f)

/-- A tensor divided by a number: the inverse, then the product (L5). -/
noncomputable def tdivN (M : ArithModel) (x s : Float64Val) : Float64Val := M.mul_rn x (M.div_rn float64One s)

/-! ## Arguments -/

/-- The four parts `W`, `omega`, `gradW`, `gradomega` of the 24 components. -/
def partSize : Fin 4 → ℕ := ![3, 3, 9, 9]
def partStart : Fin 4 → ℕ := ![0, 3, 6, 15]
def comp (p : Fin 4) (i : Fin (partSize p)) : Fin 24 :=
  ⟨partStart p + i.val, by
    have h := i.isLt
    fin_cases p <;> simp [partSize, partStart] at h ⊢ <;> omega⟩

def partOf (c : Fin 24) : Fin 4 := if c.val < 3 then 0 else if c.val < 6 then 1 else if c.val < 15 then 2 else 3

/-- `SCALING` of the component, entry `k` (`o1`, `o2`, `o3`). -/
def scaling (c : Fin 24) (k : Fin 3) : ℤ :=
  ![![-1, -1, 0], ![0, -2, 1], ![0, -2, 1], ![1, -3, 2]] (partOf c) k

/-- What one call reads for one sub-cell. `nh` labels, coefficient arrays with `nct × ncx` entries. -/
structure Data (nh nct ncx : ℕ) where
  t0 : Float64Val
  t1 : Float64Val
  x0 : Float64Val
  x1 : Float64Val
  L0 : Float64Val
  rc : Float64Val
  ta : Float64Val
  tb : Float64Val
  ha : Float64Val
  hb : Float64Val
  a : Float64Val
  leastT : Float64Val
  leastX : Float64Val
  beta : Fin nh → ℤ × ℤ
  coef : Fin nh → Fin 24 → Fin nct → Fin ncx → ComplexF
  ex : Fin nh → Fin 24 → Fin 4 → Float64Val
  e : Fin nh → Fin 24 → Float64Val

/-- The proposals. -/
structure Proposals (nh : ℕ) where
  nt : ℕ
  nx : ℕ
  S : Finset (Fin nh)

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-- `ROUND_UP = 1 + 1e-12`. -/
noncomputable def ru1 : Float64Val := roundUp M

/-- `weight`, line 295. -/
noncomputable def weight (h : Fin nh) : Float64Val :=
  if D.beta h = (0, 0) then float64One else float64Two

/-- `c_frame`, line 273. -/
noncomputable def cFrame : Float64Val :=
  M.mul_rn (M.sqrt_rn (M.add_rn (lit M (1 / 2)) (M.mul_rn D.a D.a))) (ru1 M)

/-- `L0 * tb * sqrt(.25 + a²) * ROUND_UP` (lines 277 and 719). -/
noncomputable def frameSpeed : Float64Val :=
  M.mul_rn (M.mul_rn (M.mul_rn D.L0 D.tb) (M.sqrt_rn (M.add_rn (lit M (1 / 4)) (M.mul_rn D.a D.a)))) (ru1 M)

/-! ## Coefficients, exponents (lines 286-294, 339-342) -/

/-- The moduli, `is_zero`, the exponents and `absC`. -/
structure Coefs (nh nct ncx : ℕ) where
  absC : Fin nh → Fin 24 → Fin nct → Fin ncx → Float64Val
  eTop : Fin nh → Fin 24 → Float64Val
  expo : Fin nh → Fin 24 → Fin 4 → Float64Val

def IsZero (x : Float64Val) : Prop := x.IsFin ∧ x.val = 0

open Classical in
noncomputable def coefs : Prog (Coefs nh nct ncx) := do
  let md ← Prog.each fun h : Fin nh => Prog.each fun c : Fin 24 => Prog.each fun a : Fin nct =>
    Prog.each fun b : Fin ncx => cmod (D.coef h c a b)
  let zsum ← Prog.each fun h : Fin nh => Prog.each fun c : Fin 24 =>
    Assume.torch.sum M fun k : Fin (nct * ncx) => md h c (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let eTop := fun h c => M.add_rn (D.e h c) float64Zero
  pure
    { absC := fun h c a b => M.mul_rn (md h c a b) (M.add_rn float64One (lit M (1 / 10 ^ 13)))
      eTop := eTop
      expo := fun h c k =>
        if IsZero (zsum h c) ∧ IsZero (eTop h c) then lit M (![1, 3, 0, 0] k) else D.ex h c k }

/-! ## Prefactors (lines 174-178, 316-333) -/

open Classical in
/-- `power_bound(U, I, e)`. -/
noncomputable def power_bound (U I e : Float64Val) : Prog Float64Val :=
  if Float64Val.le float64Zero e then powc U e else powc I e.neg

/-- `prefactor_bounds`: the factor in `t` of one label and component. -/
noncomputable def ftBound (reg : RadialRow) (L0 : Float64Val) (expo : Fin 4 → Float64Val) (c : Fin 24)
    (unscaled : Bool) : Prog Float64Val := do
  let pt := if unscaled then expo 0 else M.add_rn (expo 0) (lit M (scaling c 0))
  let ps := if unscaled then expo 1 else M.add_rn (expo 1) (lit M (scaling c 1))
  let f1 ← power_bound reg.t_up reg.t_inv pt
  let f2 ← power_bound reg.s_up reg.s_inv ps
  let f3 ← powc reg.d_inv (expo 2)
  let ft := M.mul_rn (M.mul_rn f1 f2) f3
  let l ← powc L0 (lit M (scaling c 2))
  pure (if unscaled then ft else M.mul_rn ft l)

/-- `prefactor_bounds`: the factor in `θ`. -/
noncomputable def fqBound (ang : AngularRow) (expo : Fin 4 → Float64Val) : Prog Float64Val :=
  power_bound ang.q_up ang.q_inv (M.mul_rn (lit M 2) (expo 3))

/-! ## Majorants and what a degree misses (lines 339-358) -/

/-- The four tables of `t_bounds` and `theta_bounds`. -/
structure Tables where
  et : Fin 7 → RadialRow
  st : RadialRow
  ex : Fin 7 → AngularRow
  sx : AngularRow

noncomputable def tables : Prog Tables := do
  let t ← t_bounds M D.ta D.tb D.t0 D.t1 D.L0 D.rc
  let x ← theta_bounds M D.ha D.hb D.x0 D.x1
  pure { et := t.1, st := t.2, ex := x.1, sx := x.2 }

open Classical in
/-- `widen`, line 351. `N = max(nct, ncx)`. -/
noncomputable def widenMaj : Float64Val :=
  let hx := M.div_rn (M.sub_rn D.x1 D.x0) (lit M 2)
  let ht := M.div_rn (M.sub_rn D.t1 D.t0) (lit M 2)
  let least := if Float64Val.lt ht hx then ht else hx
  let other := M.add_rn float64One
    (M.div_rn (M.mul_rn (lit M (8 * (max nct ncx : ℕ) ^ 2)) (lit M (3 / 10 ^ 13))) least)
  let first := M.add_rn float64One (lit M (1 / 10 ^ 5))
  if Float64Val.lt first other then other else first

/-- The majorants of one label and component: `maj_t`, `fq_seg`, `maj_x`, `ft_seg`. -/
structure Maj where
  t : Fin 7 → Float64Val
  fqSeg : Float64Val
  x : Fin 7 → Float64Val
  ftSeg : Float64Val

/-- `ellipse_majorants(unscaled)`, lines 344-352. -/
noncomputable def majorants (T : Tables) (C : Coefs nh nct ncx) (h : Fin nh) (c : Fin 24) (unscaled : Bool) :
    Prog Maj := do
  let rowT0 ← Prog.each fun a : Fin nct => Assume.torch.sum M fun b => C.absC h c a b
  let rowX0 ← Prog.each fun b : Fin ncx => Assume.torch.sum M fun a => C.absC h c a b
  let rowT := fun a : Fin nct => if a.val + 1 = nct then M.add_rn (rowT0 a) (C.eTop h c) else rowT0 a
  let rowX := fun b : Fin ncx => if b.val + 1 = ncx then M.add_rn (rowX0 b) (C.eTop h c) else rowX0 b
  let ftEll ← Prog.each fun j => ftBound M (T.et j) D.L0 (C.expo h c) c unscaled
  let ftSeg ← ftBound M T.st D.L0 (C.expo h c) c unscaled
  let fqSeg ← fqBound M T.sx (C.expo h c)
  let fqEll ← Prog.each fun j => fqBound M (T.ex j) (C.expo h c)
  let powT ← Prog.each fun j => Prog.each fun a : Fin nct => powc (T.et j).ellR (lit M a.val)
  let powX ← Prog.each fun j => Prog.each fun b : Fin ncx => powc (T.ex j).ellR (lit M b.val)
  -- lines 349, 350 are products of cuBLAS
  let sT ← Prog.each fun j => (Prog.any fun z => CheckedSigned rowT (powT j) z : Prog Float64Val)
  let sX ← Prog.each fun j => (Prog.any fun z => CheckedSigned rowX (powX j) z : Prog Float64Val)
  pure
    { t := fun j => M.mul_rn (M.mul_rn (ftEll j) (sT j)) (widenMaj M D)
      fqSeg := fqSeg
      x := fun j => M.mul_rn (M.mul_rn (fqEll j) (sX j)) (widenMaj M D)
      ftSeg := ftSeg }

/-- `geo(n)`, lines 312-314, for one ellipse. -/
noncomputable def geo (n : ℕ) (j : Fin 7) : Prog Float64Val := do
  let p ← powc (lit M (ellipses j)) (lit M (-(n : ℝ)))
  pure (M.div_rn p (M.sub_rn (lit M (ellipses j)) float64One))

/-- `(2 * maj * geo(n)).amin(ρ)`, with `g j = geo n j`. `cheb_tail(maj, n)` (lines 356-358) is this times
`ROUND_UP`. -/
noncomputable def minTail (maj g : Fin 7 → Float64Val) : Prog Float64Val :=
  tmin fun j => M.mul_rn (M.mul_rn (lit M 2) (maj j)) (g j)

/-! ## Amplitudes (lines 360-374) -/

/-- The product `einsum('pa,kcab,rb->kcpr')` for one label and component, as two products (L2), in either order. The
third way, the two real factors first, is not covered: L2 gives left to right for the certified run. -/
def twoProducts {m n : ℕ} (P : Fin m → Fin nct → Float64Val) (Q : Fin n → Fin ncx → Float64Val)
    (C : Fin nct → Fin ncx → ComplexF) : Prog (Fin m → Fin n → ComplexF) :=
  Prog.any fun R =>
    (∃ W : Fin m → Fin ncx → ComplexF, (∀ p b, CEntry (P p) (fun a => C a b) (W p b)) ∧
      ∀ p r, CEntry (Q r) (fun b => W p b) (R p r)) ∨
    (∃ W : Fin nct → Fin n → ComplexF, (∀ a r, CEntry (Q r) (C a) (W a r)) ∧
      ∀ p r, CEntry (P p) (fun a => W a r) (R p r))

/-- What `amplitudes` returns for one label and component. -/
structure Amp (m n : ℕ) where
  amp : Fin m → Fin n → ComplexF
  ft : Fin m → Float64Val
  fq : Fin n → Float64Val

noncomputable def amplitudes (C : Coefs nh nct ncx) (h : Fin nh) (c : Fin 24) {m n : ℕ} (tn : Fin m → Float64Val)
    (hn : Fin n → Float64Val) : Prog (Amp m n) := do
  let mt := M.div_rn (M.add_rn D.t0 D.t1) (lit M 2)
  let ht := M.div_rn (M.sub_rn D.t1 D.t0) (lit M 2)
  let mx := M.div_rn (M.add_rn D.x0 D.x1) (lit M 2)
  let hx := M.div_rn (M.sub_rn D.x1 D.x0) (lit M 2)
  let cosh ← Prog.each fun r => libf (hn r).IsFin (5 * u) (Real.cos (hn r).val)
  let xi := fun p => tdivN M (M.sub_rn (tn p) mt) ht
  let eta := fun r => tdivN M (M.sub_rn (cosh r) mx) hx
  let R ← twoProducts (fun p => chebyshev_values M (xi p) nct) (fun r => chebyshev_values M (eta r) ncx) (D.coef h c)
  let pt := M.add_rn (C.expo h c 0) (lit M (scaling c 0))
  let ps := M.add_rn (C.expo h c 1) (lit M (scaling c 1))
  let pd := C.expo h c 2
  let pq := C.expo h c 3
  let lc ← powc D.L0 (lit M (scaling c 2))
  let ft ← Prog.each fun p => do
    let t := tn p
    let s := M.sub_rn float64One t
    let d := M.add_rn (M.mul_rn (M.mul_rn (M.mul_rn D.L0 D.L0) t) t) (M.mul_rn (M.mul_rn (M.mul_rn D.rc D.rc) s) s)
    let lt ← libf t.IsFin (3 * u) (Real.log t.val)
    let ls ← libf s.IsFin (3 * u) (Real.log s.val)
    let ld ← libf d.IsFin (3 * u) (Real.log d.val)
    let y := M.sub_rn (M.add_rn (M.mul_rn pt lt) (M.mul_rn ps ls)) (M.mul_rn pd ld)
    let ex ← expc y
    pure (M.mul_rn ex lc)
  let fq ← Prog.each fun r => do
    let s ← libf (hn r).IsFin (5 * u) (Real.sin (hn r).val)
    let l ← libf s.IsFin (3 * u) (Real.log s.val)
    let y := M.mul_rn (M.mul_rn (lit M 2) pq) l
    expc y
  pure { amp := fun p r => cscale M (cscale M (R p r) (ft p)) (fq r), ft := ft, fq := fq }

/-! ## Nodes and factors (lines 410-423, 434-436) -/

/-- `m_t = ceil(8 n) + 1`. -/
def nodeCount (n : ℕ) : ℕ := 8 * n + 1

open Classical in
noncomputable def max1 (v : Float64Val) : Float64Val := if Float64Val.lt float64One v then v else float64One

/-- `kappa`, line 414. -/
noncomputable def kappa (nt nx : ℕ) : Float64Val :=
  M.mul_rn (lit M (2 / 10 ^ 15))
    (M.add_rn (M.mul_rn (lit M (((2 * nt) ^ 2 : ℕ) : ℝ)) (max1 (M.div_rn float64One D.leastT)))
      (M.mul_rn (lit M (((2 * nx) ^ 2 : ℕ) : ℝ)) (max1 (M.div_rn (lit M 2) D.leastX))))

/-- `math.cos(math.pi * n / (2 m))`. -/
noncomputable def mathCos (n m : ℕ) : Prog Float64Val :=
  let th := M.div_rn (M.mul_rn (lit M Real.pi) (lit M n)) (lit M (((2 * m : ℕ)) : ℝ))
  libf th.IsFin (4 * u) (Real.cos th.val)

noncomputable def ezT (nt nx : ℕ) : Prog Float64Val := do
  let cv ← mathCos M nt (nodeCount nt)
  pure (M.div_rn (M.mul_rn (ru1 M) (M.add_rn float64One (M.mul_rn (lit M 4) (kappa M D nt nx)))) cv)

noncomputable def ezX (nx : ℕ) : Prog Float64Val := do
  let cv ← mathCos M nx (nodeCount nx)
  pure (M.div_rn (ru1 M) cv)

/-- `ehlich_zeller(at_nodes, rnd, err1, err2)`, lines 421-423. -/
noncomputable def ez (zt zx v rnd e1 e2 : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn (M.mul_rn zt (M.add_rn (M.add_rn (M.mul_rn zx (M.add_rn (M.add_rn v rnd) e2)) e2) e1)) e1)
    (ru1 M)

/-- The nodes in `t` (line 434). `(ta+tb)/2` and `(tb-ta)/2` are NumPy's. -/
noncomputable def tNodes {m : ℕ} (cz : Fin m → Float64Val) : Fin m → Float64Val := fun p =>
  M.add_rn (M.div_rn (M.add_rn D.ta D.tb) (lit M 2)) (M.mul_rn (M.div_rn (M.sub_rn D.tb D.ta) (lit M 2)) (cz p))

/-- The nodes in `θ` (lines 435-436). -/
noncomputable def hNodes {n : ℕ} (cz : Fin n → Float64Val) : Prog (Fin n → Float64Val) :=
  Prog.each fun r => Assume.torch.maximum
    (M.add_rn (M.div_rn (M.add_rn D.ha D.hb) (lit M 2)) (M.mul_rn (M.div_rn (M.sub_rn D.hb D.ha) (lit M 2)) (cz r)))
    (lit M (1 / 10 ^ 300))

/-! ## One label: values at the nodes and output (II) (lines 408-409, 419-433, 533-538, 621-622) -/

/-- What the program keeps for one label. `restT`, `restX` are `rest_tq`, `rest_xq`. `md` are the moduli of the
amplitudes, `gT`, `gX` the numbers `geo`, `mT`, `mX` the minima of `cheb_tail`. -/
structure Label (m n : ℕ) where
  maj : Fin 24 → Maj
  evalErr : Fin 24 → Float64Val
  amp : Fin 24 → Amp m n
  gT : Fin 7 → Float64Val
  gX : Fin 7 → Float64Val
  mT : Fin 24 → Float64Val
  mX : Fin 24 → Float64Val
  restT : Fin 24 → Float64Val
  restX : Fin 24 → Float64Val
  md : Fin 24 → Fin (m * n) → Float64Val
  nodeH : Fin 4 → Float64Val
  rndH : Fin 4 → Float64Val
  fTq : Fin 4 → Float64Val
  fXq : Fin 4 → Float64Val
  boundH : Fin 4 → Float64Val

/-- `grow[a, b]`, lines 430-432. -/
noncomputable def grow (a b : ℕ) : Float64Val :=
  let hx := M.div_rn (M.sub_rn D.x1 D.x0) (lit M 2)
  let ht := M.div_rn (M.sub_rn D.t1 D.t0) (lit M 2)
  M.add_rn (M.add_rn (lit M (1 / 10 ^ 12))
      (M.mul_rn (M.add_rn (M.div_rn (M.mul_rn (lit M (4 / 10 ^ 16)) D.t1) ht) (lit M (1 / 10 ^ 15)))
        (lit M ((a ^ 2 : ℕ) : ℝ))))
    (M.mul_rn (M.add_rn (M.div_rn (lit M (4 / 10 ^ 16)) hx) (lit M (1 / 10 ^ 15))) (lit M ((b ^ 2 : ℕ) : ℝ)))

/-- `eval_err`, line 433. -/
noncomputable def evalErr (C : Coefs nh nct ncx) (h : Fin nh) (c : Fin 24) : Prog Float64Val := do
  let s1 ← Assume.torch.sum M fun k : Fin (nct * ncx) =>
    let ab := finProdFinEquiv.symm k
    M.mul_rn (C.absC h c ab.1 ab.2) (grow M D ab.1.val ab.2.val)
  let s2 ← Assume.torch.sum M fun k : Fin (nct * ncx) =>
    C.absC h c (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  pure (M.add_rn (M.add_rn (M.mul_rn s1 (lit M 4)) (M.mul_rn s2 (lit M (1 / 10 ^ 12)))) (C.eTop h c))

/-- One label. `zt`, `zx` are `ez_t`, `ez_x`; `tn`, `hn` the nodes. -/
noncomputable def label (P : Proposals nh) (T : Tables) (C : Coefs nh nct ncx) (zt zx : Float64Val) {m n : ℕ}
    (tn : Fin m → Float64Val) (hn : Fin n → Float64Val) (h : Fin nh) : Prog (Label m n) := do
  let maj ← Prog.each fun c => majorants M D T C h c false
  let ee ← Prog.each fun c => evalErr M D C h c
  let amp ← Prog.each fun c => amplitudes M D C h c tn hn
  let gT ← Prog.each fun j => geo M P.nt j
  let gX ← Prog.each fun j => geo M P.nx j
  let mT ← Prog.each fun c => minTail M (maj c).t gT
  let mX ← Prog.each fun c => minTail M (maj c).x gX
  let restT := fun c => M.mul_rn (M.mul_rn (mT c) (ru1 M)) (maj c).fqSeg
  let restX := fun c => M.mul_rn (M.mul_rn (mX c) (ru1 M)) (maj c).ftSeg
  let mftv ← Prog.each fun c => Assume.torch.max (amp c).ft
  let mfqv ← Prog.each fun c => Assume.torch.max (amp c).fq
  let rndN := fun c => M.mul_rn (M.mul_rn (ee c) (mftv c)) (mfqv c)
  let md ← Prog.each fun c : Fin 24 => Prog.each fun k : Fin (m * n) =>
    cmod ((amp c).amp (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  let nodeR ← Prog.each fun p : Fin 4 => Prog.each fun k : Fin (m * n) => rss M fun i => md (comp p i) k
  let nodeH ← Prog.each fun p : Fin 4 => Assume.torch.max (nodeR p)
  let rndH ← Prog.each fun p : Fin 4 => rss M fun i => rndN (comp p i)
  let fTq ← Prog.each fun p : Fin 4 => rss M fun i => restT (comp p i)
  let fXq ← Prog.each fun p : Fin 4 => rss M fun i => restX (comp p i)
  pure
    { maj := maj, evalErr := ee, amp := amp, gT := gT, gX := gX, mT := mT, mX := mX, restT := restT,
      restX := restX, md := md, nodeH := nodeH, rndH := rndH, fTq := fTq, fXq := fXq,
      boundH := fun p => ez M zt zx (nodeH p) (rndH p) (fTq p) (fXq p) }

end bounds.second_model_suprema.SubCell
