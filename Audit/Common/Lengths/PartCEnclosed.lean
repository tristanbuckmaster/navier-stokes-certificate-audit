import Audit.Common.Lengths.Parts

/-!
# Part C: the amplitude balls enclose numbers

`EnclosedStatement` (`Parts.lean`) as it is written: **proved** (`enclosed`). Page `Common/Lengths.md`.

Every amplitude ball comes, by the operations of `balls.cuh`, from node balls (which enclose the exact numbers), numbers
of Python, zero, and jets. Every operation keeps "encloses some number". A jet is the output of `band_apply`: its low
words are the errors of `sum_exact`, so that it encloses its own midpoint as soon as it is finite (`jet_size`).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables orbit.box

namespace Common.Lengths.PartC

open Common.Lengths.Order

variable (M : ArithModel) (kl : Bool)

/-- Every ball of the set encloses some number. -/
def Enc {k : Kind} (S : Set (BallOf k)) : Prop := ∀ r ∈ S, ∃ z, r.Encloses z

/-! ### The leaves -/

lemma enc_real {a : RealBall} {x : ℝ} (h : _root_.Encloses a x) : ∃ z, BallOf.Encloses (k := .real) a z :=
  ⟨x, by simpa using h, by simp⟩

lemma enc_single {k : Kind} {a : BallOf k} (h : ∃ z, a.Encloses z) : Enc (k := k) {a} := by
  intro r hr
  rw [Set.mem_singleton_iff.1 hr]
  exact h

lemma enc_narrow {a : RealBall} {v : ℝ} (h : Narrow a v) : Enc (k := .real) {a} :=
  enc_single (enc_real (Encloses.of_finite h.1 h.2.1 h.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2))

/-- A number of Python, as a ball of radius 0, encloses something whatever its size. -/
lemma enc_num (x : ℝ) : Enc (k := .real) (numS M x) := by
  refine enc_single ?_
  have z0 : (float64Zero).val = 0 := rfl
  have key : ∀ h : Float64Val, ∃ y : ℝ, _root_.Encloses ⟨h, float64Zero, float64Zero⟩ y := by
    intro h
    have nn : NonNegOrInf float64Zero := nonNegOrInf_of_fin trivial (le_of_eq z0.symm)
    rcases h with ⟨v, hv⟩ | _ | _ | _
    · refine ⟨v, Encloses.of_finite trivial trivial trivial ?_ ?_⟩
      · change |(0 : ℝ)| ≤ u * |v|
        rw [abs_zero]; exact mul_nonneg u_nonneg (abs_nonneg _)
      · change |v - (v + 0)| ≤ (0 : ℝ)
        simp
    all_goals
      refine ⟨0, nn, ?_⟩
      simp [WideValidReal, float64Zero]
  obtain ⟨y, hy⟩ := key (lit M x)
  exact enc_real hy

/-- A ball whose numbers are finite, with low words at most `u` times the high words, encloses its midpoint. -/
lemma enc_mid {a : ComplexBall} (h1 : a.hi.IsFin) (h2 : a.lo.IsFin) (h3 : a.ihi.IsFin) (h4 : a.ilo.IsFin)
    (hr : a.rad.IsFin) (r0 : 0 ≤ a.rad.val) (l1 : |a.lo.val| ≤ u * |a.hi.val|) (l2 : |a.ilo.val| ≤ u * |a.ihi.val|) :
    ∃ z, EnclosesC a z := by
  obtain ⟨hi, lo, ihi, ilo, rad⟩ := a
  obtain ⟨r, hr', rfl⟩ := exists_finite_of_isFin hr
  obtain ⟨p, hp, rfl⟩ := exists_finite_of_isFin h1
  obtain ⟨q, hq, rfl⟩ := exists_finite_of_isFin h2
  obtain ⟨s, hs, rfl⟩ := exists_finite_of_isFin h3
  obtain ⟨t, ht, rfl⟩ := exists_finite_of_isFin h4
  refine ⟨⟨p + q, s + t⟩, nonNegOrInf_of_fin trivial r0, ?_⟩
  have e1 : partErrSq (.finite p hp) (.finite q hq) (p + q) = 0 := by
    change (p + q - p - q) ^ 2 = 0
    ring
  have e2 : partErrSq (.finite s hs) (.finite t ht) (s + t) = 0 := by
    change (s + t - s - t) ^ 2 = 0
    ring
  change 0 ≤ r ∧ _
  simp only [e1, e2, add_zero, Real.sqrt_zero]
  exact ⟨r0, r0, ⟨hp, hq, hr', r0, Or.inl l1⟩, ⟨hs, ht, hr', r0, Or.inl l2⟩⟩

lemma enc_zero : Enc (k := .complex) zeroS := by
  have z0 : (float64Zero).val = 0 := rfl
  have l : |(float64Zero).val| ≤ u * |(float64Zero).val| := by rw [z0, abs_zero, mul_zero]
  exact enc_single (enc_mid (a := zeroC) trivial trivial trivial trivial trivial (le_of_eq z0.symm) l l)

lemma enc_finish (re im : Float64Val × Float64Val) (r : Float64Val) {B : ℝ} (h : BoundC (finish M re im r) B) :
    ∃ z, EnclosesC (finish M re im r) z := by
  obtain ⟨h1, h2, h3, h4, hr, r0, -⟩ := h
  have low : ∀ x y : Float64Val, (arith.kernels.exact_arith.sum_exact M x y).2.IsFin →
      |(arith.kernels.exact_arith.sum_exact M x y).2.val| ≤
        u * |(arith.kernels.exact_arith.sum_exact M x y).1.val| := by
    intro x y f
    exact ((arith.kernels.exact_arith.sum_exact.contract M (a := x) (b := y)
      (s := (arith.kernels.exact_arith.sum_exact M x y).1)
      (e := (arith.kernels.exact_arith.sum_exact M x y).2) rfl).2.2.1 f).2.2
  refine enc_mid h1 h2 h3 h4 hr r0 ?_ ?_
  · rw [finish_eq] at h2 ⊢; exact low _ _ h2
  · rw [finish_eq] at h4 ⊢; exact low _ _ h4

/-! ### The operations -/

lemma enc_add {k₁ k₂ : Kind} {S : Set (BallOf k₁)} {T : Set (BallOf k₂)} (hS : Enc S) (hT : Enc T) :
    Enc (AnyOrder.add M S T) := by
  rintro r ⟨a, ha, b, hb, rfl | rfl⟩ <;> obtain ⟨x, hx⟩ := hS a ha <;> obtain ⟨y, hy⟩ := hT b hb
  · exact ⟨_, BallOf.add_encloses M hx hy⟩
  · cases k₁ <;> cases k₂ <;> exact ⟨_, BallOf.add_encloses M hy hx⟩

lemma enc_mul {k₁ k₂ : Kind} {S : Set (BallOf k₁)} {T : Set (BallOf k₂)} (hS : Enc S) (hT : Enc T) :
    Enc (AnyOrder.mul M S T) := by
  rintro r ⟨a, ha, b, hb, rfl | rfl⟩ <;> obtain ⟨x, hx⟩ := hS a ha <;> obtain ⟨y, hy⟩ := hT b hb
  · exact ⟨_, BallOf.mul_encloses M hx hy⟩
  · cases k₁ <;> cases k₂ <;> exact ⟨_, BallOf.mul_encloses M hy hx⟩

lemma enc_neg {k : Kind} {S : Set (BallOf k)} (hS : Enc S) : Enc (AnyOrder.neg S) := by
  rintro r ⟨a, ha, rfl⟩
  obtain ⟨x, hx⟩ := hS a ha
  exact ⟨_, BallOf.neg_encloses hx⟩

lemma enc_timesI {k : Kind} {S : Set (BallOf k)} (hS : Enc S) : Enc (k := .complex) (AnyOrder.timesI S) := by
  rintro r ⟨a, ha, rfl⟩
  obtain ⟨x, hx⟩ := hS a ha
  exact ⟨_, BallOf.timesI_encloses hx⟩

lemma enc_inv {S : Set (BallOf .real)} (hS : Enc S) : Enc (k := .real) (AnyOrder.inv M S) := by
  rintro r ⟨a, ha, rfl⟩
  obtain ⟨x, hx⟩ := hS a ha
  exact ⟨_, BallOf.inv_encloses M hx⟩

lemma enc_two {k : Kind} {S : Set (BallOf k)} (hS : Enc S) : Enc (AnyOrder.scale2 M kl (two M) S) := by
  have h : IsPow2Float64 (two M) := by
    obtain ⟨f, v⟩ := two_val M
    obtain ⟨w, hw, e⟩ := exists_finite_of_isFin f
    rw [e] at v
    have v' : w = (1 : ℝ) * 2 ^ (1 : ℤ) := by rw [show w = 2 from v]; norm_num
    subst v'
    exact ⟨1, 1, hw, Or.inl rfl, e⟩
  rintro r ⟨a, ha, rfl⟩
  obtain ⟨x, hx⟩ := hS a ha
  exact ⟨_, BallOf.scale2_encloses M kl h hx⟩

lemma enc_half {k : Kind} {S : Set (BallOf k)} (hS : Enc S) : Enc (AnyOrder.scale2 M kl (half M) S) := by
  have h : IsPow2Float64 (half M) := by
    obtain ⟨f, v⟩ := half_val M
    obtain ⟨w, hw, e⟩ := exists_finite_of_isFin f
    rw [e] at v
    have v' : w = (1 : ℝ) * 2 ^ (-1 : ℤ) := by rw [show w = 2 ^ (-1 : ℤ) from v, one_mul]
    subst v'
    exact ⟨1, -1, hw, Or.inl rfl, e⟩
  rintro r ⟨a, ha, rfl⟩
  obtain ⟨x, hx⟩ := hS a ha
  exact ⟨_, BallOf.scale2_encloses M kl h hx⟩

lemma enc_timesNum {x : ℝ} {k : Kind} {S : Set (BallOf k)} (hS : Enc S) : Enc (timesNum M x S) := by
  have p : Enc (pow2S M x S) := by
    rintro r ⟨e, keepLow, e9, rfl, a, ha, rfl⟩
    have d : IsFloat64 ((2 : ℝ) ^ (e : ℤ)) := isFloat64_zpow (by omega) (by omega)
    have h : IsPow2Float64 (lit M (2 ^ e)) := by
      obtain ⟨f, v⟩ := lit_float M d
      rw [zpow_natCast] at f v
      obtain ⟨w, hw, eq⟩ := exists_finite_of_isFin f
      rw [eq] at v
      have v' : w = (1 : ℝ) * 2 ^ (e : ℤ) := by rw [show w = 2 ^ e from v, one_mul, zpow_natCast]
      subst v'
      exact ⟨1, e, hw, Or.inl rfl, eq⟩
    obtain ⟨y, hy⟩ := hS a ha
    exact ⟨_, BallOf.scale2_encloses M keepLow h hy⟩
  cases k
  · rintro r (hr | hr)
    · exact enc_mul M (k₁ := .real) (k₂ := .real) (enc_num M x) hS r hr
    · exact p r hr
  · rintro r (hr | hr)
    · exact enc_mul M (k₁ := .real) (k₂ := .complex) (enc_num M x) hS r hr
    · exact p r hr

/-- Closes a goal `Enc (formula)` from the leaves in the context. -/
local macro "closed" M:ident : tactic => `(tactic| repeat' (first
  | assumption | exact enc_num $M _ | exact enc_zero | refine enc_add $M ?_ ?_ | refine enc_mul $M ?_ ?_
  | refine enc_neg ?_ | refine enc_timesI ?_ | refine enc_inv $M ?_ | refine enc_two $M _ ?_
  | refine enc_half $M _ ?_ | refine enc_timesNum $M ?_))

/-! ### The formulas of `KeysOrder.lean` -/

lemma enc_anySum {l : List (BallOf .complex)} {r : BallOf .complex} (h : AnySum M l r) :
    (∀ a ∈ l, ∃ z, BallOf.Encloses (k := .complex) a z) → ∃ z, BallOf.Encloses (k := .complex) r z := by
  have z : ∃ z, BallOf.Encloses (k := .complex) zeroC z := enc_zero _ rfl
  have add : ∀ a b : BallOf .complex, (∃ z, BallOf.Encloses (k := .complex) a z) →
      (∃ z, BallOf.Encloses (k := .complex) b z) →
      ∃ z, BallOf.Encloses (k := .complex) (BallOf.add M (k₁ := .complex) (k₂ := .complex) a b) z := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨_, BallOf.add_encloses M hx hy⟩
  induction h with
  | one a => exact fun h => h a List.mem_cons_self
  | fromZero a r e =>
    intro h
    have ha := h a List.mem_cons_self
    rcases e with rfl | rfl
    · exact add _ _ z ha
    · exact add _ _ ha z
  | add _ _ e ih1 ih2 =>
    intro h
    have h1 := ih1 fun a ha => h a (List.mem_append_left _ ha)
    have h2 := ih2 fun a ha => h a (List.mem_append_right _ ha)
    rcases e with rfl | rfl
    · exact add _ _ h1 h2
    · exact add _ _ h2 h1
  | perm p _ ih => exact fun h => ih fun a ha => h a (p.mem_iff.1 ha)

lemma enc_fsum {L : List (Set (BallOf .complex))} (h : ∀ S ∈ L, Enc (k := .complex) S) :
    Enc (k := .complex) (fsumS M L) := by
  rintro r (⟨-, rfl⟩ | ⟨l, two, s⟩)
  · exact enc_zero _ rfl
  refine enc_anySum M s ?_
  clear s
  induction two with
  | nil => simp
  | cons hab _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h _ List.mem_cons_self _ hab
    · exact ih (fun S hS => h S (List.mem_cons_of_mem _ hS)) a ha

lemma enc_phased {s0 s1 s2 z : Set (BallOf .complex)} {S : Fin 7 → Set (BallOf .complex)} (h0 : Enc (k := .complex) s0)
    (h1 : Enc (k := .complex) s1) (h2 : Enc (k := .complex) s2) (hz : Enc (k := .complex) z)
    (hS : ∀ a, Enc (k := .complex) (S a)) (a : Fin 7) : Enc (k := .complex) (Order.phased M kl s0 s1 s2 z S a) := by
  have S0 := hS 0; have S1 := hS 1; have S2 := hS 2; have S3 := hS 3; have S4 := hS 4; have S5 := hS 5
  have S6 := hS 6
  fin_cases a <;> dsimp [Order.phased] <;> closed M

lemma enc_phasedK {zk s0 : Set (BallOf .complex)} {S : Fin 7 → Set (BallOf .complex)} (hz : Enc (k := .complex) zk)
    (h0 : Enc (k := .complex) s0) (hS : ∀ a, Enc (k := .complex) (S a)) (i : Fin 3) :
    Enc (k := .complex) (Order.phasedK M zk s0 S i) := by
  have S0 := hS 0; have S1 := hS 1
  fin_cases i <;> dsimp [Order.phasedK] <;> closed M

private lemma enc_ite {k : Kind} {c : Prop} [Decidable c] {S T : Set (BallOf k)} (hS : c → Enc S) (hT : ¬c → Enc T) :
    Enc (if c then S else T) := by
  by_cases h : c
  · rw [if_pos h]; exact hS h
  · rw [if_neg h]; exact hT h

lemma enc_dq {q x : Set (BallOf .real)} (hq : Enc (k := .real) q) (hx : Enc (k := .real) x)
    {F : ℕ → Set (BallOf .complex)} (hF : ∀ b, Enc (k := .complex) (F b)) (b : ℕ) :
    Enc (k := .complex) (Order.dq M q x F b) := by
  have h0 := hF 0; have h1 := hF 1; have h2 := hF b; have h3 := hF (b - 1); have h4 := hF (b - 2)
  unfold Order.dq
  refine enc_ite (fun _ => ?_) (fun _ => ?_)
  · closed M
  refine enc_ite (fun _ => ?_) (fun _ => ?_) <;> closed M

/-- All 18 values. -/
structure VEnc (v : Order.Values) : Prop where
  U00 : Enc (k := .complex) v.U00
  U01 : Enc (k := .complex) v.U01
  U02 : Enc (k := .complex) v.U02
  U10 : Enc (k := .complex) v.U10
  U11 : Enc (k := .complex) v.U11
  V00 : Enc (k := .complex) v.V00
  V01 : Enc (k := .complex) v.V01
  V10 : Enc (k := .complex) v.V10
  V11 : Enc (k := .complex) v.V11
  V20 : Enc (k := .complex) v.V20
  W00 : Enc (k := .complex) v.W00
  W01 : Enc (k := .complex) v.W01
  W02 : Enc (k := .complex) v.W02
  W10 : Enc (k := .complex) v.W10
  W20 : Enc (k := .complex) v.W20
  t0 : Enc (k := .complex) v.t0
  t1 : Enc (k := .complex) v.t1
  t2 : Enc (k := .complex) v.t2

lemma enc_azim1 {q x ki : Set (BallOf .real)} (hq : Enc (k := .real) q) (hx : Enc (k := .real) x)
    (hk : Enc (k := .real) ki) {U V : ℕ → ℕ → Set (BallOf .complex)} (hU : ∀ a b, Enc (k := .complex) (U a b))
    (hV : ∀ a b, Enc (k := .complex) (V a b)) (a b : ℕ) : Enc (k := .complex) (Order.azim1 M kl q x ki U V a b) := by
  have d : Enc (k := .complex) (Order.dq M q x (fun c => V a c) (b + 1)) := enc_dq M hq hx (fun c => hV a c) _
  have h1 := hU (a + 1) b
  have h2 := hU a b
  have h3 := hV a b
  unfold Order.azim1
  closed M

lemma enc_values1 {q x ki : Set (BallOf .real)} (hq : Enc (k := .real) q) (hx : Enc (k := .real) x)
    (hk : Enc (k := .real) ki) {F : Name → ℕ → ℕ → Set (BallOf .complex)} (hF : ∀ n a b, Enc (k := .complex) (F n a b)) :
    VEnc (Order.values1 M kl q x ki F) := by
  have W := enc_azim1 M kl hq hx hk (U := F .ur) (V := F .utheta) (hF _) (hF _)
  constructor <;> dsimp [Order.values1] <;> first | exact hF _ _ _ | exact W _ _

lemma enc_values0 {q x r : Set (BallOf .real)} (hq : Enc (k := .real) q) (hx : Enc (k := .real) x)
    (hr : Enc (k := .real) r) {F : Name → ℕ → ℕ → Set (BallOf .complex)} (hF : ∀ n a b, Enc (k := .complex) (F n a b)) :
    VEnc (Order.values0 M kl q x r F) := by
  have d : ∀ a b, Enc (k := .complex) (Order.dq M q x (F .psi a) b) := fun a b => enc_dq M hq hx (hF _ a) b
  constructor <;> dsimp [Order.values0] <;> repeat' (first
    | exact hF _ _ _ | exact d _ _ | assumption | refine enc_add M ?_ ?_ | refine enc_mul M ?_ ?_
    | refine enc_neg ?_ | refine enc_two M _ ?_)

lemma enc_curl {q x qinv : Set (BallOf .real)} (hq : Enc (k := .real) q) (hx : Enc (k := .real) x)
    (hqi : Enc (k := .real) qinv) {ik : Set (BallOf .complex)} (hik : Enc (k := .complex) ik) {v : Order.Values} (h : VEnc v)
    (i : Fin 3) : Enc (k := .complex) (Order.curl M q x qinv ik v i) := by
  have d : Enc (k := .complex) (Order.dq M q x (fun b => if b = 0 then v.W00 else v.W01) 1) :=
    enc_dq M hq hx (fun b => by split; exacts [h.W00, h.W01]) _
  have := h.V00; have := h.U00; have := h.W10; have := h.W00; have := h.V10; have := h.U01
  fin_cases i <;> dsimp [Order.curl] <;> closed M

lemma enc_curl2 {q x qinv : Set (BallOf .real)} (hq : Enc (k := .real) q) (hx : Enc (k := .real) x)
    (hqi : Enc (k := .real) qinv) {ik : Set (BallOf .complex)} (hik : Enc (k := .complex) ik) {v : Order.Values} (h : VEnc v)
    (i : Fin 3) : Enc (k := .complex) (Order.curl2 M q x qinv ik v i) := by
  have d : Enc (k := .complex) (Order.dq M q x (fun b => if b = 0 then v.W00 else if b = 1 then v.W01 else v.W02) 2) :=
    enc_dq M hq hx (fun b => by split; exacts [h.W00, by split; exacts [h.W01, h.W02]]) _
  have c := enc_curl M hq hx hqi hik h
  have c0 := c 0; have c1 := c 1; have c2 := c 2
  have := h.V01; have := h.U10; have := h.W20; have := h.W10; have := h.V20; have := h.V10; have := h.U11
  have := h.V11; have := h.U02
  unfold Order.curl2
  generalize Order.curl M q x qinv ik v = w at c0 c1 c2 ⊢
  fin_cases i <;> dsimp <;> closed M

lemma enc_full {q x qinv rinv : Set (BallOf .real)} (hq : Enc (k := .real) q) (hx : Enc (k := .real) x)
    (hqi : Enc (k := .real) qinv) (hri : Enc (k := .real) rinv) {ik : Set (BallOf .complex)} (hik : Enc (k := .complex) ik)
    {v : Order.Values} (h : VEnc v) {P00 P10 P01 : Set (BallOf .complex)} (p0 : Enc (k := .complex) P00)
    (p1 : Enc (k := .complex) P10) (p2 : Enc (k := .complex) P01) (i : Fin 3) :
    Enc (k := .complex) (Order.full M q x qinv rinv ik v P00 P10 P01 i) := by
  have g := enc_curl2 M hq hx hqi hik h i
  have t : Enc (k := .complex) (![v.t0, v.t1, v.t2] i) := by
    fin_cases i
    exacts [h.t0, h.t1, h.t2]
  have P : Enc (k := .complex) (Order.pressure M qinv ik P00 P10 P01 i) := by
    fin_cases i <;> dsimp [Order.pressure] <;> closed M
  unfold Order.full
  closed M

/-! ### The values of one key -/

section
variable (C : Cell) (it : Fin C.Nt) (ix : Fin C.Nx) (K : Key C.Nt C.Nx) (H : KeyData M C it ix K)
include H

lemma enc_jet (s : Scalar C.Nt C.Nx) (hs : s ∈ K.scalars) (a : Fin 7) (b : Fin 4) :
    Enc (k := .complex) (jetS M it ix s a b) := by
  have h := H.scalars s hs
  obtain ⟨b1, ratio, tmem⟩ := C.cell_facts
  obtain ⟨t0, s5, -⟩ := C.t_facts it
  have j := jet_size M s it ix a b h.nt0 h.nx0 h.ttable h.xtable b1 ratio h.high tmem t0 s5 h.coeff
  refine enc_single ?_
  change ∃ z, EnclosesC (jet M s it ix a b) z
  exact enc_finish M _ _ _ j

lemma enc_keyValues : ∀ (i : Fin 3), Enc (k := .complex) (velS M kl K it ix i) ∧
    Enc (k := .complex) (rcurlS M kl K it ix i) ∧ Enc (k := .complex) (slotS M kl K it ix i) ∧
    Enc (k := .complex) (kslotS M kl K it ix i) := by
  intro i
  have n := H.node
  have hq : Enc (k := .real) {K.node.q} := enc_narrow n.q
  have hx : Enc (k := .real) {K.node.x} := enc_narrow n.x
  have hr : Enc (k := .real) {K.node.r} := enc_narrow n.r
  have hK : Enc (k := .real) {K.node.K} := enc_narrow n.K
  have hK1 : Enc (k := .real) {K.node.K1} := enc_narrow n.K1
  have hK2 : Enc (k := .real) {K.node.K2} := enc_narrow n.K2
  have hZ0 : Enc (k := .real) {K.node.Z0} := enc_narrow n.Z0
  have hwb : Enc (k := .real) (wbS M K) := enc_num M _
  have hkb : Enc (k := .real) (kbS M K) := enc_num M _
  have hs0 : Enc (k := .complex) (s0S M K) := by unfold s0S; closed M
  have hs1 : Enc (k := .complex) (s1S M K) := by unfold s1S; closed M
  have hs2 : Enc (k := .complex) (s2S M K) := by unfold s2S; closed M
  have hz : Enc (k := .complex) (zS M kl K) := by unfold zS; closed M
  have hzk : Enc (k := .complex) (zkS M kl K) := by unfold zkS; closed M
  have mem : ∀ nm, ∀ s ∈ K.named nm, s ∈ K.scalars := fun nm s h => (List.mem_filter.1 h).1
  have F : ∀ nm a b, Enc (k := .complex) (FS M kl K it ix nm a b) := by
    intro nm a b
    unfold FS
    split
    · refine enc_fsum M fun S hS => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hS
      exact enc_phased M kl hs0 hs1 hs2 hz (fun a' => enc_jet M C it ix K H s (mem _ _ hs) a' _) _
    · exact enc_zero
  have G : ∀ nm a b, Enc (k := .complex) (GS M kl K it ix nm a b) := by
    intro nm a b
    unfold GS
    split
    · refine enc_fsum M fun S hS => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hS
      exact enc_phasedK M hzk hs0 (fun a' => enc_jet M C it ix K H s (mem _ _ hs) a' _) _
    · exact enc_zero
  have hqi : Enc (k := .real) (AnyOrder.inv M {K.node.q}) := enc_inv M hq
  have hri : Enc (k := .real) (AnyOrder.inv M {K.node.r}) := enc_inv M hr
  have hik : Enc (k := .complex) (ikS M K) := by
    unfold ikS
    split
    · exact enc_zero
    · closed M
  have V : VEnc (valuesS M kl K it ix) := by
    unfold valuesS
    split
    · exact enc_values0 M kl hq hx hr F
    · exact enc_values1 M kl hq hx (enc_narrow (n.ki ‹_›)) F
  refine ⟨?_, enc_curl M hq hx hqi hik V i, enc_full M hq hx hqi hri hik V (F _ _ _) (F _ _ _) (F _ _ _) i, ?_⟩
  · unfold velS Order.velocity
    fin_cases i
    exacts [V.U00, V.V00, V.W00]
  · unfold kslotS
    split
    · have d : Enc (k := .complex) (Order.dq M {K.node.q} {K.node.x} (GS M kl K it ix .psi 4) 1) :=
        enc_dq M hq hx (G _ _) _
      have g1 := G .psi 5 0; have g2 := G .psi 4 0; have g3 := G .omega 6 0; have g4 := G .swirl 4 0
      fin_cases i <;> dsimp [Order.timed0] <;> closed M
    · have W := enc_azim1 M kl hq hx (enc_narrow (n.ki ‹_›)) (U := GS M kl K it ix .ur) (V := GS M kl K it ix .utheta)
        (G _) (G _)
      fin_cases i <;> dsimp [Order.timed1]
      exacts [G _ _ _, G _ _ _, W _ _]

end

/-! ### The statement -/

private lemma dite_prop {α : Type} {p : Prop} [Decidable p] (P : α → Prop) (a : p → α) (b : α) (h1 : ∀ h, P (a h))
    (h2 : P b) : P (dite p a fun _ => b) := by
  by_cases h : p
  · rw [dif_pos h]; exact h1 h
  · rw [dif_neg h]; exact h2

theorem enclosed : EnclosedStatement := by
  intro M kl C
  have amp : ∀ (f : Fld) (e : ℕ) (i : Fin 3), ∀ x ∈ AmpSet M kl C f e i, ∃ z, EnclosesC x z := by
    rintro f e i x (rfl | ⟨it, ix, K, H, -, hx⟩)
    · exact enc_zero _ rfl
    have h := enc_keyValues M kl C it ix K H i
    cases f
    · exact h.1 _ hx
    · exact h.2.1 _ hx
    · exact h.2.2.1 _ hx
    · exact h.2.2.2 _ hx
  refine ⟨amp, ?_⟩
  rintro i x ⟨nf, lam, X, nf100, hlam, hX, rfl⟩
  have z0 : (float64Zero).val = 0 := rfl
  have zc : ∃ z, EnclosesC (zeroC : ComplexBall) z := enc_zero _ rfl
  have ha : ∀ f : ℕ, ∃ z, EnclosesC (if h : f < nf then
      ⟨lam ⟨f, h⟩, float64Zero, float64Zero, float64Zero, float64Zero⟩ else (zeroC : ComplexBall)) z := by
    intro f
    refine dite_prop (fun w => ∃ z, EnclosesC w z) _ _ (fun h => ?_) zc
    have lf := (hlam ⟨f, h⟩).1
    refine enc_mid lf trivial trivial trivial trivial (le_of_eq z0.symm) ?_ ?_
    · change |(float64Zero).val| ≤ u * |(lam ⟨f, h⟩).val|
      rw [z0, abs_zero]; exact mul_nonneg u_nonneg (abs_nonneg _)
    · change |(float64Zero).val| ≤ u * |(float64Zero).val|
      rw [z0, abs_zero, mul_zero]
  have hc : ∀ f : ℕ, ∃ z, EnclosesC (if h : f < nf then X ⟨f, h⟩ else (zeroC : ComplexBall)) z := by
    intro f
    exact dite_prop (fun w => ∃ z, EnclosesC w z) _ _ (fun h => amp .vel 1 i _ (hX _)) zc
  choose x hx using ha
  choose y hy using hc
  have c := arith.balls._short_constant.contract M (n := nf) (by omega)
  refine ⟨_, (arith.kernels.balls.shortBall_encloses M (ca := false) (cb := true) (K := nf) (n := nf) (x := x) (y := y)
    (by omega) (by simp) ⟨c.2.2.1, fun _ => c.2.2.2⟩ (fun k _ => hx k) (fun k _ => hy k) ?_ ?_).1⟩
  · intro k _ _
    exact dite_prop (fun w : ComplexBall => w.ihi = float64Zero ∧ w.ilo = float64Zero) _ _ (fun _ => ⟨rfl, rfl⟩)
      ⟨rfl, rfl⟩
  · intro k _ h
    exact absurd h (by simp)

end Common.Lengths.PartC
