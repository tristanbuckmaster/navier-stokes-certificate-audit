import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd100Main
import NSOrbit.Proofs.Rnd102Main
import NSOrbit.Proofs.LapRnd118C
import NSOrbit.Proofs.LapRnd118D
import NSOrbit.Proofs.LapRnd121Neg
import NSOrbit.Proofs.LapRnd121Hist
import NSOrbit.Proofs.LapRnd121Entry
import NSOrbit.Proofs.LapRnd123Asm
import NSOrbit.Proofs.LapRnd123Emit

open scoped BigOperators Classical ComplexConjugate
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.OutsideFactsV2
open NSOrbit.LapRnd121Float (u_pos u_le)
open NSOrbit.LapRnd118A (tw tw_le tw_nn tw_pos tw_add)
open NSOrbit.LapRnd121Hist (Step StateOK)
open NSOrbit.LapRnd121Entry (sg PlanOK)

namespace NSOrbit.LapRnd123Res

lemma modEq_of_eq {a b n : ℤ} (h : a = b) : a ≡ b [ZMOD n] := by rw [h]

def nch (P : ModuliPlan) (m : ℕ) : ℕ := if P.cplx = false then 1 else if P.kind m = 1 then 2 else 3

def chan (P : ModuliPlan) (m : ℕ) (N N' : ℤ) (ch : ℕ) : ℤ :=
  if P.cplx = false then N
  else if P.kind m = 1 then (if ch = 0 then N + (P.rootJ m : ℤ) * N' else N - (P.rootJ m : ℤ) * N')
  else (if ch = 0 then N else if ch = 1 then N' else N + N')

def Chans (P : ModuliPlan) (m : ℕ) (x : List ℤ) (N N' : ℤ) : Prop :=
  ∀ ch < nch P m, (-128 : ℤ) ≤ x.getD ch 0 ∧ x.getD ch 0 ≤ 128 ∧
    x.getD ch 0 ≡ chan P m N N' ch [ZMOD (P.modulus m : ℤ)]

def ChansC (P : ModuliPlan) (m : ℕ) (x : List ℤ) (N N' : ℤ) : Prop :=
  ∀ ch < nch P m, (-128 : ℤ) ≤ x.getD ch 0 ∧ x.getD ch 0 ≤ 127 ∧
    -((P.modulus m / 2 : ℕ) : ℤ) ≤ x.getD ch 0 ∧
    x.getD ch 0 ≤ (P.modulus m : ℤ) - 1 - ((P.modulus m / 2 : ℕ) : ℤ) ∧
    x.getD ch 0 ≡ chan P m N N' ch [ZMOD (P.modulus m : ℤ)]

lemma ChansC.toChans {P : ModuliPlan} {m : ℕ} {x : List ℤ} {N N' : ℤ} (h : ChansC P m x N N') :
    Chans P m x N N' := fun ch hc => by
  obtain ⟨a, b, -, -, d⟩ := h ch hc
  exact ⟨a, by omega, d⟩

lemma plan_mod {P : ModuliPlan} {cx : Bool} (hP : PlanOK P cx) {m : ℕ} (hm : m < P.nMod) :
    2 ≤ P.modulus m ∧ P.modulus m ≤ 256 ∧
      (P.cplx = true → P.kind m = 1 → ((P.rootJ m : ℤ) * P.rootJ m + 1) ≡ 0
        [ZMOD (P.modulus m : ℤ)]) := by
  have hm' : m < P.moduli.length := hm
  have hmem : P.moduli.getD m (1, 0) ∈ P.moduli := by
    rw [List.getD_eq_getElem _ _ hm']; exact List.getElem_mem _
  have h1 := hP.kinds _ hmem
  have h2 := hP.tests.2.1 _ hmem
  refine ⟨h1.1, h2, fun _ hk => ?_⟩
  have h3 := (h1.2.2.2 hk).2
  have e : P.rootJ m = squareRootOfMinusOne (P.modulus m) := by
    unfold ModuliPlan.rootJ; rw [if_pos hk]
  rw [e]
  have h4 : P.modulus m ∣ squareRootOfMinusOne (P.modulus m) * squareRootOfMinusOne (P.modulus m) + 1 :=
    Nat.dvd_of_mod_eq_zero h3
  rw [Int.modEq_zero_iff_dvd]
  exact_mod_cast h4

lemma emit_chans {P : ModuliPlan} {cx : Bool} (hP : PlanOK P cx) {m : ℕ} (hm : m < P.nMod)
    (N N' : ℤ) (re im : ℕ → ℕ) (hN : |N| < (2 : ℤ) ^ 95) (hN' : P.cplx = true → |N'| < (2 : ℤ) ^ 95)
    (hre : ∀ t < 3, (re t : ℤ) = (N + (2 : ℤ) ^ 95) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32)
    (him : P.cplx = true →
      ∀ t < 3, (im t : ℤ) = (N' + (2 : ℤ) ^ 95) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32) :
    ChansC P m (emitResidues P 3 m re im) N N' := by
  have h := LapRnd123Emit.emit_range P 3 m N N' re im hP.kinds hP.tests.2.1 hm (by norm_num)
    (by norm_num) hN hN' hre him
  dsimp only at h
  obtain ⟨hr, hc⟩ := h
  have mem : ∀ (l : List ℤ) (n : ℕ), n < l.length → l.getD n 0 ∈ l := fun l n hn => by
    rw [List.getD_eq_getElem _ _ hn]; exact List.getElem_mem _
  intro ch hch
  unfold nch at hch
  unfold chan
  by_cases hx : P.cplx = false
  · rw [if_pos hx] at hch hc ⊢
    obtain ⟨r, e, hr0⟩ := hc
    have h0 : ch = 0 := by omega
    subst h0
    have hmem := mem (emitResidues P 3 m re im) 0 (by rw [e]; simp)
    exact ⟨(hr _ hmem).2.2.1, (hr _ hmem).2.2.2, (hr _ hmem).1, (hr _ hmem).2.1, by rw [e]; simpa using hr0⟩
  · rw [if_neg hx] at hch hc ⊢
    by_cases hk : P.kind m = 1
    · rw [if_pos hk] at hch hc ⊢
      obtain ⟨r0, r1, e, h0, h1⟩ := hc
      have hmem := mem (emitResidues P 3 m re im) ch (by rw [e]; simpa using hch)
      refine ⟨(hr _ hmem).2.2.1, (hr _ hmem).2.2.2, (hr _ hmem).1, (hr _ hmem).2.1, ?_⟩
      rw [e]
      match ch, hch with
      | 0, _ => simpa using h0
      | 1, _ => simpa using h1
    · rw [if_neg hk] at hch hc ⊢
      obtain ⟨r0, r1, r2, e, h0, h1, h2⟩ := hc
      have hmem := mem (emitResidues P 3 m re im) ch (by rw [e]; simpa using hch)
      refine ⟨(hr _ hmem).2.2.1, (hr _ hmem).2.2.2, (hr _ hmem).1, (hr _ hmem).2.1, ?_⟩
      rw [e]
      match ch, hch with
      | 0, _ => simpa using h0
      | 1, _ => simpa using h1
      | 2, _ => simpa using h2

lemma chan_neg (P : ModuliPlan) (m : ℕ) (N N' : ℤ) (ch : ℕ) :
    chan P m (-N) (-N') ch = -chan P m N N' ch := by
  unfold chan
  split_ifs <;> ring

lemma neg_chans {P : ModuliPlan} {m : ℕ} {x : List ℤ} {N N' : ℤ} (hp : P.modulus m ≤ 256)
    (h : ChansC P m x N N') : Chans P m (x.map negInt8) (-N) (-N') := by
  intro ch hch
  obtain ⟨a, b, c, -, d⟩ := h ch hch
  have e : (x.map negInt8).getD ch 0 = negInt8 (x.getD ch 0) := by
    have h0 : negInt8 0 = 0 := by decide
    have := List.getD_map (l := x) (d := (0 : ℤ)) (n := ch) negInt8
    rwa [h0] at this
  obtain ⟨n1, n2, n3⟩ := LapRnd121Neg.negInt8_mod hp c a b
  rw [e, chan_neg]
  exact ⟨n2, by omega, n1.trans d.neg⟩

lemma launch_spec {p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256)
    (prev : Option ℕ) (hprev : ∀ c, prev = some c → c < p)
    (terms : List (ℤ × ℤ)) (hs : |(terms.map fun t => t.1 * t.2).sum| ≤ 2 ^ 31 - 256) :
    residueLaunch p prev terms < p ∧
    (residueLaunch p prev terms : ℤ) ≡
      (prev.getD 0 : ℤ) + (terms.map fun t => t.1 * t.2).sum [ZMOD (p : ℤ)] := by
  unfold residueLaunch
  dsimp only
  set s : ℤ := (terms.map fun t => t.1 * t.2).sum
  have hlift_lo : 2 ^ 31 - 256 ≤ lift p := by
    unfold lift; rw [mul_comm]
    exact (LapRnd118C.mul_ceilDiv_bounds (a := 2 ^ 31 - 256) (by omega : 0 < p)).1
  have hlift_hi : lift p ≤ 2 ^ 31 - 1 := by
    unfold lift; rw [mul_comm]
    have h := (LapRnd118C.mul_ceilDiv_bounds (a := 2 ^ 31 - 256) (by omega : 0 < p)).2
    omega
  have hs' := abs_le.mp hs
  have hx_ge : 0 ≤ s + (lift p : ℤ) := by omega
  have hx_lt_z : s + (lift p : ℤ) < (2 : ℤ) ^ 32 := by omega
  set x : ℕ := Rnd2aDefs.u32 (s + (lift p : ℤ))
  have hx_eq : (x : ℤ) = s + (lift p : ℤ) := by
    unfold x Rnd2aDefs.u32
    rw [Int.emod_eq_of_lt hx_ge hx_lt_z, Int.toNat_of_nonneg hx_ge]
  have hx_lt : x < 2 ^ 32 := by omega
  set m := 2 ^ 32 / p
  set q := umulhi x m
  have hm_hi : p * m ≤ 2 ^ 32 := Nat.mul_div_le (2 ^ 32) p
  have hm_lo : 2 ^ 32 ≤ p * m + p - 1 := by
    have hmod := Nat.div_add_mod (2 ^ 32) p
    have hrem : 2 ^ 32 % p ≤ p - 1 := by have := Nat.mod_lt (2 ^ 32) (by omega : 0 < p); omega
    calc 2 ^ 32 = p * m + 2 ^ 32 % p := hmod.symm
      _ ≤ p * m + (p - 1) := Nat.add_le_add_left hrem _
      _ = p * m + p - 1 := by omega
  have hqp_le : q * p ≤ x := by
    have h1 : q * 2 ^ 32 ≤ x * m := Nat.div_mul_le_self (x * m) (2 ^ 32)
    have h2 : p * (q * 2 ^ 32) ≤ x * 2 ^ 32 := by
      calc p * (q * 2 ^ 32) ≤ p * (x * m) := Nat.mul_le_mul_left _ h1
        _ = x * (p * m) := by ring
        _ ≤ x * 2 ^ 32 := Nat.mul_le_mul_left _ hm_hi
    have h3 : q * p * 2 ^ 32 ≤ x * 2 ^ 32 := by linarith
    exact Nat.le_of_mul_le_mul_right h3 (by norm_num)
  have hrem_lt_2p : x - q * p < 2 * p := by
    have h1 : x * m < (q + 1) * 2 ^ 32 := by
      have hdiv := Nat.div_add_mod (x * m) (2 ^ 32)
      have hrem : x * m % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
      dsimp only [q, umulhi]
      omega
    have hm_lo_z : (2 : ℤ) ^ 32 - (p : ℤ) + 1 ≤ (p : ℤ) * (m : ℤ) := by
      have hm_lo' : 2 ^ 32 + 1 ≤ p * m + p := by omega
      have : (2 : ℤ) ^ 32 + 1 ≤ (p : ℤ) * (m : ℤ) + (p : ℤ) := by exact_mod_cast hm_lo'
      linarith
    have hx_lt_z' : (x : ℤ) < (2 : ℤ) ^ 32 := by exact_mod_cast hx_lt
    have h1_z : (x : ℤ) * (m : ℤ) < ((q : ℤ) + 1) * (2 : ℤ) ^ 32 := by exact_mod_cast h1
    have h2_z : (x : ℤ) * ((2 : ℤ) ^ 32 - (p : ℤ) + 1) < (p : ℤ) * (((q : ℤ) + 1) * (2 : ℤ) ^ 32) := by
      have hp_pos : (0 : ℤ) < p := by omega
      have hx_nn : (0 : ℤ) ≤ x := by omega
      nlinarith
    have h3_z : (x : ℤ) * ((p : ℤ) - 1) < (p : ℤ) * (2 : ℤ) ^ 32 := by
      have hp1_nn : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
      nlinarith
    have h4_z : ((x : ℤ) - (p : ℤ)) * (2 : ℤ) ^ 32 < ((q : ℤ) + 1) * (p : ℤ) * (2 : ℤ) ^ 32 := by
      nlinarith
    have h5_z : (x : ℤ) < ((q : ℤ) + 2) * (p : ℤ) := by nlinarith
    have h5 : x < (q + 2) * p := by exact_mod_cast h5_z
    have hmul : (q + 2) * p = q * p + 2 * p := by ring
    omega
  set r0 : ℕ := Rnd2aDefs.u32 ((x : ℤ) - (q : ℤ) * (p : ℤ))
  have hr0_eq : r0 = x - q * p := by
    unfold r0 Rnd2aDefs.u32
    have hge : 0 ≤ (x : ℤ) - (q : ℤ) * (p : ℤ) := by
      have : ((q * p : ℕ) : ℤ) ≤ (x : ℤ) := by exact_mod_cast hqp_le
      push_cast at this
      omega
    have hlt : (x : ℤ) - (q : ℤ) * (p : ℤ) < (2 : ℤ) ^ 32 := by
      have h1 : (x : ℤ) < (2 : ℤ) ^ 32 := by exact_mod_cast hx_lt
      have h2 : (0 : ℤ) ≤ (q : ℤ) * (p : ℤ) := mul_nonneg (by positivity) (by positivity)
      omega
    rw [Int.emod_eq_of_lt hge hlt]
    have : ((q * p : ℕ) : ℤ) = (q : ℤ) * (p : ℤ) := by push_cast; rfl
    omega
  set r1 : ℕ := min r0 (Rnd2aDefs.u32 ((r0 : ℤ) - (p : ℤ)))
  have hr1_eq : r1 = x % p := by
    rw [show r1 = min r0 (Rnd2aDefs.u32 ((r0 : ℤ) - (p : ℤ))) from rfl, hr0_eq]
    rw [LapRnd118C.min_sub_u32_eq_mod hp2 hp256 hrem_lt_2p]
    have hx_sub : x = (x - q * p) + q * p := by omega
    conv_rhs => rw [hx_sub]
    rw [Nat.add_mul_mod_self_right]
  have hr1_lt : r1 < p := by rw [hr1_eq]; exact Nat.mod_lt x (by omega)
  have hlift_mod : (lift p : ℤ) ≡ 0 [ZMOD (p : ℤ)] := by
    unfold lift Int.ModEq; simp
  have hr1_mod : (r1 : ℤ) ≡ s [ZMOD (p : ℤ)] := by
    rw [hr1_eq]
    have h1 : ((x % p : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD (p : ℤ)] := by
      exact_mod_cast LapRnd118C.int_emod_modEq (x : ℤ) (p : ℤ)
    rw [hx_eq] at h1
    simpa using h1.trans (hlift_mod.add_left s)
  cases prev with
  | none =>
    simp only [Option.getD_none, Nat.cast_zero, zero_add]
    have hmod256 : r1 % 256 = r1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod256]
    exact ⟨hr1_lt, hr1_mod⟩
  | some c =>
    have hc : c < p := hprev c rfl
    simp only [Option.getD_some]
    have hadd_eq : min (Rnd2aDefs.u32 ((r1 : ℤ) + (c : ℤ)))
        (Rnd2aDefs.u32 ((r1 : ℤ) + (c : ℤ) - (p : ℤ))) = (r1 + c) % p := by
      have hrc_eq : Rnd2aDefs.u32 ((r1 : ℤ) + (c : ℤ)) = r1 + c := by
        unfold Rnd2aDefs.u32
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      rw [hrc_eq, show (r1 : ℤ) + (c : ℤ) - (p : ℤ) = ((r1 + c : ℕ) : ℤ) - (p : ℤ) by push_cast; rfl]
      exact LapRnd118C.min_sub_u32_eq_mod hp2 hp256 (by omega)
    have hmod_lt_p : (r1 + c) % p < p := Nat.mod_lt _ (by omega)
    rw [hadd_eq, Nat.mod_eq_of_lt (by omega : (r1 + c) % p < 256)]
    refine ⟨hmod_lt_p, ?_⟩
    have h1 : (((r1 + c) % p : ℕ) : ℤ) ≡ (r1 : ℤ) + (c : ℤ) [ZMOD (p : ℤ)] := by
      exact_mod_cast LapRnd118C.int_emod_modEq ((r1 + c : ℕ) : ℤ) (p : ℤ)
    exact h1.trans (by rw [add_comm (c : ℤ) s]; exact hr1_mod.add_right (c : ℤ))

lemma sum_spec {p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256) (launches : List (List (ℤ × ℤ)))
    (h : ∀ l ∈ launches, |(l.map fun t => t.1 * t.2).sum| ≤ 2 ^ 31 - 256) :
    residueSum p launches < p ∧ (residueSum p launches : ℤ) ≡
      (launches.map fun l => (l.map fun t => t.1 * t.2).sum).sum [ZMOD (p : ℤ)] := by
  have gen : ∀ (ls : List (List (ℤ × ℤ))), (∀ l ∈ ls, |(l.map fun t => t.1 * t.2).sum| ≤ 2 ^ 31 - 256) →
      ∀ b : Option ℕ, (∀ c, b = some c → c < p) →
      (ls.foldl (fun (b : Option ℕ) t => some (residueLaunch p b t)) b).getD 0 < p ∧
      ((ls.foldl (fun (b : Option ℕ) t => some (residueLaunch p b t)) b).getD 0 : ℤ) ≡
        (b.getD 0 : ℤ) + (ls.map fun l => (l.map fun t => t.1 * t.2).sum).sum [ZMOD (p : ℤ)] := by
    intro ls
    induction ls with
    | nil =>
      intro _ b hb
      refine ⟨?_, by simp⟩
      cases b with
      | none => simp; omega
      | some c => simpa using hb c rfl
    | cons a ls ih =>
      intro hl b hb
      have h1 := launch_spec hp2 hp256 b hb a (hl a (by simp))
      obtain ⟨p1, p2⟩ := ih (fun l hm => hl l (List.mem_cons_of_mem _ hm))
        (some (residueLaunch p b a)) (fun c hc => by cases hc; exact h1.1)
      refine ⟨p1, p2.trans ?_⟩
      simp only [Option.getD_some, List.map_cons, List.sum_cons, ← add_assoc]
      exact h1.2.add_right _
  have h0 := gen launches h none (fun c hc => by cases hc)
  simp only [Option.getD_none, Nat.cast_zero, zero_add] at h0
  exact h0

lemma mul_ru_pow (M : ArithModel) :
    M.mul_ru (pow2i 90) (pow2i 90) = pow2i (2 * ((90 : ℕ) : ℤ)) := by
  have h90 := pow2i_eq 90 (by norm_num) (by norm_num)
  have h180 := pow2i_eq 180 (by norm_num) (by norm_num)
  have e : (2 * ((90 : ℕ) : ℤ)) = 180 := by norm_num
  rw [e, h90, h180, M.mul_ru_eq]
  have hF : IsFloat64 ((2 : ℝ) ^ (180 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow 180 (by norm_num) (by norm_num)
  have hm : (2 : ℝ) ^ (90 : ℤ) * (2 : ℝ) ^ (90 : ℤ) = (2 : ℝ) ^ (180 : ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  change roundRUVal M.ru M.ru_mem ((2 : ℝ) ^ (90 : ℤ) * (2 : ℝ) ^ (90 : ℤ)) = _
  rw [hm]
  have hr : M.ru ((2 : ℝ) ^ (180 : ℤ)) = (2 : ℝ) ^ (180 : ℤ) :=
    le_antisymm (M.ru_least _ _ hF.1 le_rfl) (M.ru_ge _)
  unfold roundRUVal
  have hin : |M.ru ((2 : ℝ) ^ (180 : ℤ))| ≤ omegaMax := by rw [hr]; exact hF.2
  rw [dif_pos hin]
  simp only [hr]

lemma fLe_abs {a : Float64Val} {b : Float64Val} (hb : b.IsFin) (h : fLe a.abs b) :
    a.IsFin ∧ |a.val| ≤ b.val := by
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy => exact ⟨trivial, by simpa [fLe, Float64Val.abs, Float64Val.val] using h⟩
    | posInf => exact hb.elim
    | negInf => exact hb.elim
    | nan => exact hb.elim
  | posInf =>
    cases b <;> simp [Float64Val.abs, fLe, Float64Val.IsFin] at hb h
  | negInf =>
    cases b <;> simp [Float64Val.abs, fLe, Float64Val.IsFin] at hb h
  | nan =>
    cases b <;> simp [Float64Val.abs, fLe, Float64Val.IsFin] at hb h

lemma word_int (M : ArithModel) (w : Float64Val) {B : Float64Val} (hB : B.IsFin)
    (hBv : B.val ≤ tw 90) (hy : fLe (nearestInt128 M w (pow2i 90)).y.abs B)
    (hz : fEq (nearestInt128 M w (pow2i 90)).rest float64Zero) :
    w.IsFin ∧ ∃ n : ℤ, (n : ℝ) = w.val * (2 : ℝ) ^ (90 : ℤ) ∧ |(n : ℝ)| ≤ B.val ∧
      (nearestInt128 M w (pow2i 90)).v = u128 n := by
  obtain ⟨hyf, hyv⟩ := fLe_abs hB hy
  have ey : (nearestInt128 M w (pow2i 90)).y = rintF (M.mul_rn w (pow2i 90)) := rfl
  rw [ey] at hyf hyv
  have hq : (M.mul_rn w (pow2i 90)).IsFin := by
    cases h : M.mul_rn w (pow2i 90) <;> rw [h] at hyf <;> simp [rintF, Float64Val.IsFin] at hyf ⊢
  have hp90 := pow2i_eq 90 (by norm_num) (by norm_num)
  have hw : w.IsFin := by
    rw [M.mul_rn_eq, hp90] at hq
    cases w with
    | finite x hx => trivial
    | posInf =>
      exfalso
      simp only [ieeeMul] at hq
      split_ifs at hq <;> simp [Float64Val.IsFin] at hq
    | negInf =>
      exfalso
      simp only [ieeeMul] at hq
      split_ifs at hq <;> simp [Float64Val.IsFin] at hq
    | nan =>
      exfalso
      simp [ieeeMul, Float64Val.IsFin] at hq
  have hx : |w.val * (2 : ℝ) ^ (90 : ℤ)| ≤ (2 : ℝ) ^ (124 : ℤ) := by
    obtain ⟨x, hxf, ew⟩ : ∃ v hv, w = .finite v hv := by
      cases w with
      | finite v hv => exact ⟨v, hv, rfl⟩
      | posInf => exact hw.elim
      | negInf => exact hw.elim
      | nan => exact hw.elim
    subst ew
    change |x * (2 : ℝ) ^ (90 : ℤ)| ≤ (2 : ℝ) ^ (124 : ℤ)
    set z := x * (2 : ℝ) ^ (90 : ℤ) with hzdef
    have hmul : M.mul_rn (.finite x hxf) (pow2i 90) = roundRNVal M.rn M.rn_mem z := by
      rw [M.mul_rn_eq, hp90]; rfl
    obtain ⟨v, hv, ev⟩ : ∃ v hv, M.mul_rn (.finite x hxf) (pow2i 90) = .finite v hv := by
      revert hq
      cases M.mul_rn (.finite x hxf) (pow2i 90) with
      | finite v hv => exact fun _ => ⟨v, hv, rfl⟩
      | posInf => exact fun h => h.elim
      | negInf => exact fun h => h.elim
      | nan => exact fun h => h.elim
    rw [ev] at hyf hyv
    have hr : M.rn z = v := by
      rw [hmul] at ev
      unfold roundRNVal at ev
      split_ifs at ev
      exact Float64Val.finite.inj ev
    have hrz : (rintF (.finite v hv)).val = (rintZ v : ℝ) := by
      change (f64 (rintZ v : ℝ)).val = _
      have h : (f64 (rintZ v : ℝ)).IsFin := hyf
      unfold f64 at h ⊢
      split_ifs at h ⊢
      · rfl
      · exact h.elim
    rw [hrz] at hyv
    have hhalf : |v - (rintZ v : ℝ)| ≤ 1 / 2 := by
      have h0 := Int.floor_add_fract v
      have h1 := Int.fract_nonneg v
      have h2 := Int.fract_lt_one v
      unfold rintZ
      split_ifs <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
    have hvb : |v| ≤ (2 : ℝ) ^ (91 : ℤ) := by
      have h1 := abs_le.mp hhalf
      have h2 := abs_le.mp (hyv.trans hBv)
      have e1 : tw 90 = (2 : ℝ) ^ (90 : ℤ) := rfl
      rw [e1] at h2
      have e2 : (2 : ℝ) ^ (91 : ℤ) = 2 * (2 : ℝ) ^ (90 : ℤ) := by
        rw [show (91 : ℤ) = 90 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      have e3 : (1 : ℝ) ≤ (2 : ℝ) ^ (90 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      rw [abs_le, e2]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    by_contra hc
    push Not at hc
    have h124 : IsFloat64 ((2 : ℝ) ^ (124 : ℤ)) :=
      RoundingBallsAux.isFloat64_zpow 124 (by norm_num) (by norm_num)
    have h124n : IsFloat64Unbounded (-(2 : ℝ) ^ (124 : ℤ)) := by
      have h := isFloat64_dyadic (-1) 124 (by norm_num) (by norm_num) (by norm_num)
      simpa using h.1
    have h91 : (2 : ℝ) ^ (91 : ℤ) < (2 : ℝ) ^ (124 : ℤ) :=
      zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    have habs : (2 : ℝ) ^ (124 : ℤ) ≤ |M.rn z| := by
      have h124p : (0 : ℝ) < (2 : ℝ) ^ (124 : ℤ) := by positivity
      rcases lt_abs.mp hc with hp | hn
      · have h := M.rn_nearest z _ h124.1
        have h1 : |(2 : ℝ) ^ (124 : ℤ) - z| = z - (2 : ℝ) ^ (124 : ℤ) := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [h1] at h
        have h2 := (abs_le.mp h).1
        exact le_trans (by linarith) (le_abs_self _)
      · have h := M.rn_nearest z _ h124n
        have h1 : |-(2 : ℝ) ^ (124 : ℤ) - z| = -z - (2 : ℝ) ^ (124 : ℤ) := by
          rw [abs_of_nonneg (by linarith)]; ring
        rw [h1] at h
        have h2 := (abs_le.mp h).2
        exact le_trans (by linarith) (neg_le_abs _)
    rw [hr] at habs
    linarith
  have h := rnd_100 M w 90 hw (by norm_num) (by norm_num) hx
  dsimp only at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hrest : (nearestInt128 M w (pow2i 90)).rest.val = 0 := by
    revert hz h3
    cases (nearestInt128 M w (pow2i 90)).rest <;> intro hz h3
    · exact hz
    · rfl
    · rfl
    · rfl
  refine ⟨hw, (nearestInt128 M w (pow2i 90)).n, (h7 hrest).symm, ?_, h4⟩
  rw [← h2, ey]
  exact hyv

lemma offset_dig {z : ℤ} (hz : |z| < (2 : ℤ) ^ 95) (t : ℕ) :
    offsetWord 3 (u128 z) t = (z + (2 : ℤ) ^ 95).toNat / 2 ^ (32 * t) % 2 ^ 32 ∧
    offsetWord 3 z t = (z + (2 : ℤ) ^ 95).toNat / 2 ^ (32 * t) % 2 ^ 32 := by
  have h := abs_lt.mp hz
  have h0 : 0 ≤ z + (2 : ℤ) ^ 95 := by omega
  have h1 : z + (2 : ℤ) ^ 95 < (2 : ℤ) ^ 128 := by
    have : (2 : ℤ) ^ 95 + (2 : ℤ) ^ 95 ≤ (2 : ℤ) ^ 128 := by norm_num
    omega
  have e1 : u128 (z + (2 : ℤ) ^ 95) = z + (2 : ℤ) ^ 95 := by
    unfold u128; exact Int.emod_eq_of_lt h0 h1
  have e2 : u128 (u128 z + (2 : ℤ) ^ 95) = z + (2 : ℤ) ^ 95 := by
    rw [← e1]; unfold u128; exact Int.emod_add_emod _ _ _
  have key : ((z + (2 : ℤ) ^ 95) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32).toNat =
      (z + (2 : ℤ) ^ 95).toNat / 2 ^ (32 * t) % 2 ^ 32 := by
    conv_lhs => rw [← Int.toNat_of_nonneg h0]
    have : (((z + (2 : ℤ) ^ 95).toNat : ℤ) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32) =
        (((z + (2 : ℤ) ^ 95).toNat / 2 ^ (32 * t) % 2 ^ 32 : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.toNat_natCast]
  have e95 : (32 * 3 - 1 : ℕ) = 95 := by norm_num
  unfold offsetWord
  rw [e95, e2, e1]
  exact ⟨key, key⟩

lemma dig_int {z : ℤ} (hz : |z| < (2 : ℤ) ^ 95) (t : ℕ) :
    (((z + (2 : ℤ) ^ 95).toNat / 2 ^ (32 * t) % 2 ^ 32 : ℕ) : ℤ) =
      (z + (2 : ℤ) ^ 95) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32 := by
  have h := abs_lt.mp hz
  have h0 : 0 ≤ z + (2 : ℤ) ^ 95 := by omega
  generalize z + (2 : ℤ) ^ 95 = y at h0 ⊢
  push_cast
  rw [Int.toNat_of_nonneg h0]

lemma three_digits (A : ℕ) (hA : A < 2 ^ 96) :
    ∑ t' ∈ Finset.range 3, (A / 2 ^ (32 * t') % 2 ^ 32) * 2 ^ (32 * t') = A := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.mul_zero, pow_zero,
    Nat.div_one, Nat.mul_one, show 32 * 2 = 64 by norm_num]
  omega

lemma packed_chans (M : ArithModel) {P : ModuliPlan} {cx : Bool} (hP : PlanOK P cx) (F : PairMat)
    (i p K : ℕ) (cj : Bool) (m : ℕ) (hm : m < P.nMod) (t : ℕ) (N : ℤ × ℤ)
    (hN : t < K → |N.1| < (2 : ℤ) ^ 95 ∧ |N.2| < (2 : ℤ) ^ 95 ∧
      packV M ((90 : ℕ) : ℤ) (F.entry i (p + t) 0) = u128 N.1 ∧
      (cx = true → packV M ((90 : ℕ) : ℤ) (F.entry i (p + t) 1) = u128 N.2)) :
    ChansC P m (packedResidues M P 90 F i p K cj m t)
      (if t < K then N.1 else 0) (if t < K then (if cj then -N.2 else N.2) else 0) := by
  have z0 : |(0 : ℤ)| < (2 : ℤ) ^ 95 := by rw [abs_zero]; positivity
  unfold packedResidues
  dsimp only
  by_cases hk : t < K
  · obtain ⟨h1, h2, h3, h4⟩ := hN hk
    have h2' : |(if cj then -N.2 else N.2)| < (2 : ℤ) ^ 95 := by
      split_ifs
      · rwa [abs_neg]
      · exact h2
    simp only [if_pos hk]
    have words : ∀ (z : ℤ) (_ : |z| < (2 : ℤ) ^ 95),
        ∑ t' ∈ Finset.range 3, offsetWord 3 (u128 z) t' * 2 ^ (32 * t') =
          (z + (2 : ℤ) ^ 95).toNat := by
      intro z hz
      rw [Finset.sum_congr rfl fun t' _ => by rw [(offset_dig hz t').1]]
      apply three_digits
      have h := abs_lt.mp hz
      have e96 : (2 : ℤ) ^ 95 + (2 : ℤ) ^ 95 = ((2 ^ 96 : ℕ) : ℤ) := by norm_num
      omega
    refine emit_chans hP hm _ _ _ _ h1 (fun _ => h2') (fun t' _ => ?_) (fun hc t' _ => ?_)
    · rw [if_neg (by simp), h3, words _ h1]
      exact dig_int h1 t'
    · have hcx : cx = true := by rw [← hP.cplx]; exact hc
      rw [h4 hcx, words _ h2]
      have hneg : negateWords (N.2 + (2 : ℤ) ^ 95).toNat = (-N.2 + (2 : ℤ) ^ 95).toNat := by
        unfold negateWords
        have h := abs_lt.mp h2
        have e96 : (2 : ℤ) ^ 95 + (2 : ℤ) ^ 95 = ((2 ^ 96 : ℕ) : ℤ) := by norm_num
        have hpos : 0 < (N.2 + (2 : ℤ) ^ 95).toNat := by omega
        have hlt : (N.2 + (2 : ℤ) ^ 95).toNat < 2 ^ 96 := by omega
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      cases hconj : cj
      · rw [if_neg (by simp)]
        simpa using dig_int h2 t'
      · rw [if_pos (by simp [hc]), hneg]
        have h2n : |(-N.2)| < (2 : ℤ) ^ 95 := by rwa [abs_neg]
        simpa using dig_int h2n t'
  · simp only [if_neg hk]
    have w0 : ∀ t' : ℕ, (offsetWord 3 0 t' : ℤ) =
        (0 + (2 : ℤ) ^ 95) / (2 : ℤ) ^ (32 * t') % (2 : ℤ) ^ 32 := by
      intro t'
      rw [(offset_dig z0 t').2]
      exact dig_int z0 t'
    exact emit_chans hP hm 0 0 _ _ z0 (fun _ => z0) (fun t' _ => w0 t') (fun _ t' _ => w0 t')

lemma read_chans (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) {P : ModuliPlan}
    {cx : Bool} (hP : PlanOK P cx) (F : PairMat) (i p q : ℕ) (cj : Bool)
    (hNR : ToIntegersNoReport M Lb (pieceRow cx F i p q) 90 (some 90))
    (m : ℕ) (hm : m < P.nMod) (t : ℕ) :
    let A := toIntegers M Lb (pieceRow cx F i p q) 90 (some 90) false cj
    ChansC P m (A.residues P m t)
      (if t < q - p then A.n (t * nParts cx) else 0)
      (if t < q - p then (if cj then -A.n (t * nParts cx + 1) else A.n (t * nParts cx + 1))
        else 0) := by
  intro A
  have h := rnd_102 M Lb (pieceRow cx F i p q) 90 (some 90) false cj hO (Or.inl rfl) hNR
  dsimp only at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hw⟩ := h
  have hW : nWords 90 = 3 := rfl
  have e95 : (32 * 3 - 1 : ℕ) = 95 := by norm_num
  rw [hW] at hw
  simp only [e95] at hw
  have hAc : A.cx = cx := rfl
  have hAb : A.bits = 90 := rfl
  have hVals : (pieceRow cx F i p q).nVals = (q - p) * nParts cx := rfl
  have hRcx : (pieceRow cx F i p q).cx = cx := rfl
  unfold RowInts.residues
  rw [hAc, hAb, hW]
  set z : ℕ → ℤ := fun a => if a < (pieceRow cx F i p q).nVals then
      (if (pieceRow cx F i p q).cx ∧ a % 2 = 1 ∧ cj then -A.n a else A.n a) else 0 with hz
  have hzw : ∀ a, |z a| < (2 : ℤ) ^ 95 ∧
      ∀ t' < 3, (A.word a t' : ℤ) = (z a + (2 : ℤ) ^ 95) / (2 : ℤ) ^ (32 * t') % (2 : ℤ) ^ 32 := by
    intro a
    refine ⟨?_, fun t' ht' => (hw a t' ht').2.2⟩
    obtain ⟨a1, a2, -⟩ := hw a 0 (by norm_num)
    have e96 : (2 : ℤ) ^ (32 * 3) = (2 : ℤ) ^ 95 + (2 : ℤ) ^ 95 := by norm_num
    rw [e96] at a2
    change 0 < z a + (2 : ℤ) ^ 95 at a1
    change z a + (2 : ℤ) ^ 95 < (2 : ℤ) ^ 95 + (2 : ℤ) ^ 95 at a2
    rw [abs_lt]; constructor <;> omega
  have idx : ∀ c < nParts cx, t * nParts cx + c < (q - p) * nParts cx ↔ t < q - p := by
    intro c hc
    constructor
    · intro h
      by_contra h'
      have := Nat.mul_le_mul_right (nParts cx) (Nat.le_of_not_lt h')
      omega
    · intro h
      have := Nat.mul_le_mul_right (nParts cx) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
  have hp1 : 0 < nParts cx := by unfold nParts; split_ifs <;> omega
  have zre : z (t * nParts cx) = if t < q - p then A.n (t * nParts cx) else 0 := by
    have h0 := idx 0 hp1
    rw [Nat.add_zero] at h0
    simp only [hz, hVals, hRcx, h0]
    split_ifs with h1 h2
    · exfalso
      have hc : cx = true := h2.1
      have e : nParts cx = 2 := by unfold nParts; rw [if_pos hc]
      have := h2.2.1
      rw [e] at this
      omega
    · rfl
    · rfl
  have zim : cx = true → z (t * nParts cx + 1) =
      if t < q - p then (if cj then -A.n (t * nParts cx + 1) else A.n (t * nParts cx + 1))
        else 0 := by
    intro hc
    have e : nParts cx = 2 := by unfold nParts; rw [if_pos hc]
    have h1 := idx 1 (by rw [e]; norm_num)
    have hodd : (t * nParts cx + 1) % 2 = 1 := by rw [e]; omega
    simp only [hz]
    rw [hVals, hRcx]
    by_cases ht : t < q - p
    · rw [if_pos (h1.mpr ht), if_pos ht]
      split_ifs with a b b
      · rfl
      · exact absurd a.2.2 b
      · exact absurd ⟨hc, hodd, b⟩ a
      · rfl
    · rw [if_neg (fun h => ht (h1.mp h)), if_neg ht]
  have h95 : ∀ t' < 3, (A.word (t * nParts cx) t' : ℤ) =
      (z (t * nParts cx) + (2 : ℤ) ^ 95) / (2 : ℤ) ^ (32 * t') % (2 : ℤ) ^ 32 :=
    fun t' ht' => (hzw _).2 t' ht'
  rw [← zre]
  by_cases hc : cx = true
  · rw [← zim hc]
    exact emit_chans hP hm _ _ _ _ (hzw _).1 (fun _ => (hzw _).1) h95
      (fun _ t' ht' => (hzw _).2 t' ht')
  · have hcf : P.cplx = false := by rw [hP.cplx]; simpa using hc
    have key := emit_chans hP hm (z (t * nParts cx)) 0 (A.word (t * nParts cx))
      (A.word (t * nParts cx + 1)) (hzw _).1 (fun h => by rw [hcf] at h; exact absurd h (by simp))
      h95 (fun h => by rw [hcf] at h; exact absurd h (by simp))
    intro ch hch
    have k := key ch hch
    have e : ∀ x y, chan P m x y ch = x := fun x y => by unfold chan; rw [if_pos hcf]
    rw [e] at k ⊢
    exact k

lemma chan_zero (P : ModuliPlan) (m ch : ℕ) : chan P m 0 0 ch = 0 := by
  unfold chan; split_ifs <;> simp

lemma chans_zero {P : ModuliPlan} {m : ℕ} {x : List ℤ} (hp : 2 ≤ P.modulus m)
    (h : ChansC P m x 0 0) (ch : ℕ) (hc : ch < nch P m) : x.getD ch 0 = 0 := by
  obtain ⟨-, -, c, d, e⟩ := h ch hc
  rw [chan_zero, Int.modEq_zero_iff_dvd] at e
  obtain ⟨q, hq⟩ := e
  rw [hq] at c d ⊢
  have hp' : (2 : ℤ) ≤ (P.modulus m : ℤ) := by exact_mod_cast hp
  have h2 : ((P.modulus m / 2 : ℕ) : ℤ) < (P.modulus m : ℤ) := by
    exact_mod_cast Nat.div_lt_self (by omega) (by norm_num)
  have h3 : 0 ≤ ((P.modulus m / 2 : ℕ) : ℤ) := Int.natCast_nonneg _
  rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
  · exfalso
    have : (P.modulus m : ℤ) * q ≤ (P.modulus m : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · rw [hq0, mul_zero]
  · exfalso
    have : (P.modulus m : ℤ) * 1 ≤ (P.modulus m : ℤ) * q :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

lemma modEq_sum (p : ℤ) (s : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ x ∈ s, f x ≡ g x [ZMOD p]) :
    ∑ x ∈ s, f x ≡ ∑ x ∈ s, g x [ZMOD p] := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

lemma list_sum_range (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma sum_chunks (f : ℕ → ℤ) (k w J : ℕ) :
    ∑ cq ∈ Finset.range J, ∑ t ∈ Finset.range (min k (cq * w + w) - cq * w), f (cq * w + t) =
      ∑ x ∈ Finset.range (min k (J * w)), f x := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, add_mul, one_mul]
    have e : min k (J * w + w) = min k (J * w) + (min k (J * w + w) - J * w) := by omega
    conv_rhs => rw [e, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.mp ht
    congr 1
    omega

lemma acc_res {P : ModuliPlan} {cx : Bool} (hP : PlanOK P cx) (neg : List ℕ) (w k J : ℕ)
    (hw : w ≤ 131056) (L R : ℕ → ResidueRow) (Na Nb : ℕ → ℤ × ℤ) (m : ℕ) (hm : m < P.nMod)
    (hL : ∀ cq < J, ∀ t, ChansC P m (L cq m t)
      (if t < min k (cq * w + w) - cq * w then Na (cq * w + t) else 0).1
      (if t < min k (cq * w + w) - cq * w then Na (cq * w + t) else 0).2)
    (hR : ∀ cq < J, ∀ t, ChansC P m (R cq m t)
      (if t < min k (cq * w + w) - cq * w then Nb (cq * w + t) else 0).1
      (if t < min k (cq * w + w) - cq * w then Nb (cq * w + t) else 0).2)
    (ch : ℕ) (hc : ch < nch P m) :
    let res := residueSum (P.modulus m) ((List.range J).map fun cq =>
      (List.range (padded128 (min k (cq * w + w) - cq * w))).map fun s =>
        ((L cq m s).getD ch 0,
          (negateColumns neg (cq * w) (min k (cq * w + w) - cq * w) (R cq) m s).getD ch 0))
    res < P.modulus m ∧ (res : ℤ) ≡ ∑ x ∈ Finset.range (min k (J * w)),
      chan P m (Na x).1 (Na x).2 ch *
        chan P m (LapRnd121Neg.sgnEntry neg 0 Nb x).1 (LapRnd121Neg.sgnEntry neg 0 Nb x).2 ch
      [ZMOD (P.modulus m : ℤ)] := by
  intro res
  have hp := plan_mod hP hm
  set f : ℕ → ℤ := fun x => chan P m (Na x).1 (Na x).2 ch *
    chan P m (LapRnd121Neg.sgnEntry neg 0 Nb x).1 (LapRnd121Neg.sgnEntry neg 0 Nb x).2 ch with hf
  have one : ∀ cq < J,
      let l := (List.range (padded128 (min k (cq * w + w) - cq * w))).map fun s =>
        ((L cq m s).getD ch 0,
          (negateColumns neg (cq * w) (min k (cq * w + w) - cq * w) (R cq) m s).getD ch 0)
      |(l.map fun t => t.1 * t.2).sum| ≤ 2 ^ 31 - 256 ∧
      (l.map fun t => t.1 * t.2).sum ≡
        ∑ t ∈ Finset.range (min k (cq * w + w) - cq * w), f (cq * w + t)
          [ZMOD (P.modulus m : ℤ)] := by
    intro cq hcq l
    set K := min k (cq * w + w) - cq * w with hK
    have hKw : K ≤ 131056 := by omega
    have hKp : K ≤ padded128 K := by unfold padded128 ceilDiv; omega
    set g : ℕ → ℤ := fun s => (L cq m s).getD ch 0 *
      (negateColumns neg (cq * w) K (R cq) m s).getD ch 0 with hg
    have esum : (l.map fun t => t.1 * t.2).sum = ∑ s ∈ Finset.range K, g s := by
      have e1 : (l.map fun t => t.1 * t.2) = (List.range (padded128 K)).map g := by
        simp only [l, List.map_map]; rfl
      rw [e1, list_sum_range]
      symm
      refine Finset.sum_subset (Finset.range_mono hKp) fun s _ hs => ?_
      have hs' : ¬ s < K := fun h => hs (Finset.mem_range.mpr h)
      have r0 := hR cq hcq s
      rw [← hK, if_neg hs'] at r0
      have e2 : negateColumns neg (cq * w) K (R cq) m s = R cq m s := by
        unfold negateColumns; rw [if_neg (fun h => hs' h.1)]
      simp only [hg, e2]
      rw [chans_zero hp.1 r0 ch hc, mul_zero]
    have term : ∀ s ∈ Finset.range K, |g s| ≤ 16384 ∧ g s ≡ f (cq * w + s)
        [ZMOD (P.modulus m : ℤ)] := by
      intro s hs
      have hs' := Finset.mem_range.mp hs
      have l0 := hL cq hcq s
      have r0 := hR cq hcq s
      rw [← hK, if_pos hs'] at l0 r0
      have lc := l0.toChans ch hc
      have rc : Chans P m (negateColumns neg (cq * w) K (R cq) m s)
          (LapRnd121Neg.sgnEntry neg 0 Nb (cq * w + s)).1
          (LapRnd121Neg.sgnEntry neg 0 Nb (cq * w + s)).2 := by
        unfold negateColumns LapRnd121Neg.sgnEntry
        rw [Nat.zero_add]
        by_cases hn : cq * w + s ∈ neg
        · rw [if_pos ⟨hs', hn⟩, if_pos hn]
          exact neg_chans hp.2.1 r0
        · rw [if_neg (fun h => hn h.2), if_neg hn]
          exact r0.toChans
      obtain ⟨a1, a2, a3⟩ := lc
      obtain ⟨b1, b2, b3⟩ := rc ch hc
      refine ⟨?_, a3.mul b3⟩
      have x1 : |(L cq m s).getD ch 0| ≤ 128 := abs_le.mpr ⟨a1, a2⟩
      have x2 : |(negateColumns neg (cq * w) K (R cq) m s).getD ch 0| ≤ 128 := abs_le.mpr ⟨b1, b2⟩
      simp only [hg, abs_mul]
      calc _ ≤ (128 : ℤ) * 128 := mul_le_mul x1 x2 (abs_nonneg _) (by norm_num)
        _ = 16384 := by norm_num
    rw [esum]
    refine ⟨?_, modEq_sum _ _ _ _ fun s hs => (term s hs).2⟩
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun s hs => (term s hs).1) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (K : ℤ) ≤ 131056 := by exact_mod_cast hKw
    have e : (2 : ℤ) ^ 31 - 256 = 2147483392 := by norm_num
    rw [e]; omega
  have h := sum_spec hp.1 hp.2.1 ((List.range J).map fun cq =>
      (List.range (padded128 (min k (cq * w + w) - cq * w))).map fun s =>
        ((L cq m s).getD ch 0,
          (negateColumns neg (cq * w) (min k (cq * w + w) - cq * w) (R cq) m s).getD ch 0)) (by
    intro l hl
    obtain ⟨cq, hcq, rfl⟩ := List.mem_map.mp hl
    exact (one cq (List.mem_range.mp hcq)).1)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [List.map_map, list_sum_range, ← sum_chunks f k w J]
  exact modEq_sum _ _ _ _ fun cq hcq => (one cq (Finset.mem_range.mp hcq)).2

lemma acc_step (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) {P : ModuliPlan}
    {cx : Bool} (hP : PlanOK P cx) (neg : List ℕ) (w k J : ℕ) (hw : w ≤ 131056)
    (L R : ℕ → ResidueRow) (Na Nb : ℕ → ℤ × ℤ)
    (hreal : cx = false → ∀ x, (Na x).2 = 0 ∧ (Nb x).2 = 0)
    (hL : ∀ cq < J, ∀ m < P.nMod, ∀ t, ChansC P m (L cq m t)
      (if t < min k (cq * w + w) - cq * w then Na (cq * w + t) else 0).1
      (if t < min k (cq * w + w) - cq * w then Na (cq * w + t) else 0).2)
    (hR : ∀ cq < J, ∀ m < P.nMod, ∀ t, ChansC P m (R cq m t)
      (if t < min k (cq * w + w) - cq * w then Nb (cq * w + t) else 0).1
      (if t < min k (cq * w + w) - cq * w then Nb (cq * w + t) else 0).2)
    (hAsq : ∑ x ∈ Finset.range (min k (J * w)), (((Na x).1 : ℝ) ^ 2 + ((Na x).2 : ℝ) ^ 2) ≤
      ((2 : ℝ) ^ (90 : ℤ)) ^ 2)
    (hBsq : ∑ x ∈ Finset.range (min k (J * w)), (((Nb x).1 : ℝ) ^ 2 + ((Nb x).2 : ℝ) ^ 2) ≤
      ((2 : ℝ) ^ (90 : ℤ)) ^ 2)
    (t : ℕ) (ht : t ≤ 2 ^ 24) (C : PairEntry) (hC : StateOK cx t C) (o : ℕ → CrtOut)
    (ho : ∀ c, o c = reconstructEntry M Lb P 90 (fun m ch => residueSum (P.modulus m)
      ((List.range J).map fun cq =>
        (List.range (padded128 (min k (cq * w + w) - cq * w))).map fun s =>
          ((L cq m s).getD ch 0,
            (negateColumns neg (cq * w) (min k (cq * w + w) - cq * w) (R cq) m s).getD ch 0))) C c)
    (hfail : ∀ c < nParts cx, ¬ (o c).fail) :
    Step cx C (fun c => ((o c).outHi, (o c).outLo))
      (∑ x ∈ Finset.range (min k (J * w)), (sg neg x : ℂ) * LapRnd121Entry.cz (Na x) *
        LapRnd121Entry.cz (Nb x) * (((2 : ℝ) ^ (-180 : ℤ) : ℝ) : ℂ)) := by
  set Kt := min k (J * w) with hKt
  set Ns := LapRnd121Neg.sgnEntry neg 0 Nb with hNs
  set z := ∑ x ∈ Finset.range Kt, (sg neg x : ℂ) * LapRnd121Entry.cz (Na x) *
    LapRnd121Entry.cz (Nb x) * (((2 : ℝ) ^ (-180 : ℤ) : ℝ) : ℂ) with hz
  have hNsre : cx = false → ∀ x, (Na x).2 = 0 ∧ (Ns x).2 = 0 := by
    intro h x
    refine ⟨(hreal h x).1, ?_⟩
    simp only [hNs, LapRnd121Neg.sgnEntry]
    split_ifs <;> simp [(hreal h x).2]
  have hzD : z = (⟨(Rnd2aA.dotIntPart Kt Na Ns false : ℝ), (Rnd2aA.dotIntPart Kt Na Ns true : ℝ)⟩ : ℂ)
      * (((2 : ℝ) ^ (-180 : ℤ) : ℝ) : ℂ) := by
    have hsum_eq : (⟨(Rnd2aA.dotIntPart Kt Na Ns false : ℝ),
        (Rnd2aA.dotIntPart Kt Na Ns true : ℝ)⟩ : ℂ) =
        ∑ x ∈ Finset.range Kt, (⟨((Na x).1 : ℝ), ((Na x).2 : ℝ)⟩ : ℂ) *
          (⟨((Ns x).1 : ℝ), ((Ns x).2 : ℝ)⟩ : ℂ) := by
      apply Complex.ext <;> simp [Rnd2aA.dotIntPart, Complex.re_sum, Complex.im_sum]
    rw [hsum_eq, Finset.sum_mul, hz]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hs : (⟨((Ns x).1 : ℝ), ((Ns x).2 : ℝ)⟩ : ℂ) = (sg neg x : ℂ) * LapRnd121Entry.cz (Nb x) := by
      simp only [hNs, LapRnd121Neg.sgnEntry, sg, Nat.zero_add]
      unfold LapRnd121Entry.cz
      split_ifs <;> apply Complex.ext <;> simp
    rw [hs]
    unfold LapRnd121Entry.cz
    ring
  have hzpart : ∀ c < 2, LapRnd121Hist.part c z =
      (Rnd2aA.dotIntPart Kt Na Ns (decide (c = 1)) : ℝ) * (2 : ℝ) ^ (-180 : ℤ) := by
    intro c hc
    rw [hzD]
    unfold LapRnd121Hist.part
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [if_pos rfl, Complex.re_mul_ofReal]; rfl
    · rw [if_neg (by norm_num), Complex.im_mul_ofReal]; rfl
  have h2 : nParts cx ≤ 2 := by unfold nParts; split_ifs <;> omega
  have p90 := pow2i_eq 90 (by norm_num) (by norm_num)
  have a1 : (pow2i 90).IsFin := by rw [p90]; trivial
  have a2 : (pow2i 90).val = (2 : ℝ) ^ (90 : ℤ) := by rw [p90]; rfl
  have a3 : 0 ≤ (pow2i 90).val := by rw [a2]; positivity
  have a4 : (pow2i 90).val ≤ (2 : ℝ) ^ (90 : ℕ) := by rw [a2]; exact le_of_eq (zpow_natCast _ 90)
  have hAsq' : ∑ x ∈ Finset.range Kt, (((Na x).1 : ℝ) ^ 2 + ((Na x).2 : ℝ) ^ 2) ≤
      (pow2i 90).val ^ 2 := by rw [a2]; exact hAsq
  have hBsq' : ∑ x ∈ Finset.range Kt, (((Ns x).1 : ℝ) ^ 2 + ((Ns x).2 : ℝ) ^ 2) ≤
      (pow2i 90).val ^ 2 := by
    rw [a2]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) hBsq
    simp only [hNs, LapRnd121Neg.sgnEntry]
    split_ifs <;> simp
  set res : ℕ → ℕ → ℕ := fun m ch => residueSum (P.modulus m)
      ((List.range J).map fun cq =>
        (List.range (padded128 (min k (cq * w + w) - cq * w))).map fun s =>
          ((L cq m s).getD ch 0,
            (negateColumns neg (cq * w) (min k (cq * w + w) - cq * w) (R cq) m s).getD ch 0))
    with hres
  have acc : ∀ m < P.nMod, ∀ ch < nch P m, res m ch < P.modulus m ∧ (res m ch : ℤ) ≡
      ∑ x ∈ Finset.range Kt, chan P m (Na x).1 (Na x).2 ch * chan P m (Ns x).1 (Ns x).2 ch
        [ZMOD (P.modulus m : ℤ)] := fun m hm ch hc =>
    acc_res hP neg w k J hw L R Na Nb m hm (fun cq hcq => hL cq hcq m hm)
      (fun cq hcq => hR cq hcq m hm) ch hc
  have hres' : ∀ m < P.nMod,
      let p := P.modulus m
      let j : ℤ := P.rootJ m
      let reN := Rnd2aA.dotIntPart Kt Na Ns false
      let imN := Rnd2aA.dotIntPart Kt Na Ns true
      if P.cplx = false then res m 0 < p ∧ (res m 0 : ℤ) ≡ reN [ZMOD p]
      else if P.kind m = 1 then
        res m 0 < p ∧ res m 1 < p ∧ (res m 0 : ℤ) ≡ reN + j * imN [ZMOD p] ∧
          (res m 1 : ℤ) ≡ reN - j * imN [ZMOD p]
      else res m 0 < p ∧ res m 1 < p ∧ res m 2 < p ∧
        (res m 0 : ℤ) ≡ ∑ x ∈ Finset.range Kt, (Na x).1 * (Ns x).1 [ZMOD p] ∧
        (res m 1 : ℤ) ≡ ∑ x ∈ Finset.range Kt, (Na x).2 * (Ns x).2 [ZMOD p] ∧
        (res m 2 : ℤ) ≡ ∑ x ∈ Finset.range Kt, ((Na x).1 + (Na x).2) * ((Ns x).1 + (Ns x).2)
          [ZMOD p] := by
    intro m hm
    dsimp only
    by_cases hr : P.cplx = false
    · rw [if_pos hr]
      have hcf : cx = false := by rw [← hP.cplx]; exact hr
      have h := acc m hm 0 (by unfold nch; rw [if_pos hr]; norm_num)
      refine ⟨h.1, h.2.trans (modEq_of_eq ?_)⟩
      unfold Rnd2aA.dotIntPart
      rw [if_neg (by simp)]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold chan
      rw [if_pos hr, if_pos hr, (hNsre hcf x).1, zero_mul, sub_zero]
    · rw [if_neg hr]
      have hct : P.cplx = true := by revert hr; cases P.cplx <;> simp
      by_cases hk : P.kind m = 1
      · rw [if_pos hk]
        have hn : nch P m = 2 := by unfold nch; rw [if_neg hr, if_pos hk]
        have h0 := acc m hm 0 (by rw [hn]; norm_num)
        have h1 := acc m hm 1 (by rw [hn]; norm_num)
        have hj := (plan_mod hP hm).2.2 hct hk
        set j : ℤ := (P.rootJ m : ℤ) with hjdef
        have eRe : Rnd2aA.dotIntPart Kt Na Ns false =
            ∑ x ∈ Finset.range Kt, ((Na x).1 * (Ns x).1 - (Na x).2 * (Ns x).2) := by
          unfold Rnd2aA.dotIntPart; rw [if_neg (by simp)]
        have eIm : Rnd2aA.dotIntPart Kt Na Ns true =
            ∑ x ∈ Finset.range Kt, ((Na x).1 * (Ns x).2 + (Na x).2 * (Ns x).1) := by
          unfold Rnd2aA.dotIntPart; rw [if_pos rfl]
        have key : ∀ e : ℤ, e * e ≡ 1 [ZMOD (P.modulus m : ℤ)] → e = 1 ∨ e = -1 →
            ∑ x ∈ Finset.range Kt, ((Na x).1 + e * j * (Na x).2) * ((Ns x).1 + e * j * (Ns x).2) ≡
              Rnd2aA.dotIntPart Kt Na Ns false + e * j * Rnd2aA.dotIntPart Kt Na Ns true
                [ZMOD (P.modulus m : ℤ)] := by
          intro e _ he
          have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
          rw [eRe, eIm, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine modEq_sum _ _ _ _ fun x _ => ?_
          have hd : ((Na x).1 + e * j * (Na x).2) * ((Ns x).1 + e * j * (Ns x).2) -
              ((Na x).1 * (Ns x).1 - (Na x).2 * (Ns x).2 +
                e * j * ((Na x).1 * (Ns x).2 + (Na x).2 * (Ns x).1)) =
              (j * j + 1) * ((Na x).2 * (Ns x).2) := by
            linear_combination (j * j * (Na x).2 * (Ns x).2) * he2
          have h0' : (j * j + 1) * ((Na x).2 * (Ns x).2) ≡ 0 [ZMOD (P.modulus m : ℤ)] := by
            have := hj.mul_right ((Na x).2 * (Ns x).2)
            rwa [zero_mul] at this
          rw [← hd] at h0'
          have := h0'.add_right ((Na x).1 * (Ns x).1 - (Na x).2 * (Ns x).2 +
                e * j * ((Na x).1 * (Ns x).2 + (Na x).2 * (Ns x).1))
          simpa only [sub_add_cancel, zero_add] using this
        refine ⟨h0.1, h1.1, h0.2.trans ?_, h1.2.trans ?_⟩
        · have e0 : ∀ a b : ℤ, chan P m a b 0 = a + 1 * j * b := fun a b => by
            unfold chan; rw [if_neg hr, if_pos hk, if_pos rfl, one_mul]
          rw [Finset.sum_congr rfl fun x _ => by rw [e0, e0]]
          have := key 1 (modEq_of_eq (by norm_num)) (Or.inl rfl)
          simpa only [one_mul] using this
        · have e1 : ∀ a b : ℤ, chan P m a b 1 = a + (-1) * j * b := fun a b => by
            unfold chan; rw [if_neg hr, if_pos hk, if_neg (by norm_num)]; ring
          rw [Finset.sum_congr rfl fun x _ => by rw [e1, e1]]
          have := key (-1) (modEq_of_eq (by norm_num)) (Or.inr rfl)
          refine this.trans (modEq_of_eq (by ring))
      · rw [if_neg hk]
        have hn : nch P m = 3 := by unfold nch; rw [if_neg hr, if_neg hk]
        have h0 := acc m hm 0 (by rw [hn]; norm_num)
        have h1 := acc m hm 1 (by rw [hn]; norm_num)
        have h2' := acc m hm 2 (by rw [hn]; norm_num)
        have e0 : ∀ a b : ℤ, chan P m a b 0 = a := fun a b => by
          unfold chan; rw [if_neg hr, if_neg hk, if_pos rfl]
        have e1 : ∀ a b : ℤ, chan P m a b 1 = b := fun a b => by
          unfold chan; rw [if_neg hr, if_neg hk, if_neg (by norm_num), if_pos rfl]
        have e2 : ∀ a b : ℤ, chan P m a b 2 = a + b := fun a b => by
          unfold chan; rw [if_neg hr, if_neg hk, if_neg (by norm_num), if_neg (by norm_num)]
        refine ⟨h0.1, h1.1, h2'.1, h0.2.trans (modEq_of_eq ?_), h1.2.trans (modEq_of_eq ?_),
          h2'.2.trans (modEq_of_eq ?_)⟩
        · exact Finset.sum_congr rfl fun x _ => by rw [e0, e0]
        · exact Finset.sum_congr rfl fun x _ => by rw [e1, e1]
        · exact Finset.sum_congr rfl fun x _ => by rw [e2, e2]
  have hrow : ∀ c < nParts cx,
      (o c).outHi.IsFin ∧ (o c).outLo.IsFin ∧
        |(o c).outHi.val + (o c).outLo.val - ((C c).1.val + (C c).2.val - LapRnd121Hist.part c z)| ≤
          (6 / 5 : ℝ) * u ^ 2 * |(o c).outHi.val| +
            (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |LapRnd121Hist.part c z| + |(C c).1.val| +
              |(C c).2.val|) ∧
        |(o c).outLo.val| ≤ u * |(o c).outHi.val| := by
    intro c hc
    obtain ⟨s1, s2, s3, s4⟩ := LapRnd121Hist.state_pre hC ht c hc
    have eo : o c = crtFinish M Lb P (accumulateDigits M P res (decide (c = 1)))
        (M.mul_ru (M.mul_ru (pow2i 90) (pow2i 90)) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
        (M.mul_rn float64One.neg (pow2i (-90))) (pow2i (-90)) (C c).1 (C c).2 := by
      rw [ho c, mul_ru_pow]
      unfold reconstructEntry minusOne
      rfl
    have h := LapRnd118D.dot_to_pair M Lb P cx Kt res Na Ns (pow2i 90) (pow2i 90) C c hO hP.tests
      hP.kinds hP.cplx hP.bits hNsre hres' a1 a3 a4 a1 a3 a4 hAsq' hBsq' hc s1 s2 s3 s4 (o c) eo
      (hfail c hc) _ rfl
    obtain ⟨-, a, b, d, e⟩ := h
    have hp : LapRnd121Hist.part c z =
        (Rnd2aA.dotIntPart Kt Na Ns (decide (c = 1)) : ℝ) * (2 : ℝ) ^ (-180 : ℤ) :=
      hzpart c (lt_of_lt_of_le hc h2)
    have e1 : -((Rnd2aA.dotIntPart Kt Na Ns (decide (c = 1)) : ℤ) : ℝ) * (2 : ℝ) ^ (-180 : ℤ) =
        -LapRnd121Hist.part c z := by rw [hp]; ring
    rw [e1] at d
    rw [abs_neg, ← sub_eq_add_neg] at d
    exact ⟨a, b, d, e⟩
  refine ⟨?_, ?_, hrow⟩
  · have hd := LapRnd118D.dot_norm Kt Na Ns (pow2i 90).val (pow2i 90).val a3 a3 hAsq' hBsq'
    rw [hzD, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right hd (by positivity)) (le_of_eq ?_)
    rw [a2, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  · intro hcx
    have him : Rnd2aA.dotIntPart Kt Na Ns true = 0 := by
      unfold Rnd2aA.dotIntPart
      rw [if_pos rfl]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [(hNsre hcx x).1, (hNsre hcx x).2]; ring
    rw [hzD, him, Complex.im_mul_ofReal]
    simp

end NSOrbit.LapRnd123Res
