import Audit.holds.EnclosuresCellChain
import Audit.holds.EnclosuresCellTable
import Audit.holds.EnclosuresCellVertex

/-!
# `holds/enclosures.py`, `HoldErrors.cell`: what a run holds

Helper file of `enclosures.lean`. What one run of lines 316-336 holds (`run_facts`, `out_facts`), the raised moduli of
two runs, and the values and majorants of one derivative against the exact ones.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.enclosures.celltree

namespace holds.enclosures.cellproof

variable (M : ArithModel) {p K k : ℕ} {A : CellArgs p K k}
  {X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ} {H : Fin 2 → ℝ}

/-! ## What a run holds -/

structure RunFacts (A : CellArgs p K k) (f : Fin 2) (a : Fin K) (R : CellRun p k) : Prop where
  T : ∀ v side, R.T v side ∈ scaled M A (order f (A.mean a) side) side
  raised : ∀ h, ∃ w ∈ raised_moduli (k := .complex) (fun q : Fin (p + 2) × Fin (p + 2) => A.g f a h q.1 q.2)
    (lit M (1 / 10 ^ 80)), ∀ m n, R.raised h m n = w (m, n)
  A1 : ∀ h r c, CheckedSigned (fun s => Float64Val.abs (R.T false 0 r s)) (fun s => R.raised h s c) (R.A1 h r c)
  Atil : ∀ h r c, CheckedSigned (R.A1 h r) (fun i => Float64Val.abs (R.T false 1 c i)) (R.Atil h r c)
  C1 : ∀ h r c, RealComplexEntry (R.T true 0 r) (fun s => A.g f a h s c) (R.C1 h r c)
  C : ∀ h r c, RealComplexEntry (R.T true 1 c) (fun i => R.C1 h r i) (R.C h r c)

lemma run_facts {f : Fin 2} {a : Fin K} {R : CellRun p k} (h : R ∈ majorants_and_values M A f a) :
    RunFacts M A f a R := by
  unfold majorants_and_values at h
  obtain ⟨T, hT, h⟩ := Prog.mem_bind.1 h
  obtain ⟨raised, hr, h⟩ := Prog.mem_bind.1 h
  obtain ⟨A1, h1, h⟩ := Prog.mem_bind.1 h
  obtain ⟨Atil, h2, h⟩ := Prog.mem_bind.1 h
  obtain ⟨C1, h3, h⟩ := Prog.mem_bind.1 h
  obtain ⟨C, h4, h⟩ := Prog.mem_bind.1 h
  rw [Prog.mem_pure] at h
  subst h
  refine ⟨fun v side => Prog.mem_each.1 (Prog.mem_each.1 hT v) side, fun h => ?_,
    fun h => Prog.mem_any.1 (Prog.mem_each.1 h1 h), fun h => Prog.mem_any.1 (Prog.mem_each.1 h2 h),
    fun h => Prog.mem_any.1 (Prog.mem_each.1 h3 h), fun h => Prog.mem_any.1 (Prog.mem_each.1 h4 h)⟩
  obtain ⟨w, hw, e⟩ := Prog.mem_bind.1 (Prog.mem_each.1 hr h)
  rw [Prog.mem_pure] at e
  exact ⟨w, hw, fun m n => congrFun (congrFun e m) n⟩

structure OutFacts (A : CellArgs p K k) (R : CellRun p k) (jet : ℕ × ℕ) (out : CellOut p k) : Prop where
  Dv0 : out.Dv 0 ∈ power M A 0 jet.1
  Dv1 : out.Dv 1 ∈ power M A 1 jet.2
  De0 : out.De 0 ∈ power M A 0 jet.1
  De1 : out.De 1 ∈ power M A 1 jet.2
  V : ∃ V1 : Fin k → Fin (p + 2) → Fin (p + 2) → ComplexF,
    (∀ h r c, RealComplexEntry (out.Dv 0 r) (fun j => R.C h j c) (V1 h r c)) ∧
    (∀ h r c, RealComplexEntry (out.Dv 1 c) (fun j => V1 h r j) (out.V h r c))
  E1 : ∀ h r c, CheckedSigned (out.De 0 r) (fun j => R.Atil h j c) (out.E1 h r c)
  E2 : ∀ h r c, CheckedSigned (out.E1 h r) (fun j => out.De 1 c j) (out.E2 h r c)
  E : ∀ h m n, out.E h m n = M.mul_rn (out.E2 h m n) (lit M (1 / 10 ^ 13))
  last : ∃ r1 ∈ raised_moduli (k := .complex)
      (fun q : Fin k × Fin (p + 2) × Fin (p + 2) => out.V q.1 q.2.1 q.2.2) (lit M (1 / 10 ^ 100)),
    ∃ r2 ∈ raised_moduli (k := .real) (fun q : Fin k × Fin (p + 2) × Fin (p + 2) =>
        M.add_rn (r1 (q.1, q.2.1, q.2.2)) (M.mul_rn (lit M (10 ^ 9)) (out.E q.1 q.2.1 q.2.2)))
      (lit M (1 / 10 ^ 100)),
    (∀ h m n, out.square h m n = M.mul_rn (r2 (h, m, n)) (r2 (h, m, n))) ∧
    ∃ total : Fin (p + 2) → Fin (p + 2) → Float64Val,
      (∀ m n, total m n ∈ torch.sum M (fun h => out.square h m n)) ∧
      (∀ m n, out.bounds m n = M.mul_rn (M.sqrt_rn (total m n)) (M.add_rn float64One (lit M (1 / 10 ^ 12))))

lemma out_facts {R : CellRun p k} {jet : ℕ × ℕ} {out : CellOut p k} (h : out ∈ derivatives M A R jet) :
    OutFacts M A R jet out := by
  unfold derivatives at h
  dsimp only at h
  obtain ⟨Dv, hDv, h⟩ := Prog.mem_bind.1 h
  obtain ⟨V1, hV1, h⟩ := Prog.mem_bind.1 h
  obtain ⟨V, hV, h⟩ := Prog.mem_bind.1 h
  obtain ⟨De, hDe, h⟩ := Prog.mem_bind.1 h
  obtain ⟨E1, hE1, h⟩ := Prog.mem_bind.1 h
  obtain ⟨E2, hE2, h⟩ := Prog.mem_bind.1 h
  obtain ⟨r1, hr1, h⟩ := Prog.mem_bind.1 h
  obtain ⟨r2, hr2, h⟩ := Prog.mem_bind.1 h
  obtain ⟨total, ht, h⟩ := Prog.mem_bind.1 h
  rw [Prog.mem_pure] at h
  subst h
  exact ⟨Prog.mem_each.1 hDv 0, Prog.mem_each.1 hDv 1, Prog.mem_each.1 hDe 0, Prog.mem_each.1 hDe 1,
    ⟨V1, fun h => Prog.mem_any.1 (Prog.mem_each.1 hV1 h), fun h => Prog.mem_any.1 (Prog.mem_each.1 hV h)⟩,
    fun h => Prog.mem_any.1 (Prog.mem_each.1 hE1 h), fun h => Prog.mem_any.1 (Prog.mem_each.1 hE2 h),
    fun _ _ _ => rfl,
    ⟨r1, hr1, r2, hr2, fun _ _ _ => rfl, total, fun m n => Prog.mem_each.1 (Prog.mem_each.1 ht m) n,
      fun _ _ => rfl⟩⟩

/-! ## The raised moduli of two runs -/

lemma clamp_val {x y : Float64Val} (hx : x.IsFin) (hy : y.IsFin) : (clamp_floor x y).val = max x.val y.val := by
  obtain ⟨a, ha, rfl⟩ := exists_finite_of_isFin hx
  obtain ⟨b, hb, rfl⟩ := exists_finite_of_isFin hy
  unfold clamp_floor
  split_ifs with h
  · change a < b at h
    exact (max_eq_right h.le).symm
  · change ¬a < b at h
    exact (max_eq_left (not_lt.1 h)).symm

lemma raised_close {ι : Type} (z : ι → ComplexF) {w w' : ι → Float64Val}
    (h : w ∈ raised_moduli (k := .complex) z (lit M (1 / 10 ^ 80)))
    (h' : w' ∈ raised_moduli (k := .complex) z (lit M (1 / 10 ^ 80))) (i : ι) (zf : ComplexF.IsFin (z i))
    (size : ‖ComplexF.val (z i)‖ ≤ 10 ^ 21) : (w' i).val ≤ (1 + 11 * u) * (w i).val := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  obtain ⟨ff, flo, _⟩ := floor80 M
  have w0 : 0 ≤ (w i).val := val_nonneg (raised_value M z h i zf).1
  have w'0 : 0 ≤ (w' i).val := val_nonneg (raised_value M z h' i zf).1
  by_cases z0 : ComplexF.val (z i) = 0
  · rw [(raised_value M z h' i zf).2.2.1 z0, val_float64Zero]
    exact mul_nonneg (by linarith) w0
  have big : ‖ComplexF.val (z i)‖ ≤ omegaMax / 2 := by
    refine size.trans ?_
    have h1 : (2 : ℝ) ^ (100 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
    have h2 : (2 : ℝ) * 10 ^ 21 ≤ 2 ^ (100 : ℤ) := by norm_num
    linarith
  have get : ∀ v : ι → Float64Val, v ∈ raised_moduli (k := .complex) z (lit M (1 / 10 ^ 80)) →
      ∃ s : Float64Val, s.IsFin ∧ v i = clamp_floor s (lit M (1 / 10 ^ 80)) ∧
        ((2 : ℝ) ^ (-1022 : ℤ) ≤ ‖ComplexF.val (z i)‖ →
          |s.val - ‖ComplexF.val (z i)‖| ≤ (5 * u + 4 * u ^ 2) * ‖ComplexF.val (z i)‖) ∧
        (‖ComplexF.val (z i)‖ < (2 : ℝ) ^ (-1022 : ℤ) → |s.val - ‖ComplexF.val (z i)‖| ≤ 3 * etaMin) := by
    intro v hv
    obtain ⟨s, hs, e⟩ := Prog.mem_bind.1 (Prog.mem_each.1 hv i)
    rw [Prog.mem_pure] at e
    change NonNegOrInf s ∧ _ ∧ _ ∧ _ ∧ _ at hs
    obtain ⟨_, _, sfin, srel, ssmall⟩ := hs
    have sf := sfin zf big
    refine ⟨s, sf, ?_, srel sf, ssmall sf⟩
    rw [e, if_neg]
    exact fun c => z0 c.2
  obtain ⟨s, sf, es, rel, small⟩ := get w h
  obtain ⟨s', sf', es', rel', small'⟩ := get w' h'
  rw [es, es', clamp_val sf ff, clamp_val sf' ff]
  set f := (lit M (1 / 10 ^ 80)).val with hf
  have f0 : 0 < f := lt_of_lt_of_le (zpow_pos two_pos _) flo
  have m0 : 0 ≤ max s.val f := le_trans f0.le (le_max_right _ _)
  have grow : max s.val f ≤ (1 + 11 * u) * max s.val f := le_mul_of_one_le_left m0 (by linarith)
  refine max_le ?_ ((le_max_right s.val f).trans grow)
  by_cases t : (2 : ℝ) ^ (-1022 : ℤ) ≤ ‖ComplexF.val (z i)‖
  · have a := rel t
    have b := rel' t
    rw [abs_le] at a b
    set v := ‖ComplexF.val (z i)‖ with hv
    have v0 : 0 ≤ v := norm_nonneg _
    have num : 1 + (5 * u + 4 * u ^ 2) ≤ (1 + 11 * u) * (1 - (5 * u + 4 * u ^ 2)) := by unfold u; norm_num
    have h1 := mul_le_mul_of_nonneg_right num v0
    have h2 := mul_le_mul_of_nonneg_left (show (1 - (5 * u + 4 * u ^ 2)) * v ≤ s.val by linarith [a.1])
      (show 0 ≤ 1 + 11 * u by linarith)
    have h3 := mul_le_mul_of_nonneg_left (le_max_left s.val f) (show 0 ≤ 1 + 11 * u by linarith)
    have e : (1 + 11 * u) * (1 - (5 * u + 4 * u ^ 2)) * v = (1 + 11 * u) * ((1 - (5 * u + 4 * u ^ 2)) * v) := by ring
    linarith [b.2]
  · have b := small' (not_le.1 t)
    rw [abs_le] at b
    have tiny : ‖ComplexF.val (z i)‖ + 3 * etaMin ≤ f := by
      have h1 := not_le.1 t
      have h2 : etaMin ≤ (2 : ℝ) ^ (-1022 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      have h3 : (4 : ℝ) * 2 ^ (-1022 : ℤ) ≤ 2 ^ (-300 : ℤ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      linarith
    have : s'.val ≤ f := by linarith [b.2]
    exact this.trans ((le_max_right s.val f).trans grow)

/-! ## The data of one run -/

noncomputable def stab (A : CellArgs p K k) (X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ) (H : Fin 2 → ℝ)
    (f : Fin 2) (a : Fin K) (side : Fin 2) : Fin (p + 2) → Fin (p + 2) → ℝ :=
  scaledExact A X H (order f (A.mean a) side) side

noncomputable def tabs (A : CellArgs p K k) (X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ) (H : Fin 2 → ℝ)
    (f : Fin 2) (a : Fin K) (side : Fin 2) : Fin (p + 2) → Fin (p + 2) → ℝ :=
  fun r m => |stab A X H f a side r m|

def Pm {p k : ℕ} (R : CellRun p k) (h : Fin k) : Fin (p + 2) → Fin (p + 2) → ℝ := fun r c => (R.raised h r c).val

lemma n49 (facts : CellFacts M A X H) : p + 2 ≤ 49 := by have := facts.p_hi; omega

lemma coeff_eq (jet : ℕ × ℕ) (f : Fin 2) (a : Fin K) (h : Fin k) (m n : Fin (p + 2)) :
    coefficientExact A X H jet f a h m n
      = c4 (Dr p H 0 jet.1) (Dr p H 1 jet.2) (stab A X H f a 0) (stab A X H f a 1)
          (fun r c => (A.g f a h r c).val) m n := by
  unfold coefficientExact c4 c3 c2 c1 Dr stab
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma signs (facts : CellFacts M A X H) (jet : ℕ × ℕ) (hj : jet.1 + jet.2 ≤ 2) (f : Fin 2) (a : Fin K)
    {R : CellRun p k} {out : CellOut p k} (of : OutFacts M A R jet out) :
    Signs (Dr p H 0 jet.1) (Dr p H 1 jet.2) (tabs A X H f a 0) (tabs A X H f a 1) := by
  refine ⟨fun r c => ?_, fun r c => ?_, fun _ _ => abs_nonneg _, fun _ _ => abs_nonneg _⟩
  · exact (power_value M facts 0 _ (by omega) of.Dv0 r c).2.1
  · exact (power_value M facts 1 _ (by omega) of.Dv1 r c).2.1

lemma tabV (facts : CellFacts M A X H) {f : Fin 2} {a : Fin K} {R : CellRun p k} (rf : RunFacts M A f a R)
    (side : Fin 2) : TabV (R.T true side) (stab A X H f a side) :=
  ⟨fun r q fin => (table_value M facts (rf.T true side) r q).1 fin⟩

lemma derV (facts : CellFacts M A X H) (side : Fin 2) (e : ℕ) (he : e ≤ 2)
    {D : Fin (p + 2) → Fin (p + 2) → Float64Val} (h : D ∈ power M A side e) : DerV D (Dr p H side e) e :=
  ⟨he, fun r q fin => (power_value M facts side e he h r q).2.2.1 fin⟩

lemma abs_nni (x : Float64Val) : NonNegOrInf (Float64Val.abs x) :=
  ⟨by cases x <;> simp [Float64Val.abs], fun _ => by rw [val_abs]; exact abs_nonneg _⟩

lemma tabA (facts : CellFacts M A X H) {f : Fin 2} {a : Fin K} {R : CellRun p k} (rf : RunFacts M A f a R)
    (side : Fin 2) : TabA (fun r c => Float64Val.abs (R.T false side r c)) (tabs A X H f a side) := by
  refine ⟨fun r q => abs_nni _, fun r q fin => ?_⟩
  have e := (table_value M facts (rf.T false side) r q).1 (isFin_abs_iff.1 fin)
  have h := (abs_abs_sub_abs_le_abs_sub _ _).trans e
  rw [val_abs]
  unfold tabs stab
  rw [abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma raised_run (facts : CellFacts M A X H) {f : Fin 2} {a : Fin K} {R : CellRun p k} (rf : RunFacts M A f a R)
    (h : Fin k) (s i : Fin (p + 2)) :
    NonNegOrInf (R.raised h s i) ∧ (R.raised h s i).IsFin ∧ (R.raised h s i).val ≤ 2 ^ (71 : ℤ) ∧
      ‖(A.g f a h s i).val‖ ≤ (1 + 8 * u) * Pm R h s i ∧
      ((A.g f a h s i).val = 0 → R.raised h s i = float64Zero) := by
  obtain ⟨w, hw, e⟩ := rf.raised h
  obtain ⟨gf, size⟩ := facts.coefficients f a h s i
  have v := raised_value M (fun q : Fin (p + 2) × Fin (p + 2) => A.g f a h q.1 q.2) hw (s, i) gf
  obtain ⟨nn, low, zero, cap⟩ := v
  obtain ⟨wf, wc⟩ := cap size
  unfold Pm
  rw [e s i]
  exact ⟨nn, wf, wc, low wf, zero⟩

lemma raised_two (facts : CellFacts M A X H) {f : Fin 2} {a : Fin K} {R R' : CellRun p k}
    (rf : RunFacts M A f a R) (rf' : RunFacts M A f a R') (h : Fin k) (s i : Fin (p + 2)) :
    Pm R' h s i ≤ (1 + 11 * u) * Pm R h s i := by
  obtain ⟨w, hw, e⟩ := rf.raised h
  obtain ⟨w', hw', e'⟩ := rf'.raised h
  obtain ⟨gf, size⟩ := facts.coefficients f a h s i
  unfold Pm
  rw [e s i, e' s i]
  exact raised_close M (fun q : Fin (p + 2) × Fin (p + 2) => A.g f a h q.1 q.2) hw hw' (s, i) gf size

/-! ## The values and the majorants of one derivative -/

/-- The exact majorant of one run. -/
noncomputable def Sm (A : CellArgs p K k) (X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ) (H : Fin 2 → ℝ)
    (jet : ℕ × ℕ) (f : Fin 2) (a : Fin K) (R : CellRun p k) (h : Fin k) (m n : Fin (p + 2)) : ℝ :=
  S4 (Dr p H 0 jet.1) (Dr p H 1 jet.2) (tabs A X H f a 0) (tabs A X H f a 1) (Pm R h) m n

variable {jet : ℕ × ℕ} {f : Fin 2} {a : Fin K} {R R' : CellRun p k} {out out' : CellOut p k}

lemma values (facts : CellFacts M A X H) (hj : jet.1 + jet.2 ≤ 2) (rf : RunFacts M A f a R)
    (of : OutFacts M A R jet out) (h : Fin k) (m n : Fin (p + 2))
    (q : Qs (Dr p H 0 jet.1) (Dr p H 1 jet.2) (tabs A X H f a 0) (tabs A X H f a 1) (Pm R h)
      ((2 : ℝ) ^ (-1010 : ℤ)) m n) (fin : (out.V h m n).IsFin) :
    ‖(out.V h m n).val - coefficientExact A X H jet f a h m n‖ ≤ 700 * u * Sm A X H jet f a R h m n := by
  obtain ⟨V1, k3, k4⟩ := of.V
  rw [coeff_eq]
  exact vChain (n49 M facts) (signs M facts jet hj f a of) (tabV M facts rf 0) (tabV M facts rf 1)
    (derV M facts 0 _ (by omega) of.Dv0) (derV M facts 1 _ (by omega) of.Dv1) hj
    (fun r c => val_nonneg (raised_run M facts rf h r c).1) (gh := A.g f a h)
    (fun r c => (raised_run M facts rf h r c).2.2.2.1) (rf.C1 h) (rf.C h) (k3 h) (k4 h) q fin

lemma exact_le (facts : CellFacts M A X H) (hj : jet.1 + jet.2 ≤ 2) (rf : RunFacts M A f a R)
    (of : OutFacts M A R jet out) (h : Fin k) (m n : Fin (p + 2)) :
    ‖coefficientExact A X H jet f a h m n‖ ≤ (1 + 8 * u) * Sm A X H jet f a R h m n := by
  rw [coeff_eq]
  exact (cBounds (signs M facts jet hj f a of) (g := fun r c => (A.g f a h r c).val)
    (fun r c => (raised_run M facts rf h r c).2.2.2.1)).2.2.2 m n

lemma majorants (facts : CellFacts M A X H) (hj : jet.1 + jet.2 ≤ 2) (rf : RunFacts M A f a R)
    (of : OutFacts M A R jet out) (ne : NoEvents M R out) (h : Fin k) (m n : Fin (p + 2))
    (fin : (out.E2 h m n).IsFin) :
    (1 - 364 * u) * Sm A X H jet f a R h m n ≤ (out.E2 h m n).val ∧
    Qs (Dr p H 0 jet.1) (Dr p H 1 jet.2) (tabs A X H f a 0) (tabs A X H f a 1) (Pm R h)
      ((2 : ℝ) ^ (-1004 : ℤ)) m n := by
  have hu0 := u_nonneg
  have der : ∀ side e, e ≤ 2 → ∀ D ∈ power M A side e, ∀ r q, (D r q).IsFin →
      (1 - 65 * u) * Dr p H side e r q ≤ (D r q).val ∧ (D r q).val ≤ (1 + 65 * u) * Dr p H side e r q := by
    intro side e he D hD r q f'
    have v := power_value M facts side e he hD r q
    have err := v.2.2.1 f'
    have w := mul_le_mul_of_nonneg_right (epsD_range e).2 v.2.1
    rw [abs_le] at err
    exact ⟨by linarith [err.1], by linarith [err.2]⟩
  have s := signs M facts jet hj f a of
  have b := bEntry M (n49 M facts) s (tabA M facts rf 0) (tabA M facts rf 1)
    (raised := R.raised h) (fun r c => (raised_run M facts rf h r c).1) (rf.A1 h) (rf.Atil h) (ne.A1 h) (ne.Atil h)
    (Dh0 := out.De 0) (Dh1 := out.De 1)
    (fun r q => (power_value M facts 0 _ (by omega) of.De0 r q).1)
    (fun r q => (power_value M facts 1 _ (by omega) of.De1 r q).1)
    (der 0 _ (by omega) _ of.De0) (der 1 _ (by omega) _ of.De1) (of.E1 h) (of.E2 h)
    (ne.E1 h) (ne.E2 h) fin
  exact ⟨b.1, b.2.2⟩

end holds.enclosures.cellproof
