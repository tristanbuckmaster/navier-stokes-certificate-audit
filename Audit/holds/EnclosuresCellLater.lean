import Audit.holds.EnclosuresCellProof

/-!
# `holds/enclosures.py`, `HoldErrors.cell`: a later call has the same active modes

`HoldErrors.cell.active_again`: if a run of `majorants_and_values` with no event in its majorants finds the mode
active, every other run of the same mode does so too. This is what `cell_errors` needs: it adds the values of a later
call (line 694) only over the modes that this later call reports as active.

The majorants of the two runs are sums of products of numbers `>= 0` that agree up to a few `u`. Where a sum of the
first run is not 0, one of its products is at least `2^-1003`; so the same sum of the second run is at least `2^-1004`,
and what underflow can take from it is far smaller.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.enclosures.celltree

namespace holds.enclosures.cellproof

variable (M : ArithModel) {p K k : ℕ} {A : CellArgs p K k}
  {X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ} {H : Fin 2 → ℝ}

include M in
/-- Two rounded sums of at most 49 products of numbers `>= 0`. No event in the first, and the products of the second
are at least `1 - δ` times those of the first: then the second result is at least `1 - δ - 200 u` times the first. -/
lemma again {N : ℕ} (hN : N ≤ 49) {a b a' b' : Fin N → Float64Val} {r r' : Float64Val}
    (h : CheckedSigned a b r) (h' : CheckedSigned a' b' r')
    (na : ∀ i, NonNegOrInf (a i)) (nb : ∀ i, NonNegOrInf (b i))
    (na' : ∀ i, NonNegOrInf (a' i)) (nb' : ∀ i, NonNegOrInf (b' i))
    (quiet : ∀ i, (a i).val * (b i).val = 0 ∨ (2 : ℝ) ^ (-1003 : ℤ) ≤ |(a i).val * (b i).val|)
    (rf : r.IsFin) (rf' : r'.IsFin) {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 4)
    (near : ∀ i, (1 - δ) * ((a i).val * (b i).val) ≤ (a' i).val * (b' i).val) :
    (1 - δ - 200 * u) * r.val ≤ r'.val := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have p0 : ∀ i, 0 ≤ (a i).val * (b i).val := fun i => mul_nonneg (val_nonneg (na i)) (val_nonneg (nb i))
  have p0' : ∀ i, 0 ≤ (a' i).val * (b' i).val := fun i => mul_nonneg (val_nonneg (na' i)) (val_nonneg (nb' i))
  have hi : r.val ≤ (1 + 491 / 10 * u) * ∑ i, (a i).val * (b i).val :=
    (mm_rel M h hN (fun i => val_nonneg (na i)) (fun i => val_nonneg (nb i)) quiet rf).2
  have r0' : 0 ≤ r'.val := val_nonneg (mm_nni M h' na' nb')
  have r0 : 0 ≤ r.val := val_nonneg (mm_nni M h na nb)
  set S := ∑ i, (a i).val * (b i).val with hS
  set S' := ∑ i, (a' i).val * (b' i).val with hS'
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => p0 i
  have SS : (1 - δ) * S ≤ S' := by
    rw [hS, hS', Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => near i
  rcases S0.eq_or_lt with z | pos
  · have : r.val ≤ 0 := by rw [← z, mul_zero] at hi; exact hi
    rw [le_antisymm this r0, mul_zero]
    exact r0'
  have big : (2 : ℝ) ^ (-1003 : ℤ) ≤ S := by
    obtain ⟨i, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
    have q := (quiet i).resolve_left ne
    rw [abs_of_nonneg (p0 i)] at q
    exact q.trans (Finset.single_le_sum (fun j _ => p0 j) (Finset.mem_univ i))
  have big' : (2 : ℝ) ^ (-1005 : ℤ) ≤ S' := by
    have e : (2 : ℝ) ^ (-1005 : ℤ) = 1 / 4 * 2 ^ (-1003 : ℤ) := by
      rw [show (-1005 : ℤ) = -2 + -1003 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    rw [e]
    exact le_trans (mul_le_mul (by linarith) big (zpow_nonneg zero_le_two _) (by linarith)) SS
  have err := h'.checked.error rf'
  have ab : ∑ i, |(a' i).val * (b' i).val| = S' := Finset.sum_congr rfl fun i _ => abs_of_nonneg (p0' i)
  rw [ab, ← hS'] at err
  have loss : productLoss true N ≤ u * S' := by
    have pw : (1 + u) ^ N ≤ 2 := by
      have h1 : (1 + u) ^ N ≤ (1 + u) ^ 49 := pow_le_pow_right₀ (by linarith) hN
      have h2 : (1 + u) ^ 49 ≤ 2 := by unfold u; norm_num
      exact h1.trans h2
    have n49' : (N : ℝ) ≤ 49 := by exact_mod_cast hN
    have eta : 49 * etaMin ≤ u * (2 : ℝ) ^ (-1005 : ℤ) := by
      have e : (2 : ℝ) ^ (-1074 : ℤ) = 2 ^ (-69 : ℤ) * 2 ^ (-1005 : ℤ) := by
        rw [show (-1074 : ℤ) = -69 + -1005 by norm_num, zpow_add₀ two_ne_zero]
      have e' : etaMin = (2 : ℝ) ^ (-1074 : ℤ) := rfl
      rw [e', e, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg zero_le_two _)
      unfold u; norm_num
    have e0 : 0 ≤ etaMin := by unfold etaMin; positivity
    have : productLoss true N ≤ 2 * 49 * (etaMin / 2) := by
      unfold productLoss
      rw [if_pos rfl]
      exact mul_le_mul_of_nonneg_right (mul_le_mul pw n49' (Nat.cast_nonneg _) zero_le_two) (by linarith)
    calc productLoss true N ≤ 49 * etaMin := this.trans (le_of_eq (by ring))
      _ ≤ u * (2 : ℝ) ^ (-1005 : ℤ) := eta
      _ ≤ u * S' := mul_le_mul_of_nonneg_left big' hu0
  have S'0 : 0 ≤ S' := Finset.sum_nonneg fun i _ => p0' i
  have low : (1 - 52 * u) * S' ≤ r'.val := by
    have l := (abs_le.1 err).1
    have c : ((N : ℝ) + 1 / 20) * u * S' ≤ 50 * u * S' := by
      have : (N : ℝ) ≤ 49 := by exact_mod_cast hN
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hu0) S'0
    have uS : 0 ≤ u * S' := mul_nonneg hu0 S'0
    linarith
  have num : (1 - δ - 200 * u) * (1 + 491 / 10 * u) ≤ (1 - 52 * u) * (1 - δ) := by
    have du : δ * u ≤ 1 / 4 * u := mul_le_mul_of_nonneg_right d1 hu0
    have du0 : 0 ≤ δ * u := mul_nonneg d0 hu0
    have uu : 0 ≤ u * u := mul_nonneg hu0 hu0
    nlinarith
  by_cases neg : 1 - δ - 200 * u ≤ 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg neg r0) r0'
  have pos' : 0 ≤ 1 - δ - 200 * u := le_of_lt (not_le.1 neg)
  calc (1 - δ - 200 * u) * r.val ≤ (1 - δ - 200 * u) * ((1 + 491 / 10 * u) * S) := mul_le_mul_of_nonneg_left hi pos'
    _ = (1 - δ - 200 * u) * (1 + 491 / 10 * u) * S := by ring
    _ ≤ (1 - 52 * u) * (1 - δ) * S := mul_le_mul_of_nonneg_right num S0
    _ = (1 - 52 * u) * ((1 - δ) * S) := by ring
    _ ≤ (1 - 52 * u) * S' := mul_le_mul_of_nonneg_left SS (by linarith)
    _ ≤ r'.val := low

/-- A majorant above 0 in one run is above 0 in another run, if both are finite there. -/
lemma atil_again (facts : CellFacts M A X H) {f : Fin 2} {a : Fin K} {R R' : CellRun p k}
    (rf : RunFacts M A f a R) (rf' : RunFacts M A f a R') {h : Fin k}
    (q1 : Quiet (fun r c => Float64Val.abs (R.T false 0 r c)) (R.raised h))
    (q2 : Quiet (R.A1 h) (fun r c => Float64Val.abs (R.T false 1 c r))) (m n : Fin (p + 2))
    (fin : (R.Atil h m n).IsFin) (fin' : (R'.Atil h m n).IsFin) (pos : 0 < (R.Atil h m n).val) :
    0 < (R'.Atil h m n).val := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have N49 := n49 M facts
  have T := fun side => tabA M facts rf side
  have T' := fun side => tabA M facts rf' side
  have Tn : ∀ side r c, (Float64Val.abs (R.T false side r c)).IsFin → (Float64Val.abs (R'.T false side r c)).IsFin →
      (1 - 35 * u) * (Float64Val.abs (R.T false side r c)).val ≤ (Float64Val.abs (R'.T false side r c)).val := by
    intro side r c f1 f2
    have h1 : (Float64Val.abs (R.T false side r c)).val ≤ (1 + 17 * u) * tabs A X H f a side r c :=
      ((T side).err r c f1).2
    have h2 : (1 - 17 * u) * tabs A X H f a side r c ≤ (Float64Val.abs (R'.T false side r c)).val :=
      ((T' side).err r c f2).1
    have t0 : 0 ≤ tabs A X H f a side r c := abs_nonneg _
    have num : (1 - 35 * u) * (1 + 17 * u) ≤ 1 - 17 * u := by nlinarith [mul_nonneg hu0 hu0]
    calc (1 - 35 * u) * (Float64Val.abs (R.T false side r c)).val
        ≤ (1 - 35 * u) * ((1 + 17 * u) * tabs A X H f a side r c) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (1 - 35 * u) * (1 + 17 * u) * tabs A X H f a side r c := by ring
      _ ≤ (1 - 17 * u) * tabs A X H f a side r c := mul_le_mul_of_nonneg_right num t0
      _ ≤ _ := h2
  have P := fun s i => (raised_run M facts rf h s i).1
  have P' := fun s i => (raised_run M facts rf' h s i).1
  have Pn : ∀ s i, (1 - 11 * u) * (R.raised h s i).val ≤ (R'.raised h s i).val := by
    intro s i
    have w : (R.raised h s i).val ≤ (1 + 11 * u) * (R'.raised h s i).val := raised_two M facts rf' rf h s i
    have p' := val_nonneg (P' s i)
    have num : (1 - 11 * u) * (1 + 11 * u) ≤ 1 := by nlinarith [mul_nonneg hu0 hu0]
    calc (1 - 11 * u) * (R.raised h s i).val ≤ (1 - 11 * u) * ((1 + 11 * u) * (R'.raised h s i).val) :=
        mul_le_mul_of_nonneg_left w (by linarith)
      _ = (1 - 11 * u) * (1 + 11 * u) * (R'.raised h s i).val := by ring
      _ ≤ 1 * (R'.raised h s i).val := mul_le_mul_of_nonneg_right num p'
      _ = _ := one_mul _
  have two : ∀ {x y x' y' c d : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ c → c ≤ 1 → 0 ≤ d → d ≤ 1 → c * x ≤ x' → d * y ≤ y' →
      (c * d) * (x * y) ≤ x' * y' := by
    intro x y x' y' c d x0 y0 c0 _ d0 _ hx hy
    calc (c * d) * (x * y) = (c * x) * (d * y) := by ring
      _ ≤ x' * y' := mul_le_mul hx hy (mul_nonneg d0 y0) ((mul_nonneg c0 x0).trans hx)
  have k2 := rf.Atil h m n
  have k2' := rf'.Atil h m n
  have f2 := k2.checked.finite fin
  have f2' := k2'.checked.finite fin'
  have A0 : ∀ r c, NonNegOrInf (R.A1 h r c) := fun r c =>
    mm_nni M (rf.A1 h r c) ((T 0).nn r) (fun s => P s c)
  have A0' : ∀ r c, NonNegOrInf (R'.A1 h r c) := fun r c =>
    mm_nni M (rf'.A1 h r c) ((T' 0).nn r) (fun s => P' s c)
  have first : ∀ i, (1 - 250 * u) * (R.A1 h m i).val ≤ (R'.A1 h m i).val := by
    intro i
    have k1 := rf.A1 h m i
    have k1' := rf'.A1 h m i
    have f1 := k1.checked.finite (f2 i).1
    have f1' := k1'.checked.finite (f2' i).1
    have w := again M N49 k1 k1' ((T 0).nn m) (fun s => P s i) ((T' 0).nn m) (fun s => P' s i) (q1 m i)
      (f2 i).1 (f2' i).1 (δ := 46 * u) (by linarith) (by linarith) (fun s => by
        refine le_trans (mul_le_mul_of_nonneg_right (show 1 - 46 * u ≤ (1 - 35 * u) * (1 - 11 * u) by
          nlinarith [mul_nonneg hu0 hu0]) (mul_nonneg (val_nonneg ((T 0).nn m s)) (val_nonneg (P s i)))) ?_
        exact two (val_nonneg ((T 0).nn m s)) (val_nonneg (P s i)) (by linarith) (by linarith) (by linarith)
          (by linarith) (Tn 0 m s (f1 s).1 (f1' s).1) (Pn s i))
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (val_nonneg (A0 m i))) w
    linarith
  have w := again M N49 k2 k2' (fun i => A0 m i) (fun i => (T 1).nn n i) (fun i => A0' m i)
    (fun i => (T' 1).nn n i) (q2 m n) fin fin' (δ := 285 * u) (by linarith) (by linarith) (fun i => by
      refine le_trans (mul_le_mul_of_nonneg_right (show 1 - 285 * u ≤ (1 - 250 * u) * (1 - 35 * u) by
        nlinarith [mul_nonneg hu0 hu0]) (mul_nonneg (val_nonneg (A0 m i)) (val_nonneg ((T 1).nn n i)))) ?_
      exact two (val_nonneg (A0 m i)) (val_nonneg ((T 1).nn n i)) (by linarith) (by linarith) (by linarith)
        (by linarith) (first i) (Tn 1 n i (f2 i).2 (f2' i).2))
  exact lt_of_lt_of_le (mul_pos (by linarith) pos) w

end holds.enclosures.cellproof

namespace holds.enclosures

open holds.enclosures.cellproof

/-- **A later call has the same active modes.** `R`: the runs of the first call, with no event in their majorants
(`NoEvents` of any of its derivatives). `R'`: the runs of any later call. The entries of the table and the quotients
half width over scale are at most `2^100`, so all majorants are finite. -/
theorem HoldErrors.cell.active_again (M : ArithModel) {p K k : ℕ} (A : CellArgs p K k)
    (X : Fin 2 → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ) (H : Fin 2 → ℝ) (facts : CellFacts M A X H) (a : Fin K)
    (R R' : Fin 2 → CellRun p k) (hR : ∀ f, R f ∈ majorants_and_values M A f a)
    (hR' : ∀ f, R' f ∈ majorants_and_values M A f a)
    (tcap : ∀ o r m, |(A.hermite o r m).val| ≤ 2 ^ (100 : ℤ))
    (scap : ∀ side e, H side / (A.scale side e).val ≤ 2 ^ (100 : ℤ))
    (out : Fin 2 → CellOut p k) (ne : ∀ f, NoEvents M (R f) (out f)) (first : active R) : active R' := by
  have fin := fun f => atil_finite M facts (run_facts M (hR f)) tcap scap
  have fin' := fun f => atil_finite M facts (run_facts M (hR' f)) tcap scap
  obtain ⟨-, f, h, m, n, pos⟩ := first
  refine ⟨fun f h m n e => ?_, f, h, m, n, ?_⟩
  · have w := fin' f h m n
    rw [e] at w
    exact w
  obtain ⟨v, hv, e⟩ := exists_finite_of_isFin (fin f h m n)
  obtain ⟨v', hv', e'⟩ := exists_finite_of_isFin (fin' f h m n)
  have p1 : 0 < ((R f).Atil h m n).val := by
    rw [e] at pos ⊢
    exact pos
  have p2 := atil_again M facts (run_facts M (hR f)) (run_facts M (hR' f)) ((ne f).A1 h) ((ne f).Atil h) m n
    (fin f h m n) (fin' f h m n) p1
  rw [e'] at p2 ⊢
  exact p2

end holds.enclosures

#print axioms holds.enclosures.HoldErrors.cell.active_again
