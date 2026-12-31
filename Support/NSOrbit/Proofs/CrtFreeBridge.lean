import NSOrbit.Proofs.Rnd110Free
import Audit.arith.kernels.residue_product

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd2aDefs Common
open arith.kernels.exact_arith
open scoped BigOperators Classical

namespace NSOrbit

private lemma rint_eq (v : Float64Val) : arith.kernels.residue_product.rint v = rintF v := by
  cases v <;> rfl

private lemma pow2i_same (e : ℤ) : arith.kernels.residue_product.pow2i e = pow2i e := rfl

private lemma lt_same (a b : Float64Val) : Float64Val.lt a b ↔ fLt a b := by
  cases a <;> cases b <;> exact Iff.rfl

private lemma le_same (a b : Float64Val) : Float64Val.le a b ↔ fLe a b := by
  cases a <;> cases b <;> exact Iff.rfl

private lemma f64_zpow (e : ℤ) (h1 : (-1022 : ℤ) ≤ e) (h2 : e ≤ 1023) :
    (f64 ((2 : ℝ) ^ e)) = pow2i e := by
  rw [pow2i_eq e h1 h2, f64, dif_pos (RoundingBallsAux.isFloat64_zpow e (by omega) h2)]

private noncomputable def kernelPlan (Lb : ArithLibsV5) (P : ModuliPlan) : arith.kernels.residue_product.ModPlan :=
  ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0,
    fun _ => 0, fun _ => 0, fun _ _ => float64Zero, fun _ _ => float64Zero, P.prodDigit, P.quot Lb 0,
    P.quot Lb 1, P.quot Lb 2⟩

private lemma same_steps (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (S : ℕ → Float64Val)
    (bound sc1 sc2 cHi cLo : Float64Val) (hL : 2 ≤ P.nDigits) :
    let old := crtFinish M Lb P S bound sc1 sc2 cHi cLo
    let new := arith.kernels.residue_product.crt_finish M P.nDigits S (kernelPlan Lb P) bound sc1 sc2 cHi cLo
    (new.fail ↔ old.fail) ∧ new.out_hi = old.outHi ∧ new.out_lo = old.outLo := by
  intro old new
  set L := P.nDigits with hLdef

  have hq : arith.kernels.residue_product.crt_q M L S (kernelPlan Lb P) = old.q := by
    simp only [arith.kernels.residue_product.crt_q, old, crtFinish, rint_eq, kernelPlan, ← hLdef]

  have hdig : ∀ i < L, arith.kernels.residue_product.crt_digits M L S (kernelPlan Lb P) i = old.a i := by
    set q := old.q with hqdef
    set a0 : ℕ → Float64Val := fun l => M.fma_rn q.neg (P.prodDigit l) (S l) with ha0
    set step : (ℕ → Float64Val) → ℕ → (ℕ → Float64Val) := fun a l =>
      let carry := rintF (M.mul_rn (a l) (f64 ((2 : ℝ) ^ (-38 : ℤ))))
      let a' := Function.update a l (M.fma_rn carry.neg (f64 ((2 : ℝ) ^ (38 : ℤ))) (a l))
      Function.update a' (l + 1) (M.add_rn (a' (l + 1)) carry) with hstep
    have hold : old.a = (List.range (L - 1)).foldl step a0 := rfl
    have hnew : arith.kernels.residue_product.crt_digits M L S (kernelPlan Lb P) =
        (List.range (L - 1)).foldl (arith.kernels.residue_product.crt_carry M)
          (fun l => if l < L then a0 l else S l) := by
      unfold arith.kernels.residue_product.crt_digits
      rw [hq]
      rfl
    have one : ∀ (a b : ℕ → Float64Val) (l : ℕ), l + 1 < L → (∀ i < L, a i = b i) →
        ∀ i < L, arith.kernels.residue_product.crt_carry M a l i = step b l i := by
      intro a b l hl hab i hi
      have h38 : f64 ((2 : ℝ) ^ (38 : ℤ)) = arith.kernels.residue_product.pow2i 38 := by
        rw [pow2i_same]; exact f64_zpow 38 (by norm_num) (by norm_num)
      have h38' : f64 ((2 : ℝ) ^ (-38 : ℤ)) = arith.kernels.residue_product.pow2i (-38) := by
        rw [pow2i_same]; exact f64_zpow (-38) (by norm_num) (by norm_num)
      have e1 : a l = b l := hab l (by omega)
      have e2 : a (l + 1) = b (l + 1) := hab (l + 1) hl
      have ne : l + 1 ≠ l := by omega
      simp only [arith.kernels.residue_product.crt_carry, hstep, rint_eq, ← h38, ← h38', e1,
        Function.update_of_ne ne, e2]
      by_cases h1 : i = l + 1
      · subst h1; simp
      · by_cases h2 : i = l
        · subst h2; simp [Function.update_of_ne h1]
        · simp [Function.update_of_ne h1, Function.update_of_ne h2, hab i hi]
    have all : ∀ (ls : List ℕ) (a b : ℕ → Float64Val), (∀ l ∈ ls, l + 1 < L) → (∀ i < L, a i = b i) →
        ∀ i < L, ls.foldl (arith.kernels.residue_product.crt_carry M) a i = ls.foldl step b i := by
      intro ls
      induction ls with
      | nil => intro a b _ hab i hi; exact hab i hi
      | cons l ls ih =>
        intro a b hls hab
        simp only [List.foldl_cons]
        exact ih _ _ (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          (one a b l (hls l List.mem_cons_self) hab)
    intro i hi
    rw [hnew, hold]
    refine all _ _ _ (fun l hl => ?_) (fun j hj => by simp [hj]) i hi
    have := List.mem_range.1 hl
    omega

  have hpush : ∀ x h m r : Float64Val, arith.kernels.residue_product.push_triple M x h m r =
      JoinSec5B.pushTriple M x h m r := by
    intro x h m r
    simp only [arith.kernels.residue_product.push_triple, JoinSec5B.pushTriple, sum_exact_eq_old]
  have hlead : arith.kernels.residue_product.crt_leading M L
      (arith.kernels.residue_product.crt_digits M L S (kernelPlan Lb P)) = (old.h, old.m, old.r) := by
    have e : (old.h, old.m, old.r) = (List.range (L - 1)).reverse.foldl
        (fun (w : Float64Val × Float64Val × Float64Val) l =>
          JoinSec5B.pushTriple M (M.mul_rn (old.a l) (pow2i (38 * (l : ℤ)))) w.1 w.2.1 w.2.2)
        (M.mul_rn (old.a (L - 1)) (pow2i (38 * ((L - 1 : ℕ) : ℤ))), float64Zero, float64Zero) := rfl
    rw [e]
    unfold arith.kernels.residue_product.crt_leading
    rw [hdig (L - 1) (by omega)]
    refine List.foldl_ext _ _ _ (fun s l hl => ?_)
    have hl' : l < L := by
      have := List.mem_range.1 (List.mem_reverse.1 hl); omega
    rw [hpush, hdig l hl', pow2i_same]
  have e32 : f64 (32768 : ℝ) = arith.kernels.residue_product.pow2i 15 := by
    rw [pow2i_same, ← f64_zpow 15 (by norm_num) (by norm_num)]; norm_num
  have efail : old.fail = (¬ fLt old.q.abs (f64 32768) ∨ ¬ fLe old.h.abs bound) := rfl
  set w := JoinSec5B.pushTriple M cHi (M.mul_rn (M.mul_rn old.h sc1) sc2) (M.mul_rn (M.mul_rn old.m sc1) sc2)
    (M.mul_rn (M.mul_rn old.r sc1) sc2) with hw
  set w2 := JoinSec5B.pushTriple M cLo w.1 w.2.1 w.2.2 with hw2
  have eout : old.outHi = (sumExact M (sumExact M w2.1 (sumExact M w2.2.1 w2.2.2).1).1
        (sumExact M (sumExact M w2.1 (sumExact M w2.2.1 w2.2.2).1).2 (sumExact M w2.2.1 w2.2.2).2).1).1 ∧
      old.outLo = (sumExact M (sumExact M w2.1 (sumExact M w2.2.1 w2.2.2).1).1
        (sumExact M (sumExact M w2.1 (sumExact M w2.2.1 w2.2.2).1).2 (sumExact M w2.2.1 w2.2.2).2).1).2 :=
    ⟨rfl, rfl⟩
  have enew : new = ⟨¬Float64Val.lt old.q.abs (arith.kernels.residue_product.pow2i 15) ∨
        ¬Float64Val.le old.h.abs bound,
      (arith.kernels.residue_product.crt_tail M (arith.kernels.residue_product.crt_scale M old.h sc1 sc2)
        (arith.kernels.residue_product.crt_scale M old.m sc1 sc2)
        (arith.kernels.residue_product.crt_scale M old.r sc1 sc2) cHi cLo).1,
      (arith.kernels.residue_product.crt_tail M (arith.kernels.residue_product.crt_scale M old.h sc1 sc2)
        (arith.kernels.residue_product.crt_scale M old.m sc1 sc2)
        (arith.kernels.residue_product.crt_scale M old.r sc1 sc2) cHi cLo).2.1,
      (arith.kernels.residue_product.crt_tail M (arith.kernels.residue_product.crt_scale M old.h sc1 sc2)
        (arith.kernels.residue_product.crt_scale M old.m sc1 sc2)
        (arith.kernels.residue_product.crt_scale M old.r sc1 sc2) cHi cLo).2.2⟩ := by
    simp only [new, arith.kernels.residue_product.crt_finish_def, ← hLdef, hq, hlead]
  refine ⟨?_, ?_, ?_⟩
  · rw [enew, efail, ← e32]
    exact or_congr (not_congr (lt_same _ _)) (not_congr (le_same _ _))
  · rw [enew, eout.1]
    simp only [arith.kernels.residue_product.crt_tail, arith.kernels.residue_product.crt_sums,
      arith.kernels.residue_product.crt_scale, hpush, sum_exact_eq_old, ← hw, ← hw2]
  · rw [enew, eout.2]
    simp only [arith.kernels.residue_product.crt_tail, arith.kernels.residue_product.crt_sums,
      arith.kernels.residue_product.crt_scale, hpush, sum_exact_eq_old, ← hw, ← hw2]

theorem crtFree (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (hOF : OutsideFactsV5 M Lb)
    (hT : P.Tests) : CrtFree M Lb P := by
  intro S Sz N bound c1 c2 sg g s t hN hdig hcong hbF hbV hsg hg1 hg2 hs1 hs2 ht1 ht2 out hnf hfin Z
  obtain ⟨-, -, -, hprod, -, h7⟩ := hT
  have hL2 : 2 ≤ P.nDigits := le_max_left _ _
  have hPpos : 0 < P.product := lt_of_lt_of_le (by positivity) hprod
  have holds : P.product < 2 ^ (38 * P.nDigits) := by
    refine lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) ?_)
    have : ceilDiv (Nat.size P.product) 38 ≤ P.nDigits := le_max_right _ _
    unfold ceilDiv at this
    omega
  have size_P : (2 : ℝ) ^ (P.bits + 9) * (1 + (2 : ℝ) ^ (-20 : ℤ)) ≤ P.product := by
    have h : ((2 ^ (P.bits + 9) + 2 ^ (P.bits - 11) : ℕ) : ℝ) ≤ P.product := by exact_mod_cast hprod
    refine le_trans ?_ h
    push_cast
    rw [mul_add, mul_one]
    refine add_le_add le_rfl ?_
    have e : (2 : ℝ) ^ (P.bits + 9) * (2 : ℝ) ^ (-20 : ℤ) = (2 : ℝ) ^ ((P.bits : ℤ) - 11) := by
      rw [← zpow_natCast (2 : ℝ) (P.bits + 9), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    rw [e, ← zpow_natCast (2 : ℝ) (P.bits - 11)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have quot : ∀ y, (P.quot Lb y).IsFin ∧ 0 ≤ (P.quot Lb y).val := by
    intro y
    unfold ModuliPlan.quot
    split
    · rename_i hy
      rw [hOF.out5_processor.2.1 _ _ (by exact_mod_cast hPpos.ne')]
      set x : ℝ := (((2 : ℤ) ^ (38 * (P.nDigits - 1 - y)) : ℤ) : ℝ) / ((P.product : ℤ) : ℝ) with hx
      have x0 : 0 ≤ x := by rw [hx]; push_cast; positivity
      have x1 : x ≤ (2 : ℝ) ^ (228 : ℤ) := by
        have one : (1 : ℝ) ≤ ((P.product : ℤ) : ℝ) := by exact_mod_cast hPpos
        rw [hx]
        refine (div_le_self (by push_cast; positivity) one).trans ?_
        have : (38 * (P.nDigits - 1 - y)) ≤ 228 := by omega
        have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) this
        push_cast
        exact this.trans (le_of_eq (by norm_num))
      have r0 : 0 ≤ M.rn x := by
        have := rn_mono M x0
        have z0 : M.rn 0 = 0 := by
          have h0 : IsFloat64 (0 : ℝ) := by simpa using isFloat64_int (n := 0) (by norm_num)
          exact rn_of_isFloat64 M h0
        rwa [z0] at this
      have r1 : |M.rn x| ≤ omegaMax := by
        refine (abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (e := 228) (by norm_num)) ?_).trans
          (le_omegaMax_of_le_two_zpow (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (228 : ℤ) ≤ 1023)))
        rwa [abs_of_nonneg x0]
      have hf : IsFloat64 (M.rn x) := ⟨M.rn_mem x, r1⟩
      rw [f64, dif_pos hf]
      exact ⟨trivial, r0⟩
    · exact ⟨trivial, le_of_eq rfl⟩
  have hf2g : IsFloat64 (sg * (2 : ℝ) ^ g) := by
    have h2g := RoundingBallsAux.isFloat64_zpow g (by omega) (by omega)
    rcases hsg with rfl | rfl
    · simpa using h2g
    · rw [neg_one_mul]; exact isFloat64_neg h2g
  have hsg1 : |sg| = 1 := by rcases hsg with rfl | rfl <;> simp
  have hsc1F : IsFloat64 (sg * (2 : ℝ) ^ (g - s)) := by
    have h2g := RoundingBallsAux.isFloat64_zpow (g - s) (by omega) (by omega)
    rcases hsg with rfl | rfl
    · simpa using h2g
    · rw [neg_one_mul]; exact isFloat64_neg h2g
  have esc1 : M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s)) = .finite (sg * (2 : ℝ) ^ (g - s)) hsc1F := by
    have a1 : f64 (sg * (2 : ℝ) ^ g) = .finite (sg * (2 : ℝ) ^ g) hf2g := by rw [f64, dif_pos hf2g]
    have a2 := pow2i_eq (-s) (by omega) (by omega)
    have prod : sg * (2 : ℝ) ^ g * (2 : ℝ) ^ (-s) = sg * (2 : ℝ) ^ (g - s) := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← sub_eq_add_neg]
    have fin : (M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s))).IsFin := by
      rw [a1, a2, mul_rn_finite M (a := .finite (sg * (2 : ℝ) ^ g) hf2g)
        (b := .finite ((2 : ℝ) ^ (-s)) (RoundingBallsAux.isFloat64_zpow (-s) (by omega) (by omega)))
        trivial trivial, roundRNVal_isFin_iff]
      change |M.rn (sg * (2 : ℝ) ^ g * (2 : ℝ) ^ (-s))| ≤ omegaMax
      rw [prod, rn_of_isFloat64 M hsc1F]; exact hsc1F.2
    have val : (M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s))).val = sg * (2 : ℝ) ^ (g - s) := by
      rw [mul_rn_val M fin, a1, a2]
      change M.rn (sg * (2 : ℝ) ^ g * (2 : ℝ) ^ (-s)) = _
      rw [prod, rn_of_isFloat64 M hsc1F]
    revert fin val
    generalize M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s)) = v
    intro fin val
    cases v with
    | finite x hx => cases val; rfl
    | posInf => exact fin.elim
    | negInf => exact fin.elim
    | nan => exact fin.elim
  have same := same_steps M Lb P S bound (M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s))) (pow2i (-t)) c1 c2 hL2
  simp only at same
  obtain ⟨sfail, shi, slo⟩ := same
  have contract := arith.kernels.residue_product.crt_finish.contract M (L := P.nDigits) (P := P.product)
    (B := P.bits) (a := S) (basis := kernelPlan Lb P) (bound := bound)
    (sc1 := M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s))) (sc2 := pow2i (-t)) (c_hi := c1) (c_lo := c2)
    (N := N) (g1 := g - s) (g2 := -t) (aZ := fun l => (Sz l).toNat) hL2 h7
    (fun l hl => by
      obtain ⟨f, v, p, q⟩ := hdig l hl
      have c : (((Sz l).toNat : ℕ) : ℤ) = Sz l := Int.toNat_of_nonneg p
      refine ⟨f, v.trans (by exact_mod_cast c.symm), ?_⟩
      have : (((Sz l).toNat : ℕ) : ℤ) ≤ ((2 ^ 15 - 1) * (2 ^ 38 - 1) : ℕ) := by
        rw [c]; exact q.trans (by norm_num)
      exact_mod_cast this)
    hN size_P holds (fun l _ => rfl) ⟨quot 0, quot 1, quot 2⟩
    ⟨by intro h; rw [h] at hbF; exact hbF, fun _ => hbV⟩
    (by
      rw [esc1]
      refine ⟨trivial, ?_⟩
      change |sg * (2 : ℝ) ^ (g - s)| = _
      rw [abs_mul, hsg1, one_mul, abs_of_pos (by positivity)])
    (by rw [pow2i_eq (-t) (by omega) (by omega)]; exact ⟨trivial, rfl⟩)
    (by omega) (by omega) rfl
  have cong : (∑ l ∈ Finset.range P.nDigits, (((Sz l).toNat : ℕ) : ℤ) * 2 ^ (38 * l)) ≡ N [ZMOD (P.product : ℤ)] := by
    have e : (∑ l ∈ Finset.range P.nDigits, (((Sz l).toNat : ℕ) : ℤ) * 2 ^ (38 * l)) =
        ∑ l ∈ Finset.range P.nDigits, Sz l * 2 ^ (38 * l) :=
      Finset.sum_congr rfl fun l hl => by
        rw [Int.toNat_of_nonneg (hdig l (Finset.mem_range.1 hl)).2.2.1]
    rw [e]; exact hcong
  have res := contract.1 cong (fun h => hnf (sfail.1 h)) (by rw [shi]; exact hfin)
  obtain ⟨⟨-, -, flo, -⟩, -, main, -⟩ := res
  rw [shi, slo] at main
  rw [slo] at flo
  refine ⟨flo, ?_⟩
  have eZ : (N : ℝ) * (M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s))).val * (pow2i (-t)).val = Z := by
    have v1 : (M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s))).val = sg * (2 : ℝ) ^ (g - s) := by rw [esc1]; rfl
    have v2 : (pow2i (-t)).val = (2 : ℝ) ^ (-t) := by rw [pow2i_eq (-t) (by omega) (by omega)]; rfl
    rw [v1, v2]
    have split : (2 : ℝ) ^ (g - s) * (2 : ℝ) ^ (-t) = (2 : ℝ) ^ g * (2 : ℝ) ^ (-(s + t)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring
    change (N : ℝ) * (sg * (2 : ℝ) ^ (g - s)) * (2 : ℝ) ^ (-t) = sg * (2 : ℝ) ^ g * (N : ℝ) * (2 : ℝ) ^ (-(s + t))
    linear_combination (N : ℝ) * sg * split
  rwa [eZ] at main

end NSOrbit
