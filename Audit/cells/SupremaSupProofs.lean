import Audit.cells.SupremaSup

/-!
# `cells/suprema.py`: the proofs of the contracts of `sup` and `sup_complex`

Statements, hypotheses and what stays outside Lean: `SupremaSup.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open arith.kernels.balls arith.kernels.exact_arith cells.kernels.sampled_bound
open scoped Matrix

namespace cells.suprema

variable [NodeCalls]

theorem CellSuprema.sup.contract : CellSuprema.sup.Contract := by
  intro M table d os K D Lr Lz F0 H shape hD C φ ψ tables obj size s ran
  unfold CellSuprema.sup at ran
  by_cases zero : ∀ h c a b, ¬ nonzero (C h c a b)
  · rw [if_pos zero, Prog.mem_pure] at ran
    subst ran
    have z0 : ∀ c h a b, coefficient C c h a b = 0 := by
      intro c h a b
      unfold coefficient
      split_ifs with hc
      · exact zero_of_not_nonzero (zero h ⟨c, hc⟩ a b)
      · rfl
    refine ⟨trivial, fun h c a b => fin_of_zero (zero h c a b), fun _ => rfl, fun _ => Or.inl rfl,
      fun x _ y _ α β => ?_⟩
    intro F
    have Fz : ∀ c, F c = 0 := fun c => by simp [F, fieldAt, z0]
    have v0 : float64Zero.val = 0 := rfl
    refine ⟨fun c => by rw [Fz]; rfl, fun _ => by simp [Fz, v0], fun _ v => by simp [Fz, v0],
      fun _ v _ => by simp [Fz, v0]⟩
  rw [if_neg zero] at ran
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at ran
  obtain ⟨_, mir, _, conj, _, sym, V, hV, out, hout, _, clean, rfl⟩ := ran
  let n1 := labelMax fun h => (H h).1
  let n2 := labelMax fun h => (H h).2
  let N := os * (d + 2)
  have os2 := obj.os2
  have N0 : 0 < N := Nat.mul_pos (by omega) (by omega)
  have lt1 : d + 2 < N := by
    change d + 2 < os * (d + 2)
    have := Nat.mul_le_mul_right (d + 2) os2
    omega
  have lt2 : d < N := lt_trans (by omega : d < d + 2) lt1
  have ang : ∀ n, 2 * n < angleCount os n := by
    intro n
    have h4 : 4 * n ≤ 2 * os * n := by
      have := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 os2)
      omega
    unfold angleCount
    omega
  have ang1 : ∀ n, 0 < angleCount os n := fun n => by have := ang n; omega
  let up := upperList H C
  obtain ⟨pr, upperm, pspec⟩ : ∃ pr : Fin K → Bool, up.Perm ((List.finRange K).filter pr) ∧
      ∀ i, pr i = true ↔ upperLabel (H i) ∧ ∃ c a b, nonzero (C i c a b) := by
    refine ⟨?pr, ?perm, ?spec⟩
    case perm =>
      show (upperList H C).Perm _
      unfold upperList
      exact List.mergeSort_perm _ _
    case spec =>
      intro i
      simp only [decide_eq_true_eq]
  have lenK : up.length ≤ K := by
    rw [upperm.length_eq]
    exact (List.length_filter_le _ _).trans (by simp)
  let X := weighted M H C
  let φ' : Fin D → Polynomial ℝ := fun a => φ (Fin.castLE hD a)
  obtain ⟨venc, vfin⟩ := CellSuprema.values_at_nodes.contract _ _ _ _ _ _ Lr Lz hD X
    (fun i a => (φ' a).eval (chebyshevZero N i.val)) (fun j b => (ψ b).eval (chebyshevZero N j.val))
    (fun i a => obj.in_r i (Fin.castLE hD a)) (fun j b => obj.in_z j b) V hV clean
  let lab : Fin up.length → ℤ × ℤ := fun h => H (up.get h)
  let B := nodeValues shape false V.val lab (angleCount os n1) (angleCount os n2)
  set Vx : ℕ → ℕ → ℕ → ℂ := fun x h c =>
    if hx : x % N < N ∧ x / N < N ∧ h < up.length ∧ c < shape.nc then
      ∑ a, ∑ b, ComplexF.val (X ⟨h, hx.2.2.1⟩ ⟨c, hx.2.2.2⟩ a b) * (((φ' a).eval (chebyshevZero N (x % N)) : ℝ) : ℂ) *
        (((ψ b).eval (chebyshevZero N (x / N)) : ℝ) : ℂ)
    else 0 with hVx
  have balls := node_balls shape false V.val lab (angleCount os n1) (angleCount os n2) N0 Vx
    (fun x h c h1 h2 hh hc => by
      have p : x % N < N ∧ x / N < N ∧ h < up.length ∧ c < shape.nc := ⟨h1, h2, hh, hc⟩
      simp only [hVx, dif_pos p]
      exact venc ⟨x % N, h1⟩ ⟨x / N, h2⟩ ⟨h, hh⟩ ⟨c, hc⟩)
  have symm : B.shape = .symmetric → ∀ x < B.n_points, ∀ a < B.N1, ∀ b < B.N2, ∀ r t : Fin 3,
      B.exact Vx x a b (3 * r.val + t.val) = B.exact Vx x a b (3 * t.val + r.val) := by
    intro hs x hx a _ b _ r t
    change shape = .symmetric at hs
    have nc9 : shape.nc = 9 := by rw [hs]; rfl
    have e : ∀ h < up.length, Vx x h (3 * r.val + t.val) = Vx x h (3 * t.val + r.val) := by
      intro h hh
      have q1 : 3 * r.val + t.val < shape.nc := by omega
      have q2 : 3 * t.val + r.val < shape.nc := by omega
      have m1 : x % N < N := Nat.mod_lt _ N0
      have m2 : x / N < N := Nat.div_lt_of_lt_mul hx
      simp only [hVx]
      rw [dif_pos ⟨m1, m2, hh, q1⟩, dif_pos ⟨m1, m2, hh, q2⟩]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      have same : C (up.get ⟨h, hh⟩) ⟨_, q1⟩ a' b' = C (up.get ⟨h, hh⟩) ⟨_, q2⟩ a' b' := by
        have v := sym hs (up.get ⟨h, hh⟩) r t ⟨_, q1⟩ ⟨_, q2⟩ rfl rfl a' b'
        exact Prod.ext v.1.1 v.2.1
      have sameX : X ⟨h, hh⟩ ⟨_, q1⟩ a' b' = X ⟨h, hh⟩ ⟨_, q2⟩ a' b' := by
        change timesReal M _ (C (up.get ⟨h, hh⟩) ⟨_, q1⟩ a' b') = timesReal M _ (C (up.get ⟨h, hh⟩) ⟨_, q2⟩ a' b')
        rw [same]
      rw [sameX]
    unfold Values.exact
    rw [if_neg (show ¬ (B.complex = true) from Bool.false_ne_true),
      if_neg (show ¬ (B.complex = true) from Bool.false_ne_true)]
    congr 2
    exact Finset.sum_congr rfl fun h hh => by rw [e h (Finset.mem_range.1 hh)]
  have ran' : (out.1, out.2) ∈ sampled_bound M table B := hout
  obtain ⟨Uf, Lf, U90, at_⟩ :=
    sampled_bound.contract M tables (B := B) (V := Vx) (lo := nodeLow V.val) balls symm ran'
  obtain ⟨Ub, Lb, radf, gap⟩ := run_facts M tables (B := B) (V := Vx) (lo := nodeLow V.val) balls symm ran'
  have radf' : ∀ i j h c, (V.val i j h c).rad.IsFin := node_radii V.val radf
  have Xfin : ∀ h c a b, FinC (X h c a b) := by
    rcases size with m | ⟨sr, sz⟩
    · exact fun h c a b => weight_fin M (H (up.get h)) (m (up.get h) c a b)
    · have s1 : up.length * shape.nc * (d + 1) ≤ 2000000 :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul lenK (shape_nc_le shape))).trans sz
      have s2 : N * (up.length * shape.nc) ≤ 2000000 :=
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul lenK (shape_nc_le shape))).trans sr
      exact vfin N0 s1 s2 radf'
  choose m hm using mir
  have upfin : ∀ i, upperLabel (H i) → ∀ c a b, FinC (C i c a b) := by
    intro i u0 c a b
    by_cases nz : ∃ c a b, nonzero (C i c a b)
    · have mem : i ∈ up := upperm.mem_iff.2 (List.mem_filter.2 ⟨List.mem_finRange _, (pspec i).2 ⟨u0, nz⟩⟩)
      obtain ⟨k, rfl⟩ := List.mem_iff_get.1 mem
      have f := Xfin k c a b
      exact ⟨(mul_rn_isFin_args M f.1).2, (mul_rn_isFin_args M f.2).2⟩
    · exact fin_of_zero fun t => nz ⟨c, a, b, t⟩
  have Cfin : ∀ h c a b, FinC (C h c a b) := by
    intro h c a b
    by_cases u0 : upperLabel (H h)
    · exact upfin h u0 c a b
    · have u1 : upperLabel (H (m h)) := by
        rw [hm]
        unfold upperLabel at u0 ⊢
        simp only [Prod.fst_neg, Prod.snd_neg]
        omega
      exact fin_conj (conj h (m h) (hm h) c a b) (upfin _ u1 c a b)
  have wX : ∀ h c a b, ComplexF.val (X h c a b) = (weight (H (up.get h)) : ℂ) * ComplexF.val (C (up.get h) c a b) :=
    fun h c a b => weight_val M _ (Cfin _ c a b) (Xfin h c a b)
  have cm : ∀ c h a b, coefficient C c (m h) a b = (starRingEnd ℂ) (coefficient C c h a b) := by
    intro c h a b
    unfold coefficient
    split_ifs with hc
    · exact val_conj (conj h (m h) (hm h) ⟨c, hc⟩ a b)
    · simp
  classical
  set S := Finset.univ.filter (fun i : Fin K => upperLabel (H i) ∧ ∃ c a b, nonzero (C i c a b)) with hS
  have Sz : ∀ c h, upperLabel (H h) → h ∉ S → ∀ a b, coefficient C c h a b = 0 := by
    intro c h u0 no a b
    unfold coefficient
    split_ifs with hc
    · refine zero_of_not_nonzero fun nz => no ?_
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u0, _, _, _, nz⟩
    · rfl
  have real := fun c x y α β => field_real H obj.inj m hm φ' ψ (coefficient C c) (cm c) S
    (fun h hh => (Finset.mem_filter.1 hh).2.1) (Sz c) x y α β
  have sample : ∀ i < N, ∀ j < N, ∀ a < angleCount os n1, ∀ b < angleCount os n2, ∀ c < shape.nc,
      B.exact Vx (j * N + i) a b c = fieldAt H φ' ψ (coefficient C c) (chebyshevZero N i) (chebyshevZero N j)
        (2 * Real.pi * a / (angleCount os n1 : ℕ)) (2 * Real.pi * b / (angleCount os n2 : ℕ)) := by
    intro i hi j hj a _ b _ c hc
    obtain ⟨-, q2, q3⟩ := node_index hi hj
    have R := real c (chebyshevZero N i) (chebyshevZero N j) (2 * Real.pi * a / (angleCount os n1 : ℕ))
      (2 * Real.pi * b / (angleCount os n2 : ℕ))
    unfold Values.exact
    rw [if_neg (show ¬ (B.complex = true) from Bool.false_ne_true)]
    refine Complex.ext ?_ (by rw [Complex.ofReal_im]; exact R.1.symm)
    rw [Complex.ofReal_re, R.2, Complex.re_sum]
    change ∑ h ∈ Finset.range up.length, (Vx (j * N + i) h c * root (angleCount os n1) (B.n h * a) *
      root (angleCount os n2) (B.l h * b)).re = _
    rw [Finset.sum_range]
    obtain ⟨g, hg⟩ : ∃ g : Fin K → ℝ, g = fun k => (if H k = 0 then 1 else 2) *
          ((∑ a', ∑ b', coefficient C c k a' b' * (((φ' a').eval (chebyshevZero N i) : ℝ) : ℂ) *
            (((ψ b').eval (chebyshevZero N j) : ℝ) : ℂ)) *
          Complex.exp (((((H k).1 : ℝ) * (2 * Real.pi * a / (angleCount os n1 : ℕ)) +
            ((H k).2 : ℝ) * (2 * Real.pi * b / (angleCount os n2 : ℕ)) : ℝ) : ℂ) * Complex.I)).re := ⟨_, rfl⟩
    have step : ∀ h : Fin up.length, (Vx (j * N + i) h.val c * root (angleCount os n1) (B.n h.val * a) *
        root (angleCount os n2) (B.l h.val * b)).re =
        g (up.get h) := by
      intro h
      have nH : B.n h.val = (H (up.get h)).1 := by
        exact dif_pos h.isLt
      have lH : B.l h.val = (H (up.get h)).2 := by
        exact dif_pos h.isLt
      have Ve : Vx (j * N + i) h.val c = (weight (H (up.get h)) : ℂ) *
          ∑ a', ∑ b', coefficient C c (up.get h) a' b' * (((φ' a').eval (chebyshevZero N i) : ℝ) : ℂ) *
            (((ψ b').eval (chebyshevZero N j) : ℝ) : ℂ) := by
        simp only [hVx]
        rw [dif_pos ⟨by rw [q2]; exact hi, by rw [q3]; exact hj, h.isLt, hc⟩, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [wX]
        simp only [q2, q3]
        unfold coefficient
        rw [dif_pos hc]
        ring
      have w : weight (H (up.get h)) = if H (up.get h) = 0 then 1 else 2 := rfl
      have assoc : ∀ p q r s : ℂ, p * q * r * s = p * (q * (r * s)) := fun p q r s => by ring
      simp only [hg]
      rw [Ve, nH, lH, assoc, root_pair, Complex.re_ofReal_mul, w]
    rw [Finset.sum_congr rfl fun h _ => step h,
      sum_list up (List.finRange K) pr upperm (List.nodup_finRange K) List.mem_finRange g]
    simp only [hg]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    rw [hS, Finset.mem_filter, Finset.mem_filter, pspec]
  have fac := sampleFactor_facts (m1 := d + 2) (m2 := d) (k1 := n1) (k2 := n2) lt1 lt2 (ang n1) (ang n2)
  set σ := sampleFactor (d + 2) d n1 n2 N (angleCount os n1) (angleCount os n2) with hσ
  have σF : σ ≤ F0.val := obj.ge
  have F1 : 1 ≤ F0.val := fac.1.trans σF
  have σ0 : 0 ≤ σ := le_trans zero_le_one fac.1
  have deg : ∀ a, (φ' a).natDegree ≤ d + 2 := fun a => obj.deg_r _
  have b1 : ∀ h, (H h).1.natAbs ≤ n1 := fun h => Finset.le_sup (f := fun h => (H h).1.natAbs) (Finset.mem_univ h)
  have b2 : ∀ h, (H h).2.natAbs ≤ n2 := fun h => Finset.le_sup (f := fun h => (H h).2.natAbs) (Finset.mem_univ h)
  by_cases hs : shape = .symmetric
  · rw [if_pos hs]
    have nc9 : shape.nc = 9 := by rw [hs]; rfl
    have gap' := gap hs (Nat.mul_pos N0 N0) (ang1 n1) (ang1 n2)
    obtain ⟨sf, sb⟩ := max_value M Uf Lf obj.fin Ub Lb gap' F1 obj.le
    refine ⟨sf, Cfin, fun z => absurd z zero, fun h => absurd hs h, fun x hx y hy α β => ?_⟩
    intro F
    refine ⟨fun c => (real c x y α β).1, (fun h => by rw [hs] at h; cases h),
      (fun h => by rw [hs] at h; cases h), fun _ v v1 => ?_⟩
    set cc : Fin K → Fin D → Fin (d + 1) → ℂ := fun h a b => ∑ p : Fin 3 × Fin 3,
      ((v p.1 * v p.2 : ℝ) : ℂ) * coefficient C (3 * p.1.val + p.2.val) h a b with hcc
    have lin : ∀ x y α β, (fieldAt H φ' ψ cc x y α β).re = ∑ r : Fin 3, ∑ t : Fin 3,
        v r * (fieldAt H φ' ψ (coefficient C (3 * r.val + t.val)) x y α β).re * v t := by
      intro x y α β
      rw [hcc, fieldAt_lin H φ' ψ (fun p : Fin 3 × Fin 3 => ((v p.1 * v p.2 : ℝ) : ℂ))
        (fun p => coefficient C (3 * p.1.val + p.2.val)), Fintype.sum_prod_type, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Complex.re_ofReal_mul]
      try dsimp only
      ring
    have D0 : 0 ≤ out.1.val - out.2.val := le_trans (by positivity) gap'
    have b := field_bound H φ' ψ cc ((out.1.val + out.2.val) / 2) ((out.1.val - out.2.val) / 2) lt1 lt2
      (ang n1) (ang n2) deg obj.deg_z b1 b2 (fun i hi j hj a ha b hb => by
        obtain ⟨q1, -, -⟩ := node_index hi hj
        have T := (at_ (j * N + i) q1 a ha b hb).2.2 hs v v1
        have e : (∑ r : Fin 3, ∑ t : Fin 3, v r * (B.exact Vx (j * N + i) a b (3 * r.val + t.val)).re * v t) =
            (fieldAt H φ' ψ cc (chebyshevZero N i) (chebyshevZero N j) (2 * Real.pi * a / (angleCount os n1 : ℕ))
              (2 * Real.pi * b / (angleCount os n2 : ℕ))).re := by
          rw [lin]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by
            rw [sample i hi j hj a ha b hb _ (by omega)]
        change out.2.val ≤ (∑ r : Fin 3, ∑ t : Fin 3, v r * (B.exact Vx (j * N + i) a b
          (3 * r.val + t.val)).re * v t) ∧ (∑ r : Fin 3, ∑ t : Fin 3, v r * (B.exact Vx (j * N + i) a b
          (3 * r.val + t.val)).re * v t) ≤ out.1.val at T
        rw [e] at T
        rw [abs_le]
        constructor <;> linarith only [T.1, T.2]) x hx y hy α β
    rw [lin] at b
    have h1 := (abs_le.1 b).2
    change _ ≤ (out.1.val - out.2.val) / 2 * σ at h1
    change (∑ r : Fin 3, ∑ t : Fin 3, v r *
      (fieldAt H φ' ψ (coefficient C (3 * r.val + t.val)) x y α β).re * v t) ≤ (maxForm M F0 out.1 out.2).val
    have h2 := mul_le_mul_of_nonneg_left σF (show 0 ≤ (out.1.val - out.2.val) / 2 by linarith only [D0])
    have e : F0.val * (out.1.val - out.2.val) / 2 = (out.1.val - out.2.val) / 2 * F0.val := by ring
    linarith only [h1, h2, sb, e]
  · rw [if_neg hs]
    have U90' : 1 / 10 ^ 90 ≤ out.1.val := U90 hs
    obtain ⟨sf, sb⟩ := norm_value M Uf obj.fin U90' ((le_abs_self _).trans Ub) F1 obj.le
    have U0 : 0 ≤ out.1.val := le_trans (by positivity) U90'
    have sU := (le_mul_of_one_le_right U0 F1).trans sb
    have bound := (mul_le_mul_of_nonneg_left σF U0).trans sb
    refine ⟨sf, Cfin, fun z => absurd z zero, fun _ => Or.inr (U90'.trans sU), fun x hx y hy α β => ?_⟩
    intro F
    have samples : ∀ i < N, ∀ j < N, ∀ a < angleCount os n1, ∀ b < angleCount os n2,
        NormAt shape (fun c => fieldAt H φ' ψ (coefficient C c) (chebyshevZero N i) (chebyshevZero N j)
          (2 * Real.pi * a / (angleCount os n1 : ℕ)) (2 * Real.pi * b / (angleCount os n2 : ℕ))) out.1.val := by
      intro i hi j hj a ha b hb
      obtain ⟨q1, -, -⟩ := node_index hi hj
      have T := at_ (j * N + i) q1 a ha b hb
      refine ⟨fun sv => ?_, fun sm v => ?_⟩
      · have t : Real.sqrt (∑ c ∈ Finset.range 3, ‖B.exact Vx (j * N + i) a b c‖ ^ 2) ≤ out.1.val := T.1 sv
        rw [← Fin.sum_univ_eq_sum_range (fun c => ‖B.exact Vx (j * N + i) a b c‖ ^ 2) 3] at t
        have e : ∀ c : Fin 3, fieldAt H φ' ψ (coefficient C c.val) (chebyshevZero N i) (chebyshevZero N j)
            (2 * Real.pi * a / (angleCount os n1 : ℕ)) (2 * Real.pi * b / (angleCount os n2 : ℕ)) =
            B.exact Vx (j * N + i) a b c.val := fun c =>
          (sample i hi j hj a ha b hb c.val (by rw [sv]; exact c.isLt)).symm
        simp only [e]
        exact t
      · have t : Real.sqrt (∑ r : Fin 3, ‖∑ q : Fin 3, B.exact Vx (j * N + i) a b (3 * r.val + q.val) * v q‖ ^ 2) ≤
            out.1.val * Real.sqrt (∑ q, ‖v q‖ ^ 2) := T.2.1 sm v
        have e : ∀ r q : Fin 3, fieldAt H φ' ψ (coefficient C (3 * r.val + q.val)) (chebyshevZero N i)
            (chebyshevZero N j) (2 * Real.pi * a / (angleCount os n1 : ℕ))
            (2 * Real.pi * b / (angleCount os n2 : ℕ)) = B.exact Vx (j * N + i) a b (3 * r.val + q.val) :=
          fun r q => (sample i hi j hj a ha b hb _ (by
            have : shape.nc = 9 := by rw [sm]; rfl
            omega)).symm
        simp only [e]
        exact t
    have NB := norm_bounds H φ' ψ (coefficient C) shape out.1.val U0 lt1 lt2 (ang n1) (ang n2) deg obj.deg_z b1 b2
      σ0 samples x hx y hy α β
    refine ⟨fun c => (real c x y α β).1, fun sv => (NB.1 sv).trans bound, fun sm v =>
      (NB.2 sm v).trans (mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _)), fun h => absurd h hs⟩

theorem CellSuprema.sup_complex.contract : CellSuprema.sup_complex.Contract := by
  intro M table d os K Lr Lz F0 H shape C l φ ψ tables obj mir conj ns s ran
  unfold CellSuprema.sup_complex at ran
  choose m hm using mir
  have cm : ∀ c h a b, coefficient C c (m h) a b = (starRingEnd ℂ) (coefficient C c h a b) := by
    intro c h a b
    unfold coefficient
    split_ifs with hc
    · exact val_conj (conj h (m h) (hm h) ⟨c, hc⟩ a b)
    · simp
  have mm : ∀ i, m (m i) = i := fun i => obj.inj (by rw [hm, hm, neg_neg])
  have ml : ∀ h, (H (m h)).2 = -(H h).2 := fun h => by rw [hm]; rfl
  have both : (∀ h, (H h).2 = l → ∀ c a b, FinC (C h c a b)) →
      ∀ h, (H h).2 = l ∨ (H h).2 = -l → ∀ c a b, FinC (C h c a b) := by
    intro fl h hl c a b
    rcases hl with q | q
    · exact fl h q c a b
    · have q' : (H (m h)).2 = l := by rw [ml, q, neg_neg]
      exact fin_conj (conj h (m h) (hm h) c a b) (fl _ q' c a b)
  split_ifs at ran with zero
  · rw [Prog.mem_pure] at ran
    subst ran
    have z1 : ∀ c h a b, (H h).2 = l → coefficient C c h a b = 0 := by
      intro c h a b hl
      unfold coefficient
      split_ifs with hc
      · exact zero_of_not_nonzero (zero h hl ⟨c, hc⟩ a b)
      · rfl
    have z2 : ∀ c h a b, (H h).2 = -l → coefficient C c h a b = 0 := by
      intro c h a b hl
      have t := z1 c (m h) a b (by rw [ml, hl, neg_neg])
      rw [cm] at t
      exact (starRingEnd ℂ).injective (by rw [t, map_zero])
    refine ⟨trivial, Or.inl rfl, fun _ => rfl,
      fun _ => both (fun h hl c a b => fin_of_zero (zero h hl c a b)), fun l' hl' x _ y _ α => ?_⟩
    intro F
    have Fz : ∀ c, F c = 0 := by
      intro c
      have z : ∀ h a b, (if (H h).2 = l' then coefficient C c h a b else 0) = 0 := by
        intro h a b
        split_ifs with e
        · rcases hl' with q | q
          · exact z1 c h a b (e.trans q)
          · exact z2 c h a b (e.trans q)
        · rfl
      change fieldAt (fun h => ((H h).1, 0)) (fun a => φ (Fin.castLE (by omega) a)) ψ
        (fun h a b => if (H h).2 = l' then coefficient C c h a b else 0) x y α 0 = 0
      unfold fieldAt
      refine Finset.sum_eq_zero fun h _ => ?_
      simp only [z]
      simp
    have v0 : float64Zero.val = 0 := rfl
    exact ⟨fun _ => by simp [Fz, v0], fun _ v => by simp [Fz, v0]⟩
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at ran
  obtain ⟨V, hV, out, hout, _, clean, rfl⟩ := ran
  classical
  let n1 := labelMax fun h => (H h).1
  let n2 := labelMax fun h => (H h).2
  let N := os * (d + 2)
  have os2 := obj.os2
  have N0 : 0 < N := Nat.mul_pos (by omega) (by omega)
  have lt1 : d + 2 < N := by
    change d + 2 < os * (d + 2)
    have := Nat.mul_le_mul_right (d + 2) os2
    omega
  have lt2 : d < N := lt_trans (by omega : d < d + 2) lt1
  have ang : ∀ n, 2 * n < angleCount os n := by
    intro n
    have h4 : 4 * n ≤ 2 * os * n := by
      have := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 os2)
      omega
    unfold angleCount
    omega
  let up := complexList H C l
  let φ' : Fin (d + 1) → Polynomial ℝ := fun a => φ (Fin.castLE (by omega) a)
  obtain ⟨venc, vfin⟩ := CellSuprema.values_at_nodes.contract _ _ _ _ _ _ Lr Lz (show d + 1 ≤ d + 3 by omega)
    (fun h => C (up.get h)) (fun i a => (φ' a).eval (chebyshevZero N i.val))
    (fun j b => (ψ b).eval (chebyshevZero N j.val))
    (fun i a => obj.in_r i (Fin.castLE (by omega) a)) (fun j b => obj.in_z j b) V hV clean
  let lab : Fin up.length → ℤ × ℤ := fun h => ((H (up.get h)).1, 0)
  let B := nodeValues shape true V.val lab (angleCount os n1) 1
  set Vx : ℕ → ℕ → ℕ → ℂ := fun x h c =>
    if hx : x % N < N ∧ x / N < N ∧ h < up.length ∧ c < shape.nc then
      ∑ a, ∑ b, ComplexF.val (C (up.get ⟨h, hx.2.2.1⟩) ⟨c, hx.2.2.2⟩ a b) *
        (((φ' a).eval (chebyshevZero N (x % N)) : ℝ) : ℂ) * (((ψ b).eval (chebyshevZero N (x / N)) : ℝ) : ℂ)
    else 0 with hVx
  have balls := node_balls shape true V.val lab (angleCount os n1) 1 N0 Vx
    (fun x h c h1 h2 hh hc => by
      have p : x % N < N ∧ x / N < N ∧ h < up.length ∧ c < shape.nc := ⟨h1, h2, hh, hc⟩
      simp only [hVx, dif_pos p]
      exact venc ⟨x % N, h1⟩ ⟨x / N, h2⟩ ⟨h, hh⟩ ⟨c, hc⟩)
  have symm : B.shape = .symmetric → ∀ x < B.n_points, ∀ a < B.N1, ∀ b < B.N2, ∀ r t : Fin 3,
      B.exact Vx x a b (3 * r.val + t.val) = B.exact Vx x a b (3 * t.val + r.val) := fun h => absurd h ns
  have ran' : (out.1, out.2) ∈ sampled_bound M table B := hout
  obtain ⟨Uf, -, U90, at_⟩ :=
    sampled_bound.contract M tables (B := B) (V := Vx) (lo := nodeLow V.val) balls symm ran'
  obtain ⟨Ub, -, radf, -⟩ := run_facts M tables (B := B) (V := Vx) (lo := nodeLow V.val) balls symm ran'
  have finl : SmallProducts d os K → ∀ h, (H h).2 = l → ∀ c a b, FinC (C h c a b) := by
    rintro ⟨sr, sz⟩ h hl c a b
    by_cases nz : ∃ c a b, nonzero (C h c a b)
    · have lenK : up.length ≤ K := by
        change (complexList H C l).length ≤ K
        unfold complexList
        exact (List.length_filter_le _ _).trans (by simp)
      have s1 : up.length * shape.nc * (d + 1) ≤ 2000000 :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul lenK (shape_nc_le shape))).trans sz
      have s2 : N * (up.length * shape.nc) ≤ 2000000 :=
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul lenK (shape_nc_le shape))).trans sr
      have mem : h ∈ up := by
        change h ∈ complexList H C l
        unfold complexList
        exact List.mem_filter.2 ⟨List.mem_finRange _, by
          simp only [decide_eq_true_eq]
          exact ⟨hl, nz⟩⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.1 mem
      exact vfin N0 s1 s2 (node_radii V.val radf) k c a b
    · exact fin_of_zero fun t => nz ⟨c, a, b, t⟩
  set H0 : Fin K → ℤ × ℤ := fun h => ((H h).1, 0) with hH0
  set cl : ℤ → ℕ → Fin K → Fin (d + 1) → Fin (d + 1) → ℂ := fun l' c h a b =>
    if (H h).2 = l' then coefficient C c h a b else 0 with hcl
  have sample : ∀ i < N, ∀ j < N, ∀ a < angleCount os n1, ∀ b < 1, ∀ c < shape.nc, ∀ β : ℝ,
      B.exact Vx (j * N + i) a b c = fieldAt H0 φ' ψ (cl l c) (chebyshevZero N i) (chebyshevZero N j)
        (2 * Real.pi * a / (angleCount os n1 : ℕ)) β := by
    intro i hi j hj a _ b _ c hc β
    obtain ⟨-, q2, q3⟩ := node_index hi hj
    unfold Values.exact
    rw [if_pos (show B.complex = true from rfl)]
    change ∑ h ∈ Finset.range up.length, Vx (j * N + i) h c * root (angleCount os n1) (B.n h * a) = _
    rw [Finset.sum_range]
    set term : Fin K → ℂ := fun k => (∑ a', ∑ b', cl l c k a' b' *
        (((φ' a').eval (chebyshevZero N i) : ℝ) : ℂ) * (((ψ b').eval (chebyshevZero N j) : ℝ) : ℂ)) *
      Complex.exp (((((H0 k).1 : ℝ) * (2 * Real.pi * a / (angleCount os n1 : ℕ)) + ((H0 k).2 : ℝ) * β : ℝ) : ℂ) *
        Complex.I) with hterm
    have F : fieldAt H0 φ' ψ (cl l c) (chebyshevZero N i) (chebyshevZero N j)
        (2 * Real.pi * a / (angleCount os n1 : ℕ)) β = ∑ k, term k := rfl
    have step : ∀ h : Fin up.length, Vx (j * N + i) h.val c * root (angleCount os n1) (B.n h.val * a) =
        term (up.get h) := by
      intro h
      have nH : B.n h.val = (H (up.get h)).1 := by
        exact dif_pos h.isLt
      have inl : (H (up.get h)).2 = l := by
        have t : up.get h ∈ complexList H C l := List.get_mem up h
        unfold complexList at t
        have t' := (List.mem_filter.1 t).2
        exact (of_decide_eq_true t').1
      have rt : root (angleCount os n1) ((H (up.get h)).1 * a) =
          Complex.exp (((((H0 (up.get h)).1 : ℝ) * (2 * Real.pi * a / (angleCount os n1 : ℕ)) +
            ((H0 (up.get h)).2 : ℝ) * β : ℝ) : ℂ) * Complex.I) := by
        unfold root
        congr 1
        simp only [hH0, Int.cast_zero, zero_mul, add_zero]
        push_cast
        ring
      rw [nH, rt]
      simp only [hterm]
      congr 1
      simp only [hVx]
      rw [dif_pos ⟨by rw [q2]; exact hi, by rw [q3]; exact hj, h.isLt, hc⟩]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      simp only [q2, q3]
      simp only [hcl, if_pos inl, coefficient, dif_pos hc]
    obtain ⟨pr, perm, pspec⟩ : ∃ pr : Fin K → Bool, up.Perm ((List.finRange K).filter pr) ∧
        ∀ i, pr i = true ↔ (H i).2 = l ∧ ∃ c a b, nonzero (C i c a b) := by
      refine ⟨?pr, ?perm, ?spec⟩
      case perm =>
        show (complexList H C l).Perm _
        unfold complexList
        exact List.Perm.refl _
      case spec =>
        intro i
        simp only [decide_eq_true_eq]
    rw [F, Finset.sum_congr rfl fun h _ => step h,
      sum_list up (List.finRange K) pr perm (List.nodup_finRange K) List.mem_finRange]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ no => ?_
    have z : ∀ a' b', cl l c k a' b' = 0 := by
      intro a' b'
      simp only [hcl]
      split_ifs with e
      · unfold coefficient
        split_ifs with hc'
        · refine zero_of_not_nonzero fun nz => no ?_
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (pspec k).2 ⟨e, _, _, _, nz⟩⟩
      · rfl
    simp [hterm, z]
  have fac := sampleFactor_facts (m1 := d + 2) (m2 := d) (k1 := n1) (k2 := n2) lt1 lt2 (ang n1) (ang n2)
  set σ := sampleFactor (d + 2) d n1 0 N (angleCount os n1) 1 with hσ
  have σF : σ ≤ F0.val := fac.2.trans obj.ge
  have F1 : 1 ≤ F0.val := fac.1.trans obj.ge
  have σ0 : 0 ≤ σ := le_trans zero_le_one (sampleFactor_facts (m1 := d + 2) (m2 := d) (k1 := n1) (k2 := 0) lt1 lt2
    (ang n1) (by omega : 2 * 0 < 1)).1
  have deg : ∀ a, (φ' a).natDegree ≤ d + 2 := fun a => obj.deg_r _
  have b1 : ∀ h, (H0 h).1.natAbs ≤ n1 := fun h => Finset.le_sup (f := fun h => (H h).1.natAbs) (Finset.mem_univ h)
  have b2 : ∀ h, (H0 h).2.natAbs ≤ 0 := fun h => le_rfl
  have U90' : 1 / 10 ^ 90 ≤ out.1.val := U90 ns
  obtain ⟨sf, sb⟩ := norm_value M Uf obj.fin U90' ((le_abs_self _).trans Ub) F1 obj.le
  have U0 : 0 ≤ out.1.val := le_trans (by positivity) U90'
  have sU := (le_mul_of_one_le_right U0 F1).trans sb
  have bound := (mul_le_mul_of_nonneg_left σF U0).trans sb
  refine ⟨sf, Or.inr (U90'.trans sU), fun z => absurd z zero, fun small => both (finl small),
    fun l' hl' x hx y hy α => ?_⟩
  intro F
  have samples : ∀ i < N, ∀ j < N, ∀ a < angleCount os n1, ∀ b < (1 : ℕ),
      NormAt shape (fun c => fieldAt H0 φ' ψ (cl l c) (chebyshevZero N i) (chebyshevZero N j)
        (2 * Real.pi * a / (angleCount os n1 : ℕ)) (2 * Real.pi * b / (1 : ℕ))) out.1.val := by
    intro i hi j hj a ha b hb
    obtain ⟨q1, -, -⟩ := node_index hi hj
    have T := at_ (j * N + i) q1 a ha b hb
    refine ⟨fun sv => ?_, fun sm v => ?_⟩
    · have t : Real.sqrt (∑ c ∈ Finset.range 3, ‖B.exact Vx (j * N + i) a b c‖ ^ 2) ≤ out.1.val := T.1 sv
      rw [← Fin.sum_univ_eq_sum_range (fun c => ‖B.exact Vx (j * N + i) a b c‖ ^ 2) 3] at t
      have e : ∀ c : Fin 3, fieldAt H0 φ' ψ (cl l c.val) (chebyshevZero N i) (chebyshevZero N j)
          (2 * Real.pi * a / (angleCount os n1 : ℕ)) (2 * Real.pi * b / (1 : ℕ)) =
          B.exact Vx (j * N + i) a b c.val := fun c =>
        (sample i hi j hj a ha b hb c.val (by rw [sv]; exact c.isLt) _).symm
      simp only [e]
      exact t
    · have t : Real.sqrt (∑ r : Fin 3, ‖∑ q : Fin 3, B.exact Vx (j * N + i) a b (3 * r.val + q.val) * v q‖ ^ 2) ≤
          out.1.val * Real.sqrt (∑ q, ‖v q‖ ^ 2) := T.2.1 sm v
      have e : ∀ r q : Fin 3, fieldAt H0 φ' ψ (cl l (3 * r.val + q.val)) (chebyshevZero N i)
          (chebyshevZero N j) (2 * Real.pi * a / (angleCount os n1 : ℕ)) (2 * Real.pi * b / (1 : ℕ)) =
          B.exact Vx (j * N + i) a b (3 * r.val + q.val) :=
        fun r q => (sample i hi j hj a ha b hb _ (by
          have : shape.nc = 9 := by rw [sm]; rfl
          omega) _).symm
      simp only [e]
      exact t
  have NB := norm_bounds H0 φ' ψ (cl l) shape out.1.val U0 lt1 lt2 (ang n1) (by omega : 2 * 0 < 1) deg obj.deg_z
    b1 b2 σ0 samples x hx y hy α 0
  have NB1 : NormAt shape (fun c => fieldAt H0 φ' ψ (cl l c) x y α 0)
      (M.mul_rn (M.mul_rn out.1 F0) (cells.budgets.UP M)).val :=
    ⟨fun sv => (NB.1 sv).trans bound, fun sm v =>
      (NB.2 sm v).trans (mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _))⟩
  rcases hl' with q | q
  · have e : F = fun c => fieldAt H0 φ' ψ (cl l c) x y α 0 := by
      funext c
      subst q
      rfl
    rw [e]
    exact NB1
  · have flip : ∀ c, F c = (starRingEnd ℂ) (fieldAt H0 φ' ψ (cl l c) x y α 0) := by
      intro c
      change fieldAt H0 φ' ψ (cl l' c) x y α 0 = _
      unfold fieldAt
      rw [map_sum]
      refine (Fintype.sum_bijective m (Function.Involutive.bijective mm) _ _ fun h => ?_).symm
      have ce : ∀ a b, cl l' c (m h) a b = (starRingEnd ℂ) (cl l c h a b) := by
        intro a b
        simp only [hcl]
        have iff : (H (m h)).2 = l' ↔ (H h).2 = l := by
          rw [ml, q]
          exact neg_inj
        by_cases e : (H h).2 = l
        · rw [if_pos (iff.2 e), if_pos e, cm]
        · rw [if_neg (fun t => e (iff.1 t)), if_neg e, map_zero]
      have nm : (H0 (m h)).1 = -(H0 h).1 := by
        change (H (m h)).1 = -(H h).1
        rw [hm]
        rfl
      rw [map_mul, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ce]
      · rw [← Complex.exp_conj]
        congr 1
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I, nm]
        push_cast
        ring
    refine ⟨fun sv => ?_, fun sm v => ?_⟩
    · have := NB1.1 sv
      simpa only [flip, RCLike.norm_conj] using this
    · have t := NB1.2 sm (fun t => (starRingEnd ℂ) (v t))
      have e : ∀ r : Fin 3, ‖∑ t : Fin 3, F (3 * r.val + t.val) * v t‖ =
          ‖∑ t : Fin 3, fieldAt H0 φ' ψ (cl l (3 * r.val + t.val)) x y α 0 * (starRingEnd ℂ) (v t)‖ := by
        intro r
        rw [← RCLike.norm_conj (∑ t : Fin 3, F (3 * r.val + t.val) * v t), map_sum]
        congr 1
        exact Finset.sum_congr rfl fun t _ => by rw [map_mul, flip, Complex.conj_conj]
      simp only [RCLike.norm_conj] at t
      simp only [e]
      exact t

end cells.suprema

#print axioms cells.suprema.CellSuprema.sup.contract
#print axioms cells.suprema.CellSuprema.sup_complex.contract
