import Audit.bounds.SubCellUnscaled

/-!
# `bounds/second_model_suprema.py`, `_sub_cell_suprema`: the contract

Page: `second_model_suprema.md`, section `_sub_cell_suprema`, "Concludes". For one sub-cell of one mesh cell, with and
without labels, and also where `single` is true (all sampled labels have `l = 0`), **every output of (I), (II) and
(III)** is covered: `bounds.second_model_suprema._sub_cell_suprema.contract`.

By hand, and named as hypotheses (no theorem supplies them):

| hypothesis | page |
|---|---|
| `Step1` (in `Run`, and in `UnscRun` for the majorants without powers) | step 1 |
| `Step4` (in `Run`), `Step4U` (in `UnscRun`) | (4.1) in step 4, step 11 |
| `Good`, `GoodDev` and the same lines in `FirstRun`, `SingleRun` | (6.2) in step 6 |
| `GoodCtr`, `GoodDif` and the same lines in `SingleRun` | step 8, the field of the constants |
| `GoodV`, `GoodVC`, `GoodVD` | step 10, at the samples |
| `ctrBig` (in `SecondNum`) | step 9, "Second bounds": `err_ctr ≥ 1e-112` |

The other hypotheses are the data limits, the tests of the program (`Run`, `Shared`, `big` in `FirstNum`, `Ok`) and the
range monitor (`NoLoss`, `Kept`, `…Kept`, `TailU`). `fine` is `fac_fine`; that it is finite and `≥ 1` is assumed, since
no test of the program says it.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-! ## What all outputs share -/

/-- `n_a1f`, line 479. -/
def fineCount (J : ℕ) : ℕ := if J = 0 then 1 else 8 * angleCount 24 J

/-- `err_ctr[p]`, line 632. -/
noncomputable def errCtr {m n : ℕ} (L : Fin nh → Label m n) (S : Finset (Fin nh)) (p : Fin 4) : Prog Float64Val := do
  let s ← weighted M D S (fun h => (L h).nodeH p)
  pure (M.mul_rn s (lit M (1 / 10 ^ 11)))

variable {P : Proposals nh} {T : Tables} {C : Coefs nh nct ncx} {zt zx : Float64Val}
  {czT : Fin (nodeCount P.nt) → Float64Val} {czX : Fin (nodeCount P.nx) → Float64Val}
  {hn : Fin (nodeCount P.nx) → Float64Val} {L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)}
  {a : Fin nh → Fin 24 → ℝ → ℝ → ℂ}

/-- The labels, the sampled ones `S`, `j1max = J`, `largest_level = Lm`, and the three factors. -/
structure Shared (P : Proposals nh) (T : Tables) (C : Coefs nh nct ncx) (zt zx : Float64Val)
    (czT : Fin (nodeCount P.nt) → Float64Val) (czX : Fin (nodeCount P.nx) → Float64Val)
    (hn : Fin (nodeCount P.nx) → Float64Val) (L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx))
    (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (S : Finset (Fin nh)) (J Lm : ℕ) (fac1 fac2 fine : Float64Val) : Prop where
  run : Run M D P T C zt zx czT czX hn L a
  tab : TabOk M D T
  /-- at most 1200 labels (`checks/clauses.py:862`), all distinct (`weights/tail.py:87`) -/
  many : nh ≤ 1200
  distinct : Function.Injective D.beta
  /-- `(0,0)` is never dropped (lines 439-448) -/
  zero : ∀ h, D.beta h = (0, 0) → h ∈ S
  J2 : J ≤ 200
  L2 : Lm ≤ 100
  hJ : ∀ h ∈ S, ((D.beta h).1 - (D.beta h).2).natAbs ≤ J
  hLm : ∀ h ∈ S, (D.beta h).2.natAbs ≤ Lm
  m1 : fac1 ∈ angFac M J (angleCount 24 J)
  m2 : fac2 ∈ angFac M Lm (angleCount 10 Lm)
  mf : ∃ f ∈ angFac M J (fineCount J), fine = M.mul_rn f float64One
  t1 : fac1.IsFin ∧ 1 ≤ fac1.val
  t2 : fac2.IsFin ∧ 1 ≤ fac2.val
  tf : fine.IsFin ∧ 1 ≤ fine.val

variable {S : Finset (Fin nh)} {J Lm : ℕ} {fac1 fac2 fine : Float64Val}

lemma Shared.ctx (K : Shared M D P T C zt zx czT czX hn L a S J Lm fac1 fac2 fine) :
    Ctx M D P T C zt zx czT czX hn L a S J Lm (angleCount 24 J) (angleCount 10 Lm) fac1 fac2 where
  run := K.run
  many := K.many
  hJ := K.hJ
  hLm := K.hLm
  hN1 := by unfold angleCount; omega
  hN2 := by unfold angleCount; omega
  f1 := angFac_low M (by unfold angleCount; omega) (by unfold angleCount; omega)
    (by have := K.J2; unfold angleCount; omega) K.m1 K.t1.1 K.t1.2
  f2 := angFac_low M (by unfold angleCount; omega) (by unfold angleCount; omega)
    (by have := K.L2; unfold angleCount; omega) K.m2 K.t2.1 K.t2.2
  fin1 := K.t1.1
  fin2 := K.t2.1

lemma Shared.fine_ok (K : Shared M D P T C zt zx czT czX hn L a S J Lm fac1 fac2 fine) :
    2 * J < fineCount J ∧ angleFactor J (fineCount J) ≤ fine.val := by
  have c : 2 * J < fineCount J ∧ (J = 0 ∨ 10 * J ≤ fineCount J) ∧ fineCount J ≤ 100000 := by
    have := K.J2
    unfold fineCount angleCount
    split_ifs with h <;> omega
  obtain ⟨f, hf, e⟩ := K.mf
  have ff : (M.mul_rn f float64One).IsFin := by rw [← e]; exact K.tf.1
  have v : fine.val = f.val := by
    rw [e, mul_rn_val M ff, val_float64One, mul_one, rn_of_unbounded M (isFloat64Unbounded_val (mul_rn_isFin_args M ff).1)]
  refine ⟨c.1, ?_⟩
  rw [v]
  exact angFac_low M c.2.1 (by omega) c.2.2 hf (mul_rn_isFin_args M ff).1 (by rw [← v]; exact K.tf.2)

lemma errCtr_nn (H : Run M D P T C zt zx czT czX hn L a) {p : Fin 4} {ctr : Float64Val}
    (h : ctr ∈ errCtr M D L S p) : NonNegOrInf ctr := by
  unfold errCtr at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨lf, lv⟩ := lit_small M (x := 1 / 10 ^ 11) (by rw [abs_of_nonneg (by positivity)]; norm_num)
  refine nonNegOrInf_mul_rn M (nn_weighted M D S (fun h => ?_) hs)
    (nonNegOrInf_of_fin lf (by rw [lv]; exact rn_nonneg M (by positivity)))
  have hL := H.hL h
  unfold label at hL
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_each] at hL
  obtain ⟨maj, -, ee, -, amp, -, gT, -, gX, -, mT, -, mX, -, mftv, -, mfqv, -, md, -, nodeR, hnR,
    nodeH, hnH, rndH, -, fTq, -, fXq, -, e⟩ := hL
  rw [e]
  obtain ⟨⟨k, hk⟩, -⟩ := hnH p
  dsimp only
  rw [hk]; exact nn_rss M (hnR p k)

/-! ## Fields -/

/-- `r` is `field_bound` of the part `p` where `single` is true, for the field of the labels with `keep`. -/
def SingleRun (czT : Fin (nodeCount P.nt) → Float64Val) (hn : Fin (nodeCount P.nx) → Float64Val)
    (L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)) (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ)
    (zt zx : Float64Val) (S : Finset (Fin nh)) (J : ℕ) (fac1 fac2 fine : Float64Val) (p : Fin 4) (keep : Fin nh → Prop)
    [DecidablePred keep] (r : Float64Val) : Prop :=
  ∃ (an a2 atC atD e0 ctr e1 e2 out : Float64Val) (Ā : Fin nh → Fin 24 → ℂ)
    (V dv Vd : Sample (angleCount 24 J) (angleCount 10 0) (nodeCount P.nt) (nodeCount P.nx) →
      Fin (partSize p) → Float64Val) (Vc : Fin (fineCount J) → Fin (partSize p) → Float64Val),
    an ∈ peakRss M V ∧ a2 ∈ peakRss M dv ∧ atC ∈ peakRss M Vc ∧ atD ∈ peakRss M Vd ∧
    e0 ∈ weighted M D S (fun h => (L h).rndH p) ∧ ctr ∈ errCtr M D L S p ∧
    e1 ∈ weighted M D S (fun h => (L h).fTq p) ∧ e2 ∈ weighted M D S (fun h => (L h).fXq p) ∧
    out ∈ weighted M D Sᶜ (fun h => (L h).boundH p) ∧
    r ∈ fieldSingle M zt zx fac1 fac2 an a2 fine atC atD e0 ctr e1 e2 out ∧
    (∀ s i, Kept ((V s i).val * (V s i).val)) ∧ (∀ s i, Kept ((dv s i).val * (dv s i).val)) ∧
    (∀ s i, Kept ((Vc s i).val * (Vc s i).val)) ∧ (∀ s i, Kept ((Vd s i).val * (Vd s i).val)) ∧
    Good M D P czT hn a (S.filter keep) p e0 V ∧ GoodDev M D P czT hn a (S.filter keep) p e0 dv ∧
    GoodCtr D (S.filter keep) p ctr Ā Vc ∧ GoodDif M D P czT hn a (S.filter keep) p e0 ctr Ā Vd ∧
    FirstKept M zt zx fac1 fac2 an a2 e0 e1 e2 ∧ CentredKept M zt zx fac1 fine atC atD e0 ctr e1 e2

/-- `field_bound`, in both cases. -/
def FieldRun (czT : Fin (nodeCount P.nt) → Float64Val) (hn : Fin (nodeCount P.nx) → Float64Val)
    (L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)) (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ)
    (zt zx : Float64Val) (S : Finset (Fin nh)) (J Lm : ℕ) (fac1 fac2 fine : Float64Val) (p : Fin 4)
    (keep : Fin nh → Prop) [DecidablePred keep] (r : Float64Val) : Prop :=
  (Lm ≠ 0 ∧ FirstRun M D czT hn L a zt zx S J Lm p keep r) ∨
    (Lm = 0 ∧ SingleRun M D czT hn L a zt zx S J fac1 fac2 fine p keep r)

lemma field_run (K : Shared M D P T C zt zx czT czX hn L a S J Lm fac1 fac2 fine) {p : Fin 4} {keep : Fin nh → Prop}
    [DecidablePred keep] {r : Float64Val} (run : FieldRun M D czT hn L a zt zx S J Lm fac1 fac2 fine p keep r)
    (fin : r.IsFin) :
    ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 4000 * u) * ‖field D (Finset.univ.filter keep) p (fun h c => a h c ξ η) α1 α2‖ ≤ r.val := by
  rcases run with ⟨-, run⟩ | ⟨z, run⟩
  · exact first_run_bound M D K.run K.many K.J2 K.L2 K.hJ K.hLm run fin
  subst z
  have Q := K.ctx
  have H := K.run
  have u0 := u_pos
  obtain ⟨f1, f2⟩ := K.fine_ok
  obtain ⟨an, a2, atC, atD, e0, ctr, e1, e2, out, Ā, V, dv, Vd, Vc, han, ha2, hC, hD, h0, hctr, h1, h2, hout, hr, kV, kD,
    kC, kVd, good, goodD, goodC, goodV, nl, nlc⟩ := run
  unfold fieldSingle at hr
  simp only [Prog.mem_bind, Prog.mem_pure] at hr
  obtain ⟨m, hm, rfl⟩ := hr
  obtain ⟨mf, outf⟩ := add_rn_isFin_args M fin
  have sub : S.filter keep ⊆ S := Finset.filter_subset _ _
  have hJ' : ∀ h ∈ S.filter keep, ((D.beta h).1 - (D.beta h).2).natAbs ≤ J := fun h hh => K.hJ h (sub hh)
  have hL' : ∀ h ∈ S.filter keep, (D.beta h).2.natAbs ≤ 0 := fun h hh => K.hLm h (sub hh)
  have part : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 6000 * u) * ‖field D (S.filter keep) p (fun h c => a h c ξ η) α1 α2‖ ≤ m.val := by
    intro ξ hξ η hη α1 α2
    rcases tmin_two hm with e | e
    · rw [e] at mf ⊢
      exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
        (first_part M D H K.many p sub hJ' hL' Q.hN1 Q.hN2 Q.f1 Q.f2 han ha2 kV kD h1 h2 good goodD nl mf ξ hξ η hη α1 α2)
    · rw [e] at mf ⊢
      exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
        (centred_part M D H K.many p sub hJ' hL' Q.hN1 (by unfold angleCount; omega) f1 Q.f1 f2 hC hD kC kVd h1 h2
          (nn_weighted M D S (fun h => nn_rnd M D H h p) h0).2 Ā goodC goodV nlc mf ξ hξ η hη α1 α2)
  intro ξ hξ η hη α1 α2
  have union : S.filter keep ∪ Sᶜ.filter keep = Finset.univ.filter keep := by
    rw [← Finset.filter_union, Finset.union_compl]
  have o := (out_low M D H K.many (Finset.filter_subset keep Sᶜ) p hout outf hξ hη α1 α2).2
  have h := add_two (by norm_num) (by norm_num) (norm_nonneg _) (norm_nonneg _) (part ξ hξ η hη α1 α2) o
    (norm_add_le _ _) fin
  rw [← field_union D (Finset.disjoint_filter_filter disjoint_compl_right), union] at h
  exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans h

/-! ## `lam` and `strain_opnorm` -/

/-- Lines 651-669. `r = (lam, strain_opnorm)`. -/
def LamRun (czT : Fin (nodeCount P.nt) → Float64Val) (hn : Fin (nodeCount P.nx) → Float64Val)
    (L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)) (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ)
    (zt zx : Float64Val) (S : Finset (Fin nh)) (J Lm : ℕ) (fac1 fac2 fine : Float64Val)
    (r : Float64Val × Float64Val) : Prop :=
  ∃ (la mu a2 e0 e1 e2 out : Float64Val) (first : Float64Val × Float64Val)
    (V dv : Sample (angleCount 24 J) (angleCount 10 Lm) (nodeCount P.nt) (nodeCount P.nx) →
      Fin (partSize 2) → Float64Val),
    FirstNum M D V dv L S zt zx fac1 fac2 la mu a2 e0 e1 e2 ∧ Good M D P czT hn a S 2 e0 V ∧
    GoodDev M D P czT hn a S 2 e0 dv ∧ out ∈ weighted M D Sᶜ (fun h => (L h).boundH 2) ∧
    first ∈ lamStrain M ⟨zt, zx, fac1, la, mu, e0, e1, e2, errA2 M fac2 a2 e0, out⟩ ∧
    ((Lm ≠ 0 ∧ r = first) ∨
      (Lm = 0 ∧ ∃ (lac muc dev ctr : Float64Val) (Ā : Fin nh → Fin 24 → ℂ)
        (Vd : Sample (angleCount 24 J) (angleCount 10 Lm) (nodeCount P.nt) (nodeCount P.nx) →
          Fin (partSize 2) → Float64Val) (Vc : Fin (fineCount J) → Fin (partSize 2) → Float64Val),
        ctr ∈ errCtr M D L S 2 ∧ SecondNum M D Vc Vd L S J zt zx fac1 lac muc dev e0 e1 e2 fine ctr ∧
        GoodCtr D S 2 ctr Ā Vc ∧ GoodDif M D P czT hn a S 2 e0 ctr Ā Vd ∧
        r ∈ lamStrainSingle M ⟨zt, zx, fac1, la, mu, e0, e1, e2, errA2 M fac2 a2 e0, out⟩ fine lac muc dev ctr first))

lemma lam_all (K : Shared M D P T C zt zx czT czX hn L a S J Lm fac1 fac2 fine) {r : Float64Val × Float64Val}
    (run : LamRun M D czT hn L a zt zx S J Lm fac1 fac2 fine r) : LamHolds D a r.1 r.2 := by
  obtain ⟨la, mu, a2, e0, e1, e2, out, first, V, dv, n, good, goodD, hout, hf, cases⟩ := run
  have F := lam_run M D K.ctx n good goodD hout hf
  rcases cases with ⟨-, rfl⟩ | ⟨z, lac, muc, dev, ctr, Ā, Vd, Vc, -, n2, goodC, goodV, hr⟩
  · exact F
  · subst z
    exact lam_run_single M D K.ctx n2 goodC goodV hout F hr

/-! ## `V_plus` and `V_minus` -/

/-- Lines 671-701 for one sign. -/
def SpeedRun (P : Proposals nh) (T : Tables) (czT : Fin (nodeCount P.nt) → Float64Val)
    (hn : Fin (nodeCount P.nx) → Float64Val)
    (L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx)) (a : Fin nh → Fin 24 → ℝ → ℝ → ℂ)
    (zt zx : Float64Val) (S : Finset (Fin nh)) (J Lm : ℕ) (fac1 fac2 fine wsup : Float64Val) (σ : ℝ)
    (v : Float64Val) : Prop :=
  ∃ (an a2 e0 w r1 r2 out bv : Float64Val)
    (V dv : Sample (angleCount 24 J) (angleCount 10 Lm) (nodeCount P.nt) (nodeCount P.nx) →
      Fin (partSize 0) → Float64Val),
    w ∈ w2 M D.ta D.tb ∧ SpeedCut M D P T L S w r1 r2 ∧
    SpeedFirst M D zt zx fac1 fac2 L S V dv an a2 e0 w r1 r2 ∧ GoodV M D P czT hn a S σ e0 w V ∧
    GoodDev M D P czT hn a S 0 e0 dv ∧ out ∈ weighted M D Sᶜ (fun h => (L h).boundH 0) ∧
    Kept (out.val * w.val) ∧ Kept ((M.sub_rn float64One D.ta).val * wsup.val) ∧
    ((Lm ≠ 0 ∧ bv = vBound M D zt zx fac1 an (errA2 M fac2 a2 e0) e0 w r1 r2) ∨
      (Lm = 0 ∧ ∃ (atC atD ctr : Float64Val) (Ā : Fin nh → Fin 24 → ℂ) (yb : EuclideanSpace ℝ (Fin (partSize 0)))
        (Vd : Sample (angleCount 24 J) (angleCount 10 Lm) (nodeCount P.nt) (nodeCount P.nx) →
          Fin (partSize 0) → Float64Val) (Vc : Fin (fineCount J) → Fin (partSize 0) → Float64Val),
        ctr ∈ errCtr M D L S 0 ∧ SpeedSecond M D zt zx fac1 L S J Vc Vd fine atC atD e0 ctr w r1 r2 ∧
        GoodVC D S ctr w Ā yb Vc ∧ GoodVD M D P czT hn a S σ e0 ctr w Ā yb Vd ∧
        bv ∈ tmin ![vBound M D zt zx fac1 an (errA2 M fac2 a2 e0) e0 w r1 r2,
          vCentred M D zt zx fac1 fine atC atD e0 ctr w r1 r2])) ∧
    v ∈ vSpeed M D bv out w wsup

/-- `SpeedClaim` in terms of `motion`. -/
lemma speedClaim_of {σ : ℝ} {v : Float64Val} (h : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
    ∀ a' : ℝ, |a' - D.a.val| ≤ 100 * u * D.a.val → ‖motion D Finset.univ a σ a' ξ η α1 α2‖ ≤ v.val) :
    SpeedClaim D a σ v := by
  intro ξ hξ η hη α1 α2 a' ha
  refine le_trans (le_of_eq ?_) (h ξ hξ η hη α1 α2 a' ha)
  rw [EuclideanSpace.norm_eq]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Real.norm_eq_abs, sq_abs]
  rfl

lemma speed_all (K : Shared M D P T C zt zx czT czX hn L a S J Lm fac1 fac2 fine) (a0 : 0 ≤ D.a.val) (a7 : D.a.val ≤ 7)
    (af : D.a.IsFin) {wsup : Float64Val}
    (hws : wsup.IsFin → ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 3000 * u) * (tOf D ξ * (1 - tOf D ξ) * ‖field D Finset.univ 0 (fun h c => a h c ξ η) α1 α2‖) ≤ wsup.val)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {v : Float64Val}
    (run : SpeedRun M D P T czT hn L a zt zx S J Lm fac1 fac2 fine wsup σ v) (vf : v.IsFin) : SpeedClaim D a σ v := by
  obtain ⟨an, a2, e0, w, r1, r2, out, bv, V, dv, hw, sc, n, good, goodD, hout, k1, k2, cases, hv⟩ := run
  have A : SpeedArgs M D w σ := ⟨hw, K.tab.argT.L0_range.1, a0, a7, hσ⟩
  refine speedClaim_of D fun ξ hξ η hη α1 α2 a' ha => ?_
  refine speed_run M D K.run K.many A K.tab.argT.L0_range.2 K.tab.argT.fin.2.2.2.2.1 af ha hout k1 k2 (fun bf => ?_) hws
    hv vf ξ hξ η hη α1 α2
  have u0 := u_pos
  rcases cases with ⟨-, rfl⟩ | ⟨z, atC, atD, ctr, Ā, yb, Vd, Vc, -, n2, goodC, goodV, hb⟩
  · intro ξ hξ η hη α1 α2
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
      (speed_first M D K.ctx A sc n good goodD ha bf ξ hξ η hη α1 α2)
  · subst z
    intro ξ hξ η hη α1 α2
    rcases tmin_two hb with e | e
    · rw [e] at bf ⊢
      exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
        (speed_first M D K.ctx A sc n good goodD ha bf ξ hξ η hη α1 α2)
    · rw [e] at bf ⊢
      exact speed_second M D K.ctx A sc n2 goodC goodV ha bf ξ hξ η hη α1 α2

/-! ## The whole call -/

/-- The data limits that both branches need. -/
structure Limits : Prop where
  ok : SubCellOk M D
  L0f : D.L0.IsFin
  L01 : 10 ≤ D.L0.val
  L02 : D.L0.val ≤ 100
  af : D.a.IsFin
  a0 : 0 ≤ D.a.val
  a7 : D.a.val ≤ 7

/-- One call for one sub-cell with labels: `q` are the ten arrays, `boundH` output (II). `a` are the exact amplitudes,
`b` those of `∇ω` times `s³ / (L0² t)`. -/
def LabelRun (a b : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (boundH : Fin nh → Fin 4 → Float64Val) (q : Pot) : Prop :=
  ∃ (P : Proposals nh) (T : Tables) (C : Coefs nh nct ncx) (zt zx : Float64Val)
    (czT : Fin (nodeCount P.nt) → Float64Val) (czX : Fin (nodeCount P.nx) → Float64Val)
    (hn : Fin (nodeCount P.nx) → Float64Val) (L : Fin nh → Label (nodeCount P.nt) (nodeCount P.nx))
    (S : Finset (Fin nh)) (J Lm : ℕ) (fac1 fac2 fine : Float64Val),
    Shared M D P T C zt zx czT czX hn L a S J Lm fac1 fac2 fine ∧ boundH = (fun h p => (L h).boundH p) ∧
    FieldRun M D czT hn L a zt zx S J Lm fac1 fac2 fine 1 (fun _ => True) q.omega_sup ∧
    FieldRun M D czT hn L a zt zx S J Lm fac1 fac2 fine 3 (fun _ => True) q.gradomega_sup ∧
    FieldRun M D czT hn L a zt zx S J Lm fac1 fac2 fine 3 (fun h => D.beta h ≠ (0, 0)) q.gradomega_nonmean_sup ∧
    q.g0 ∈ weighted M D (S.filter fun h => D.beta h = (0, 0)) (fun h => (L h).boundH 3) ∧
    LamRun M D czT hn L a zt zx S J Lm fac1 fac2 fine (q.lam, q.strain_opnorm) ∧
    (∃ fb, FieldRun M D czT hn L a zt zx S J Lm fac1 fac2 fine 0 (fun _ => True) fb ∧
      q.W_sup = M.mul_rn fb (w1 M D.ta D.tb) ∧ Kept (fb.val * (w1 M D.ta D.tb).val)) ∧
    SpeedRun M D P T czT hn L a zt zx S J Lm fac1 fac2 fine q.W_sup (-1) q.V_plus ∧
    SpeedRun M D P T czT hn L a zt zx S J Lm fac1 fac2 fine q.W_sup 1 q.V_minus ∧
    (∃ (per : Fin nh → Float64Val) (A : Fin nh → Fin 9 → Amp (nodeCount P.nt) (nodeCount P.nx))
      (un : Fin nh → Fin 24 → Maj),
      (∀ h, per h ∈ unscaledLabel M D zt zx (tNodes M D czT) (L h) (A h) (un h)) ∧ q.gradomega_unscaled ∈ unscaled M D per ∧
      (D.t0.val = 0 → ∀ h, UnscRun M D zt zx P.nt P.nx (tNodes M D czT) (L h) (A h) (un h) (b h) (yT M D czT) (yH D hn)))

/-- What the call concludes: (I), (II). A number that `ok` does not test is bounded only where it is finite. -/
structure ConcludesAll (a b : Fin nh → Fin 24 → ℝ → ℝ → ℂ) (boundH : Fin nh → Fin 4 → Float64Val) (q : Pot) :
    Prop where
  five : Concludes D a boundH q
  lam : LamClaim D a q.lam
  strain : q.strain_opnorm.IsFin → StrainClaim D a q.strain_opnorm
  vplus : SpeedClaim D a (-1) q.V_plus
  vminus : SpeedClaim D a 1 q.V_minus
  unscaled : q.gradomega_unscaled.IsFin → UnscaledClaim D b q.gradomega_unscaled


lemma label_run {b : Fin nh → Fin 24 → ℝ → ℝ → ℂ} (lim : Limits M D) {boundH : Fin nh → Fin 4 → Float64Val} {q : Pot}
    (run : LabelRun M D a b boundH q) (ok : Ok q) : ConcludesAll D a b boundH q := by
  have u0 := u_pos
  obtain ⟨P, T, C, zt, zx, czT, czX, hn, L, S, J, Lm, fac1, fac2, fine, K, rfl, omega, grad, nonmean, g0, lam,
    ⟨fb, wrun, we, wk⟩, vp, vm, per, A, un, hper, hg, hun⟩ := run
  obtain ⟨o0, o1, o2, o3, o4, o5, o6⟩ := ok
  have H := K.run
  have drop : ∀ {x y : ℝ}, 0 ≤ x → (1 + 4000 * u) * x ≤ y → x ≤ y := fun x0 h =>
    (le_mul_of_one_le_left x0 (by linarith)).trans h
  have univ : (Finset.univ.filter fun _ : Fin nh => True) = Finset.univ := Finset.filter_true _
  have sampled : (S.filter fun h => D.beta h = (0, 0)) = Finset.univ.filter fun h => D.beta h = (0, 0) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun x => x.2, fun x => ⟨K.zero h x, x⟩⟩
  rw [sampled] at g0
  have hw : fb.IsFin → ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 4000 * u) * ‖field D Finset.univ 0 (fun h c => a h c ξ η) α1 α2‖ ≤ fb.val := by
    intro fbf ξ hξ η hη α1 α2
    have h := field_run M D K wrun fbf ξ hξ η hη α1 α2
    rwa [univ] at h
  have hws : q.W_sup.IsFin → ∀ t ∈ Set.Icc D.ta.val D.tb.val, ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1,
      ∀ α1 α2 : ℝ, (1 + 3000 * u) * (t * (1 - t) * ‖field D Finset.univ 0 (fun h c => a h c ξ η) α1 α2‖) ≤ q.W_sup.val := by
    intro wf t ht ξ hξ η hη α1 α2
    rw [we] at wf ⊢
    exact w_sup_low M D H.ok (fb := fb) (N := fun _ => ‖field D Finset.univ 0 (fun h c => a h c ξ η) α1 α2‖)
      (fun _ => norm_nonneg _) (fun fbf s _ => hw fbf ξ hξ η hη α1 α2) wk wf t ht
  have hws' : q.W_sup.IsFin → ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ∀ η ∈ Set.Icc (-1 : ℝ) 1, ∀ α1 α2 : ℝ,
      (1 + 3000 * u) * (tOf D ξ * (1 - tOf D ξ) * ‖field D Finset.univ 0 (fun h c => a h c ξ η) α1 α2‖) ≤ q.W_sup.val :=
    fun wf ξ hξ η hη α1 α2 => hws wf _ (tOf_mem M D H.ok hξ) ξ hξ η hη α1 α2
  have LH := lam_all M D K lam
  refine ⟨⟨fun ξ hξ η hη α1 α2 => ?_, fun ξ hξ η hη α1 α2 => ?_, fun ξ hξ η hη α1 α2 => ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h := field_run M D K omega o1 ξ hξ η hη α1 α2
    rw [univ] at h
    exact drop (norm_nonneg _) h
  · have h := field_run M D K grad o2 ξ hξ η hη α1 α2
    rw [univ] at h
    exact drop (norm_nonneg _) h
  · exact drop (norm_nonneg _) (field_run M D K nonmean o3 ξ hξ η hη α1 α2)
  · intro h0 b0 ξ hξ η hη
    have one : (Finset.univ.filter fun h => D.beta h = (0, 0)) = {h0} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun e => K.distinct (e.trans b0.symm), fun e => e ▸ b0⟩
    rw [one] at g0
    exact g0_low M D H K.many b0 g0 o4 ξ hξ η hη
  · intro none
    have empty : (Finset.univ.filter fun h => D.beta h = (0, 0)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun h _ => none h
    rw [empty] at g0
    exact weighted_empty M D g0
  · intro wf t ht ξ hξ η hη α1 α2
    refine le_trans (le_mul_of_one_le_left ?_ (by linarith)) (hws wf t ht ξ hξ η hη α1 α2)
    exact mul_nonneg (mul_nonneg (H.ok.ta0.trans ht.1) (by linarith [ht.2, H.ok.tb1])) (norm_nonneg _)
  · intro h p fin ξ hξ η hη
    have lb := label_bound M D H.ok (h := h) H.nt0 H.nt1 H.nx0 H.nx1 H.hzt H.hzx H.testT H.testX H.testK H.hct
      H.hcx H.hhn (H.hL h) (a h) (H.step1t h) (H.step1x h) (H.step4 h) (H.noloss h) p fin ξ hξ η hη
    exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)).trans lb
  · exact LH.lam o0
  · exact fun f => LH.op f
  · exact speed_all M D K lim.a0 lim.a7 lim.af hws' (by norm_num) vp o5
  · exact speed_all M D K lim.a0 lim.a7 lim.af hws' (by norm_num) vm o6
  · exact unscaled_sum M D H K.many K.tab.argT.fin.2.2.1 hun hper hg

/-- The branch without labels (lines 275-280): `nh = 0`. -/
lemma no_label {D : Data 0 nct ncx} {a b : Fin 0 → Fin 24 → ℝ → ℝ → ℂ} {boundH : Fin 0 → Fin 4 → Float64Val}
    (lim : Limits M D) (ok : Ok (noLabel M D)) : ConcludesAll D a b boundH (noLabel M D) := by
  have z : ∀ (S : Finset (Fin 0)) (p : Fin 4) (A : Fin 0 → Fin 24 → ℂ) (α1 α2 : ℝ), field D S p A α1 α2 = 0 := by
    intro S p A α1 α2
    unfold field
    ext i
    simp [Finset.eq_empty_of_isEmpty S]
  have q0 : ∀ x : Fin 3 → ℝ, quad 0 x = 0 := fun x => map_zero (quadL x)
  have zero : (float64Zero : Float64Val).val = 0 := rfl
  have frame : ∀ σ : ℝ, σ ^ 2 = 1 → SpeedClaim D a σ (frameSpeed M D) := by
    intro σ hσ
    refine speedClaim_of D fun ξ hξ η _ α1 α2 a' ha => ?_
    have t0 := (tOf_unit M D lim.ok hξ).1
    unfold motion
    rw [z, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith [lim.L01]) t0), frameC_norm hσ]
    exact noLabel_speed M D lim.ok lim.L0f lim.L01 lim.L02 lim.af lim.a0 lim.a7 ok.2.2.2.2.2.1 _
      (tOf_mem M D lim.ok hξ) (hOf D η) a' ha
  refine ⟨⟨fun ξ _ η _ α1 α2 => ?_, fun ξ _ η _ α1 α2 => ?_, fun ξ _ η _ α1 α2 => ?_, fun h => h.elim0, fun _ => rfl,
    fun _ t _ ξ _ η _ α1 α2 => ?_, fun h => h.elim0⟩, ⟨le_rfl, fun ξ _ η _ α1 α2 x _ => ?_⟩,
    fun _ ξ _ η _ α1 α2 x _ => ?_, frame (-1) (by norm_num), frame 1 (by norm_num), fun _ _ ξ _ η _ => ?_⟩
  · rw [z, norm_zero]; exact zero.ge
  · rw [z, norm_zero]; exact zero.ge
  · rw [z, norm_zero]; exact zero.ge
  · rw [z, norm_zero, mul_zero]; exact zero.ge
  · rw [z, q0]; exact zero.ge
  · rw [z, q0, abs_zero]; exact zero.ge
  · rw [Fin.sum_univ_zero]; exact zero.ge

end bounds.second_model_suprema.SubCell

namespace bounds.second_model_suprema

open SubCell

/-- **Contract of `_sub_cell_suprema`** for one sub-cell: where `ok` is true, all ten arrays of (I) and the bounds (II)
hold. The hypotheses that rest on the proof by hand are listed in the header of this file. -/
theorem _sub_cell_suprema.contract (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)
    {a b : Fin nh → Fin 24 → ℝ → ℝ → ℂ} {boundH : Fin nh → Fin 4 → Float64Val} {q : Pot} (lim : Limits M D)
    (run : (nh = 0 ∧ q = noLabel M D) ∨ LabelRun M D a b boundH q) (ok : Ok q) : ConcludesAll D a b boundH q := by
  rcases run with ⟨z, rfl⟩ | run
  · subst z
    exact no_label M lim ok
  · exact label_run M D lim run ok

#print axioms _sub_cell_suprema.contract

end bounds.second_model_suprema
