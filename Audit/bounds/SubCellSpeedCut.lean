import Audit.bounds.SubCellLamRun

/-!
# `_sub_cell_suprema`, step 10: what a degree misses of the motion

The motion is `t (1-t)² F_W + L₀ t (½ sin θ, ∓a sin θ, ½ cos θ)`. In `t` the second part is linear, and the first has on
the ellipse the bound `t_up · s_up²` times the majorant (`tailW1_cut`). In `θ` the sine and the cosine are cut
(`frame_cut`), with the bounds of `theta_bounds` on the ellipse. No `ROUND_UP` stands in `tail_w1`; the 1300 u that
`ez_sup` leaves pay its roundings.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace bounds.second_model_suprema.SubCell

open bounds.second_model_suprema

variable (M : ArithModel) {nh nct ncx : ℕ} (D : Data nh nct ncx)

/-! ## Ellipses -/

/-- The closed ellipse with the half axes `a`, `b` lies in the ellipse given by the distances to `±1`. -/
lemma ellipse_in {ρ : ℝ} (ρ1 : 1 < ρ) {z : ℂ} (hz : z ∈ bernsteinEllipse ρ) : InEllipse ρ z := by
  have ρ0 : 0 < ρ := lt_trans one_pos ρ1
  set a := bernsteinA ρ with ha
  set b := bernsteinB ρ with hb
  have ii : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ ρ0.ne'
  have ab : b ^ 2 = a ^ 2 - 1 := by
    rw [ha, hb]; unfold bernsteinA bernsteinB; linear_combination (-1 : ℝ) * ii
  have i1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ ρ1
  have b0 : 0 < b := by rw [hb]; unfold bernsteinB; linarith
  have a1 : 1 ≤ a := by
    have : 0 ≤ (ρ - 1) * (1 - ρ⁻¹) := mul_nonneg (by linarith) (by linarith)
    rw [ha]; unfold bernsteinA; nlinarith
  have a0 : 0 < a := by linarith
  have eq : (z.re / a) ^ 2 + (z.im / b) ^ 2 = 1 := hz
  have y2 : z.im ^ 2 = b ^ 2 * (1 - (z.re / a) ^ 2) := by
    have : (z.im / b) ^ 2 = 1 - (z.re / a) ^ 2 := by linarith
    rw [← this]; field_simp
  have xa : |z.re / a| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (z.im / b)]
  obtain ⟨x1, x2⟩ := abs_le.1 xa
  set x := z.re / a with hx
  have re : z.re = a * x := by rw [hx]; field_simp
  have n1 : ‖z - 1‖ = a - x := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_sq (show 0 ≤ a - x by linarith)]
    congr 1
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    rw [y2, ab, re]; ring
  have n2 : ‖z + 1‖ = a + x := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_sq (show 0 ≤ a + x by linarith)]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    rw [y2, ab, re]; ring
  unfold InEllipse
  rw [n1, n2, one_div]
  refine le_of_eq ?_
  rw [ha]; unfold bernsteinA; ring

lemma ellipse_nonempty {ρ : ℝ} (ρ1 : 1 < ρ) : ∃ z, z ∈ bernsteinEllipse ρ := by
  have ρ0 : 0 < ρ := lt_trans one_pos ρ1
  have A0 : bernsteinA ρ ≠ 0 := by
    have : 0 < bernsteinA ρ := by unfold bernsteinA; have := inv_pos.2 ρ0; positivity
    exact this.ne'
  refine ⟨((bernsteinA ρ : ℝ) : ℂ), ?_⟩
  show (((bernsteinA ρ : ℝ) : ℂ).re / bernsteinA ρ) ^ 2 + (((bernsteinA ρ : ℝ) : ℂ).im / bernsteinB ρ) ^ 2 = 1
  rw [Complex.ofReal_re, Complex.ofReal_im, div_self A0, zero_div]; norm_num

lemma Extends.nonneg {g : ℝ → ℂ} {ρ B : ℝ} (ρ1 : 1 < ρ) (h : Extends g ρ B) : 0 ≤ B := by
  obtain ⟨V, F, -, -, -, Fb, -⟩ := h
  obtain ⟨z, hz⟩ := ellipse_nonempty ρ1
  exact (norm_nonneg _).trans (Fb z hz)

/-- What a degree misses of one function. -/
lemma Extends.cut {g : ℝ → ℂ} {ρ B : ℝ} (ρ1 : 1 < ρ) (h : Extends g ρ B) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : ‖g x - ChebyshevCut.chebCut n g x‖ ≤ 2 * B * cutG ρ n := by
  have B0 := h.nonneg ρ1
  obtain ⟨V, F, Vo, Vs, Fa, Fb, Fe⟩ := h
  have c := ChebyshevCut.cut_error ρ1 B0 Vo Vs Fa Fb n hx
  rw [chebCut_congr Fe n, Fe x hx] at c
  refine c.trans (le_of_eq ?_)
  unfold cutG; ring

/-- A product with an entire function. -/
lemma Extends.mul {g : ℝ → ℂ} {ρ B K : ℝ} (ρ1 : 1 < ρ) (h : Extends g ρ B) {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (mK : ∀ z ∈ bernsteinEllipse ρ, ‖m z‖ ≤ K) : Extends (fun x => m x * g x) ρ (K * B) := by
  have B0 := h.nonneg ρ1
  obtain ⟨V, F, Vo, Vs, Fa, Fb, Fe⟩ := h
  refine ⟨V, fun z => m z * F z, Vo, Vs, (hm.differentiableOn.analyticOnNhd Vo).mul Fa, fun z hz => ?_,
    fun x hx => by simp only [Fe x hx]⟩
  rw [norm_mul]
  exact mul_le_mul (mK z hz) (Fb z hz) (norm_nonneg _) ((norm_nonneg _).trans (mK z hz))

lemma Extends.of_entire {ρ K : ℝ} {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (mK : ∀ z ∈ bernsteinEllipse ρ, ‖m z‖ ≤ K) : Extends (fun x => m x) ρ K :=
  ⟨Set.univ, m, isOpen_univ, Set.subset_univ _, hm.differentiableOn.analyticOnNhd isOpen_univ, mK, fun _ _ => rfl⟩

lemma rho_one (j : Fin 7) : 1 < (lit M (ellipses j)).val := lt_of_lt_of_le (by norm_num) (rho_range M j).1

/-- The minimum over the ellipses, without `ROUND_UP`. -/
lemma minTail_cut {n : ℕ} (n0 : 4 ≤ n) (n1 : n ≤ 64) {maj g : Fin 7 → Float64Val} {mm : Float64Val}
    (hg : ∀ j, g j ∈ geo M n j) (hm : mm ∈ minTail M maj g) (mf : mm.IsFin) {f : ℝ → ℂ} {κ : ℝ} (κ0 : 0 ≤ κ)
    (ext : ∀ j, (maj j).IsFin → Extends f (lit M (ellipses j)).val (κ * |(maj j).val|))
    (two : ∀ j, Kept (2 * (maj j).val)) (kg : ∀ j, Kept ((M.mul_rn (lit M 2) (maj j)).val * (g j).val))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖f x - ChebyshevCut.chebCut n f x‖ ≤ (1 + 30 * u) * (κ * |mm.val|) := by
  have u0 := u_pos
  have u1 := u_le16
  have c0 := one_sub_u_nonneg
  obtain ⟨⟨j, hj⟩, -⟩ := hm
  replace hj : mm = M.mul_rn (M.mul_rn (lit M 2) (maj j)) (g j) := hj
  have tf : (M.mul_rn (M.mul_rn (lit M 2) (maj j)) (g j)).IsFin := by rw [← hj]; exact mf
  obtain ⟨t2f, gf⟩ := mul_rn_isFin_args M tf
  obtain ⟨-, majf⟩ := mul_rn_isFin_args M t2f
  obtain ⟨Glow, gl⟩ := geo_low M n0 n1 j (hg j) gf
  have cut := (ext j majf).cut (rho_one M j) n hx
  refine cut.trans ?_
  set G := cutG (lit M (ellipses j)).val n
  have G0 : 0 < G := lt_of_lt_of_le (by positivity) Glow
  have g0 : 0 ≤ (g j).val := le_trans (mul_nonneg (by norm_num at u1 ⊢; linarith) G0.le) gl
  have v2 : (1 - u) * (2 * |(maj j).val|) ≤ |(M.mul_rn (lit M 2) (maj j)).val| := by
    rw [mul_rn_val M t2f, (two_lit M).2]
    have := abs_rn_ge M (two j)
    rwa [abs_mul, abs_two] at this
  have mmv : (1 - u) * (|(M.mul_rn (lit M 2) (maj j)).val| * (g j).val) ≤ |mm.val| := by
    rw [hj, mul_rn_val M tf]
    have := abs_rn_ge M (kg j)
    rwa [abs_mul, abs_of_nonneg g0] at this
  set m := |(maj j).val|
  have m0 : 0 ≤ m := abs_nonneg _
  have h1 : (1 - u) * ((1 - u) * (2 * m) * ((1 - 20 * u) * G)) ≤ |mm.val| := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c0) mmv
    exact mul_le_mul v2 gl (mul_nonneg (by norm_num at u1 ⊢; linarith) G0.le) (abs_nonneg _)
  have h2 : 2 * m * G ≤ (1 + 30 * u) * |mm.val| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 30 * u by linarith))
    have e : (1 + 30 * u) * ((1 - u) * ((1 - u) * (2 * m) * ((1 - 20 * u) * G)))
        = ((1 + 30 * u) * ((1 - u) ^ 2 * (1 - 20 * u))) * (2 * m * G) := by ring
    rw [e]
    refine le_mul_of_one_le_left (by positivity) ?_
    have h3 := bernoulli_one_sub_u 2
    push_cast at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 - 20 * u by norm_num at u1 ⊢; linarith)
    have h5 : 1 ≤ (1 + 30 * u) * ((1 - 2 * u) * (1 - 20 * u)) := by
      have : 0 ≤ u * u * u := by positivity
      norm_num at u1
      nlinarith
    exact h5.trans (mul_le_mul_of_nonneg_left h4 (by linarith))
  calc 2 * (κ * m) * G = κ * (2 * m * G) := by ring
    _ ≤ κ * ((1 + 30 * u) * |mm.val|) := mul_le_mul_of_nonneg_left h2 κ0
    _ = _ := by ring

/-! ## The sub-cell in its local variables -/

/-- The point `t` of the local variable `ξ`. -/
noncomputable def tOf (ξ : ℝ) : ℝ := (D.ta.val + D.tb.val) / 2 + (D.tb.val - D.ta.val) / 2 * ξ

/-- The angle `θ` of the local variable `η`. -/
noncomputable def hOf (η : ℝ) : ℝ := (D.ha.val + D.hb.val) / 2 + (D.hb.val - D.ha.val) / 2 * η

lemma tOf_mem (ok : SubCellOk M D) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) : tOf D ξ ∈ Set.Icc D.ta.val D.tb.val := by
  have w := ok.wideT
  have w0 : 0 ≤ (D.tb.val - D.ta.val) / 2 := le_trans (by positivity) w
  have h1 := mul_le_mul_of_nonneg_left hξ.1 w0
  have h2 := mul_le_mul_of_nonneg_left hξ.2 w0
  unfold tOf
  constructor <;> linarith

lemma tOf_unit (ok : SubCellOk M D) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ tOf D ξ ∧ tOf D ξ ≤ 1 :=
  ⟨ok.ta0.trans (tOf_mem M D ok hξ).1, (tOf_mem M D ok hξ).2.trans ok.tb1⟩

/-- The factor `t (1-t)²` of `W`. -/
noncomputable def gOf (ξ : ℝ) : ℝ := tOf D ξ * (1 - tOf D ξ) ^ 2

/-- What `t_bounds` and `theta_bounds` need, and that the four tables are theirs. -/
structure TabOk (T : Tables) : Prop where
  mem : T ∈ tables M D
  argT : t_bounds.Arguments D.ta D.tb D.t0 D.t1 D.L0 D.rc
  argH : theta_bounds.Arguments D.ha D.hb D.x0 D.x1

variable {T : Tables}

lemma tab_t (H : TabOk M D T) (j : Fin 7) {z : ℂ} (hz : z ∈ bernsteinEllipse (lit M (ellipses j)).val) :
    IsUp (T.et j).t_up ‖(((D.ta.val + D.tb.val) / 2 : ℝ) + ((D.tb.val - D.ta.val) / 2 : ℝ) * z : ℂ)‖ ∧
      IsUp (T.et j).s_up ‖(1 - (((D.ta.val + D.tb.val) / 2 : ℝ) + ((D.tb.val - D.ta.val) / 2 : ℝ) * z) : ℂ)‖ := by
  have h := H.mem
  unfold tables at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨t, ht, x, -, rfl⟩ := h
  have r := (t_bounds.contract M H.argT ht).1 j z (ellipse_in (rho_one M j) hz)
  exact ⟨r.t_up, r.s_up⟩

lemma tab_h (H : TabOk M D T) (j : Fin 7) {z : ℂ} (hz : z ∈ bernsteinEllipse (lit M (ellipses j)).val) :
    IsUp (T.ex j).q_up ‖Complex.sin (((D.ha.val + D.hb.val) / 2 : ℝ) + ((D.hb.val - D.ha.val) / 2 : ℝ) * z)‖ ∧
      IsUp (T.ex j).x_up ‖Complex.cos (((D.ha.val + D.hb.val) / 2 : ℝ) + ((D.hb.val - D.ha.val) / 2 : ℝ) * z)‖ := by
  have h := H.mem
  unfold tables at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨t, -, x, hx, rfl⟩ := h
  have r := (theta_bounds.contract M H.argH hx).1 j z (ellipse_in (rho_one M j) hz)
  exact ⟨r.q_up, r.x_up⟩

lemma up_nonneg {v : Float64Val} {x : ℝ} (h : IsUp v x) (x0 : 0 ≤ x) : v.IsFin ∧ 0 ≤ v.val := ⟨h.1, x0.trans h.2⟩

/-! ## `tail_w1` -/

/-- `ts2`, line 680. -/
noncomputable def ts2 (T : Tables) (j : Fin 7) : Float64Val :=
  M.mul_rn (T.et j).t_up (M.mul_rn (T.et j).s_up (T.et j).s_up)

/-- `tail_w1` of one label loses nothing by being small. -/
structure TailKept (T : Tables) (maj : Fin 24 → Maj) (g : Fin 7 → Float64Val) : Prop where
  s : ∀ j, Kept ((T.et j).s_up.val * (T.et j).s_up.val)
  t : ∀ j, Kept ((T.et j).t_up.val * (M.mul_rn (T.et j).s_up (T.et j).s_up).val)
  prod : ∀ (i : Fin 3) j, Kept (((maj (comp 0 i)).t j).val * (ts2 M T j).val)
  two : ∀ (i : Fin 3) j, Kept (2 * (M.mul_rn ((maj (comp 0 i)).t j) (ts2 M T j)).val)
  geo : ∀ (i : Fin 3) j, Kept ((M.mul_rn (lit M 2) (M.mul_rn ((maj (comp 0 i)).t j) (ts2 M T j))).val * (g j).val)
  seg : ∀ i : Fin 3, ∀ m ∈ minTail M (fun j => M.mul_rn ((maj (comp 0 i)).t j) (ts2 M T j)) g,
    Kept (m.val * (maj (comp 0 i)).fqSeg.val) ∧
    Kept ((M.mul_rn m (maj (comp 0 i)).fqSeg).val * (M.mul_rn m (maj (comp 0 i)).fqSeg).val)

/-- **In `t`**: `tail_w1` bounds what the degree misses of `t (1-t)² Â_W`. -/
lemma tailW1_cut (H : TabOk M D T) {n : ℕ} (n0 : 4 ≤ n) (n1 : n ≤ 64) {maj : Fin 24 → Maj}
    {g : Fin 7 → Float64Val} (hg : ∀ j, g j ∈ geo M n j) {a : Fin 24 → ℝ → ℝ → ℂ}
    (step1 : Step1 M a (fun c => (maj c).t) (fun c => (maj c).fqSeg)) (k : TailKept M T maj g) {r : Float64Val}
    (hr : r ∈ tailW1 M T maj g) (rf : r.IsFin) {ξ η : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1)
    (hη : η ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt (∑ i, ‖(gOf D ξ : ℂ) * a (comp 0 i) ξ η
      - ChebyshevCut.chebCut n (fun t => (gOf D t : ℂ) * a (comp 0 i) t η) ξ‖ ^ 2) ≤ (1 + 60 * u) * r.val := by
  have u0 := u_pos
  have u1 := u_le16
  have c0 := one_sub_u_nonneg
  unfold tailW1 at hr
  simp only [Prog.mem_bind, Prog.mem_each] at hr
  obtain ⟨m, hm, hr⟩ := hr
  have hm' : ∀ i : Fin 3, m i ∈ minTail M (fun j => M.mul_rn ((maj (comp 0 i)).t j) (ts2 M T j)) g := hm
  obtain ⟨xf, r0, low⟩ := rss_lower M hr rf (fun i => (k.seg i (m i) (hm' i)).2)
  have one : ∀ i : Fin 3, ‖(gOf D ξ : ℂ) * a (comp 0 i) ξ η
      - ChebyshevCut.chebCut n (fun t => (gOf D t : ℂ) * a (comp 0 i) t η) ξ‖
      ≤ (1 + 40 * u) * |(M.mul_rn (m i) (maj (comp 0 i)).fqSeg).val| := by
    intro i
    obtain ⟨mf, sf⟩ := mul_rn_isFin_args M (xf i)
    set σ := (maj (comp 0 i)).fqSeg
    have c := minTail_cut M n0 n1 hg (hm' i) mf (f := fun t => (gOf D t : ℂ) * a (comp 0 i) t η)
      (κ := (1 + 5 * u) * |σ.val|) (by positivity) (fun j pf => by
        obtain ⟨majf, tsf⟩ := mul_rn_isFin_args M pf
        obtain ⟨tupf, ssf⟩ := mul_rn_isFin_args M (show (M.mul_rn _ _).IsFin from tsf)
        have ext := step1 (comp 0 i) j majf sf η hη
        obtain ⟨z0, hz0⟩ := ellipse_nonempty (rho_one M j)
        have t0 := (up_nonneg (tab_t M D H j hz0).1 (norm_nonneg _)).2
        have s0 := (up_nonneg (tab_t M D H j hz0).2 (norm_nonneg _)).2
        have hK := ext.mul (rho_one M j)
          (m := fun z : ℂ => (((D.ta.val + D.tb.val) / 2 : ℝ) + ((D.tb.val - D.ta.val) / 2 : ℝ) * z : ℂ)
            * (1 - (((D.ta.val + D.tb.val) / 2 : ℝ) + ((D.tb.val - D.ta.val) / 2 : ℝ) * z)) ^ 2)
          (K := (T.et j).t_up.val * (T.et j).s_up.val ^ 2) (by fun_prop) (fun z hz => by
            obtain ⟨h1, h2⟩ := tab_t M D H j hz
            rw [norm_mul, norm_pow]
            exact mul_le_mul h1.2 (pow_le_pow_left₀ (norm_nonneg _) h2.2 2) (by positivity) t0)
        have fe : (fun x : ℝ => (((D.ta.val + D.tb.val) / 2 : ℝ) + ((D.tb.val - D.ta.val) / 2 : ℝ) * (x : ℂ) : ℂ)
            * (1 - (((D.ta.val + D.tb.val) / 2 : ℝ) + ((D.tb.val - D.ta.val) / 2 : ℝ) * (x : ℂ))) ^ 2
            * a (comp 0 i) x η) = fun t => (gOf D t : ℂ) * a (comp 0 i) t η := by
          funext x; unfold gOf tOf; push_cast; ring
        rw [fe] at hK
        obtain ⟨V, F, h1, h2, h3, h4, h5⟩ := hK
        refine ⟨V, F, h1, h2, h3, fun z hz => (h4 z hz).trans ?_, h5⟩
        -- the rounded product
        have s2 : (1 - u) * (T.et j).s_up.val ^ 2 ≤ (M.mul_rn (T.et j).s_up (T.et j).s_up).val := by
          rw [mul_rn_val M ssf, sq]; exact rn_ge_kept M (k.s j) (mul_nonneg s0 s0)
        have s20 := le_trans (mul_nonneg c0 (sq_nonneg _)) s2
        have t2 : (1 - u) * ((T.et j).t_up.val * (M.mul_rn (T.et j).s_up (T.et j).s_up).val) ≤ (ts2 M T j).val := by
          unfold ts2
          rw [mul_rn_val M (show (M.mul_rn _ _).IsFin from tsf)]
          exact rn_ge_kept M (k.t j) (mul_nonneg t0 s20)
        set X := (T.et j).t_up.val * (T.et j).s_up.val ^ 2 with hX
        have X0 : 0 ≤ X := by positivity
        have ts : (1 - u) * ((1 - u) * X) ≤ (ts2 M T j).val := by
          refine le_trans (mul_le_mul_of_nonneg_left ?_ c0) t2
          exact le_trans (le_of_eq (by rw [hX]; ring)) (mul_le_mul_of_nonneg_left s2 t0)
        have ts0 : 0 ≤ (ts2 M T j).val := le_trans (mul_nonneg c0 (mul_nonneg c0 X0)) ts
        have p : (1 - u) * (|((maj (comp 0 i)).t j).val| * (ts2 M T j).val)
            ≤ |(M.mul_rn ((maj (comp 0 i)).t j) (ts2 M T j)).val| := by
          rw [mul_rn_val M pf]
          have := abs_rn_ge M (k.prod i j)
          rwa [abs_mul, abs_of_nonneg ts0] at this
        have q := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ts (abs_nonneg _)) c0).trans p
        rw [abs_mul]
        have pw : 1 ≤ (1 + 5 * u) * ((1 - u) * ((1 - u) * (1 - u))) := by
          have h3 := bernoulli_one_sub_u 3
          push_cast at h3
          have e : (1 - u) ^ 3 = (1 - u) * ((1 - u) * (1 - u)) := by ring
          rw [e] at h3
          refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by linarith))
          norm_num at u1; nlinarith
        have Y0 : 0 ≤ X * |((maj (comp 0 i)).t j).val| := mul_nonneg X0 (abs_nonneg _)
        have h6 : X * |((maj (comp 0 i)).t j).val|
            ≤ (1 + 5 * u) * |(M.mul_rn ((maj (comp 0 i)).t j) (ts2 M T j)).val| := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_left q (by linarith))
          refine (le_mul_of_one_le_left Y0 pw).trans (le_of_eq (by ring))
        have h7 := mul_le_mul_of_nonneg_right h6 (abs_nonneg σ.val)
        refine le_trans (le_of_eq (by ring)) (h7.trans (le_of_eq (by ring))))
      (k.two i) (k.geo i) hξ
    refine c.trans ?_
    have l : (1 - u) * (|(m i).val| * |σ.val|) ≤ |(M.mul_rn (m i) σ).val| := by
      rw [mul_rn_val M (xf i)]
      have := abs_rn_ge M (k.seg i (m i) (hm' i)).1
      rwa [abs_mul] at this
    have Z0 : 0 ≤ |(m i).val| * |σ.val| := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left l (show 0 ≤ 1 + 40 * u by linarith))
    have e : (1 + 30 * u) * ((1 + 5 * u) * |σ.val| * |(m i).val|)
        = ((1 + 30 * u) * (1 + 5 * u)) * (|(m i).val| * |σ.val|) := by ring
    rw [e, ← mul_assoc (1 + 40 * u)]
    refine mul_le_mul_of_nonneg_right ?_ Z0
    norm_num at u1; nlinarith
  have k0 : (0 : ℝ) ≤ 1 + 40 * u := by linarith
  refine (sqrt_sum_le (fun i => norm_nonneg _) one).trans ?_
  have e : (∑ i : Fin 3, ((1 + 40 * u) * |(M.mul_rn (m i) (maj (comp 0 i)).fqSeg).val|) ^ 2)
      = (1 + 40 * u) ^ 2 * ∑ i : Fin 3, (M.mul_rn (m i) (maj (comp 0 i)).fqSeg).val ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, sq_abs]
  change Real.sqrt (∑ i : Fin 3, ((1 + 40 * u) * |(M.mul_rn (m i) (maj (comp 0 i)).fqSeg).val|) ^ 2) ≤ _
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k0]
  have h3 := pow_small _ (by norm_num) (Real.sqrt_nonneg _) low
  refine (mul_le_mul_of_nonneg_left h3 k0).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ r0
  norm_num at u1; nlinarith

end bounds.second_model_suprema.SubCell

#print axioms bounds.second_model_suprema.SubCell.tailW1_cut
