import Audit.adjoint.AdjointCellValue

/-!
Lower bounds of the held numbers of `cell_bounds`, VALUE and GRADIENT: each rounded operation with a finite result.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra orbit.box

namespace cell_bounds


/-- A square is `>= 0`, `+inf` or not a number. -/
lemma sq_nn (M : ArithModel) (a : Float64Val) : NonNegOrInf (M.mul_rn a a) := by
  have round : ∀ y : ℝ, 0 ≤ y → NonNegOrInf (roundRNVal M.rn M.rn_mem y) := by
    intro y y0
    unfold roundRNVal
    split_ifs with h1 h2
    · exact ⟨by simp, fun _ => rn_nonneg M y0⟩
    · exact ⟨by simp, fun h => h.elim⟩
    · have h0 : y = 0 := le_antisymm (le_of_not_gt h2) y0
      rw [h0, rn_zero, abs_zero] at h1
      exact absurd omegaMax_nonneg h1
  cases a with
  | finite v hv =>
    rw [mul_rn_finite M (a := .finite v hv) (b := .finite v hv) trivial trivial]
    exact round _ (mul_self_nonneg v)
  | posInf =>
    rw [M.mul_rn_eq]
    exact ⟨by simp [ieeeMul], fun h => by simp [ieeeMul, Float64Val.IsFin] at h⟩
  | negInf =>
    rw [M.mul_rn_eq]
    exact ⟨by simp [ieeeMul], fun h => by simp [ieeeMul, Float64Val.IsFin] at h⟩
  | nan =>
    rw [M.mul_rn_eq]
    exact ⟨by simp [ieeeMul], fun h => by simp [ieeeMul, Float64Val.IsFin] at h⟩

lemma square_norm_nn (M : ArithModel) (w : Fin 16 → Float64Val) {q : Float64Val} (qn : NonNegOrInf q) :
    NonNegOrInf (square_norm M w q) :=
  nonNegOrInf_add_rn M (sq_nn M _) (nonNegOrInf_mul_rn M qn (nonNegOrInf_add_rn M (sq_nn M _) (sq_nn M _)))

lemma gradient_square_nn (M : ArithModel) (w : Fin 16 → Float64Val) (x : Float64Val) {q : Float64Val}
    (qn : NonNegOrInf q) : NonNegOrInf (gradient_square M w x q) := by
  unfold gradient_square _square
  have s := sq_nn M
  refine nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M
    (nonNegOrInf_add_rn M (s _) (nonNegOrInf_mul_rn M qn ?_)) (s _)) (s _)) (s _)) (s _)
  exact nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (s _) (s _)) (s _)) (s _)

/-- A product of two numbers `>= 0` with a finite result. -/
lemma mul_low (M : ArithModel) {a b : Float64Val} (an : NonNegOrInf a) (bn : NonNegOrInf b)
    (f : (M.mul_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ 0 ≤ a.val ∧ 0 ≤ b.val ∧ 0 ≤ (M.mul_rn a b).val ∧
      (1 - u) * (a.val * b.val) - etaMin / 2 ≤ (M.mul_rn a b).val := by
  obtain ⟨af, bf⟩ := mul_rn_isFin_args M f
  have a0 := an.2 af
  have b0 := bn.2 bf
  rw [mul_rn_val M f]
  exact ⟨af, bf, a0, b0, rn_nonneg M (mul_nonneg a0 b0), rn_ge M (mul_nonneg a0 b0)⟩

/-- A sum of two numbers `>= 0` with a finite result. -/
lemma add_low (M : ArithModel) {a b : Float64Val} (an : NonNegOrInf a) (bn : NonNegOrInf b)
    (f : (M.add_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ 0 ≤ a.val ∧ 0 ≤ b.val ∧ (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val := by
  obtain ⟨af, bf⟩ := add_rn_isFin_args M f
  have a0 := an.2 af
  have b0 := bn.2 bf
  exact ⟨af, bf, a0, b0, one_sub_mul_le_add_rn M f (add_nonneg a0 b0)⟩

/-- A number that is exactly representable and `>= 0`. -/
lemma lit_nat (M : ArithModel) {m : ℕ} (hm : m ≤ 2000000) : (lit M (m : ℝ)).IsFin ∧ (lit M (m : ℝ)).val = m ∧
    NonNegOrInf (lit M (m : ℝ)) := by
  have f : IsFloat64 (((m : ℤ)) : ℝ) := isFloat64_int (by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by exact_mod_cast hm : (m : ℤ) ≤ 2000000) (by norm_num))
  push_cast at f
  have h : (lit M (m : ℝ)).IsFin ∧ (lit M (m : ℝ)).val = m := by
    unfold lit
    rw [roundRNVal_eq_self M f]
    exact ⟨trivial, rfl⟩
  exact ⟨h.1, h.2, nonNegOrInf_of_fin h.1 (by rw [h.2]; positivity)⟩

/-- A literal `a >= 2^-1022` of moderate size. -/
lemma lit_near (M : ArithModel) {a : ℝ} (lo : (1 : ℝ) / 10 ^ 30 ≤ a) (hi : a ≤ 2) :
    (lit M a).IsFin ∧ NonNegOrInf (lit M a) ∧ (1 - u) * a ≤ (lit M a).val ∧ (lit M a).val ≤ (1 + u) * a := by
  have a0 : 0 ≤ a := le_trans (by positivity) lo
  have small : |a| ≤ omegaMax := by
    rw [abs_of_nonneg a0]
    have : (2 : ℝ) ^ (1 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
    exact le_trans hi (by simpa using this)
  have nrm : (2 : ℝ) ^ (-1022 : ℤ) ≤ a := by
    have q : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 / 10 ^ 30 := by
      rw [zpow_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by norm_num)
    exact (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans (q.trans lo)
  obtain ⟨f, v⟩ := lit_val M small
  have r := abs_le.1 (rn_rel_err_pos M nrm)
  refine ⟨f, nonNegOrInf_of_fin f (by rw [v]; exact rn_nonneg M a0), ?_, ?_⟩
  · rw [v]; linarith [r.1]
  · rw [v]; linarith [r.2]

/-- `(1-u)^n` is near 1 for the numbers of operations here. -/
lemma near_one {n : ℕ} (hn : n ≤ 200000) : 1 - 3 / 10 ^ 11 ≤ (1 - u) ^ n := by
  have h := bernoulli_one_sub_u n
  have uu : u ≤ 12 / 10 ^ 17 := by rw [u_eq]; norm_num
  have n' : (n : ℝ) ≤ 200000 := by exact_mod_cast hn
  have m := mul_le_mul n' uu u_nonneg (by norm_num)
  have t : (200000 : ℝ) * (12 / 10 ^ 17) ≤ 3 / 10 ^ 11 := by norm_num
  linarith

/-- `.sum` of at most `200000` numbers `>= 0`. -/
lemma sum_near (M : ArithModel) {n : ℕ} (hn : n ≤ 200000) {y : Fin n → Float64Val} {r : Float64Val}
    (h : r ∈ Assume.torch.sum M y) (yn : ∀ i, NonNegOrInf (y i)) :
    NonNegOrInf r ∧ (r.IsFin → (∀ i, (y i).IsFin) ∧ (1 - 3 / 10 ^ 11) * ∑ i, (y i).val ≤ r.val) := by
  have s := Assume.torch.sum_lower M h yn
  refine ⟨s.1, fun f => ?_⟩
  obtain ⟨ff, low⟩ := s.2 f
  refine ⟨ff, le_trans (mul_le_mul_of_nonneg_right (near_one (n := n - 1) (by omega)) ?_) low⟩
  exact Finset.sum_nonneg fun i _ => (yn i).2 (ff i)

lemma overTangents_near (M : ArithModel) {T : ℕ} (hT : T ≤ 1000) (y : Fin T → Float64Val)
    (yn : ∀ i, NonNegOrInf (y i)) :
    NonNegOrInf (overTangents M y) ∧ ((overTangents M y).IsFin → (∀ i, (y i).IsFin) ∧
      (1 - 3 / 10 ^ 11) * ∑ i, (y i).val ≤ (overTangents M y).val) := by
  have h := evaluate.contract M Unit (List.ofFn fun i => fun _ : Unit => y i) (fun s hs _ => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hs
    exact yn i) ()
  have e : evaluate M (List.ofFn fun i => fun _ : Unit => y i) () = overTangents M y := by
    unfold evaluate overTangents
    have g : ∀ (l : List Float64Val) (a : Unit → Float64Val),
        (l.map fun v => fun _ : Unit => v).foldl (fun S s i => M.add_rn (S i) (s i)) a () =
          l.foldl (fun s v => M.add_rn s v) (a ()) := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons v l ih => exact fun a => ih _
    have := g (List.ofFn y) (fun _ => float64Zero)
    rwa [List.map_ofFn] at this
  rw [e] at h
  refine ⟨h.1, fun f => ?_⟩
  obtain ⟨ff, low⟩ := h.2 f
  have m : (List.ofFn fun i => fun _ : Unit => y i).map (fun s => (s ()).val) = List.ofFn fun i => (y i).val := by
    rw [List.map_ofFn]; rfl
  rw [List.length_ofFn, m, List.sum_ofFn] at low
  have fin : ∀ i, (y i).IsFin := fun i => ff _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  refine ⟨fin, le_trans (mul_le_mul_of_nonneg_right (near_one (n := T) (by omega)) ?_) low⟩
  exact Finset.sum_nonneg fun i _ => (yn i).2 (fin i)

/-- `f = k s`, squared: from `s >= (1 - d) t - c eta`, the rounded square is at least `(1-10^-10) (k t)^2 - eta`. -/
lemma square_low (M : ArithModel) {s k : Float64Val} {κ t : ℝ} (sn : NonNegOrInf s) (kf : k.IsFin) (kv : k.val = κ)
    (κ0 : 0 ≤ κ) (κ4 : κ ≤ 4) (t0 : 0 ≤ t) (low : s.IsFin → (1 - 4 / 10 ^ 11) * t - 9 * etaMin ≤ s.val)
    (f : (M.mul_rn (M.mul_rn k s) (M.mul_rn k s)).IsFin) :
    (1 - 2 / 10 ^ 10) * (κ * t) ^ 2 - etaMin ≤ (M.mul_rn (M.mul_rn k s) (M.mul_rn k s)).val := by
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  have kn : NonNegOrInf k := nonNegOrInf_of_fin kf (by rw [kv]; exact κ0)
  set g := M.mul_rn k s with hg
  have gn : NonNegOrInf g := nonNegOrInf_mul_rn M kn sn
  obtain ⟨gf, -, g0, -, sq0, sqlow⟩ := mul_low M gn gn f
  obtain ⟨-, sf, -, s0, -, glow⟩ := mul_low M kn sn gf
  rw [← hg, kv] at glow
  have h1 := low sf
  set τ := κ * t with hτ
  have τ0 : 0 ≤ τ := mul_nonneg κ0 t0
  set c := (1 - 5 / 10 ^ 11 : ℝ) with hc
  have c0 : (0 : ℝ) ≤ c := by rw [hc]; norm_num
  have gl : c * τ - 37 * etaMin ≤ g.val := by
    have a := mul_le_mul_of_nonneg_left h1 (mul_nonneg one_sub_u_nonneg κ0)
    have b : (1 - u) * κ * ((1 - 4 / 10 ^ 11) * t - 9 * etaMin) =
        ((1 - u) * (1 - 4 / 10 ^ 11)) * τ - (1 - u) * κ * (9 * etaMin) := by rw [hτ]; ring
    have d : c ≤ (1 - u) * (1 - 4 / 10 ^ 11) := by
      have := mul_le_mul_of_nonneg_right (show 1 - 1 / 10 ^ 15 ≤ 1 - u by linarith)
        (show (0 : ℝ) ≤ 1 - 4 / 10 ^ 11 by norm_num)
      have t : c ≤ (1 - 1 / 10 ^ 15) * (1 - 4 / 10 ^ 11) := by rw [hc]; norm_num
      exact t.trans this
    have d' := mul_le_mul_of_nonneg_right d τ0
    have e : (1 - u) * κ ≤ 4 := by
      have := mul_le_mul one_sub_u_le_one κ4 κ0 (by norm_num)
      linarith
    have e' := mul_le_mul_of_nonneg_right e (show (0 : ℝ) ≤ 9 * etaMin by positivity)
    have a' : (1 - u) * κ * s.val = (1 - u) * (κ * s.val) := by ring
    have h36 : c * τ ≤ (1 - u) * (κ * s.val) + 36 * etaMin := by
      calc c * τ ≤ (1 - u) * (1 - 4 / 10 ^ 11) * τ := d'
        _ = (1 - u) * κ * ((1 - 4 / 10 ^ 11) * t - 9 * etaMin) + (1 - u) * κ * (9 * etaMin) := by
          rw [b, sub_add_cancel]
        _ ≤ (1 - u) * κ * s.val + 4 * (9 * etaMin) := add_le_add a e'
        _ = (1 - u) * (κ * s.val) + 36 * etaMin := by ring
    have fin : ∀ p y z h : ℝ, p ≤ y + 36 * h → y - h / 2 ≤ z → 0 ≤ h → p - 37 * h ≤ z := by
      intro p y z h h1 h2 h3
      linarith
    exact fin _ _ _ _ h36 glow eta
  -- the square
  have e1 : etaMin ≤ 1 / 10 ^ 200 := eta_200
  have sq : c ^ 2 * τ ^ 2 - 74 * etaMin * τ ≤ g.val ^ 2 := by
    rcases le_total (37 * etaMin) (c * τ) with h | h
    · have p := pow_le_pow_left₀ (by linarith) gl 2
      have c1 : c ≤ 1 := by rw [hc]; norm_num
      have m : c * (74 * etaMin * τ) ≤ 74 * etaMin * τ := mul_le_of_le_one_left (by positivity) c1
      have q : (c * τ - 37 * etaMin) ^ 2 = c ^ 2 * τ ^ 2 - c * (74 * etaMin * τ) + (37 * etaMin) ^ 2 := by ring
      linarith [sq_nonneg (37 * etaMin)]
    · have p := mul_le_mul_of_nonneg_left h (mul_nonneg c0 τ0)
      have c1 : c ≤ 1 := by rw [hc]; norm_num
      have m : c * τ * (37 * etaMin) ≤ 74 * etaMin * τ := by
        have h2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left τ0 c1)
          (show (0 : ℝ) ≤ 37 * etaMin by positivity)
        have h3 := mul_nonneg eta τ0
        linarith
      have q : c * τ * (c * τ) = c ^ 2 * τ ^ 2 := by ring
      linarith [sq_nonneg g.val]
  -- `74 eta tau <= eta/4 + 74^2 eta tau^2`
  have am : 74 * etaMin * τ ≤ etaMin / 4 + 5476 * etaMin * τ ^ 2 := by
    have h := mul_nonneg eta (sq_nonneg (74 * τ - 1 / 2))
    have e : etaMin * (74 * τ - 1 / 2) ^ 2 = 5476 * etaMin * τ ^ 2 - 74 * etaMin * τ + etaMin / 4 := by ring
    linarith
  have small : 5476 * etaMin ≤ 1 / 10 ^ 30 := by
    have := mul_le_mul_of_nonneg_left e1 (show (0 : ℝ) ≤ 5476 by norm_num)
    have t : (5476 : ℝ) * (1 / 10 ^ 200) ≤ 1 / 10 ^ 30 := by
      rw [show (200 : ℕ) = 30 + 170 by norm_num, pow_add]
      have a : (5476 : ℝ) ≤ 10 ^ 170 := le_trans (by norm_num : (5476 : ℝ) ≤ 10 ^ 4)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have := mul_le_mul_of_nonneg_right a (show (0 : ℝ) ≤ 10 ^ 30 by positivity)
      linarith
    linarith
  have s2 := mul_le_mul_of_nonneg_right small (sq_nonneg τ)
  have r1 : (c ^ 2 - 1 / 10 ^ 30) * τ ^ 2 - etaMin / 4 ≤ g.val ^ 2 := by
    have e : (c ^ 2 - 1 / 10 ^ 30) * τ ^ 2 = c ^ 2 * τ ^ 2 - 1 / 10 ^ 30 * τ ^ 2 := by ring
    refine (show (c ^ 2 - 1 / 10 ^ 30) * τ ^ 2 - etaMin / 4 =
      c ^ 2 * τ ^ 2 - (1 / 10 ^ 30 * τ ^ 2 + etaMin / 4) by ring).le.trans (sub_le_iff_le_add.2 ?_)
    calc c ^ 2 * τ ^ 2 = (c ^ 2 * τ ^ 2 - 74 * etaMin * τ) + 74 * etaMin * τ := (sub_add_cancel _ _).symm
      _ ≤ g.val ^ 2 + (etaMin / 4 + 5476 * etaMin * τ ^ 2) := add_le_add sq am
      _ ≤ g.val ^ 2 + (etaMin / 4 + 1 / 10 ^ 30 * τ ^ 2) := add_le_add le_rfl (add_le_add le_rfl s2)
      _ = g.val ^ 2 + (1 / 10 ^ 30 * τ ^ 2 + etaMin / 4) := by ring
  have r2 := mul_le_mul_of_nonneg_left r1 one_sub_u_nonneg
  have k1 : (1 - 2 / 10 ^ 10 : ℝ) ≤ (1 - u) * (c ^ 2 - 1 / 10 ^ 30) := by
    have h0 : (0 : ℝ) ≤ c ^ 2 - 1 / 10 ^ 30 := by rw [hc]; norm_num
    have := mul_le_mul_of_nonneg_right (show 1 - 1 / 10 ^ 15 ≤ 1 - u by linarith) h0
    have t : (1 - 2 / 10 ^ 10 : ℝ) ≤ (1 - 1 / 10 ^ 15) * (c ^ 2 - 1 / 10 ^ 30) := by rw [hc]; norm_num
    exact t.trans this
  have k2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg τ)
  have k3 : (1 - u) * (etaMin / 4) ≤ etaMin / 4 := mul_le_of_le_one_left (by positivity) one_sub_u_le_one
  have k4 : (1 - u) * (g.val * g.val) - etaMin / 2 ≤ (M.mul_rn g g).val := sqlow
  have q : g.val * g.val = g.val ^ 2 := by ring
  have q2 : (1 - u) * ((c ^ 2 - 1 / 10 ^ 30) * τ ^ 2 - etaMin / 4) =
      (1 - u) * (c ^ 2 - 1 / 10 ^ 30) * τ ^ 2 - (1 - u) * (etaMin / 4) := by ring
  rw [q] at k4
  linarith

/-- The sum of the errors with the added bounds, at least. -/
lemma errors_low (M : ArithModel) {n : ℕ} (hn : n ≤ 16) {e A : Fin n → Float64Val} {κ : ℝ} {s : Float64Val}
    (κ1 : 1 ≤ κ) (κ30 : κ ≤ 30)
    (en : ∀ k, NonNegOrInf (e k)) (An : ∀ k, NonNegOrInf (A k))
    (h : s ∈ Assume.torch.sum M fun k => M.add_rn (e k) (M.mul_rn (lit M (κ * u)) (A k))) :
    NonNegOrInf s ∧ (s.IsFin → (∀ k, (e k).IsFin ∧ (A k).IsFin) ∧
      (1 - 4 / 10 ^ 11) * (∑ k, ((e k).val + κ * u * (A k).val)) - 9 * etaMin ≤ s.val) := by
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  have lo : (1 : ℝ) / 10 ^ 30 ≤ κ * u := by
    have u1 : (1 : ℝ) / 10 ^ 17 ≤ u := by rw [u_eq]; norm_num
    have := le_mul_of_one_le_left un κ1
    have t : (1 : ℝ) / 10 ^ 30 ≤ 1 / 10 ^ 17 := by norm_num
    linarith
  have hi : κ * u ≤ 2 := by
    have := mul_le_mul κ30 uu un (by norm_num)
    exact this.trans (by norm_num)
  obtain ⟨cf, cn, clo, -⟩ := lit_near M lo hi
  have tn : ∀ k, NonNegOrInf (M.add_rn (e k) (M.mul_rn (lit M (κ * u)) (A k))) := fun k =>
    nonNegOrInf_add_rn M (en k) (nonNegOrInf_mul_rn M cn (An k))
  have sm := sum_near M (hn.trans (by norm_num)) h tn
  refine ⟨sm.1, fun f => ?_⟩
  obtain ⟨tf, low⟩ := sm.2 f
  have each : ∀ k, ((e k).IsFin ∧ (A k).IsFin) ∧ (1 - 3 * u) * ((e k).val + κ * u * (A k).val) - etaMin / 2 ≤
      (M.add_rn (e k) (M.mul_rn (lit M (κ * u)) (A k))).val ∧ 0 ≤ (e k).val + κ * u * (A k).val := by
    intro k
    obtain ⟨ef, mf, e0, m0, al⟩ := add_low M (en k) (nonNegOrInf_mul_rn M cn (An k)) (tf k)
    obtain ⟨-, Af, c0, A0, -, ml⟩ := mul_low M cn (An k) mf
    have ku : 0 ≤ κ * u := le_trans (by positivity) lo
    refine ⟨⟨ef, Af⟩, ?_, add_nonneg e0 (mul_nonneg ku A0)⟩
    have h1 := mul_le_mul_of_nonneg_right clo A0
    have h2 := mul_le_mul_of_nonneg_left h1 one_sub_u_nonneg
    have h3 : (1 - u) * ((1 - u) * (κ * u * (A k).val)) - etaMin / 2 ≤ (M.mul_rn (lit M (κ * u)) (A k)).val := by
      linarith
    have h4 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (e k).val) h3) one_sub_u_nonneg
    have kA : 0 ≤ κ * u * (A k).val := mul_nonneg ku A0
    have p1 : 1 - 3 * u ≤ (1 - u) ^ 3 := by
      have h := bernoulli_one_sub_u 3
      have : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rwa [this] at h
    have p2 : 1 - 3 * u ≤ 1 - u := by linarith
    have q1 := mul_le_mul_of_nonneg_right p1 kA
    have q2 := mul_le_mul_of_nonneg_right p2 e0
    have q3 : (1 - u) * (etaMin / 2) ≤ etaMin / 2 := mul_le_of_le_one_left (by positivity) one_sub_u_le_one
    have q4 : (1 - u) * ((e k).val + ((1 - u) * ((1 - u) * (κ * u * (A k).val)) - etaMin / 2)) =
        (1 - u) * (e k).val + (1 - u) ^ 3 * (κ * u * (A k).val) - (1 - u) * (etaMin / 2) := by ring
    have q5 : (1 - 3 * u) * ((e k).val + κ * u * (A k).val) =
        (1 - 3 * u) * (e k).val + (1 - 3 * u) * (κ * u * (A k).val) := by ring
    linarith
  refine ⟨fun k => (each k).1, ?_⟩
  have total : (1 - 3 * u) * (∑ k, ((e k).val + κ * u * (A k).val)) - 8 * etaMin ≤
      ∑ k, (M.add_rn (e k) (M.mul_rn (lit M (κ * u)) (A k))).val := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => (each k).2.1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    have n16 : (n : ℝ) ≤ 16 := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_right n16 (show 0 ≤ etaMin / 2 by positivity)
    linarith
  set X := ∑ k, ((e k).val + κ * u * (A k).val) with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun k _ => (each k).2.2
  have a := mul_le_mul_of_nonneg_left total (show (0 : ℝ) ≤ 1 - 3 / 10 ^ 11 by norm_num)
  have b : (1 - 4 / 10 ^ 11 : ℝ) ≤ (1 - 3 / 10 ^ 11) * (1 - 3 * u) := by
    have := mul_le_mul_of_nonneg_left (show 1 - 3 * (1 / 10 ^ 15) ≤ 1 - 3 * u by linarith)
      (show (0 : ℝ) ≤ 1 - 3 / 10 ^ 11 by norm_num)
    have t : (1 - 4 / 10 ^ 11 : ℝ) ≤ (1 - 3 / 10 ^ 11) * (1 - 3 * (1 / 10 ^ 15)) := by norm_num
    exact t.trans this
  have b' := mul_le_mul_of_nonneg_right b X0
  have d : (1 - 3 / 10 ^ 11) * (8 * etaMin) ≤ 9 * etaMin :=
    (mul_le_of_le_one_left (by positivity) (by norm_num)).trans (by linarith)
  have q : (1 - 3 / 10 ^ 11) * ((1 - 3 * u) * X - 8 * etaMin) =
      (1 - 3 / 10 ^ 11) * (1 - 3 * u) * X - (1 - 3 / 10 ^ 11) * (8 * etaMin) := by ring
  linarith

/-- The number `1 + 1e-6`. -/
lemma oneMore_facts (M : ArithModel) : (oneMore M).IsFin → NonNegOrInf (oneMore M) ∧
    (1 + 1 / 10 ^ 6) * (1 - 3 * u) ≤ (oneMore M).val := by
  intro f
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨-, an, alo, -⟩ := lit_near M (a := 1) (by norm_num) (by norm_num)
  obtain ⟨-, bn, blo, -⟩ := lit_near M (a := 1 / 10 ^ 6) (by norm_num) (by norm_num)
  unfold oneMore at f ⊢
  obtain ⟨-, -, -, -, l⟩ := add_low M an bn f
  refine ⟨nonNegOrInf_add_rn M an bn, ?_⟩
  have h := mul_le_mul_of_nonneg_left (add_le_add alo blo) one_sub_u_nonneg
  have e : (1 - u) * ((1 - u) * 1 + (1 - u) * (1 / 10 ^ 6)) = (1 + 1 / 10 ^ 6) * (1 - u) ^ 2 := by ring
  have p : 1 - 3 * u ≤ (1 - u) ^ 2 := by
    have q : (1 - u) ^ 2 = 1 - 2 * u + u ^ 2 := by ring
    linarith [sq_nonneg u]
  have m := mul_le_mul_of_nonneg_left p (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 6 by norm_num)
  linarith

lemma oneMore_nn (M : ArithModel) : NonNegOrInf (oneMore M) :=
  nonNegOrInf_add_rn M (lit_near M (a := 1) (by norm_num) (by norm_num)).2.1
    (lit_near M (a := 1 / 10 ^ 6) (by norm_num) (by norm_num)).2.1

/-- A sample of a square at least `L >= 0`: the sum `rn(rn(h c) + E)`. -/
lemma pair_side (M : ArithModel) {h E : Float64Val} (hn : NonNegOrInf h) (En : NonNegOrInf E)
    (f : (M.add_rn (M.mul_rn h (oneMore M)) E).IsFin) :
    h.IsFin ∧ E.IsFin ∧ 0 ≤ h.val ∧ 0 ≤ E.val ∧ 0 ≤ (M.add_rn (M.mul_rn h (oneMore M)) E).val ∧
      (1 - 6 * u) * ((1 + 1 / 10 ^ 6) * h.val + E.val) - etaMin ≤ (M.add_rn (M.mul_rn h (oneMore M)) E).val := by
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  have mn := nonNegOrInf_mul_rn M hn (oneMore_nn M)
  obtain ⟨mf, Ef, m0, E0, al⟩ := add_low M mn En f
  obtain ⟨hf, cf, h0, c0, -, ml⟩ := mul_low M hn (oneMore_nn M) mf
  have cl := (oneMore_facts M cf).2
  refine ⟨hf, Ef, h0, E0, (nonNegOrInf_add_rn M mn En).2 f, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left cl h0
  have h2 := mul_le_mul_of_nonneg_left h1 one_sub_u_nonneg
  have h3 : (1 - u) * (h.val * ((1 + 1 / 10 ^ 6) * (1 - 3 * u))) - etaMin / 2 ≤ (M.mul_rn h (oneMore M)).val := by
    linarith
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h3 (le_refl E.val)) one_sub_u_nonneg
  have q : (1 - u) * ((1 - u) * (h.val * ((1 + 1 / 10 ^ 6) * (1 - 3 * u))) - etaMin / 2 + E.val) =
      ((1 - u) ^ 2 * (1 - 3 * u)) * ((1 + 1 / 10 ^ 6) * h.val) + (1 - u) * E.val - (1 - u) * (etaMin / 2) := by
    ring
  have p1 : 1 - 6 * u ≤ (1 - u) ^ 2 * (1 - 3 * u) := by
    have e : (1 - u) ^ 2 * (1 - 3 * u) = 1 - 5 * u + u ^ 2 * (7 - 3 * u) := by ring
    have : 0 ≤ u ^ 2 * (7 - 3 * u) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have X0 : 0 ≤ (1 + 1 / 10 ^ 6) * h.val := mul_nonneg (by norm_num) h0
  have r1 := mul_le_mul_of_nonneg_right p1 X0
  have r2 := mul_le_mul_of_nonneg_right (show 1 - 6 * u ≤ 1 - u by linarith) E0
  have r3 : (1 - u) * (etaMin / 2) ≤ etaMin := (mul_le_of_le_one_left (by positivity) one_sub_u_le_one).trans
    (by linarith)
  have q2 : (1 - 6 * u) * ((1 + 1 / 10 ^ 6) * h.val + E.val) =
      (1 - 6 * u) * ((1 + 1 / 10 ^ 6) * h.val) + (1 - 6 * u) * E.val := by ring
  linarith

/-- A quotient by `N` with a finite result. -/
lemma div_low (M : ArithModel) {N : ℕ} (N1 : 1 ≤ N) (N4 : N ≤ 200000) {s d : Float64Val} (sn : NonNegOrInf s)
    (h : d ∈ torch_div_number M s (lit M (N : ℝ))) :
    NonNegOrInf d ∧ (d.IsFin → s.IsFin ∧ (1 - 2 * u) * (s.val / N) - etaMin / 2 ≤ d.val) := by
  have un := u_nonneg
  have eta := etaMin_nonneg
  have Np : (0 : ℝ) < N := by exact_mod_cast N1
  have N1' : (1 : ℝ) ≤ N := by exact_mod_cast N1
  obtain ⟨cf, cv, cn⟩ := lit_nat M (m := N) (by omega)
  have lo : (1 : ℝ) / 10 ^ 30 ≤ 1 / N := by
    refine one_div_le_one_div_of_le Np ?_
    exact le_trans (by exact_mod_cast N4 : (N : ℝ) ≤ 200000) (by norm_num)
  have inv1 : 1 / (N : ℝ) ≤ 2 := le_trans (by rw [div_le_one Np]; exact N1') one_le_two
  have small : |(1 : ℝ) / N| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    have : (2 : ℝ) ^ (1 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
    exact le_trans inv1 (by simpa using this)
  have inv : M.div_rn float64One (lit M N) = lit M (1 / N) := by
    rw [div_rn_finite M isFin_float64One cf (by rw [cv]; exact Np.ne'), val_float64One, cv]
    rfl
  obtain ⟨rf, rnn, rlo, -⟩ := lit_near M lo inv1
  have p2 : 1 - 2 * u ≤ (1 - u) * (1 - u) := by
    have q : (1 - u) * (1 - u) = 1 - 2 * u + u ^ 2 := by ring
    linarith [sq_nonneg u]
  rcases h with h | h
  · rw [inv] at h
    rw [h]
    refine ⟨nonNegOrInf_mul_rn M sn rnn, fun f => ?_⟩
    obtain ⟨sf, -, s0, r0, -, l⟩ := mul_low M sn rnn f
    refine ⟨sf, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left rlo s0
    have h2 := mul_le_mul_of_nonneg_left h1 one_sub_u_nonneg
    have X0 : 0 ≤ s.val / N := div_nonneg s0 Np.le
    have h3 := mul_le_mul_of_nonneg_right p2 X0
    have e : (1 - u) * (s.val * ((1 - u) * (1 / N))) = (1 - u) * (1 - u) * (s.val / N) := by ring
    linarith
  · have dn : NonNegOrInf d := by
      rw [h]
      cases s with
      | finite v hv =>
        have v0 : 0 ≤ v := sn.2 trivial
        rw [div_rn_finite M (a := .finite v hv) trivial cf (by rw [cv]; exact Np.ne')]
        have q0 : 0 ≤ v / (lit M (N : ℝ)).val := by rw [cv]; exact div_nonneg v0 Np.le
        change NonNegOrInf (roundRNVal M.rn M.rn_mem (v / (lit M (N : ℝ)).val))
        unfold roundRNVal
        split_ifs with h1 h2
        · exact ⟨by simp, fun _ => rn_nonneg M q0⟩
        · exact ⟨by simp, fun h => h.elim⟩
        · have h0 : v / (lit M (N : ℝ)).val = 0 := le_antisymm (le_of_not_gt h2) q0
          rw [h0, rn_zero, abs_zero] at h1
          exact absurd omegaMax_nonneg h1
      | posInf =>
        obtain ⟨y, hy, e⟩ := exists_finite_of_isFin cf
        have y0 : 0 < y := by
          have : (lit M (N : ℝ)).val = y := by rw [e]; rfl
          rw [← this, cv]; exact Np
        rw [e, M.div_rn_posInf_fin_ne y hy y0.ne', if_pos y0]
        exact ⟨by simp, fun h => h.elim⟩
      | negInf => exact absurd rfl sn.1
      | nan =>
        rw [M.div_rn_nan_left]
        exact ⟨by simp, fun h => h.elim⟩
    refine ⟨dn, fun f => ?_⟩
    have sf : s.IsFin := by
      cases s with
      | finite v hv => trivial
      | posInf =>
        obtain ⟨y, hy, e⟩ := exists_finite_of_isFin cf
        have y0 : 0 < y := by
          have : (lit M (N : ℝ)).val = y := by rw [e]; rfl
          rw [← this, cv]; exact Np
        rw [h, e, M.div_rn_posInf_fin_ne y hy y0.ne', if_pos y0] at f
        exact f.elim
      | negInf => exact absurd rfl sn.1
      | nan =>
        rw [h, M.div_rn_nan_left] at f
        exact f.elim
    refine ⟨sf, ?_⟩
    have s0 : 0 ≤ s.val := sn.2 sf
    have q0 : 0 ≤ s.val / N := div_nonneg s0 Np.le
    have e : d = roundRNVal M.rn M.rn_mem (s.val / N) := by
      rw [h, div_rn_finite M sf cf (by rw [cv]; exact Np.ne'), cv]
    have v : d.val = M.rn (s.val / N) := by
      rw [e] at f ⊢
      exact roundRNVal_val M f
    have l := rn_ge M q0
    have h3 := mul_le_mul_of_nonneg_right (show 1 - 2 * u ≤ 1 - u by linarith) q0
    linarith

end cell_bounds

end adjoint.adjoint_defect
