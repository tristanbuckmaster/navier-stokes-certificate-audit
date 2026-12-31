import NSOrbit.Statements.Rnd5aDefsA
import NSOrbit.Statements.Rnd5aDefsB

open scoped BigOperators Classical
open NSOrbit.Rnd3a NSOrbit.Rnd5a

namespace NSOrbit

namespace Rnd5aB

def NoUF1 (x : ℝ) : Prop := x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|

def InNormRange (x : ℝ) : Prop := NoUF1 x ∧ |x| ≤ omegaMax

def IsFloat32 (x : ℝ) : Prop :=
  (∃ m e : ℤ, |m| < (2 : ℤ) ^ 24 ∧ -149 ≤ e ∧ e ≤ 104 ∧ x = (m : ℝ) * (2 : ℝ) ^ e) ∧
  |x| ≤ ((2 : ℝ) ^ 24 - 1) * (2 : ℝ) ^ 104

def IsFloat32RNE (x y : ℝ) : Prop :=
  IsFloat32 y ∧
  (∀ z, IsFloat32 z → |x - y| ≤ |x - z|) ∧
  (∀ z, IsFloat32 z → |x - y| = |x - z| → y ≠ z →
    ∃ m e : ℤ, Even m ∧ |m| < (2 : ℤ) ^ 24 ∧ -149 ≤ e ∧ e ≤ 104 ∧ y = (m : ℝ) * (2 : ℝ) ^ e)

noncomputable def exactLevelAAB
    (first epsOn muOn member anyF anyB : Bool)
    (gradFirstE sUp sLo tUp invT L0 aHi frameE omegaSup gradomegaSup gradWAllE : ℝ)
    (epsUpE epsLoE muUpE muLoE gEpsE gMuE : ℝ)
    (eta th1 th2 rho ell Wpartial t0 t1c t2 t3 t4 : ℝ)
    (GFwdE OmFwdE GOmFwdE WFwdE GBackE OmBackE GOmBackE WBackE omegaNE : ℝ) :
    ℝ × ℝ × ℝ :=
  let onE : ℝ := if epsOn then 1 else 0
  let onM : ℝ := if muOn then 1 else 0
  let eUp := epsUpE * onE
  let mUp := muUpE * onM
  let gE := gEpsE * onE
  let gM := gMuE * onM
  let sEps := sUp * eUp
  let L0sq := L0 ^ 2
  let area (h : ℝ) := sUp ^ 2 * h / L0
  let vel (h : ℝ) := tUp * sUp * h
  let grad (h : ℝ) := if first then gradFirstE else sUp ^ 3 * h * invT / L0sq
  let sgrad (h : ℝ) := if first then gradFirstE * L0sq / sLo ^ 2 else sUp * h * invT
  let a1 := sEps * area GFwdE / (2 * t1c)
  let a2 := sEps * area OmFwdE / (2 * t3)
  let a3 := sUp ^ 2 * mUp * vel WFwdE / (2 * t4)
  let b1 := sEps * sgrad GOmFwdE * (if anyF then 1 else 0) / (2 * t2)
  let b2 := sUp ^ 2 * gradWAllE * GFwdE / (2 * eta)
  if !member then (-a1, -a2 - a3, -b1 - b2)
  else
    let inner := sEps * (aHi + (1 / 2) * (1 + t0) * omegaSup + (1 / 2) * t1c * area GBackE +
      (1 / 2) * t2 * grad GOmBackE * (if anyB then 1 else 0) + (1 / 2) * t3 * area OmBackE)
    let c1 := sLo * epsLoE * omegaNE
    let c2 := (eUp * frameE + sUp ^ 2 * gE / L0) ^ 2 / (4 * th1)
    let c3 := sEps ^ 2 * Wpartial * sUp * vel WBackE / (4 * th2)
    let c4 := (1 / 2) * eUp * ell * gradomegaSup
    let d1 := sEps * omegaSup / (2 * t0)
    let d2 := rho * onM
    let f1 := sEps * sUp * sgrad gradomegaSup / (2 * ell)
    let f2 := (9 / 10) * L0sq * muLoE * omegaNE
    let f3 := (L0 * mUp * frameE + sUp ^ 2 * gM) ^ 2 / (4 * rho)
    let f4 := L0sq * mUp * (aHi + (1 / 2) * t4 * vel WBackE)
    let f5 := (1 / 2) * eta * L0sq * sUp ^ 2 * mUp ^ 2
    let f6 := sUp ^ 2 * gradWAllE ^ 2 / (2 * eta)
    (-a1 + c1 - c2 - c3 - inner - c4,
     -a2 - a3 - d1 - d2,
     -b1 - b2 - f1 + f2 - f3 - f4 - f5 - f6)

def TailLevelOpOk (M : ArithModel) (L : ArithLibsV5) (first : Bool)
    (gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal cMu omegaSup gradomegaSup gradWAll : Float64Val)
    (st : TailLevelStep) : Prop :=
  let onE := if st.epsOn then float64One else float64Zero
  let onM := if st.muOn then float64One else float64Zero
  let gE := M.mul_rn st.gradEps onE
  let gM := M.mul_rn st.gradMu onM
  let eUp := M.mul_rn st.epsUp onE
  let mUp := M.mul_rn st.muUp onM
  let sEps := M.mul_rn sUp eUp
  let sUpSq := L.npSquare sUp
  let anyF := if st.anyForward then float64One else float64Zero
  let anyB := if st.anyBackward then float64One else float64Zero
  let acc := tailLevelUpdate M L first gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal cMu
    omegaSup gradomegaSup gradWAll tailAccumZero st
  let chkMul (a b : Float64Val) := InNormRange (a.val * b.val) ∧ (M.mul_rn a b).IsFin
  let chkDiv (a b : Float64Val) := InNormRange (a.val / b.val) ∧ (M.div_rn a b).IsFin
  let chkArea (h : Float64Val) := chkMul sUpSq h ∧ chkDiv (M.mul_rn sUpSq h) L0
  let chkVel (h : Float64Val) := chkMul tUp sUp ∧ chkMul (M.mul_rn tUp sUp) h
  let chkGrad (h : Float64Val) :=
    if first then True
    else chkMul (pow3 M L st.siteGb3 sUp) h ∧
      chkMul (M.mul_rn (pow3 M L st.siteGb3 sUp) h) invT ∧
      chkDiv (M.mul_rn (M.mul_rn (pow3 M L st.siteGb3 sUp) h) invT) L0sq ∧
      (pow3 M L st.siteGb3 sUp).IsFin
  let chkSGrad (h : Float64Val) :=
    if first then chkMul h L0sq ∧ chkMul sLo sLo ∧ chkDiv (M.mul_rn h L0sq) (L.npSquare sLo)
    else chkMul sUp h ∧ chkMul (M.mul_rn sUp h) invT
  acc.AFlat.IsFin ∧ acc.AAFlat.IsFin ∧ acc.BFlat.IsFin ∧
  acc.totalA.IsFin ∧ acc.totalAA.IsFin ∧ acc.totalB.IsFin ∧
  chkMul sUp eUp ∧ chkMul sUp sUp ∧
  chkArea st.GFwd ∧ chkMul sEps (tailArea M L sUp L0 st.GFwd) ∧
  chkMul twoF st.t1c ∧ chkDiv (M.mul_rn sEps (tailArea M L sUp L0 st.GFwd)) (M.mul_rn twoF st.t1c) ∧
  chkArea st.OmFwd ∧ chkMul sEps (tailArea M L sUp L0 st.OmFwd) ∧
  chkMul twoF st.t3 ∧ chkDiv (M.mul_rn sEps (tailArea M L sUp L0 st.OmFwd)) (M.mul_rn twoF st.t3) ∧
  chkMul sUpSq mUp ∧ chkVel st.WFwd ∧ chkMul (M.mul_rn sUpSq mUp) (tailVelocity M tUp sUp st.WFwd) ∧
  chkMul twoF st.t4 ∧
  chkDiv (M.mul_rn (M.mul_rn sUpSq mUp) (tailVelocity M tUp sUp st.WFwd)) (M.mul_rn twoF st.t4) ∧
  chkSGrad st.GOmFwd ∧ chkMul sEps (tailScaledGrad M L first gradFirst L0sq sLo sUp st.GOmFwd invT) ∧
  chkMul (M.mul_rn sEps (tailScaledGrad M L first gradFirst L0sq sLo sUp st.GOmFwd invT)) anyF ∧
  chkMul twoF st.t2 ∧
  chkDiv (M.mul_rn (M.mul_rn sEps (tailScaledGrad M L first gradFirst L0sq sLo sUp st.GOmFwd invT)) anyF) (M.mul_rn twoF st.t2) ∧
  chkMul sUpSq gradWAll ∧ chkMul (M.mul_rn sUpSq gradWAll) st.GFwd ∧
  chkMul twoF st.eta ∧ chkDiv (M.mul_rn (M.mul_rn sUpSq gradWAll) st.GFwd) (M.mul_rn twoF st.eta) ∧
  (st.member = true →
    let c2n := M.add_rn (M.mul_rn eUp frameVal) (M.div_rn (M.mul_rn sUpSq gE) L0)
    let f3n := M.add_rn (M.mul_rn (M.mul_rn L0 mUp) frameVal) (M.mul_rn sUpSq gM)
    let f4i := M.add_rn aUp (M.mul_rn (M.mul_rn halfF st.t4) (tailVelocity M tUp sUp st.WBack))
    let ini := M.add_rn (M.add_rn (M.add_rn (M.add_rn aUp
      (M.mul_rn (M.mul_rn halfF (M.add_rn float64One st.t0)) omegaSup))
      (M.mul_rn (M.mul_rn halfF st.t1c) (tailArea M L sUp L0 st.GBack)))
      (M.mul_rn (M.mul_rn (M.mul_rn halfF st.t2)
        (tailGradient M L st.siteGb3 first gradFirst sUp st.GOmBack invT L0sq)) anyB))
      (M.mul_rn (M.mul_rn halfF st.t3) (tailArea M L sUp L0 st.OmBack))
    chkMul halfF (M.add_rn float64One st.t0) ∧
    chkMul (M.mul_rn halfF (M.add_rn float64One st.t0)) omegaSup ∧
    chkMul halfF st.t1c ∧ chkArea st.GBack ∧
    chkMul (M.mul_rn halfF st.t1c) (tailArea M L sUp L0 st.GBack) ∧
    chkMul halfF st.t2 ∧ chkGrad st.GOmBack ∧
    chkMul (M.mul_rn halfF st.t2) (tailGradient M L st.siteGb3 first gradFirst sUp st.GOmBack invT L0sq) ∧
    chkMul (M.mul_rn (M.mul_rn halfF st.t2) (tailGradient M L st.siteGb3 first gradFirst sUp st.GOmBack invT L0sq)) anyB ∧
    chkMul halfF st.t3 ∧ chkArea st.OmBack ∧
    chkMul (M.mul_rn halfF st.t3) (tailArea M L sUp L0 st.OmBack) ∧
    chkMul sEps ini ∧
    chkMul sLo st.epsLo ∧ chkMul (M.mul_rn sLo st.epsLo) st.omegaN ∧
    chkMul eUp frameVal ∧ chkMul sUpSq gE ∧ chkDiv (M.mul_rn sUpSq gE) L0 ∧
    chkMul c2n c2n ∧ chkMul fourF st.th1 ∧ chkDiv (L.npSquare c2n) (M.mul_rn fourF st.th1) ∧
    chkMul sEps sEps ∧ chkMul (L.npSquare sEps) st.Wpartial ∧
    chkMul (M.mul_rn (L.npSquare sEps) st.Wpartial) sUp ∧ chkVel st.WBack ∧
    chkMul (M.mul_rn (M.mul_rn (L.npSquare sEps) st.Wpartial) sUp) (tailVelocity M tUp sUp st.WBack) ∧
    chkMul fourF st.th2 ∧
    chkDiv (M.mul_rn (M.mul_rn (L.npSquare sEps) st.Wpartial) sUp |> fun z => M.mul_rn z (tailVelocity M tUp sUp st.WBack)) (M.mul_rn fourF st.th2) ∧
    chkMul halfF eUp ∧ chkMul (M.mul_rn halfF eUp) st.ell ∧
    chkMul (M.mul_rn (M.mul_rn halfF eUp) st.ell) gradomegaSup ∧
    chkMul sEps omegaSup ∧ chkMul twoF st.t0 ∧ chkDiv (M.mul_rn sEps omegaSup) (M.mul_rn twoF st.t0) ∧
    chkMul sEps sUp ∧ chkSGrad gradomegaSup ∧
    chkMul (M.mul_rn sEps sUp) (tailScaledGrad M L first gradFirst L0sq sLo sUp gradomegaSup invT) ∧
    chkMul twoF st.ell ∧
    chkDiv (M.mul_rn (M.mul_rn sEps sUp) (tailScaledGrad M L first gradFirst L0sq sLo sUp gradomegaSup invT)) (M.mul_rn twoF st.ell) ∧
    chkMul (M.sub_rn float64One cMu) L0sq ∧ chkMul (M.mul_rn (M.sub_rn float64One cMu) L0sq) st.muLo ∧
    chkMul (M.mul_rn (M.mul_rn (M.sub_rn float64One cMu) L0sq) st.muLo) st.omegaN ∧
    chkMul L0 mUp ∧ chkMul (M.mul_rn L0 mUp) frameVal ∧ chkMul sUpSq gM ∧
    chkMul f3n f3n ∧ chkMul fourF st.rho ∧ chkDiv (L.npSquare f3n) (M.mul_rn fourF st.rho) ∧
    chkMul L0sq mUp ∧ chkMul halfF st.t4 ∧ chkVel st.WBack ∧
    chkMul (M.mul_rn halfF st.t4) (tailVelocity M tUp sUp st.WBack) ∧ chkMul (M.mul_rn L0sq mUp) f4i ∧
    chkMul halfF st.eta ∧ chkMul (M.mul_rn halfF st.eta) L0sq ∧
    chkMul (M.mul_rn (M.mul_rn halfF st.eta) L0sq) sUpSq ∧ chkMul mUp mUp ∧
    chkMul (M.mul_rn (M.mul_rn (M.mul_rn halfF st.eta) L0sq) sUpSq) (L.npSquare mUp) ∧
    chkMul gradWAll gradWAll ∧ chkMul sUpSq (L.npSquare gradWAll) ∧
    chkDiv (M.mul_rn sUpSq (L.npSquare gradWAll)) (M.mul_rn twoF st.eta) ∧
    c2n.IsFin ∧ f3n.IsFin ∧ f4i.IsFin ∧ ini.IsFin ∧ (M.sub_rn float64One cMu).IsFin)

example (M : ArithModel) :
    let L := exactHLibOps M; let f0 := float64Zero; let f1 := float64One
    let st : TailLevelStep :=
      ⟨0, f1, f1, f1, f1, f1, f1, f1, f1, f1, f1, f1, f0, f0, f0, f0, f0, f0,
       false, false, false, false, false, f0, f0, f0, f0, f0, f0, f0, f0, f0⟩
    TailLevelOpOk M L false f0 f1 f1 f1 f1 f1 f1 f1 f0 (tenInvF M) f0 f0 f0 st ∧
      exactLevelAAB false false false false false false 0 1 1 1 1 1 0 0 0 0 0 0 0 0 0 0 0
        1 1 1 1 1 1 1 1 1 1 1 0 0 0 0 0 0 0 0 0 = (0, 0, 0) := by
  intro L f0 f1 st
  have h1 := RoundingBallsAux.isFloat64_one; have h0 := RoundingBallsAux.isFloat64_zero
  have hr : ∀ {x : ℝ} (hx : IsFloat64 x), M.rn x = x := fun {x} hx =>
    sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using M.rn_nearest x x hx.1))
  have htf : ∀ {x : ℝ} (hx : IsFloat64 x), toFloat M x = .finite x hx := fun {x} hx => by
    unfold toFloat roundRNVal; rw [dif_pos (by rw [hr hx]; exact hx.2)]; congr 1; exact hr hx
  have hm : ∀ {x y : ℝ} (hx : IsFloat64 x) (hy : IsFloat64 y),
      M.mul_rn (.finite x hx) (.finite y hy) = toFloat M (x * y) := fun hx hy => by rw [M.mul_rn_eq]; rfl
  have hd : ∀ {x y : ℝ} (hx : IsFloat64 x) (hy : IsFloat64 y), y ≠ 0 →
      M.div_rn (.finite x hx) (.finite y hy) = toFloat M (x / y) := fun hx hy hy0 => M.div_rn_fin _ hx _ hy hy0
  have ha : ∀ {x y : ℝ} (hx : IsFloat64 x) (hy : IsFloat64 y),
      M.add_rn (.finite x hx) (.finite y hy) = toFloat M (x + y) := fun hx hy => by rw [M.add_rn_eq]; rfl
  have hs : ∀ {x y : ℝ} (hx : IsFloat64 x) (hy : IsFloat64 y),
      M.sub_rn (.finite x hx) (.finite y hy) = toFloat M (x - y) := fun hx hy => by
    rw [M.sub_rn_eq]; simp [sub_eq_add_neg]; rfl
  have h2 : IsFloat64 (2 : ℝ) := by simpa using RoundingBallsAux.isFloat64_zpow 1 (by norm_num) (by norm_num)
  have hz : toFloat M 0 = f0 := htf h0
  have ho : toFloat M 1 = f1 := htf h1
  have ht2 : toFloat M 2 = twoF := by rw [htf h2]; unfold twoF; congr 1; norm_num
  have ht2' : toFloat M (2 ^ (1 : ℤ)) = twoF := by rw [zpow_one]; exact ht2
  have h0r : InNormRange 0 := ⟨Or.inl rfl, by rw [abs_zero]; exact (abs_nonneg _).trans h1.2⟩
  have h1r : InNormRange 1 := ⟨Or.inr (by
    rw [abs_one]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)), by simpa using h1.2⟩
  have h2r : InNormRange 2 := ⟨Or.inr (by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans (by norm_num)),
    by simpa using h2.2⟩
  have hsq1 : L.npSquare float64One = float64One := by
    change M.mul_rn (.finite 1 h1) (.finite 1 h1) = float64One; rw [hm h1 h1, mul_one, ho]
  have hz' : M.mul_rn float64Zero float64Zero = float64Zero := by
    change M.mul_rn (.finite 0 h0) (.finite 0 h0) = float64Zero; rw [hm h0 h0, mul_zero, hz]
  have h01m : M.mul_rn float64One float64Zero = float64Zero := by
    change M.mul_rn (.finite 1 h1) (.finite 0 h0) = float64Zero; rw [hm h1 h0, one_mul, hz]
  have h10m : M.mul_rn float64Zero float64One = float64Zero := by
    change M.mul_rn (.finite 0 h0) (.finite 1 h1) = float64Zero; rw [hm h0 h1, zero_mul, hz]
  have h02m : M.mul_rn float64Zero twoF = float64Zero := by
    change M.mul_rn (.finite 0 h0) (.finite _ _) = float64Zero; rw [hm h0 _, zero_mul, hz]
  have h21m : M.mul_rn twoF float64One = twoF := by
    change M.mul_rn (.finite _ _) (.finite 1 h1) = twoF; rw [hm _ h1, mul_one, ht2']
  have h01d : M.div_rn float64Zero float64One = float64Zero := by
    change M.div_rn (.finite 0 h0) (.finite 1 h1) = float64Zero; rw [hd h0 h1 one_ne_zero, zero_div, hz]
  have h02d : M.div_rn float64Zero twoF = float64Zero := by
    change M.div_rn (.finite 0 h0) (.finite _ _) = float64Zero; rw [hd h0 _ (by norm_num), zero_div, hz]
  have h00a : M.add_rn float64Zero float64Zero = float64Zero := by
    change M.add_rn (.finite 0 h0) (.finite 0 h0) = float64Zero; rw [ha h0 h0, add_zero, hz]
  have h00s : M.sub_rn float64Zero float64Zero = float64Zero := by
    change M.sub_rn (.finite 0 h0) (.finite 0 h0) = float64Zero; rw [hs h0 h0, sub_zero, hz]
  have h11m : M.mul_rn float64One float64One = float64One := hsq1
  refine ⟨?_, by simp [exactLevelAAB]⟩
  unfold TailLevelOpOk tailLevelUpdate tailAccumZero tailArea tailVelocity tailScaledGrad
  dsimp only [st, f0, f1]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    hsq1, hz', h01m, h10m, h02m, h21m, h01d, h02d, h00a, h00s, h11m,
    and_self, imp_false, not_true_eq_false, false_imp_iff, true_and, and_true]
  simp only [twoF, float64Zero, float64One, Float64Val.IsFin, Float64Val.val,
    mul_zero, zero_mul, zero_div, mul_one, one_mul, zpow_one, h0r, h1r, h2r,
    and_self]

def ShareOpOk (M : ArithModel) (L : ArithLibsV5) (first : Bool) (k vL : ℕ)
    (tUp Qup sUp sLo L0 L0sq invT Omega1 gradFirst Pgp Pg0 lam ellHi ellLo far : Float64Val)
    (ch0 ch1 ch2 thC marg aOm aS B sh : Float64Val) : Prop :=
  let sq7 := sqrt7_2 M L
  let kF := toFloat M (k : ℝ)
  let tq := M.mul_rn tUp Qup
  let tqSq := L.npSquare tq
  let g1Num := if 2 ≤ k then L.npSquare (pyMax (M.sub_rn kF float64One) float64Zero) else float64Zero
  let g2Num := L.npSquare (pyMax (M.sub_rn kF twoF) float64Zero)
  let gainOm := M.div_rn g1Num tqSq
  let gainTh := M.div_rn g2Num tqSq
  let sLoSq := L.npSquare sLo
  let gradP := if first then M.div_rn gradFirst sLo
               else M.div_rn (M.mul_rn (M.mul_rn (L.npSquare sUp) Pgp) invT) L0sq
  let gpSc := tailScaledGrad M L first gradFirst L0sq sLo sUp Pgp invT
  let crIn := if first then M.div_rn (M.mul_rn (L.npSquare gradFirst) L0sq) sLoSq
              else L.npSquare (M.div_rn (M.mul_rn (M.mul_rn (L.npSquare sUp) Pg0) invT) L0)
  let crossSq := M.mul_rn (L.npSquare sq7) crIn
  let margPos := pyMax marg float64Zero
  let gOmTerm := M.div_rn (M.mul_rn (M.mul_rn margPos gainOm) sLoSq) L0sq
  let thGain := M.div_rn (M.mul_rn (M.mul_rn (pyMax thC float64Zero) gainTh) sLoSq) L0sq
  let AOm := M.sub_rn (M.add_rn (M.sub_rn aOm lam) gOmTerm) ch0
  let inner := M.mul_rn (M.mul_rn (M.mul_rn halfF sq7) gradP) ellHi
  let outer := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn halfF sq7) sUp) gpSc) ellLo
  let chV := if flt float64Zero ch2 then M.div_rn (M.mul_rn ch2 L0sq) (L.npSquare far) else float64Zero
  let APt := M.add_rn (M.add_rn (M.sub_rn (M.sub_rn aS inner) ch1) (M.mul_rn twoF (pyMin AOm float64Zero))) thGain
  let BPt := M.sub_rn (M.sub_rn B outer) chV
  let beta0 := M.mul_rn sh (pyMax APt float64Zero)
  let totA := M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn aS.abs inner) ch1)
    (M.mul_rn twoF (M.add_rn (M.add_rn (M.add_rn aOm.abs lam) gOmTerm) ch0))) thGain) beta0
  let totB := M.add_rn (M.add_rn (M.add_rn B.abs outer) chV) (M.mul_rn beta0 gainOm)
  let aSh := M.sub_rn (M.sub_rn (M.sub_rn APt beta0)
    (M.mul_rn (c11 M) (M.add_rn (M.add_rn aS.abs aOm.abs) float64One))) (M.mul_rn (c13 M) totA)
  let bSh := M.sub_rn (M.sub_rn (M.add_rn BPt (M.mul_rn beta0 gainOm))
    (M.mul_rn (c11 M) (M.add_rn B.abs (M.mul_rn (M.mul_rn L0sq (toFloat M (vL : ℝ))) Omega1)))) (M.mul_rn (c13 M) totB)
  let w := M.add_rn (M.mul_rn crossSq (margin M)) (c300 M)
  let cM (a b : Float64Val) := InNormRange (a.val * b.val) ∧ (M.mul_rn a b).IsFin
  let cD (a b : Float64Val) := InNormRange (a.val / b.val) ∧ (M.div_rn a b).IsFin
  cM tUp Qup ∧ cM tq tq ∧ cD g1Num tqSq ∧ cD g2Num tqSq ∧ cM sLo sLo ∧ cM sUp sUp ∧
  cM sq7 sq7 ∧ cM (L.npSquare sq7) crIn ∧ cM crossSq (margin M) ∧
  (if first then cD gradFirst sLo ∧ cM gradFirst gradFirst ∧ cM (L.npSquare gradFirst) L0sq ∧
      cD (M.mul_rn (L.npSquare gradFirst) L0sq) sLoSq ∧ cM gradFirst L0sq ∧ cD (M.mul_rn gradFirst L0sq) sLoSq
   else cM (L.npSquare sUp) Pgp ∧ cM (M.mul_rn (L.npSquare sUp) Pgp) invT ∧
      cD (M.mul_rn (M.mul_rn (L.npSquare sUp) Pgp) invT) L0sq ∧ cM sUp Pgp ∧ cM (M.mul_rn sUp Pgp) invT ∧
      cM (L.npSquare sUp) Pg0 ∧ cM (M.mul_rn (L.npSquare sUp) Pg0) invT ∧
      cD (M.mul_rn (M.mul_rn (L.npSquare sUp) Pg0) invT) L0 ∧
      cM (M.div_rn (M.mul_rn (M.mul_rn (L.npSquare sUp) Pg0) invT) L0)
         (M.div_rn (M.mul_rn (M.mul_rn (L.npSquare sUp) Pg0) invT) L0)) ∧
  cM margPos gainOm ∧ cM (M.mul_rn margPos gainOm) sLoSq ∧ cD (M.mul_rn (M.mul_rn margPos gainOm) sLoSq) L0sq ∧
  cM (pyMax thC float64Zero) gainTh ∧ cM (M.mul_rn (pyMax thC float64Zero) gainTh) sLoSq ∧
  cD (M.mul_rn (M.mul_rn (pyMax thC float64Zero) gainTh) sLoSq) L0sq ∧
  cM halfF sq7 ∧ cM (M.mul_rn halfF sq7) gradP ∧ cM (M.mul_rn (M.mul_rn halfF sq7) gradP) ellHi ∧
  cM (M.mul_rn halfF sq7) sUp ∧ cM (M.mul_rn (M.mul_rn halfF sq7) sUp) gpSc ∧
  cD (M.mul_rn (M.mul_rn (M.mul_rn halfF sq7) sUp) gpSc) ellLo ∧
  (flt float64Zero ch2 → cM ch2 L0sq ∧ cM far far ∧ cD (M.mul_rn ch2 L0sq) (L.npSquare far)) ∧
  cM sh (pyMax APt float64Zero) ∧ cM beta0 gainOm ∧
  cM (c13 M) totA ∧ cM (c13 M) totB ∧
  cM (c11 M) (M.add_rn (M.add_rn aS.abs aOm.abs) float64One) ∧
  cM (c11 M) (M.add_rn B.abs (M.mul_rn (M.mul_rn L0sq (toFloat M (vL : ℝ))) Omega1)) ∧
  cM fourF aSh ∧ cM (M.mul_rn fourF aSh) bSh ∧ cD (M.mul_rn (M.mul_rn fourF aSh) bSh) w ∧
  AOm.IsFin ∧ APt.IsFin ∧ BPt.IsFin ∧ totA.IsFin ∧ totB.IsFin ∧ aSh.IsFin ∧ bSh.IsFin ∧ w.IsFin

end Rnd5aB

open Rnd5aB

def RND_413 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (first : Bool)
    (gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal cMu omegaSup gradomegaSup gradWAll lam : Float64Val)
    (st : TailLevelStep) (W : ℝ),
    HLib M L →
    st.th1.IsFin → st.th2.IsFin → tUp.IsFin → st.WFwd.IsFin → st.Wpartial.IsFin → lam.IsFin →
    0 ≤ st.th1.val → 0 ≤ st.th2.val → 0 ≤ tUp.val → 0 ≤ W → 0 < st.Wpartial.val →
    W ≤ st.WFwd.val →
    let onE : ℝ := if st.epsOn then 1 else 0
    let onEF : Float64Val := if st.epsOn then float64One else float64Zero
    let acc := tailLevelUpdate M L first gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal cMu
      omegaSup gradomegaSup gradWAll tailAccumZero st
    let thRow := (tailContribRow M L0sq (tailZero M lam) acc).1
    let ThExact := st.th1.val * onE * (if st.member then 1 else 0) +
      st.th2.val * onE * tUp.val * W / st.Wpartial.val
    InNormRange (st.th2.val * onE * tUp.val) →
    InNormRange ((M.mul_rn (M.mul_rn st.th2 onEF) tUp).val * st.WFwd.val) →
    InNormRange ((M.mul_rn (M.mul_rn (M.mul_rn st.th2 onEF) tUp) st.WFwd).val / st.Wpartial.val) →
    InNormRange (acc.thetaHat.val * (margin M).val) →
    acc.thetaHat.IsFin → thRow.IsFin →
    (1 + 90000 * u) * ThExact ≤ thRow.val

def RND_414 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (first : Bool)
    (gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal omegaSup gradomegaSup gradWAll lam : Float64Val)
    (st : TailLevelStep)
    (sUpE sLoE invTE aHiE frameE omegaNE : ℝ)
    (epsUpE epsLoE muUpE muLoE gEpsE gMuE : ℝ)
    (GFwdE OmFwdE GOmFwdE WFwdE GBackE OmBackE GOmBackE WBackE gradWAllE : ℝ),
    HLib M L →
    let cMu := tenInvF M
    let zero := tailZero M lam
    let acc := tailLevelUpdate M L first gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal cMu
      omegaSup gradomegaSup gradWAll tailAccumZero st
    let row := tailContribRow M L0sq zero acc
    let exact := exactLevelAAB first st.epsOn st.muOn st.member st.anyForward st.anyBackward
      gradFirst.val sUpE sLoE tUp.val invTE L0.val aHiE frameE omegaSup.val gradomegaSup.val gradWAllE
      epsUpE epsLoE muUpE muLoE gEpsE gMuE
      st.eta.val st.th1.val st.th2.val st.rho.val st.ell.val st.Wpartial.val
      st.t0.val st.t1c.val st.t2.val st.t3.val st.t4.val
      GFwdE OmFwdE GOmFwdE WFwdE GBackE OmBackE GOmBackE WBackE omegaNE
    gradFirst.IsFin → sUp.IsFin → sLo.IsFin → tUp.IsFin → invT.IsFin →
    L0.IsFin → L0sq.IsFin → aUp.IsFin → frameVal.IsFin → omegaSup.IsFin →
    gradomegaSup.IsFin → gradWAll.IsFin → lam.IsFin →
    st.eta.IsFin → st.th1.IsFin → st.th2.IsFin → st.rho.IsFin → st.ell.IsFin →
    st.Wpartial.IsFin → st.t0.IsFin → st.t1c.IsFin → st.t2.IsFin → st.t3.IsFin → st.t4.IsFin →
    st.epsUp.IsFin → st.epsLo.IsFin → st.muUp.IsFin → st.muLo.IsFin →
    st.gradEps.IsFin → st.gradMu.IsFin → st.omegaN.IsFin →
    st.WFwd.IsFin → st.GFwd.IsFin → st.OmFwd.IsFin → st.GOmFwd.IsFin →
    st.WBack.IsFin → st.GBack.IsFin → st.OmBack.IsFin → st.GOmBack.IsFin →
    0 < L0.val → 0 < L0sq.val → 0 ≤ tUp.val → 0 ≤ gradFirst.val →
    0 ≤ sUpE → 0 ≤ sLoE → (first = true → 0 < sLoE ∧ 0 < sLo.val) → 0 ≤ invTE →
    0 < st.eta.val → 0 < st.th1.val → 0 < st.th2.val → 0 < st.rho.val → 0 < st.ell.val →
    0 < st.Wpartial.val → 0 < st.t0.val → 0 < st.t1c.val → 0 < st.t2.val →
    0 < st.t3.val → 0 < st.t4.val →
    0 ≤ aHiE → aHiE ≤ aUp.val → 0 ≤ frameE → (1 - u) * frameE ≤ frameVal.val →
    0 ≤ omegaSup.val → 0 ≤ gradomegaSup.val →
    0 ≤ epsUpE → epsUpE ≤ st.epsUp.val → 0 ≤ muUpE → muUpE ≤ st.muUp.val →
    0 ≤ gEpsE → gEpsE ≤ st.gradEps.val → 0 ≤ gMuE → gMuE ≤ st.gradMu.val →
    0 ≤ st.epsLo.val → st.epsLo.val ≤ epsLoE → 0 ≤ st.muLo.val → st.muLo.val ≤ muLoE →
    0 ≤ omegaNE → HasCount 1 omegaNE st.omegaN.val →
    0 ≤ WFwdE → WFwdE ≤ st.WFwd.val → 0 ≤ GFwdE → GFwdE ≤ st.GFwd.val →
    0 ≤ OmFwdE → OmFwdE ≤ st.OmFwd.val → 0 ≤ GOmFwdE → GOmFwdE ≤ st.GOmFwd.val →
    0 ≤ WBackE → WBackE ≤ st.WBack.val → 0 ≤ GBackE → GBackE ≤ st.GBack.val →
    0 ≤ OmBackE → OmBackE ≤ st.OmBack.val → 0 ≤ GOmBackE → GOmBackE ≤ st.GOmBack.val →
    0 ≤ gradWAllE → gradWAllE ≤ gradWAll.val →
    HasCount 1 sUpE sUp.val → HasCount 1 sLoE sLo.val →
    HasCount 1 invTE invT.val → HasCount 8 (L0.val ^ 2) L0sq.val →
    TailLevelOpOk M L first gradFirst sUp sLo tUp invT L0 L0sq aUp frameVal cMu
      omegaSup gradomegaSup gradWAll st →
    row.2.1.IsFin → row.2.2.1.IsFin → row.2.2.2.IsFin →
    NoUF1 ((c11 M).val * (M.add_rn acc.AFlat.abs float64One).val) →
    NoUF1 ((c11 M).val * (M.add_rn acc.AAFlat.abs float64One).val) →
    NoUF1 ((c11 M).val * (M.add_rn acc.BFlat.abs L0sq).val) →
    InNormRange ((c14 M).val * acc.totalA.val) →
    InNormRange ((c14 M).val * acc.totalAA.val) →
    InNormRange ((c14 M).val * acc.totalB.val) →
    InNormRange ((c11 M).val * (M.add_rn acc.AFlat.abs float64One).val) →
    InNormRange ((c11 M).val * (M.add_rn acc.AAFlat.abs float64One).val) →
    InNormRange ((c11 M).val * (M.add_rn acc.BFlat.abs L0sq).val) →
    InNormRange ((M.mul_rn (c14 M) acc.totalA).val / (M.mul_rn (c11 M) (M.add_rn acc.AFlat.abs float64One)).val) →
    InNormRange ((M.mul_rn (c14 M) acc.totalAA).val / (M.mul_rn (c11 M) (M.add_rn acc.AAFlat.abs float64One)).val) →
    InNormRange ((M.mul_rn (c14 M) acc.totalB).val / (M.mul_rn (c11 M) (M.add_rn acc.BFlat.abs L0sq)).val) →
    fle (tailUseRatio M acc.totalA acc.AFlat float64One zero) float64One →
    fle (tailUseRatio M acc.totalAA acc.AAFlat float64One zero) float64One →
    fle (tailUseRatio M acc.totalB acc.BFlat L0sq zero) float64One →
    (row.2.1.val ≤ exact.1 - (632 / 1000) * (c11 M).val * (|row.2.1.val| + 1) ∧ row.2.1.val ≤ exact.1) ∧
    (row.2.2.1.val ≤ exact.2.1 - (854 / 1000) * (c11 M).val * (|row.2.2.1.val| + 1) ∧ row.2.2.1.val ≤ exact.2.1) ∧
    (row.2.2.2.val ≤ exact.2.2 - (710 / 1000) * (c11 M).val * (|row.2.2.2.val| + L0sq.val) ∧ row.2.2.2.val ≤ exact.2.2)

def RND_415 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5)
    (U0 M0 thLo thUp w0 sUp sLo L0sq thD2 vpLo vpUp vpD2 : Float64Val)
    (U1 U2 U3 M1 M2 M3 : Float64Val)
    (Thp Thm thetaInf thetaSup S cForm : ℝ),
    0 ≤ Thp → 0 ≤ Thm → 1 / 20 ≤ cForm → cForm ≤ thetaInf → thetaInf ≤ thetaSup → 0 ≤ S →
    U0.IsFin → M0.IsFin → thLo.IsFin → thUp.IsFin →
    (1 + 90000 * u) * Thp ≤ U0.val → (1 + 90000 * u) * Thm ≤ M0.val →
    thetaSup ≤ (1 + 3 * u) * S →
    thetaSup + 800 * u * S ≤ thUp.val → thLo.val ≤ thetaInf - 800 * u * S →
    |thLo.val| ≤ (31 / 10) * S + 2 / 10 ^ 300 →
    let c0 := toFloat M cForm
    let c' := scaledC M c0
    let cb := coeffBounds M L c' w0 sUp sLo L0sq (U0, U1, U2, U3) (M0, M1, M2, M3) thLo thUp thD2 vpLo vpUp vpD2
    c0.IsFin → c'.IsFin → (M.add_rn U0 M0).IsFin →
    (M.mul_rn (M.add_rn U0 M0) (margin M)).IsFin →
    (M.sub_rn float64One (M.mul_rn (M.add_rn U0 M0) (margin M))).IsFin →
    cb.2.1.IsFin → cb.1.IsFin →
    NoUF1 ((M.add_rn U0 M0).val * (margin M).val) →
    NoUF1 (c0.val * (oneAdd1e15 M).val) →
    (0 ≤ cb.2.1.val → cb.2.1.val ≤ 1 - (Thp + Thm) - thetaSup) ∧
    cb.1.val ≤ thetaInf - cForm ∧
    (1 + 7 * u) * cForm ≤ c'.val

def RND_416 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5)
    (c' sUp sLo L0sq d2' vpLo vpUp vpD2 thLo thUp : Float64Val)
    (U0 U1 U2 U3 M0 M1 M2 M3 : Float64Val)
    (Ap Am AAp AAm vpInf vpSup S d2 sUpE L0 cForm : ℝ),
    HLib M L → 0 ≤ S → 0 ≤ d2 → 0 < sUpE → 0 < L0 → 0 ≤ cForm →
    c'.IsFin → sUp.IsFin → L0sq.IsFin → d2'.IsFin → vpLo.IsFin → vpUp.IsFin →
    U1.IsFin → M1.IsFin → U2.IsFin → M2.IsFin →
    HasCount 1 sUpE sUp.val → HasCount 8 (L0 ^ 2) L0sq.val →
    (1 + 100 * u) * d2 ≤ d2'.val → (1 + 7 * u) * cForm ≤ c'.val →
    U1.val ≤ Ap - (632 / 1000) * (c11 M).val * (|U1.val| + 1) →
    M1.val ≤ Am - (632 / 1000) * (c11 M).val * (|M1.val| + 1) →
    U2.val ≤ AAp - (854 / 1000) * (c11 M).val * (|U2.val| + 1) →
    M2.val ≤ AAm - (854 / 1000) * (c11 M).val * (|M2.val| + 1) →
    vpSup + 800 * u * S ≤ vpUp.val → vpLo.val ≤ vpInf - 800 * u * S →
    |vpUp.val| ≤ (31 / 10) * S + 2 / 10 ^ 300 →
    |vpLo.val| ≤ (31 / 10) * S + 2 / 10 ^ 300 →
    let w0 := toFloat M (39 / 50)
    let thD2' := scaledThD2 M L d2' sUp L0sq
    let cb := coeffBounds M L c' w0 sUp sLo L0sq (U0, U1, U2, U3) (M0, M1, M2, M3) thLo thUp thD2' vpLo vpUp vpD2
    let D := sUpE ^ 2 / L0 ^ 2 * d2
    let aOmE := 1 / 4 + Ap + Am - vpSup
    let aSE := vpInf - D - cForm * (39 / 50) + AAp + AAm
    thD2'.IsFin → w0.IsFin → (M.mul_rn c' w0).IsFin →
    cb.2.2.1.IsFin → cb.2.2.2.1.IsFin →
    InNormRange (sUp.val * sUp.val) →
    InNormRange (d2'.val * (L.npSquare sUp).val) →
    InNormRange ((M.mul_rn d2' (L.npSquare sUp)).val / L0sq.val) →
    InNormRange (c'.val * w0.val) →
    cb.2.2.1.val ≤ aOmE - u * (56000 * (2 + |U1.val| + |M1.val|) + 750 * S) ∧
    cb.2.2.2.1.val ≤ aSE - u * (76000 * (2 + |U2.val| + |M2.val|) + 750 * S + 70 * D + 2 * cForm * (39 / 50)) ∧
    cb.2.2.2.1.val + u * |cb.2.2.2.1.val| ≤ aSE - 76000 * u * (2 + |U2.val| + |M2.val|)

def RND_417 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5)
    (c' w0 sUp sLo L0sq thLo thUp thD2 vpLo vpUp vpD2 : Float64Val)
    (U0 U1 U2 U3 M0 M1 M2 M3 : Float64Val)
    (Bp Bm d2 sUpE sLoE L0 : ℝ),
    HLib M L → 0 ≤ d2 → 0 ≤ sLoE → sLoE ≤ sUpE → 0 < L0 →
    sUp.IsFin → sLo.IsFin → L0sq.IsFin → vpD2.IsFin → U3.IsFin → M3.IsFin →
    HasCount 1 sUpE sUp.val → HasCount 1 sLoE sLo.val → HasCount 8 (L0 ^ 2) L0sq.val →
    (1 + 100 * u) * d2 ≤ vpD2.val →
    U3.val ≤ Bp - (710 / 1000) * (c11 M).val * (|U3.val| + L0sq.val) →
    M3.val ≤ Bm - (710 / 1000) * (c11 M).val * (|M3.val| + L0sq.val) →
    let cb := coeffBounds M L c' w0 sUp sLo L0sq (U0, U1, U2, U3) (M0, M1, M2, M3) thLo thUp thD2 vpLo vpUp vpD2
    let B := cb.2.2.2.2.1
    let aV := cb.2.2.2.2.2
    let BE := Bp + Bm - d2
    let sSel := if flt B float64Zero then sUp else sLo
    let g (y : ℝ) := if y < 0 then y * sUpE ^ 2 / L0 ^ 2 else y * sLoE ^ 2 / L0 ^ 2
    B.IsFin → aV.IsFin → (M.add_rn U3 M3).IsFin →
    InNormRange (sSel.val * sSel.val) →
    InNormRange (B.val * (L.npSquare sSel).val) →
    InNormRange ((M.mul_rn B (L.npSquare sSel)).val / L0sq.val) →
    B.val ≤ BE - u * (63000 * (|U3.val| + |M3.val| + 2 * L0 ^ 2) + 90 * d2) ∧
    aV.val ≤ g BE

def RND_418 : Prop :=
  ∀ (M : ArithModel) (aOm aS r2 r3 U1 M1 vpUp : Float64Val) (aOmE aSE S : ℝ),
    0 ≤ S → aOm.IsFin → aS.IsFin → r2.IsFin → r3.IsFin → U1.IsFin → M1.IsFin → vpUp.IsFin →
    aOm = M.sub_rn (M.add_rn (M.add_rn quarterF U1) M1) vpUp →
    |vpUp.val| ≤ (31 / 10) * S + 2 / 10 ^ 300 →
    (M.add_rn quarterF U1).IsFin → (M.add_rn (M.add_rn quarterF U1) M1).IsFin →
    aOm.val ≤ aOmE - u * (56000 * (2 + |U1.val| + |M1.val|) + 750 * S) →
    aS.val + u * |aS.val| ≤ aSE - 152000 * u →
    0 ≤ r2.val → r2.val ≤ 80000 →
    let T' := pairTestVal M aOm aS r2
    (M.sub_rn aOm r2).IsFin → (M.mul_rn twoF (pyMin (M.sub_rn aOm r2) float64Zero)).IsFin →
    T'.IsFin → (M.sub_rn T' r3).IsFin → 0 ≤ (M.sub_rn T' r3).val →
    r3.val ≤ aSE + 2 * min (aOmE - r2.val) 0

def RND_419 : Prop :=
  ∀ (M : ArithModel) (L0 bi bnext xj xnext r1 r2 z1 z2 H : Float64Val) (topRing : Bool)
    (R x : ℝ),
    L0.IsFin → bi.IsFin → bnext.IsFin → xj.IsFin → xnext.IsFin →
    r1.IsFin → r2.IsFin → z1.IsFin → z2.IsFin → H.IsFin →
    0 < L0.val → 0 ≤ bi.val → bi.val < bnext.val → bnext.val ≤ 1 →
    (topRing = true ↔ bnext.val = 1) →
    0 ≤ xj.val → xj.val < xnext.val → xnext.val ≤ 1 →
    (0 < xj.val → 1 / 10 ^ 4 ≤ 1 - xj.val) →
    (xnext.val < 1 → 1 / 10 ^ 4 ≤ 1 - xnext.val) →
    L0.val * bi.val / (1 - bi.val) ≤ R →
    (topRing = false → R ≤ L0.val * bnext.val / (1 - bnext.val)) →
    xj.val ≤ x → x ≤ xnext.val →
    let mc := meshCorners M L0 bi bnext xj xnext topRing
    let rLo := M.div_rn (M.mul_rn L0 bi) (M.sub_rn float64One bi)
    let rHi := M.div_rn (M.mul_rn L0 bnext) (M.sub_rn float64One bnext)
    let oneMR := M.sub_rn float64One (M.mul_rn xnext xnext)
    let oneML := M.sub_rn float64One (M.mul_rn xj xj)
    let loFac := M.sub_rn float64One (c12 M)
    let hiFac := oneAdd1e12 M
    let rho := R * Real.sqrt (1 - x ^ 2)
    let z := R * x
    mc.1.IsFin → mc.2.2.1.IsFin →
    (topRing = false → mc.2.1.IsFin ∧ mc.2.2.2.IsFin ∧
      InNormRange (L0.val * bnext.val) ∧ InNormRange ((M.mul_rn L0 bnext).val / (M.sub_rn float64One bnext).val) ∧
      InNormRange (rHi.val * (M.sqrt_rn oneML).val) ∧
      InNormRange ((M.mul_rn rHi (M.sqrt_rn oneML)).val * hiFac.val) ∧
      InNormRange (rHi.val * xnext.val) ∧ InNormRange ((M.mul_rn rHi xnext).val * hiFac.val)) →
    InNormRange (L0.val * bi.val) → InNormRange ((M.mul_rn L0 bi).val / (M.sub_rn float64One bi).val) →
    InNormRange (xnext.val * xnext.val) → InNormRange (xj.val * xj.val) →
    InNormRange (Real.sqrt oneMR.val) → InNormRange (Real.sqrt oneML.val) →
    InNormRange (rLo.val * (M.sqrt_rn oneMR).val) →
    InNormRange ((M.mul_rn rLo (M.sqrt_rn oneMR)).val * loFac.val) →
    InNormRange (rLo.val * xj.val) → InNormRange ((M.mul_rn rLo xj).val * loFac.val) →
    mc.1.val ≤ rho ∧ (mc.2.1 = .posInf ∨ (mc.2.1.IsFin ∧ rho ≤ mc.2.1.val)) ∧
    mc.2.2.1.val ≤ z ∧ (mc.2.2.2 = .posInf ∨ (mc.2.2.2.IsFin ∧ z ≤ mc.2.2.2.val)) ∧
    (r1.val ≤ rho → rho ≤ r2.val → z1.val ≤ z → z ≤ z2.val →
      meshMeetsRect mc.1 mc.2.1 mc.2.2.1 mc.2.2.2 r1 r2 z1 z2 = true) ∧
    ((H.val ≤ rho ∨ H.val ≤ z) → meshOutside mc.2.1 mc.2.2.2 H = true)

def RND_420 : Prop :=
  ∀ (M : ArithModel) (outside : Bool)
    (sLo sUp L0 H ellMin ellMax cex chMax : Float64Val)
    (sLoE sUpE ellK chK r z : ℝ),
    sLo.IsFin → sUp.IsFin → L0.IsFin → H.IsFin → ellMin.IsFin → ellMax.IsFin →
    cex.IsFin → chMax.IsFin →
    0 < L0.val → 0 < H.val → 0 < cex.val → 0 < ellMin.val →
    ellMin.val ≤ ellK → ellK ≤ ellMax.val → 0 ≤ chK → chK ≤ chMax.val →
    0 ≤ sLoE → sLoE ≤ sUpE → HasCount 1 sLoE sLo.val → HasCount 1 sUpE sUp.val →
    0 ≤ r → r ≤ H.val → 0 ≤ z → z ≤ H.val →
    let s := L0.val / (Real.sqrt (r ^ 2 + z ^ 2) + L0.val)
    let farExact := max sLoE (L0.val / ((3 / 2) * H.val + L0.val))
    let far := meshFar M sLo L0 H
    let ellHi := meshEllHi M outside ellMax sUp cex
    let ellLo := meshEllLo M outside ellMin far cex
    let chOut := meshChargeOut M chMax
    sLoE ≤ s → s ≤ sUpE →
    far.IsFin → ellHi.IsFin → ellLo.IsFin → chOut.IsFin →
    InNormRange ((3 / 2) * H.val) →
    (M.add_rn (M.mul_rn (toFloat M (3 / 2)) H) L0).IsFin →
    InNormRange (L0.val / (M.add_rn (M.mul_rn (toFloat M (3 / 2)) H) L0).val) →
    InNormRange (ellMax.val * sUp.val) →
    InNormRange ((M.mul_rn ellMax sUp).val * (margin M).val) →
    InNormRange (ellMin.val * far.val) →
    InNormRange ((M.mul_rn ellMin far).val / (margin M).val) →
    InNormRange (chMax.val * (margin M).val) →
    ellLo.val ≤ ellK * s ∧ ellK * s ≤ ellHi.val ∧
    (outside = true → ellLo.val ≤ cex.val ∧ cex.val ≤ ellHi.val) ∧
    (1 + 90000 * u) * chK ≤ chOut.val ∧
    HasCount 3 farExact far.val ∧ farExact ≤ s

def RND_421 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (first : Bool) (k vL : ℕ)
    (tUp Qup sUp sLo L0 L0sq invT Omega1 gradFirst Pgp Pg0 lam ellHi ellLo far : Float64Val)
    (ch0 ch1 ch2 thC marg aOm aS B : Float64Val)
    (sUpE sLoE invTE farE lamE marginE hE aOmE aSE BE : ℝ),
    HLib M L → k < 2 ^ 53 → vL < 2 ^ 53 →
    tUp.IsFin → Qup.IsFin → sUp.IsFin → sLo.IsFin → L0.IsFin → L0sq.IsFin → invT.IsFin →
    Omega1.IsFin → gradFirst.IsFin → Pgp.IsFin → Pg0.IsFin → lam.IsFin →
    ellHi.IsFin → ellLo.IsFin → far.IsFin → ch0.IsFin → ch1.IsFin → ch2.IsFin →
    thC.IsFin → marg.IsFin → aOm.IsFin → aS.IsFin → B.IsFin →
    0 < tUp.val → 0 < Qup.val → 0 < sLoE → 0 < sLo.val → 0 < sUpE → 0 < L0.val →
    0 < ellLo.val → 0 ≤ ellHi.val → 0 < farE → 0 < far.val → 0 ≤ invTE →
    0 ≤ Omega1.val → 0 ≤ gradFirst.val → 0 ≤ Pgp.val → 0 ≤ Pg0.val → 0 ≤ lamE →
    0 ≤ ch0.val → 0 ≤ ch1.val → 0 ≤ ch2.val →
    HasCount 1 sUpE sUp.val → HasCount 1 sLoE sLo.val →
    (first = false → HasCount 1 invTE invT.val) →
    HasCount 8 (L0.val ^ 2) L0sq.val → HasCount 3 farE far.val → HasCount 5 lamE lam.val →
    marg.val ≤ marginE → thC.val ≤ hE → aOm.val ≤ aOmE → aS.val ≤ aSE → B.val ≤ BE →
    0 ≤ (sqrt7_2 M L).val → 7 / 2 ≤ (sqrt7_2 M L).val ^ 2 → (sqrt7_2 M L).IsFin →
    let shares := if k < 2 then [float64Zero] else tailShares M
    let out := tailOutcome M L first k vL tUp Qup sUp sLo L0 L0sq invT Omega1
      gradFirst Pgp Pg0 lam ellHi ellLo far ch0 ch1 ch2 thC marg aOm aS B
    (∀ sh ∈ shares, ShareOpOk M L first k vL tUp Qup sUp sLo L0 L0sq invT Omega1
      gradFirst Pgp Pg0 lam ellHi ellLo far ch0 ch1 ch2 thC marg aOm aS B sh) →
    out.IsFin → 0 ≤ out.val →
    let gain1 : ℝ := if 2 ≤ k then ((k : ℝ) - 1) ^ 2 / (tUp.val * Qup.val) ^ 2 else 0
    let gain2 : ℝ := (max ((k : ℝ) - 2) 0) ^ 2 / (tUp.val * Qup.val) ^ 2
    let gradP : ℝ := if first then gradFirst.val / sLoE else sUpE ^ 2 * Pgp.val * invTE / L0.val ^ 2
    let gpSc : ℝ := if first then gradFirst.val * L0.val ^ 2 / sLoE ^ 2 else sUpE * Pgp.val * invTE
    let cross : ℝ := (7 / 2) * (if first then gradFirst.val ^ 2 * L0.val ^ 2 / sLoE ^ 2
      else (sUpE ^ 2 * Pg0.val * invTE / L0.val) ^ 2)
    let kap := Real.sqrt (7 / 2)
    let AOm := aOmE - lamE + max marginE 0 * gain1 * sLoE ^ 2 / L0.val ^ 2 - ch0.val
    let inner := (kap / 2) * gradP * ellHi.val
    let outer := (kap / 2) * sUpE * gpSc / ellLo.val
    let chV := ch2.val * L0.val ^ 2 / farE ^ 2
    let A := aSE - inner - ch1.val + 2 * min AOm 0 + max hE 0 * gain2 * sLoE ^ 2 / L0.val ^ 2
    let Bpt := BE - outer - chV
    0 ≤ marginE ∧
    ∃ sigma : ℝ, 0 ≤ sigma ∧ 0 ≤ A - sigma ∧ 0 ≤ Bpt + sigma * gain1 ∧
      cross ≤ 4 * (A - sigma) * (Bpt + sigma * gain1)

def RND_422 : Prop :=
  ∀ (M : ArithModel) (L : ArithLibsV5) (m : ℕ) (dec : Float64Val → ℝ)
    (epsTerms gradEpsTerms : List Float64Val) (epsExact gradEpsExact : List ℝ)
    (sides : List (ℕ × Float64Val)) (muExact : List ℝ)
    (sUp Omega1 aLo aHi : Float64Val)
    (sUpE aPot omega1LowExact omega1HighExact : ℝ),
    HLib M L → ReprRoundTrip M dec → 0 < m → IsFloat64 (m : ℝ) →
    epsTerms.length = 2 → gradEpsTerms.length = 2 → sides.length = 2 →
    List.Forall₂ (fun x y => x.IsFin ∧ 0 ≤ y ∧ HasCount 6 y x.val) epsTerms epsExact →
    List.Forall₂ (fun x y => x.IsFin ∧ 0 ≤ y ∧ HasCount 6 y x.val) gradEpsTerms gradEpsExact →
    List.Forall₂ (fun p y => p.2.IsFin ∧ IsFloat64 ((p.1 + 1 : ℕ) : ℝ) ∧ 0 ≤ y ∧ y ≤ p.2.val) sides muExact →
    sUp.IsFin → Omega1.IsFin → aLo.IsFin → aHi.IsFin →
    0 ≤ sUpE → HasCount 1 sUpE sUp.val →
    0 < Omega1.val → 0 < aLo.val → aLo.val ≤ aPot → aPot ≤ aHi.val →
    Omega1.val ≤ (m : ℝ) * aLo.val →
    aLo.val * (m : ℝ) ≤ omega1LowExact → omega1HighExact ≤ aHi.val * (m : ℝ) →
    let supE := tailSummaryEps M epsTerms
    let supG := tailSummaryEps M gradEpsTerms
    let kap := tailSummaryKappa M L sUp Omega1 sides
    let omLo := omega1LowOut M Omega1
    let sumEps := epsTerms.foldl (fun acc x => M.add_rn acc x) float64Zero
    let sumG := gradEpsTerms.foldl (fun acc x => M.add_rn acc x) float64Zero
    let kTerms := sides.map fun p =>
      M.div_rn (M.mul_rn (L.npSquare sUp) p.2) (M.mul_rn (M.mul_rn twoF (toFloat M ((p.1 + 1 : ℕ) : ℝ))) Omega1)
    let sumK := kTerms.foldl (fun acc x => M.add_rn acc x) float64Zero
    supE.IsFin → supG.IsFin → kap.IsFin → omLo.IsFin → (aUpBound M aHi).IsFin →
    sumEps.IsFin → sumG.IsFin → sumK.IsFin →
    InNormRange (sumEps.val * (margin M).val) →
    InNormRange (sumG.val * (margin M).val) →
    InNormRange (sumK.val * (margin M).val) →
    InNormRange (Omega1.val * (margin M).val) →
    InNormRange (aHi.val * (margin M).val) →
    InNormRange (sUp.val * sUp.val) →
    (∀ p ∈ sides,
      (M.mul_rn twoF (toFloat M ((p.1 + 1 : ℕ) : ℝ))).IsFin ∧
      (M.mul_rn (M.mul_rn twoF (toFloat M ((p.1 + 1 : ℕ) : ℝ))) Omega1).IsFin ∧
      InNormRange ((L.npSquare sUp).val * p.2.val) ∧
      InNormRange ((2 * ((p.1 + 1 : ℕ) : ℝ)) * Omega1.val) ∧
      InNormRange ((M.mul_rn (L.npSquare sUp) p.2).val /
        (M.mul_rn (M.mul_rn twoF (toFloat M ((p.1 + 1 : ℕ) : ℝ))) Omega1).val)) →
    (2 : ℝ) ^ (-1022 : ℤ) ≤ omLo.val →
    epsExact.sum ≤ supE.val ∧
    gradEpsExact.sum ≤ supG.val ∧
    (List.zipWith (fun p y => sUpE ^ 2 * y / (2 * ((p.1 + 1 : ℕ) : ℝ) * Omega1.val)) sides muExact).sum ≤ kap.val ∧
    (∀ Om ∈ Set.Icc omega1LowExact omega1HighExact,
      Omega1.val ≤ Om ∧ Om / (m : ℝ) ≤ aHi.val ∧ aHi.val ≤ (aUpBound M aHi).val ∧
      |Om / (m : ℝ) - aPot| ≤ max (aHi.val - aPot) (aPot - aLo.val)) ∧
    Omega1.val ≤ dec omLo

def RND_425 : Prop :=
  ∀ (M : ArithModel) (α : Type) (decode : α → Float64Val)
    (addα : α → α → α) (mul2α : α → α) (levels depths : List ℕ)
    (base : Fin 5 → ℕ → ℕ → α) (gradeL gradeS : ℕ → Fin 4 → ℕ → α) (u w : ℕ),
    (∃ e : α ≃ Float64Val, (∀ x, decode x = e x) ∧
      (∀ x y, e (addα x y) = M.add_rn (e x) (e y)) ∧
      (∀ x, e (mul2α x) = M.mul_rn twoF (e x))) →
    let rowU := weightRowWith M.add_rn (M.mul_rn twoF) levels depths
      (fun i a b => decode (base i a b)) (fun d i l => decode (gradeL d i l))
      (fun d i l => decode (gradeS d i l)) u w
    let rowT := fun i => decode (weightRowWith addα mul2α levels depths base gradeL gradeS u w i)
    rowU = rowT ∧
    (levels.filter fun L => decide (L < Int.natAbs (u : ℤ))).length = modeLevel levels u

def RND_427 : Prop :=
  (∀ x : ℝ, IsFloat32 x → IsFloat64 x) ∧
  IsFloat32 1 ∧ IsFloat32 ((2 : ℝ) ^ (-24 : ℤ)) ∧
  IsFloat64 (1 + (2 : ℝ) ^ (-24 : ℤ)) ∧
  (∀ (M : ArithModel) (add32 : ℝ → ℝ → ℝ),
    (∀ x y, IsFloat32 x → IsFloat32 y → IsFloat32RNE (x + y) (add32 x y)) →
    let base32 : Fin 5 → ℕ → ℕ → ℝ := fun i _ _ => if i.val = 3 ∨ i.val = 4 then 1 else 0
    let grL32 : ℕ → Fin 4 → ℕ → ℝ := fun _ i _ => if i.val = 2 then (2 : ℝ) ^ (-24 : ℤ) else 0
    let grS32 : ℕ → Fin 4 → ℕ → ℝ := fun _ _ _ => 0
    let rowT := weightRowWith add32 (fun x => add32 x x) [2] [0, 1, 2] base32 grL32 grS32 0 1
    let rowU := weightRowWith M.add_rn (M.mul_rn twoF) [2] [0, 1, 2]
      (fun i a b => toFloat M (base32 i a b)) (fun d i l => toFloat M (grL32 d i l))
      (fun d i l => toFloat M (grS32 d i l)) 0 1
    rowT 3 = 1 ∧ (rowU 3).IsFin ∧ (rowU 3).val = 1 + (2 : ℝ) ^ (-24 : ℤ) ∧ rowT 3 < (rowU 3).val)

end NSOrbit
