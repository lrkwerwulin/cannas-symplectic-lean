import CannasHarness.Chapter29IntervalResidualSmooth

/-! The exact unit-period generator and actual residual interval moment
formula. No radians/period-one normalization is silently identified. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Filter
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalProjectiveAtlas
open CannasHarness.Chapter29IntervalSmoothSlices
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth

def chartSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

def chartRotation (i : Fin 2) (w : ℂ) (t : ℝ) : ℂ :=
  chartCharacter i (unitPeriodCircle t)*w

def chartVelocity (i : Fin 2) (w : ℂ) : ℂ :=
  Complex.I*(chartSign i*(2*Real.pi) : ℝ)*w

theorem chartRotation_exp (i : Fin 2) (w : ℂ) (t : ℝ) :
    chartRotation i w t = Complex.exp ((t : ℂ)*(chartSign i*(2*Real.pi) : ℝ)*Complex.I)*w := by
  fin_cases i
  · simp [chartRotation,chartCharacter,unitPeriodCircle,chartSign,Circle.coe_exp,mul_comm]
  · simp [chartRotation,chartCharacter,unitPeriodCircle,chartSign,Circle.coe_inv,Circle.coe_exp,
      ← Complex.exp_neg,mul_comm]

@[simp] theorem chartRotation_zero (i : Fin 2) (w : ℂ) : chartRotation i w 0 = w := by
  rw [chartRotation_exp]
  simp

theorem hasFDerivAt_chartRotation_zero (i : Fin 2) (w : ℂ) :
    HasFDerivAt (chartRotation i w) ((chartVelocity i w) • Complex.ofRealCLM) 0 := by
  let c : ℂ := (chartSign i*(2*Real.pi) : ℝ)
  have hc := ((Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).mul_const c).mul_const Complex.I
  have hh := hc.cexp.mul_const w
  convert! hh using 1
  · funext t
    exact chartRotation_exp i w t
  · apply ContinuousLinearMap.ext
    intro t
    simp [chartVelocity,c,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm]

theorem chartMoment_fderiv {a b : ℝ} (hab : a < b) (i : Fin 2) (w h : ℂ) :
    fderiv ℝ (chartMoment a b i) w h =
      -chartSign i*(2*Real.pi)*localCoefficient a b w*radialDot w h := by
  have hs : HasFDerivAt (scale a b) (fderiv ℝ (scale a b) w) w :=
    (((contDiff_scale hab).differentiable (by norm_num)) w).hasFDerivAt
  have hp := (hasFDerivAt_const Real.pi w).mul (hs.pow 2)
  have ha := (hasFDerivAt_const a w).add hp
  have hb := (hasFDerivAt_const b w).sub hp
  have hA : fderiv ℝ (fun z : ℂ ↦ a+Real.pi*(scale a b z)^2) w h =
      2*Real.pi*scale a b w*(fderiv ℝ (scale a b) w h) := by
    have hh := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L h) ha.fderiv
    convert! hh using 1
    simp [smul_apply,smul_eq_mul]
    ring
  have hB : fderiv ℝ (fun z : ℂ ↦ b-Real.pi*(scale a b z)^2) w h =
      -(2*Real.pi*scale a b w*(fderiv ℝ (scale a b) w h)) := by
    have hh := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L h) hb.fderiv
    convert! hh using 1
    simp [smul_apply,smul_eq_mul]
    ring
  rw [← localCoefficient_eq hab w]
  by_cases hi : i = 0
  · have hf : chartMoment a b i = (fun z : ℂ ↦ a+Real.pi*(scale a b z)^2) := by
      funext z
      simp [chartMoment,hi]
    rw [hf]
    simp only [chartSign,if_pos hi]
    calc
      _ = 2*Real.pi*scale a b w*(fderiv ℝ (scale a b) w h) := hA
      _ = _ := by
        rw [scale_fderiv_apply hab w h]
        field_simp [(denominator_pos w).ne']
  · have hf : chartMoment a b i = (fun z : ℂ ↦ b-Real.pi*(scale a b z)^2) := by
      funext z
      simp [chartMoment,hi]
    rw [hf]
    simp only [chartSign,if_neg hi]
    calc
      _ = -(2*Real.pi*scale a b w*(fderiv ℝ (scale a b) w h)) := hB
      _ = _ := by
        rw [scale_fderiv_apply hab w h]
        field_simp [(denominator_pos w).ne']

/-- Correct period-one Hamiltonian identity in BOTH genuine quotient
charts, tied to the actual residual action and the actual interval x. -/
theorem chartHamiltonian_identity {a b : ℝ} (hab : a < b) (i : Fin 2) (w h : ℂ) :
    fderiv ℝ (chartMoment a b i) w h = localForm a b w (chartVelocity i w) h := by
  rw [chartMoment_fderiv hab i w h]
  simp [localForm,chartVelocity,planeArea,radialDot,Complex.mul_re,Complex.mul_im]
  ring

theorem unitPeriodCircle_contMDiff :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleModel) ∞ unitPeriodCircle := by
  have hc : ContDiff ℝ ∞ (fun t : ℝ ↦ 2*Real.pi*t) := contDiff_const.mul contDiff_id
  exact contMDiff_circleExp.comp hc.contMDiff

/-- The native identity tangent generator selected by the actual
period-one homomorphism t ↦ exp(2πit). -/
def unitPeriodGenerator : TangentSpace 𝓘(ℝ,CircleModel) (1 : Circle) :=
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleModel) unitPeriodCircle 0 (1 : ℝ)

section Native
variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => hFact.out
local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab

def unitOrbit (q : OrbitQuotient a b) (t : ℝ) : OrbitQuotient a b :=
  residualAction (unitPeriodCircle t) q

theorem unitOrbit_contMDiff (q : OrbitQuotient a b) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ (unitOrbit q) :=
  (residualSmoothAction (a := a) (b := b)).smooth.comp
    (unitPeriodCircle_contMDiff.prodMk contMDiff_const)

def unitFundamental (q : OrbitQuotient a b) : TangentSpace 𝓘(ℝ,ℂ) q :=
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) (unitOrbit q) 0 (1 : ℝ)

theorem native_fundamental_eq (q : OrbitQuotient a b) :
    (residualSmoothAction (a := a) (b := b)).fundamental unitPeriodGenerator q = unitFundamental q := by
  have ho : ContMDiff 𝓘(ℝ,CircleModel) 𝓘(ℝ,ℂ) ∞ (fun u : Circle ↦ residualAction u q) :=
    (residualSmoothAction (a := a) (b := b)).smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hc := mfderiv_comp 0 (ho.mdifferentiableAt (by simp))
    (unitPeriodCircle_contMDiff.mdifferentiableAt (by simp))
  rw [unitPeriodCircle_zero] at hc
  have hh := congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L (1 : ℝ)) hc
  unfold SmoothAction.fundamental unitPeriodGenerator unitFundamental
  convert! hh.symm using 1

theorem unitFundamental_chart (i : Fin 2) (w : ℂ) :
    unitFundamental ((orbitChart hab i).symm w) =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm w (chartVelocity i w) := by
  have he : (orbitChart hab i).MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) :=
    mdifferentiable_of_mem_atlas ⟨i,rfl⟩
  have hr := hasFDerivAt_chartRotation_zero i w
  have hfun : unitOrbit ((orbitChart hab i).symm w) =
      (orbitChart hab i).symm ∘ chartRotation i w := by
    funext t
    exact residualAction_chart hab i (unitPeriodCircle t) w
  unfold unitFundamental
  rw [hfun,mfderiv_comp 0 (he.mdifferentiableAt_symm (by simp))
    hr.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hr.fderiv]
  change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm (chartRotation i w (0 : ℝ)))
    (chartVelocity i w*(1 : ℂ)) = _
  rw [chartRotation_zero,mul_one]

theorem orbitChart_covers (q : OrbitQuotient a b) :
    ∃ (i : Fin 2) (w : ℂ), (orbitChart hab i).symm w = q := by
  let i := selectedIndex hab q
  have hi : q ∈ (orbitChart hab i).source := by
    rw [← preferredChart q]
    exact mem_chart_source ℂ q
  exact ⟨i,orbitChart hab i q,(orbitChart hab i).left_inv hi⟩

/-- GLOBAL native moment formula for the exact residual circle action,
using the identity tangent generator selected by exp(2πit). -/
theorem residualUnitPeriod_moment_identity (q : OrbitQuotient a b)
    (v : TangentSpace 𝓘(ℝ,ℂ) q) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (residualMoment a b) q v =
      Form.eval₂ (actualQuotientSymplecticForm hab).form q
        ((residualSmoothAction (a := a) (b := b)).fundamental unitPeriodGenerator q) v := by
  rw [native_fundamental_eq]
  obtain ⟨i,w,rfl⟩ := orbitChart_covers q
  have he : (orbitChart hab i).MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) :=
    mdifferentiable_of_mem_atlas ⟨i,rfl⟩
  obtain ⟨h,rfl⟩ := he.symm.mfderiv_surjective (by simp) v
  have hm := residualMoment_contMDiff (a := a) (b := b)
  have hfun : residualMoment a b ∘ (orbitChart hab i).symm = chartMoment a b i := by
    funext z
    exact residualMoment_chart hab i z
  have hchain := mfderiv_comp w (hm.mdifferentiableAt (by simp)) (he.mdifferentiableAt_symm (by simp))
  rw [hfun,mfderiv_eq_fderiv] at hchain
  have hμ := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L h) hchain
  have hform := congrArg (fun f : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ f ![chartVelocity i w,h])
    (actualQuotientSymplecticForm_pullback_chart hab i w)
  have hformValue : (actualQuotientSymplecticForm hab).form ((orbitChart hab i).symm w)
      ![mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm w (chartVelocity i w),
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm w h] =
      localForm a b w (chartVelocity i w) h := by
    convert! hform using 1
  unfold Form.eval₂
  rw [unitFundamental_chart]
  exact hμ.symm.trans ((chartHamiltonian_identity hab i w h).trans hformValue.symm)

end Native
/-- Explicit-assumption public entry point. Smooth circle action, actual
quotient form, original moment coordinate and unit-period generator. -/
theorem actualResidualUnitPeriod_moment_identity {a b : ℝ} (hab : a < b) :
    letI := actualOrbitChartedSpace hab
    letI := actualOrbit_isManifold hab
    letI : Fact (a < b) := ⟨hab⟩
    ∀ (q : OrbitQuotient a b) (v : TangentSpace 𝓘(ℝ,ℂ) q),
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (residualMoment a b) q v =
        Form.eval₂ (actualQuotientSymplecticForm hab).form q
          ((residualSmoothAction (a := a) (b := b)).fundamental unitPeriodGenerator q) v := by
  letI : Fact (a < b) := ⟨hab⟩
  exact residualUnitPeriod_moment_identity

end CannasHarness.Chapter29IntervalResidualHamiltonian
