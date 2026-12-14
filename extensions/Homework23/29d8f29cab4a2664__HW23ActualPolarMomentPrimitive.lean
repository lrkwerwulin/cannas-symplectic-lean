import CannasHarness.HW23ActualExcisionOmegaPolar
import CannasHarness.HW23ActualMomentOrdinaryOverlap
import CannasHarness.HW23ActualInvariantMetricMomentPrimitive
import CannasHarness.HW23ActualInnerBoundaryOrientation

/-! Literal negative-moment primitive in the actual radian polar
window, evaluated on the two genuine partial velocities. The seam
and the clockwise boundary sign are properties of this same primitive.
No integration or Stokes theorem is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold ContinuousLinearMap
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualPolarMomentPrimitive
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualSmallCircleMetricLimit
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualChartMetricMomentPrimitive
open CannasHarness.Smooth.HW23ActualMomentOrdinaryOverlap
open CannasHarness.Smooth.HW23ActualRadianInvariantMetricTransport
open CannasHarness.Smooth.HW23ActualInvariantMetricMomentPrimitive
open CannasHarness.Smooth.HW23ActualExcisionOmegaPolar
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualFixedRadiusBoundaryContinuity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ,P)
local notation "vR" => ((1,0) : P)
local notation "vT" => ((0,1) : P)
local notation "T" => (2 * Real.pi)
variable (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "c" => extChartAt IE p
local notation "z₀" => extChartAt IE p p

/-- The original ordinary polar map with real radius and radian time. -/
def actualExcisionOrdinaryPolar (q : P) : E :=
  ordinaryFixedPointChartCircle p e q.1 q.2

local notation "Y" => actualExcisionOrdinaryPolar p e

/-- Bivariate polar map followed by the same actual ordinary inverse chart. -/
def actualExcisionNativePolar (q : P) : M := (c).symm (Y q)

local notation "J" => actualExcisionNativePolar p e

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Smoothness of the actual ordinary polar map, before restriction
to a chart target or to a positive-radius annulus. -/
theorem actualExcisionOrdinaryPolar_smooth : ContDiff ℝ ∞ Y := by
  have ht : ContDiff ℝ ∞ ordinaryUnitClock := by
    have hcast : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    exact (contDiff_const.mul hcast).cexp
  exact contDiff_const.add (contDiff_fst.smul
    (e.symm.toContinuousLinearEquiv.contDiff.comp (ht.comp contDiff_snd)))

/-- Actual bivariate native differential expressed in the original
ordinary chart. No derivative of a surrogate polar map occurs. -/
theorem actualExcisionNativePolar_tangent (q : P) (hq : Y q ∈ (c).target) :
    (show P →L[ℝ] E from mfderiv IP IE J q) =
      (ordinaryChartInverseD p (Y q)).comp (fderiv ℝ Y q) := by
  have hInv : ContMDiffAt IE IE ∞ (c).symm (Y q) := by
    apply (contMDiffWithinAt_extChartAt_symm_range p hq).contMDiffAt
    simp only [modelWithCornersSelf_coe,range_id,univ_mem]
  have hY : MDifferentiableAt IP IE Y q :=
    ((actualExcisionOrdinaryPolar_smooth p e).differentiable (by simp) q).mdifferentiableAt
  have hd : (show P →L[ℝ] E from mfderiv IP IE ((c).symm ∘ Y) q) =
    (ordinaryChartInverseD p (Y q)).comp (show P →L[ℝ] E from mfderiv IP IE Y q) :=
    mfderiv_comp q (hInv.mdifferentiableAt (by simp)) hY
  rwa [mfderiv_eq_fderiv] at hd

/-- The two literal axis slots of the native bivariate tangent are
exactly the one-variable velocities already used in Ω and the circle
boundary coefficient. -/
theorem actualExcisionNativePolar_tangent_slots (r t : ℝ) (h : Y (r,t) ∈ (c).target) :
    (show P →L[ℝ] E from mfderiv IP IE J (r,t)) vR =
      (show ℝ →L[ℝ] E from mfderiv IR IE
        (fun s : ℝ => actualExcisionNativePolarPoint p e s t) r) 1 ∧
    (show P →L[ℝ] E from mfderiv IP IE J (r,t)) vT =
      (show ℝ →L[ℝ] E from mfderiv IR IE
        (fun s : ℝ => actualExcisionNativePolarPoint p e r s) t) 1 := by
  have hInv : ContMDiffAt IE IE ∞ (c).symm (Y (r,t)) := by
    apply (contMDiffWithinAt_extChartAt_symm_range p h).contMDiffAt
    simp only [modelWithCornersSelf_coe,range_id,univ_mem]
  have hY : ContMDiffAt IP IE ∞ Y (r,t) :=
    (actualExcisionOrdinaryPolar_smooth p e).contDiffAt.contMDiffAt
  have hD : MDifferentiableAt IP IE J (r,t) :=
    (hInv.comp (r,t) hY).mdifferentiableAt (by simp)
  have hR := hasFDerivAt_prodMk_left (𝕜 := ℝ) r t
  have hT := hasFDerivAt_prodMk_right (𝕜 := ℝ) r t
  have hR' := mfderiv_comp_apply r hD hR.differentiableAt.mdifferentiableAt (1:ℝ)
  have hT' := mfderiv_comp_apply t hD hT.differentiableAt.mdifferentiableAt (1:ℝ)
  rw [mfderiv_eq_fderiv,hR.fderiv] at hR'
  rw [mfderiv_eq_fderiv,hT.fderiv] at hT'
  exact ⟨hR'.symm,hT'.symm⟩

variable [AddAction RadianCircle M]

/-- The same intrinsic −μθ pulled back along the true native polar
map. The continuous linear map is the native tangent of that map. -/
def actualExcisionPolarMomentPrimitive (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (μ : M → ℝ) (q : P) : P →L[ℝ] ℝ :=
  -(μ (J q)) • (actualNativeNormalizedCovector G (J q)).comp
    (show P →L[ℝ] E from mfderiv IP IE J q)

/-- Chart representative of the literal native pulled-back primitive. -/
theorem actualExcisionPolarMomentPrimitive_eq_pullback
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (q : P)
    (hq : Y q ∈ (c).target) :
    let β := fun z : E => -(μ ((c).symm z)) • actualRadianChartNormalizedCovector p G z
    actualExcisionPolarMomentPrimitive p e G μ q = (β (Y q)).comp (fderiv ℝ Y q) := by
  apply ContinuousLinearMap.ext
  intro v
  change -(μ (J q)) * actualNativeNormalizedCovector G (J q)
      ((mfderiv IP IE J q) v) =
    -(μ ((c).symm (Y q))) * actualRadianChartNormalizedCovector p G (Y q) (fderiv ℝ Y q v)
  rw [actualRadianChartNormalizedCovector_is_pullback p hA G _ _ hq]
  have hD := congrArg (fun D : P →L[ℝ] E => D v) (actualExcisionNativePolar_tangent p e q hq)
  change (mfderiv IP IE J q) v = ordinaryChartInverseD p (Y q) (fderiv ℝ Y q v) at hD
  rw [hD]
  rfl

/-- The radial coefficients match on the true full-radian seam; this
is obtained by differentiating equality of the actual radius paths. -/
theorem actualExcisionPolarMomentPrimitive_radial_seam
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (r : ℝ)
    (h0 : Y (r,0) ∈ (c).target) (h1 : Y (r,T) ∈ (c).target) :
    actualExcisionPolarMomentPrimitive p e G μ (r,T) vR =
      actualExcisionPolarMomentPrimitive p e G μ (r,0) vR := by
  have hA : Complex.I * ((2*Real.pi : ℝ) : ℂ) = 2*(Real.pi : ℂ)*Complex.I := by
    push_cast
    ring
  have he : ordinaryUnitClock T = ordinaryUnitClock 0 := by
    change Complex.exp (Complex.I * ((2*Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((0:ℝ) : ℂ))
    rw [hA,Complex.exp_two_pi_mul_I]
    simp
  have hPath : (fun s : ℝ => actualExcisionNativePolarPoint p e s T) =
      (fun s : ℝ => actualExcisionNativePolarPoint p e s 0) := by
    funext s
    simp only [actualExcisionNativePolarPoint,ordinaryFixedPointChartCircle,he]
  have hPt : J (r,T) = J (r,0) := congrFun hPath r
  have hD := congrArg (fun F : ℝ → M => (show ℝ →L[ℝ] E from mfderiv IR IE F r) 1) hPath
  change -(μ (J (r,T))) * actualNativeNormalizedCovector G (J (r,T))
      ((show P →L[ℝ] E from mfderiv IP IE J (r,T)) vR) =
    -(μ (J (r,0))) * actualNativeNormalizedCovector G (J (r,0))
      ((show P →L[ℝ] E from mfderiv IP IE J (r,0)) vR)
  rw [(actualExcisionNativePolar_tangent_slots p e r T h1).1,
    (actualExcisionNativePolar_tangent_slots p e r 0 h0).1,hPt,hD]

/-- The positive angular slot is the negative of the true clockwise
coefficient after reversing the real clock, with no rescaling. -/
theorem actualExcisionPolarMomentPrimitive_angular_clockwise
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (r t : ℝ)
    (h : Y (r,-t) ∈ (c).target) :
    actualExcisionPolarMomentPrimitive p e G μ (r,-t) vT =
      -actualClockwisePrimitiveCoeff p e μ G r t := by
  have hRev := actualClockwiseNativeCircle_velocity p e r t h
  change (show ℝ →L[ℝ] E from mfderiv IR IE (actualClockwiseNativeCircle p e r) t) 1 =
    -((show ℝ →L[ℝ] E from mfderiv IR IE
      (fun a : ℝ => actualExcisionNativePolarPoint p e r a) (-t)) 1) at hRev
  change -(μ (J (r,-t))) * actualNativeNormalizedCovector G (J (r,-t))
      ((show P →L[ℝ] E from mfderiv IP IE J (r,-t)) vT) =
    -(-(μ (J (r,-t)) * actualNativeNormalizedCovector G (J (r,-t))
      ((show ℝ →L[ℝ] E from mfderiv IR IE (actualClockwiseNativeCircle p e r) t) 1)))
  rw [(actualExcisionNativePolar_tangent_slots p e r (-t) h).2,hRev,map_neg]
  ring

/-- The real signed exterior coefficient of the *same* native polar
primitive equals the verified native polar Ω density. This identity
uses the Hamiltonian equation in the actual ordinary chart and the
genuine invariant metric hypothesis. -/
theorem actualExcisionPolarMomentPrimitive_signedDerivative
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (hInv : ActualRadianMetricInvariant G)
    (μ : M → ℝ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (r t : ℝ) (hq : Y (r,t) ∈ (c).target)
    (hMove : actualNativeRadianField (E := E) (J (r,t)) ≠ 0)
    (hPos : ∀ v : E, v ≠ 0 → 0 < G (J (r,t)) v v)
    (hMetric : DifferentiableAt ℝ (ordinaryChartMetric p G) (Y (r,t)))
    (hMu : DifferentiableAt ℝ (fun z => μ ((c).symm z)) (Y (r,t)))
    (hHam : ∀ v : E, fderiv ℝ (fun z => μ ((c).symm z)) (Y (r,t)) v =
      ordinaryChartMetric p Ω (Y (r,t)) (actualRadianChartField p (Y (r,t))) v) :
    let A := actualExcisionPolarMomentPrimitive p e G μ
    fderiv ℝ A (r,t) vR vT - fderiv ℝ A (r,t) vT vR =
      actualExcisionNativePolarCoefficient p e Ω r t := by
  let A := actualExcisionPolarMomentPrimitive p e G μ
  let β := fun z : E => -(μ ((c).symm z)) • actualRadianChartNormalizedCovector p G z
  have hY := actualExcisionOrdinaryPolar_smooth p e
  have hNear : ∀ᶠ q : P in 𝓝 (r,t), Y q ∈ (c).target :=
    hY.continuous.continuousAt.eventually ((isOpen_extChartAt_target p).mem_nhds hq)
  have hLoc : A =ᶠ[𝓝 (r,t)] (fun q => (β (Y q)).comp (fderiv ℝ Y q)) := by
    filter_upwards [hNear] with q hq'
    exact actualExcisionPolarMomentPrimitive_eq_pullback p e hA G μ q hq'
  have hβ : DifferentiableAt ℝ β (Y (r,t)) :=
    actualChartMinusMomentPrimitive_differentiableAt p hA G μ _ hq hMove hPos hMetric hMu
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hCartan := actualChartMinusMomentPrimitive_signedDerivative_of_invariant_metric
    p e hA G hInv μ (Y (r,t)) hq hMove hPos hMetric hMu
    (ordinaryChartMetric p Ω (Y (r,t))) (by intro u v; exact hSkew _ _ _) hHam
  change fderiv ℝ A (r,t) vR vT - fderiv ℝ A (r,t) vT vR = _
  rw [hLoc.fderiv_eq]
  refine (ordinarySignedCovectorDerivative_pullback Y β (r,t) (hY.contDiffAt.of_le h2) hβ vR vT).trans
    ((hCartan _ _).trans ?_)
  rw [ordinaryChartMetric_apply]
  have hD := actualExcisionNativePolar_tangent p e (r,t) hq
  have hR := congrArg (fun D : P →L[ℝ] E => D vR) hD
  have hT := congrArg (fun D : P →L[ℝ] E => D vT) hD
  change (show P →L[ℝ] E from mfderiv IP IE J (r,t)) vR = ordinaryChartInverseD p (Y (r,t)) (fderiv ℝ Y (r,t) vR) at hR
  change (show P →L[ℝ] E from mfderiv IP IE J (r,t)) vT = ordinaryChartInverseD p (Y (r,t)) (fderiv ℝ Y (r,t) vT) at hT
  rw [← hR,← hT]
  change Ω (J (r,t)) ((show P →L[ℝ] E from mfderiv IP IE J (r,t)) vR)
    ((show P →L[ℝ] E from mfderiv IP IE J (r,t)) vT) = _
  rw [(actualExcisionNativePolar_tangent_slots p e r t hq).1,
    (actualExcisionNativePolar_tangent_slots p e r t hq).2]
  rfl

/-- True C¹ regularity of the same primitive on the moving polar
window, from smooth ordinary metric and moment coefficients. This is
the regularity needed for the outer derivative and slice FTC. -/
theorem actualExcisionPolarMomentPrimitive_contDiffAt_one
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (q : P)
    (hq : Y q ∈ (c).target)
    (hMove : actualNativeRadianField (E := E) (J q) ≠ 0)
    (hPos : ∀ v : E, v ≠ 0 → 0 < G (J q) v v)
    (hMetric : ContDiffAt ℝ 1 (ordinaryChartMetric p G) (Y q))
    (hMu : ContDiffAt ℝ 1 (fun z => μ ((c).symm z)) (Y q)) :
    ContDiffAt ℝ 1 (actualExcisionPolarMomentPrimitive p e G μ) q := by
  let β := fun z : E => -(μ ((c).symm z)) • actualRadianChartNormalizedCovector p G z
  let X := actualRadianChartField (E := E) p
  let B := ordinaryChartMetric p G
  have hX : ContDiffAt ℝ 1 X (Y q) :=
    (actualRadianChartField_smoothAt_target p hA (Y q) hq).of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hDen : B (Y q) (X (Y q)) (X (Y q)) ≠ 0 := by
    rw [show B (Y q) (X (Y q)) (X (Y q)) =
      ordinaryChartMetric p G (Y q) (actualRadianChartField p (Y q)) (actualRadianChartField p (Y q)) from rfl,
      ordinaryChartMetric_apply,ordinaryChartInverseD_map_radianField p hA (Y q) hq]
    exact (hPos _ hMove).ne'
  have hθ : ContDiffAt ℝ 1 (actualRadianChartNormalizedCovector p G) (Y q) :=
    (((hMetric.clm_apply hX).clm_apply hX).inv hDen).smul (hMetric.clm_apply hX)
  have hβ : ContDiffAt ℝ 1 β (Y q) := hMu.neg.smul hθ
  have hY := (actualExcisionOrdinaryPolar_smooth p e).contDiffAt (x := q)
  have h1 : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
    have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
    convert h2 using 1
    norm_num
  have hV : ContDiffAt ℝ 1 (fderiv ℝ Y) q := hY.fderiv_right h1
  have hLoc : actualExcisionPolarMomentPrimitive p e G μ =ᶠ[𝓝 q]
      (fun z => (β (Y z)).comp (fderiv ℝ Y z)) := by
    filter_upwards [hY.continuousAt.eventually ((isOpen_extChartAt_target p).mem_nhds hq)] with z hz
    exact actualExcisionPolarMomentPrimitive_eq_pullback p e hA G μ z hz
  exact ((hβ.comp q (hY.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)))).clm_comp hV).congr_of_eventuallyEq hLoc

#print axioms actualExcisionOrdinaryPolar_smooth
#print axioms actualExcisionNativePolar_tangent_slots
#print axioms actualExcisionPolarMomentPrimitive_eq_pullback
#print axioms actualExcisionPolarMomentPrimitive_radial_seam
#print axioms actualExcisionPolarMomentPrimitive_angular_clockwise
#print axioms actualExcisionPolarMomentPrimitive_signedDerivative
#print axioms actualExcisionPolarMomentPrimitive_contDiffAt_one
end CannasHarness.Smooth.HW23ActualPolarMomentPrimitive
