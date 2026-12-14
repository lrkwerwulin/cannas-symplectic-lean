import CannasHarness.Chapter25ActualHopfNativeGaugeOnAnyConnection
import CannasHarness.Chapter25ActualHopfNativeGaugeCurvature

/-! Original §25.5 exercise (b) for arbitrary genuine smooth
connections on the round Hopf bundle, in the same genuine total
stereographic/radian clocks. Subtracting reference α before and
after gauge gives the same field, so the verified reference
exterior identity transfers by actual derivative linearity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeEveryGaugeCurvature
open Bundle Set Function
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeRadianLieGroup
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeSmoothHorizontal
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeTotalCurvature
open CannasHarness.Chapter25ActualHopfNativeGaugeClassification
open CannasHarness.Chapter25ActualHopfNativeGaugeOnAnyConnection
open CannasHarness.Chapter25ActualHopfNativeGaugeCurvature
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
  actualHopfRadianGroupChartedSpace actualHopfRadianGroup_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR
local notation "IP" => 𝓘(ℝ,ℂ × ℝ)
local notation "ITB" => ModelWithCorners.tangent IT
local notation "IPB" => ModelWithCorners.tangent IP
local notation "TB" => TangentBundle IT HopfS3
local notation "PB" => TangentBundle IP (ℂ × ℝ)

/-- Evaluate A on the pushforward of a constant vector in the exact
inverse of the original total-space clock chart. -/
def actualHopfAnyClockCoeff (A : ActualHopfConnectionCovector)
    (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) : ℝ :=
  A (actualHopfGaugeClockPoint i a p)
    (mfderiv IBR IT (actualHopfGaugeClockPoint i a) p s)

private def clockVectorSelf (Z : ℂ × ℝ → HopfS3) (p s : ℂ × ℝ) : X3 :=
  letI : ChartedSpace (ℂ × ℝ) (ℂ × ℝ) := chartedSpaceSelf (ℂ × ℝ)
  mfderiv IP IT Z p s

private theorem clock_self_derivative (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) :
    (mfderiv IBR IT (actualHopfGaugeClockPoint i a) p s : X3) =
      clockVectorSelf (actualHopfGaugeClockPoint i a) p s := by
  unfold clockVectorSelf
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
  rfl

/-- Smoothness here concerns the actual coefficients of A, obtained
from its native smooth tangent evaluation, not prescribed numbered
one-form coordinates. -/
theorem actualHopfAnyClockCoeff_contDiff (A : ActualHopfConnectionCovector)
    (hA : ContMDiff ITB IR ∞ (fun q : TB => A q.1 q.2))
    (i : Fin 2) (a : ℝ) (s : ℂ × ℝ) :
    ContDiff ℝ ∞ (fun p : ℂ × ℝ => actualHopfAnyClockCoeff A i a p s) := by
  letI : ChartedSpace (ℂ × ℝ) (ℂ × ℝ) := chartedSpaceSelf (ℂ × ℝ)
  let Z := actualHopfGaugeClockPoint i a
  have hZ : ContMDiff IP IT ∞ Z := by
    have h0 := (contMDiff_subtype_val (U := hopfCapTotalOpen i)).comp
      (actualHopfCapClockChart_inverse_contMDiff i a)
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at h0
    exact h0
  let V : (p : ℂ × ℝ) → TangentSpace IP p := fun _ => s
  have hV : ContMDiff IP IPB ∞ (fun p : ℂ × ℝ => (⟨p,V p⟩ : PB)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hD : ContMDiff IPB ITB ∞ (tangentMap IP IT Z) :=
    hZ.contMDiff_tangentMap (by simp)
  have hE : ContDiff ℝ ∞ (fun p : ℂ × ℝ =>
      A (Z p) (mfderiv IP IT Z p s)) :=
    (hA.comp (hD.comp hV)).contDiff
  have he : (fun p : ℂ × ℝ => actualHopfAnyClockCoeff A i a p s) =
      fun p : ℂ × ℝ => A (Z p) (mfderiv IP IT Z p s) := by
    funext p
    exact congrArg (fun w : X3 => A (Z p) w) (clock_self_derivative i a p s)
  rw [he]
  exact hE

/-- True exterior on constant coordinate vectors, with no global
angle and no bundled de Rham API substituted for this exterior. -/
def actualHopfAnyClockExterior (A : ActualHopfConnectionCovector)
    (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) : ℝ :=
  fderiv ℝ (fun q => actualHopfAnyClockCoeff A i a q v) p u -
    fderiv ℝ (fun q => actualHopfAnyClockCoeff A i a q u) p v

private theorem reference_is_smooth_connection :
    HopfActualNativeSmoothConnection actualHopfConnection :=
  ⟨actualHopfConnectionEvaluation_contMDiff,actualHopfConnection_generator_one,
    actualHopfConnection_fixed_phase_invariant⟩

theorem actualHopfAnyGaugeClockExterior_invariant (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A)
    (f : HopfS2 → RadianGroup) (hf : ContMDiff IB IR ∞ f)
    (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) :
    actualHopfAnyClockExterior
        (actualHopfNativePullback (actualHopfGaugeDiffeomorph f hf).symm A) i a p u v =
      actualHopfAnyClockExterior A i a p u v := by
  let F : HopfS3 → HopfS3 := (actualHopfGaugeDiffeomorph f hf).symm
  let G := actualHopfNativePullback F actualHopfConnection
  let B := actualHopfNativePullback F A
  let S := actualHopfAnyClockCoeff A i a
  let R := actualHopfAnyClockCoeff actualHopfConnection i a
  let T := actualHopfAnyClockCoeff G i a
  let U := actualHopfAnyClockCoeff B i a
  have hSC (s : ℂ × ℝ) : ContDiff ℝ ∞ (fun q => S q s) :=
    actualHopfAnyClockCoeff_contDiff A hA.1 i a s
  have hRC (s : ℂ × ℝ) : ContDiff ℝ ∞ (fun q => R q s) :=
    actualHopfAnyClockCoeff_contDiff actualHopfConnection reference_is_smooth_connection.1 i a s
  have hGC : HopfActualNativeSmoothConnection G :=
    actualHopfAnyConnectionGauge_preserves actualHopfConnection reference_is_smooth_connection f hf
  have hTC (s : ℂ × ℝ) : ContDiff ℝ ∞ (fun q => T q s) :=
    actualHopfAnyClockCoeff_contDiff G hGC.1 i a s
  have hDifference (s : ℂ × ℝ) : (fun q => U q s) =
      fun q => S q s - R q s + T q s := by
    funext q
    let z := actualHopfGaugeClockPoint i a q
    let w : TangentSpace IT z := mfderiv IBR IT (actualHopfGaugeClockPoint i a) q s
    have h₁ : B z w = A z w - actualHopfAngularCorrection f z w :=
      DFunLike.congr_fun (actualHopfAnyConnectionGauge_inverse_formula A hA.2.1 hA.2.2 f hf z) w
    have h₂ : G z w = actualHopfConnection z w - actualHopfAngularCorrection f z w :=
      DFunLike.congr_fun (actualHopfAnyConnectionGauge_inverse_formula actualHopfConnection
        actualHopfConnection_generator_one actualHopfConnection_fixed_phase_invariant f hf z) w
    change B z w = A z w - actualHopfConnection z w + G z w
    linarith only [h₁,h₂]
  have hD (s t : ℂ × ℝ) :
      fderiv ℝ (fun q => U q s) p t =
        fderiv ℝ (fun q => S q s) p t - fderiv ℝ (fun q => R q s) p t +
          fderiv ℝ (fun q => T q s) p t := by
    have hs := (hSC s).differentiable (by simp) p
    have hr := (hRC s).differentiable (by simp) p
    have ht := (hTC s).differentiable (by simp) p
    have hSub : DifferentiableAt ℝ (fun q => S q s - R q s) p :=
      (hs.hasFDerivAt.sub hr.hasFDerivAt).differentiableAt
    rw [hDifference s,fderiv_fun_add hSub ht,fderiv_fun_sub hs hr]
    rfl
  have hTransfer := actualHopfGaugeClockExterior_eq_original f hf i a p u v
  change fderiv ℝ (fun q => T q v) p u - fderiv ℝ (fun q => T q u) p v =
    fderiv ℝ (fun q => R q v) p u - fderiv ℝ (fun q => R q u) p v at hTransfer
  change fderiv ℝ (fun q => U q v) p u - fderiv ℝ (fun q => U q u) p v =
    fderiv ℝ (fun q => S q v) p u - fderiv ℝ (fun q => S q u) p v
  rw [hD v u,hD u v]
  linarith only [hTransfer]

#print axioms actualHopfAnyClockCoeff_contDiff
#print axioms actualHopfAnyGaugeClockExterior_invariant
end CannasHarness.Chapter25ActualHopfNativeEveryGaugeCurvature
