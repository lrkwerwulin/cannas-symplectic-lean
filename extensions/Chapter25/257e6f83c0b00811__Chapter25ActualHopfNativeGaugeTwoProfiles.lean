import CannasHarness.Chapter25ActualHopfNativeGaugeInfinitesimal
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! A finite-dimensional consequence of the original §25.5 pointwise
circle gauge group, on the exact original round Hopf bundle.
Two selected real base profiles give commuting genuine diffeomorphisms
and their actual vertical manifold Lie bracket vanishes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 390000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeGaugeTwoProfiles
open Set Function
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeSmoothHorizontal
open CannasHarness.Chapter25ActualHopfNativeGaugeClassification
open CannasHarness.Chapter25ActualHopfNativeGaugeInfinitesimal
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
  actualHopfRadianGroupChartedSpace actualHopfRadianGroup_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ITB" => ModelWithCorners.tangent IT
local notation "TB" => TangentBundle IT HopfS3

/-- Commutation of the two genuine, possibly nonconstant, real-profile
Hopf gauge diffeomorphisms at arbitrary chosen times. -/
theorem actualHopfGaugeAtTime_commute (X Y : HopfS2 → ℝ)
    (hX : ContMDiff IB IR ∞ X) (hY : ContMDiff IB IR ∞ Y) (s t : ℝ) :
    Function.Commute
      (actualHopfGaugeAtTime X hX s : HopfS3 → HopfS3)
      (actualHopfGaugeAtTime Y hY t : HopfS3 → HopfS3) := by
  let f := actualHopfGaugeExp X s
  let g := actualHopfGaugeExp Y t
  have hfg : (fun b : HopfS2 => f b * g b) = (fun b : HopfS2 => g b * f b) :=
    funext (fun b => mul_comm (f b) (g b))
  have h := (actualHopfGaugeAct_mul f g).symm.trans
    ((congrArg actualHopfGaugeAct hfg).trans (actualHopfGaugeAct_mul g f))
  intro z
  exact congrFun h z

/-- The actual vertical section associated with a real base profile. -/
def actualHopfGaugeProfileField (X : HopfS2 → ℝ) : (z : HopfS3) → TangentSpace IT z :=
  (X ∘ actualHopfRound) • actualHopfVerticalGenerator

theorem actualHopfGaugeProfileField_differentiableAt (X : HopfS2 → ℝ)
    (hX : ContMDiff IB IR ∞ X) (z : HopfS3) :
    MDifferentiableAt IT ITB
      (fun p : HopfS3 => (⟨p,actualHopfGaugeProfileField X p⟩ : TB)) z := by
  have hA : MDifferentiableAt IT IR (X ∘ actualHopfRound) z :=
    (hX.comp actualHopfRound_contMDiff).mdifferentiableAt (by simp)
  have hV : MDifferentiableAt IT ITB
      (fun p : HopfS3 => (⟨p,actualHopfVerticalGenerator p⟩ : TB)) z :=
    actualHopfVerticalSection_contMDiff.mdifferentiableAt (by simp)
  exact hA.smul_section hV

/-- Every pulled profile differentiates to zero in the actual vertical
direction, using the native derivative of the very same π. -/
theorem actualHopfGaugePullbackProfile_vertical_derivative (X : HopfS2 → ℝ)
    (hX : ContMDiff IB IR ∞ X) (z : HopfS3) :
    mvfderiv IT (X ∘ actualHopfRound) z (actualHopfVerticalGenerator z) = 0 := by
  have hP : MDifferentiableAt IT IB actualHopfRound z :=
    actualHopfRound_contMDiff.mdifferentiableAt (by simp)
  have hF : MDifferentiableAt IB IR X (actualHopfRound z) :=
    hX.mdifferentiableAt (by simp)
  have hd := mfderiv_comp_apply (f := actualHopfRound) (g := X) z hF hP
    (actualHopfVerticalGenerator z)
  let L : ℂ →L[ℝ] ℝ := mfderiv IB IR X (actualHopfRound z)
  have hv : mfderiv IT IR (X ∘ actualHopfRound) z (actualHopfVerticalGenerator z) = 0 :=
    hd.trans ((congrArg L (actualHopfVerticalGenerator_in_kernel z)).trans L.map_zero)
  rw [mvfderiv,ContinuousLinearMap.comp_apply,hv,map_zero]

/-- The literal Mathlib manifold Lie bracket on the original S³.
Both Leibniz derivative terms vanish since the coefficients descend
to the true base and V is tangent to the real Hopf fibres. -/
theorem actualHopfGaugeProfileField_bracket_zero (X Y : HopfS2 → ℝ)
    (hX : ContMDiff IB IR ∞ X) (hY : ContMDiff IB IR ∞ Y) (z : HopfS3) :
    VectorField.mlieBracket IT (actualHopfGaugeProfileField X)
      (actualHopfGaugeProfileField Y) z = 0 := by
  let V := actualHopfVerticalGenerator
  let a : HopfS3 → ℝ := X ∘ actualHopfRound
  let b : HopfS3 → ℝ := Y ∘ actualHopfRound
  have ha : MDifferentiableAt IT IR a z :=
    (hX.comp actualHopfRound_contMDiff).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt IT IR b z :=
    (hY.comp actualHopfRound_contMDiff).mdifferentiableAt (by simp)
  have hV : MDifferentiableAt IT ITB (fun p : HopfS3 => (⟨p,V p⟩ : TB)) z :=
    actualHopfVerticalSection_contMDiff.mdifferentiableAt (by simp)
  have ha0 : mvfderiv IT a z (V z) = 0 :=
    actualHopfGaugePullbackProfile_vertical_derivative X hX z
  have hb0 : mvfderiv IT b z (V z) = 0 :=
    actualHopfGaugePullbackProfile_vertical_derivative Y hY z
  have hb0a : mvfderiv IT b z ((a • V) z) = 0 := by
    change mvfderiv IT b z (a z • V z) = 0
    rw [map_smul,hb0,smul_zero]
  have hSelf : VectorField.mlieBracket IT V V z = 0 :=
    congrFun (VectorField.mlieBracket_self (I := IT) (V := V)) z
  have hL := VectorField.mlieBracket_smul_left (V := V) (W := V) ha hV
  have hR := VectorField.mlieBracket_smul_right (V := a • V) (W := V) hb hV
  have hL0 : VectorField.mlieBracket IT (a • V) V z = 0 := by
    rw [hL,ha0,hSelf,neg_zero,zero_smul,smul_zero,add_zero]
  change VectorField.mlieBracket IT (a • V) (b • V) z = 0
  rw [hR,hb0a,hL0,zero_smul,smul_zero,add_zero]

#print axioms actualHopfGaugeAtTime_commute
#print axioms actualHopfGaugeProfileField_differentiableAt
#print axioms actualHopfGaugePullbackProfile_vertical_derivative
#print axioms actualHopfGaugeProfileField_bracket_zero

end CannasHarness.Chapter25ActualHopfNativeGaugeTwoProfiles
