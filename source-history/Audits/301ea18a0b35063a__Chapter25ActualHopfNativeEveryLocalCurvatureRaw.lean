import CannasHarness.Chapter25ActualHopfNativeEveryLocalCurvature
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeEveryLocalCurvature.Raw
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeGaugeOnAnyConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR

theorem literal_actual_section_exterior
    (A : (z : HopfS3) → TangentSpace IT z →L[ℝ] ℝ)
    (hA : HopfActualNativeSmoothConnection A)
    (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) :
    let Z : ℂ × ℝ → HopfS3 := fun q => ((actualHopfCapClockChart i a).symm q).val
    let S : ℂ → HopfS3 := fun w => actualCapSection i (actualCapStereoInverse i w)
    let H := fun q s => A (Z q) (mfderiv IBR IT Z q s)
    let K := fun w v => A (S w) (mfderiv IB IT S w v)
    fderiv ℝ (fun q => H q v) p u - fderiv ℝ (fun q => H q u) p v =
      fderiv ℝ (fun w => K w v.1) p.1 u.1 - fderiv ℝ (fun w => K w u.1) p.1 v.1 :=
  actualHopfAnyClockExterior_eq_section_exterior A hA i a p u v

#print axioms literal_actual_section_exterior
end CannasHarness.Chapter25ActualHopfNativeEveryLocalCurvature.Raw
