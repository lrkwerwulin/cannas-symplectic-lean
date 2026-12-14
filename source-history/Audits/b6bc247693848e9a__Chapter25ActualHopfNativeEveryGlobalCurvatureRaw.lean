import CannasHarness.Chapter25ActualHopfNativeEveryGlobalCurvature
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeEveryGlobalCurvature.Raw
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeGaugeOnAnyConnection
open CannasHarness.Chapter25ActualHopfNativeEveryLocalCurvature
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR

theorem literal_gluing_actual_base (A : (z : HopfS3) → TangentSpace IT z →L[ℝ] ℝ)
    (hA : HopfActualNativeSmoothConnection A) :
    ∃! B : (b : HopfS2) → TangentSpace IB b →L[ℝ] TangentSpace IB b →L[ℝ] ℝ,
      ∀ (i : Fin 2) (b : HopfS2) (hb : b ∈ cap i) (u v : TangentSpace IB b),
        B b u v = actualHopfAnyLocalBaseCurvature A i ⟨b,hb⟩ u v :=
  actualHopfAnyGlobalBaseCurvature_unique A hA

theorem literal_global_base_pullback (A : (z : HopfS3) → TangentSpace IT z →L[ℝ] ℝ)
    (hA : HopfActualNativeSmoothConnection A) (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) :
    let Z : ℂ × ℝ → HopfS3 := fun q => ((actualHopfCapClockChart i a).symm q).val
    let H := fun q s => A (Z q) (mfderiv IBR IT Z q s)
    fderiv ℝ (fun q => H q v) p u - fderiv ℝ (fun q => H q u) p v =
      actualHopfAnyGlobalBaseCurvature A (actualHopfRound (Z p))
        (mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p u))
        (mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p v)) :=
  actualHopfAnyClockExterior_eq_global_base_pullback A hA i a p u v

#print axioms literal_gluing_actual_base
#print axioms literal_global_base_pullback
end CannasHarness.Chapter25ActualHopfNativeEveryGlobalCurvature.Raw
