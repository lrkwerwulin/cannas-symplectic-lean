import CannasHarness.Chapter25ActualHopfNativeAffineCurvature
set_option autoImplicit false
set_option warningAsError true

namespace CannasHarness.Chapter25ActualHopfNativeAffineCurvatureRaw
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeBaseCurvature
open CannasHarness.Chapter25ActualHopfNativeAffineCurvature
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR

theorem rawActualHopfFGExteriorIsOriginalPlusWedge (f g : HopfS2 → ℝ)
    (hf : ContMDiff IB IR ∞ f) (hg : ContMDiff IB IR ∞ g)
    (t : ℝ) (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) :
    let Z : ℂ × ℝ → HopfS3 := fun q => ((actualHopfCapClockChart i a).symm q).val
    let b := actualHopfRound (Z p)
    let U : ℂ := mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p u)
    let V : ℂ := mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p v)
    fderiv ℝ (fun q => actualHopfFGClockCoeff f g t i a q v) p u -
      fderiv ℝ (fun q => actualHopfFGClockCoeff f g t i a q u) p v =
    actualHopfBaseCurvature b U V + t *
      (actualHopfRealBaseDifferential f b U * actualHopfRealBaseDifferential g b V -
        actualHopfRealBaseDifferential g b U * actualHopfRealBaseDifferential f b V) := by
  exact (actualHopfFGClockExterior_eq_base_curvature f g hf hg t i a p u v).trans
    (actualHopfFGAffineBaseCurvature_apply f g t _ _ _)

theorem rawActualHopfShiftPreservesBasicCurvature (f g : HopfS2 → ℝ) (t : ℝ)
    (k : RadianGroup) (z : HopfS3) (u v : TangentSpace IT z) :
    actualHopfFGAffinePulledCurvature f g t (rotate k z)
      (mfderiv IT IT (rotate k) z u) (mfderiv IT IT (rotate k) z v) =
      actualHopfFGAffinePulledCurvature f g t z u v :=
  actualHopfFGAffinePulledCurvature_invariant f g t k z u v

#print axioms rawActualHopfFGExteriorIsOriginalPlusWedge
#print axioms rawActualHopfShiftPreservesBasicCurvature
end CannasHarness.Chapter25ActualHopfNativeAffineCurvatureRaw
