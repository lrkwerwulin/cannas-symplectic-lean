import CannasHarness.Chapter25ActualHopfNativeTotalCurvature

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeTotalCurvatureRaw
open Set
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeTotalCurvature
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR

theorem rawActualHopfExteriorWindow (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) :
    fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q v) p u -
      fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q u) p v =
    actualHopfTotalCapForm i ((actualHopfCapClockChart i a).symm p).val
      (mfderiv IBR IT (fun q => ((actualHopfCapClockChart i a).symm q).val) p u)
      (mfderiv IBR IT (fun q => ((actualHopfCapClockChart i a).symm q).val) p v) :=
  actualHopfClockExterior_eq_pullback i a p u v

theorem rawActualHopfCapExteriorBasic (i : Fin 2) (z : HopfS3)
    (hz : actualHopfRound z ∈ cap i) (u v : TangentSpace IT z) :
    (u ∈ (mfderiv IT IB actualHopfRound z).ker →
      actualHopfTotalCapForm i z u v = 0 ∧ actualHopfTotalCapForm i z v u = 0) ∧
    (∀ g : RadianGroup,
      actualHopfTotalCapForm i (rotate g z) (mfderiv IT IT (rotate g) z u)
        (mfderiv IT IT (rotate g) z v) = actualHopfTotalCapForm i z u v) :=
  ⟨actualHopfTotalCapForm_on_vertical i z hz u v,
    fun g => actualHopfTotalCapForm_phase_invariant i g z hz u v⟩

#print axioms rawActualHopfExteriorWindow
#print axioms rawActualHopfCapExteriorBasic
end CannasHarness.Chapter25ActualHopfNativeTotalCurvatureRaw
