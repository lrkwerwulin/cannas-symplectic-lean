import CannasHarness.Chapter25ActualHopfNativeBasicDescent
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeBasicDescent.Raw
open Bundle
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem literal_original_two_connections (A B : (z : HopfS3) → TangentSpace IT z →L[ℝ] ℝ)
    (hA : ∀ z, A z (actualHopfVerticalGenerator z) = 1)
    (hB : ∀ z, B z (actualHopfVerticalGenerator z) = 1)
    (hIA : ∀ (g : RadianGroup) (z : HopfS3) (v : TangentSpace IT z),
      A (rotate g z) (mfderiv IT IT (rotate g) z v) = A z v)
    (hIB : ∀ (g : RadianGroup) (z : HopfS3) (v : TangentSpace IT z),
      B (rotate g z) (mfderiv IT IT (rotate g) z v) = B z v)
    (hSA : ContMDiff (ModelWithCorners.tangent IT) IR ∞
      (fun p : TangentBundle IT HopfS3 => A p.1 p.2))
    (hSB : ContMDiff (ModelWithCorners.tangent IT) IR ∞
      (fun p : TangentBundle IT HopfS3 => B p.1 p.2)) :
    ∃! η : (b : HopfS2) → TangentSpace IB b →L[ℝ] ℝ,
      ContMDiff (ModelWithCorners.tangent IB) IR ∞
        (fun p : TangentBundle IB HopfS2 => η p.1 p.2) ∧
      ∀ (z : HopfS3) (v : TangentSpace IT z),
        η (actualHopfRound z) (mfderiv IT IB actualHopfRound z v) = A z v - B z v := by
  have h := actualHopfSmoothConnection_difference_existsUnique A B hA hB hIA hIB hSA hSB
  refine (existsUnique_congr ?_).mp h
  intro η
  constructor
  · rintro ⟨hs,he⟩
    exact ⟨hs,fun z v => DFunLike.congr_fun (congrFun he z) v⟩
  · rintro ⟨hs,he⟩
    refine ⟨hs,?_⟩
    funext z
    exact ContinuousLinearMap.ext (he z)

#print axioms literal_original_two_connections
end CannasHarness.Chapter25ActualHopfNativeBasicDescent.Raw
