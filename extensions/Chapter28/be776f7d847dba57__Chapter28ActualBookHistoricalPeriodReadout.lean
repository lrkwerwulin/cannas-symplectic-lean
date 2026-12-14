import CannasHarness.Chapter28ActualBookCoordinateFaceTransport
import CannasHarness.Chapter28ActualStockStabilizerNativeKernel
import CannasHarness.Chapter28ActualFiniteBookRangeTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualBookHistoricalPeriodReadout
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookCoordinateFaceTransport
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualNativeBookPhysicalImageCalibration
open CannasHarness.Chapter28ActualFiniteBookRangeTransport

variable {n : ℕ} {M : Type}
local notation "K" => Fin n
local notation "R" => RealEdgeVector n
local notation "W" => (R →L[ℝ] ℝ)
local notation "G" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "V" => (D →L[ℝ] ℝ)
local notation "C" => actualBookMomentCoordinates n
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace K

/-- Actual physical covector evaluation is the literal unscaled
dot evaluation of its vector coordinates, on every real period
coordinate, not just integral periods. -/
theorem actualBookCoordinates_literal_real_dot (q : W) (v : R) :
    q v = ∑ i : K, C q i * v i := by
  calc
    q v = q (∑ i : K, v i • Pi.basisFun ℝ K i) := by
      apply congrArg q
      simpa only [Pi.basisFun_repr] using ((Pi.basisFun ℝ K).sum_repr v).symm
    _ = ∑ i : K, C q i * v i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,actualBookMomentCoordinates_eval,mul_comm]

/-- Actual vector-coordinate readout of the original native moment. -/
def actualOriginalBookMomentVectorReadout (μ : M → V) : M → R :=
  C ∘ actualOriginalActiveFaceMoment μ

/-- The period-one line with the checked Chapter 29 standard-frame
coordinate formula has exactly the current native velocity, in
the identical inherited stock circle atlas. The factor 2π is not
removed from this line or inserted into the unsigned dot readout. -/
theorem actualHistoricalStockGenerator_eq_nativePeriodJet
    (γ : R → ℝ → G)
    (hγ : ∀ (v : R) (t : ℝ) (i : K), γ v t i = Circle.exp (2 * Real.pi * t * v i))
    (v : R) :
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (γ v) 0 : ℝ →L[ℝ] D) (1 : ℝ) =
      actualStockPeriodExponentialJet v := by
  have hEq : γ v = actualOriginalStockCircleLine v := by
    funext t i
    rw [hγ v t i]
    change Circle.exp (2 * Real.pi * t * v i) = Circle.exp (2 * Real.pi * (t * v i))
    rw [mul_assoc]
  have hD : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (actualOriginalStockCircleLine v) 0 : ℝ →L[ℝ] D) =
      ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet v) :=
    (actualOriginalStockCircleLine_hasJet v).mfderiv
  rw [hEq]
  exact (congrArg (fun A : ℝ →L[ℝ] D ↦ A (1 : ℝ)) hD).trans
    (by rw [ContinuousLinearMap.toSpanSingleton_apply,one_smul])

/-- An actual moment with the literal old dot pairing along these
very stock period lines has exactly the old real-coordinate
readout, not a scaled or translated image. No old realization
object or hypothesized Lie basis is imported. -/
theorem actualOriginalHistoricalMomentPairing_identifies_vectorReadout
    (γ : R → ℝ → G)
    (hγ : ∀ (v : R) (t : ℝ) (i : K), γ v t i = Circle.exp (2 * Real.pi * t * v i))
    (μ : M → V) (m : M → R)
    (hPair : ∀ (x : M) (v : R),
      μ x ((mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (γ v) 0 : ℝ →L[ℝ] D) (1 : ℝ)) = ∑ i : K, m x i * v i) :
    m = actualOriginalBookMomentVectorReadout μ := by
  funext x i
  symm
  change C (actualOriginalActiveFaceMoment μ x) i = m x i
  rw [actualBookMomentCoordinates_eval]
  let u := Pi.basisFun ℝ K i
  change μ x (actualStockPeriodExponentialJet u) = m x i
  rw [← actualHistoricalStockGenerator_eq_nativePeriodJet γ hγ u,hPair]
  classical
  rw [Finset.sum_eq_single i]
  · simp [u,Pi.basisFun_apply]
  · intro j _ hj
    simp [u,Pi.basisFun_apply,hj]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Equality of the realized real-vector carrier is equivalent to
equality of the exact original book covector carrier. This uses the
same finite-V image, not a second H input. -/
theorem actualOriginalBookVectorRange_eq_hull_iff (μ : M → V) (X : Set W) :
    range (actualOriginalBookMomentVectorReadout μ) = convexHull ℝ (C '' X) ↔
      range (actualOriginalActiveFaceMoment μ) = convexHull ℝ X := by
  rw [actualOriginalBookMomentVectorReadout,range_comp,← actualBookCoordinates_image_finiteCarrier]
  exact (Set.image_injective.mpr (C).injective).eq_iff

/-- Reading moment values as real vectors does not change any
actual fiber in the original source. This includes the fiber at
any genuinely attained native level. -/
theorem actualOriginalBookVectorReadout_fiber_eq (μ : M → V) (η : V) :
    (actualOriginalBookMomentVectorReadout μ) ⁻¹' {C (actualNativeToBookFaceMomentEquiv K η)} =
      μ ⁻¹' {η} := by
  ext x
  change C (actualOriginalActiveFaceMoment μ x) = C (actualNativeToBookFaceMomentEquiv K η) ↔ μ x = η
  rw [actualFiniteBookReadout_eq_nativePeriodEquiv]
  exact ((C).injective.comp (actualNativeToBookFaceMomentEquiv K).injective).eq_iff

/-- The exact native attained connected-fiber type of the archived
Chapter 27 theorem supplies the preconnectedness required by
the new comparison, and the identical real-vector fiber also has
that property. This is a type-level compatibility implication,
not a call to that historical connected-fiber theorem. -/
theorem actualOriginalNativeAttainedConnectedFibers_supply_comparison [TopologicalSpace M]
    (μ : M → V)
    (h27 : ∀ η ∈ range μ, IsConnected (μ ⁻¹' ({η} : Set V))) :
    (∀ η ∈ range μ, IsPreconnected (μ ⁻¹' ({η} : Set V))) ∧
    (∀ y ∈ range (actualOriginalBookMomentVectorReadout μ),
      IsPreconnected ((actualOriginalBookMomentVectorReadout μ) ⁻¹' ({y} : Set R))) := by
  refine ⟨fun η hη ↦ (h27 η hη).2,?_⟩
  rintro y ⟨x,rfl⟩
  have hEq := actualOriginalBookVectorReadout_fiber_eq μ (μ x)
  rw [← actualFiniteBookReadout_eq_nativePeriodEquiv μ x] at hEq
  change IsPreconnected ((actualOriginalBookMomentVectorReadout μ) ⁻¹' {C (actualOriginalActiveFaceMoment μ x)})
  rw [hEq]
  exact (h27 _ (mem_range_self x)).2

#print axioms actualBookCoordinates_literal_real_dot
#print axioms actualHistoricalStockGenerator_eq_nativePeriodJet
#print axioms actualOriginalHistoricalMomentPairing_identifies_vectorReadout
#print axioms actualOriginalBookVectorRange_eq_hull_iff
#print axioms actualOriginalBookVectorReadout_fiber_eq
#print axioms actualOriginalNativeAttainedConnectedFibers_supply_comparison
end CannasHarness.Chapter28ActualBookHistoricalPeriodReadout
