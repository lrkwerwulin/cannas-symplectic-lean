import CannasHarness.Chapter28FiniteOriginalModelGluing

/-! COMPLETE native original-to-interval-reduction GLOBAL equivalence
for the DIMENSION-ONE Delzant branch. Source and target are the actual
original/native models; the global map and its inverse are CONSTRUCTED
through finite corrected cut-gluing. This is NOT general-dimensional
Delzant classification. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalCircleGlobalEquivalence
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalCircleExactlyTwoPoles
open CannasHarness.Chapter28ActualOrderedModelComparisonCover
open CannasHarness.Chapter28FiniteOriginalModelGluing
local notation "MI" => 𝓘(ℝ,ℂ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- RAW ORIGINAL DIMENSION-ONE GLOBAL EQUIVALENCE. The positive original
moment interval, actual native global diffeomorphism, smooth inverse,
full Circle equivariance, FULL native dual-valued moment and original
two-form pullback are ALL derived. No fiber connectedness, local charts,
fixed count, finite cover, phase/cocycle, global gauge/section/comparison,
compatible gluing or inverse/form identity is supplied as extra input.
The target is the exact previously constructed actual C2 level/diagonal
Circle quotient with its actual native projective atlas and actual
reduced symplectic form, not a transported original atlas or form.
-/
theorem exists_original_circle_global_interval_equivalence
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) :
    ∃ (a b : ℝ) (hab : a < b),
      letI : Fact (a < b) := ⟨hab⟩
      letI : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
      letI : IsManifold MI ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab
      Set.range (fun x ↦ μ x generatorModel) = Icc a b ∧
      ∃ F : M ≃ₘ⟮MI,MI⟯ OrbitQuotient a b,
        (∀ (u : Circle) (x : M), F (ψ.action u x) = residualAction u (F x)) ∧
        (∀ x : M, residualDualMoment a b (F x) = μ x) ∧
        Form.pullback F (actualQuotientSymplecticForm hab).form = η.form := by
  obtain ⟨a,b,_pMin,_pMax,hab,_hne,_hMin,_hMax,hBound,hRange,_hpMin,_hpMax,_hFixed⟩ :=
    original_exactly_two_fixed_points ψ η μ hm hη hEff
  refine ⟨a,b,hab,?_⟩
  letI : Fact (a < b) := ⟨hab⟩
  letI : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
  letI : IsManifold MI ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab
  obtain ⟨C⟩ := exists_actual_ordered_model_comparison_cover_of_image ψ η μ hm hη hEff hBound hRange
  exact ⟨hRange,exists_global_equivalence_from_ordered_cover ψ η μ hm hη hEff hRange C⟩

end CannasHarness.Chapter28OriginalCircleGlobalEquivalence
