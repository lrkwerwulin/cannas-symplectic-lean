import CannasHarness.Chapter28ActualOrderedModelComparisonCover

/-! RAW ORIGINAL construction of a positive interval and a finite
ORDERED cover of the entire original surface by ACTUAL equivariant
moment-preserving local symplectic comparisons with its actual interval
reduction. No true interval or local-cover data is supplied as an input.
This does not claim that all local maps have already been globally glued. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalOrderedModelComparisonCover
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalCircleExactlyTwoPoles
open CannasHarness.Chapter28ActualOrderedModelComparisonCover
local notation "MI" => 𝓘(ℝ,ℂ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- From only raw native original Hamiltonian surface hypotheses,
CONSTRUCT a positive true moment interval and genuine finite ordered
original-to-model local symplectic comparison maps covering all of M.
The actual original two-form, full moment, circle action and atlas remain
unchanged. This is a verified COVER theorem, not yet a glued global map. -/
theorem exists_original_ordered_model_comparison_cover
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) :
    ∃ (a b : ℝ) (h : a < b),
      letI : Fact (a < b) := ⟨h⟩
      Set.range (fun x ↦ μ x generatorModel) = Icc a b ∧
      Nonempty (ActualOrderedModelComparisonCover (a := a) (b := b) ψ η μ) := by
  obtain ⟨a,b,_pMin,_pMax,hab,_hne,_hMin,_hMax,hBound,hRange,_hpMin,_hpMax,_hFixed⟩ :=
    original_exactly_two_fixed_points ψ η μ hm hη hEff
  refine ⟨a,b,hab,?_⟩
  letI : Fact (a < b) := ⟨hab⟩
  exact ⟨hRange,exists_actual_ordered_model_comparison_cover_of_image ψ η μ hm hη hEff hBound hRange⟩

end CannasHarness.Chapter28OriginalOrderedModelComparisonCover
