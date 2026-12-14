import CannasHarness.Chapter30ActualFreeNativePrincipalLevel

/-! The literal original regular level is a closed smooth embedding
in the precise native book interface. Its actual tangent image
is the kernel of the original moment derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualSliceLevelAtlas
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "IL" => 𝓘(ℝ,EL)
local notation "IS" => 𝓘(ℝ,ES)
local notation "Iμ" => 𝓘(ℝ,TD)
local instance actualOriginalClosedLevelCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "L" => ActualNativeFixedLevel μ c

include hμ in
theorem actual_original_regular_level_isClosed :
    IsClosed {x : M | μ x=c} := isClosed_eq hμ.smooth.continuous continuous_const

omit [Fintype I] [TopologicalSpace M] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] in
theorem actual_original_literal_level_range :
    range (Subtype.val : L→M)=μ⁻¹' {c} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact z.property
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩

variable (hR : ∀ x : ActualNativeFixedLevel μ c,
  Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val :
    RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))

theorem actual_original_regular_level_inclusion_jet_kernel (z : L) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    let j : EL→L[ℝ]ES := mfderiv IL IS (Subtype.val : L→M) z
    Injective j ∧ j.toLinearMap.range=(mfderiv IS Iμ μ z.val : ES→L[ℝ]TD).toLinearMap.ker :=
  actual_native_fixed_level_inclusion_jet_range μ hμ.smooth c hR
    (actual_native_fixed_level_standard_finrank μ c hR) z

/-- Proper injective immersion in the original native book API;
properness of the inclusion follows from the actual closed fibre,
not compactness of the ambient or properness of the moment map. -/
theorem actual_original_regular_level_closed_smooth_embedding :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actual_original_regular_level_isManifold hμ c hR
    IsClosedSmoothEmbedding (E:=ES) (F:=EL) (Subtype.val : L→M) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  have hp : IsProperMap (Subtype.val : L→M) :=
    (actual_original_regular_level_isClosed hμ c).isClosedEmbedding_subtypeVal.isProperMap
  exact ⟨⟨actual_original_regular_level_inclusion_smooth hμ c hR,
    fun z=>(actual_original_regular_level_inclusion_jet_kernel hμ c hR z).1⟩,
    Subtype.val_injective,fun K hK=>hp.isCompact_preimage hK⟩

def actualOriginalRegularLevelClosedSubmanifold :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actual_original_regular_level_isManifold hμ c hR
    ClosedSubmanifold EL L ES M := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  exact ⟨Subtype.val,actual_original_regular_level_closed_smooth_embedding hμ c hR⟩

#print axioms actual_original_regular_level_isClosed
#print axioms actual_original_literal_level_range
#print axioms actual_original_regular_level_inclusion_jet_kernel
#print axioms actual_original_regular_level_closed_smooth_embedding
#print axioms actualOriginalRegularLevelClosedSubmanifold
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
