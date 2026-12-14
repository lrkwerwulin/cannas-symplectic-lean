import CannasHarness.Chapter30ActualFreeOriginalQuotientCharts

/-! The original fixed regular level uses the established native
regular-value atlas on its literal inherited subtype. The actual
original phase action lifts jointly smoothly to this very level.
No second orbit quotient or smooth level is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualFiniteLevelSliceAction
open Ch30ActualPhaseHaar Ch30ActualFreePhaseReduction
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "ID" => 𝓘(ℝ,D)
local instance chapter30ActualFreeNativePrincipalLevelCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "L" => ActualNativeFixedLevel μ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c

variable (hR : ∀ x : ActualNativeFixedLevel μ c,
  Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val :
    RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))

/-- The canonical original atlas, in dimension equal to the real
ambient dimension minus the dimension of the marked dual. -/
@[reducible]
def actualOriginalRegularLevelChartedSpace : ChartedSpace EL L :=
  actualNativeFixedLevelChartedSpace μ hμ.smooth c hR
    (actual_native_fixed_level_standard_finrank μ c hR)

theorem actual_original_regular_level_isManifold :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    IsManifold IL ∞ L :=
  actual_native_fixed_level_isManifold μ hμ.smooth c hR
    (actual_native_fixed_level_standard_finrank μ c hR)

theorem actual_original_regular_level_inclusion_smooth :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    ContMDiff IL IS ∞ (Subtype.val : L→M) :=
  actual_native_fixed_level_inclusion_smooth μ hμ.smooth c hR
    (actual_native_fixed_level_standard_finrank μ c hR)

theorem actual_original_regular_level_smooth_lift {A P : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace P] [ChartedSpace A P]
    (f : P→M) (hf : ContMDiff 𝓘(ℝ,A) IS ∞ f) (hm : ∀ y,μ (f y)=c) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    ContMDiff 𝓘(ℝ,A) IL ∞ (actualNativeFixedLevelLift μ c f hm) :=
  actual_native_fixed_level_smooth_lift μ hμ.smooth c hR
    (actual_native_fixed_level_standard_finrank μ c hR) f hf hm

def actualOriginalFreeLevelAction (y : G×L) : L :=
  letI := actualOriginalLiteralFixedLevelAction μ hμ c
  y.1•y.2

theorem actual_original_free_level_action_val (y : G×L) :
    (actualOriginalFreeLevelAction hμ c y).val=ψ.action y.1 y.2.val := rfl

/-- Joint smoothness in the original phase and level point, on the
actual level already used by the established literal quotient. -/
theorem actual_original_free_level_action_smooth :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    ContMDiff ((ID).prod IL) IL ∞ (actualOriginalFreeLevelAction hμ c) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI : ChartedSpace (D×EL) (G×L) := prodChartedSpace D G EL L
  let j : G×L→M := fun y=>ψ.action y.1 y.2.val
  have hi : ContMDiff IL IS ∞ (Subtype.val : L→M) :=
    actual_original_regular_level_inclusion_smooth hμ c hR
  have hj : ContMDiff ((ID).prod IL) IS ∞ j :=
    ψ.smooth.comp (contMDiff_fst.prodMk (hi.comp contMDiff_snd))
  have hj' : ContMDiff 𝓘(ℝ,D×EL) IS ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact hj
  have hm (y : G×L) : μ (j y)=c :=
    (actual_original_phase_moment_action_invariant ψ w μ hμ y.1 y.2.val).trans y.2.property
  rw [←modelWithCornersSelf_prod]
  exact actual_original_regular_level_smooth_lift hμ c hR j hj' hm

theorem actual_original_free_level_action_class (y : G×L) :
    p (actualOriginalFreeLevelAction hμ c y)=p y.2 :=
  ((actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c y.2
    (actualOriginalFreeLevelAction hμ c y)).mpr ⟨y.1,rfl⟩).symm

#print axioms actualOriginalRegularLevelChartedSpace
#print axioms actual_original_regular_level_isManifold
#print axioms actual_original_regular_level_inclusion_smooth
#print axioms actual_original_regular_level_smooth_lift
#print axioms actual_original_free_level_action_smooth
#print axioms actual_original_free_level_action_class
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
