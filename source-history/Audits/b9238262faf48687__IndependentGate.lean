import CannasHarness.Chapter30ActualToricCompactRegularBetaMultiplicity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ToricMultiplicity.Raw
open Ch30ActualPhaseCoarea Ch30ActualCrossWindow Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualSliceLevelAtlas Ch30ActualAffineSupport
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "DD" => CircleProductModel (Fin 2)
local notation "GG" => (Fin 2→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "E4" => RealCoordinates 4
local notation "IE" => 𝓘(ℝ,E4)
local notation "IT" => 𝓘(ℝ,TD)
local instance rawToricMultiplicityAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace (Fin 2)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (RealCoordinates 4) M]
  [IsManifold 𝓘(ℝ,RealCoordinates 4) ∞ M]

/-- Only the representative must be regular for this literal
component-membership equivalence on the original level set. -/
theorem raw_rank_two_regular_representative_has_actual_orbit_component
    (ψ : SmoothAction DD GG E4 M) (w : SymplecticForm E4 M) (f : M→TD)
    (hm : IsMomentMap ψ w f) (hs : ψ.IsSymplectic w) (c : TD)
    (x y : {p : M // f p=c})
    (hx : Surjective (mfderiv IE IT f x.val : E4→L[ℝ]TD)) :
    y∈connectedComponent x ↔ ∃ g : GG,ψ.action g x.val=y.val := by
  rw [actual_toric_regular_component_eq_original_orbit_range (n:=2) f hm c hs rfl x hx]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,congrArg Subtype.val hg⟩
  · rintro ⟨g,hg⟩
    exact ⟨g,Subtype.ext hg⟩

variable [PreconnectedSpace M] [SecondCountableTopology M]

/-- The global kernel is specified literally, not as a model
orbifold group. This verifies the order-two coefficient for the
actual whole level, without assuming the level is connected,
and preserves its literal native connected-component count. -/
theorem raw_rank_two_proper_regular_beta_ineffective_order_two
    (ψ : SmoothAction DD GG E4 M) (w : SymplecticForm E4 M) (f : M→TD)
    (hm : IsMomentMap ψ w f) (hs : ψ.IsSymplectic w) (hP : IsProperMap f) (c : TD)
    (hr : ∀ p : {p : M // f p=c},Surjective (mfderiv IE IT f p.val : E4→L[ℝ]TD))
    (h2 : Nat.card {g : GG // ∀ p : M,ψ.action g p=p}=2) :
    letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace (n:=2) f hm c) := borel _
    actualCoareaOriginalRegularQuotientBeta (n:=2) hm c hs hr=(2:ℝ≥0∞)⁻¹ • Measure.count ∧
    actualCoareaOriginalRegularQuotientBeta (n:=2) hm c hs hr univ=
      (Nat.card (ConnectedComponents {p : M // f p=c}):ℝ≥0∞)/2 := by
  letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace (n:=2) f hm c) := borel _
  have hK : Nat.card (actualGlobalSmoothActionKernel ψ)=2 := by
    change Nat.card {g : GG // g∈(actualGlobalSmoothActionKernel ψ:Set GG)}=2
    rw [actual_global_smooth_action_kernel_carrier]
    exact h2
  have hC := hP.isCompact_preimage (isCompact_singleton (x:=c))
  have hμ := actual_toric_compact_regular_original_beta_eq_kernel_scaled_count (n:=2) f hm c hs rfl hr hC
  have hν := actual_toric_compact_regular_original_beta_mass_eq_components_over_kernel (n:=2) f hm c hs rfl hr hC
  rw [hK,Nat.cast_two] at hμ hν
  exact ⟨hμ,hν⟩

/-- True original effective case: a component contributes 1,
and no alternative free or single-orbit hypotheses are imposed. -/
theorem raw_rank_two_effective_compact_regular_beta_component_count
    (ψ : SmoothAction DD GG E4 M) (w : SymplecticForm E4 M) (f : M→TD)
    (hm : IsMomentMap ψ w f) (hs : ψ.IsSymplectic w) (c : TD)
    (hr : ∀ p : {p : M // f p=c},Surjective (mfderiv IE IT f p.val : E4→L[ℝ]TD))
    (hC : IsCompact {p : M | f p=c}) (hEff : ∀ g : GG,(∀ p : M,ψ.action g p=p)→g=1) :
    actualCoareaOriginalRegularQuotientBeta (n:=2) hm c hs hr univ=
      (Nat.card (ConnectedComponents {p : M // f p=c}):ℝ≥0∞) :=
  (actual_toric_compact_effective_regular_original_beta_is_unweighted_count (n:=2)
    f hm c hs rfl hr hC hEff).2

#print axioms raw_rank_two_regular_representative_has_actual_orbit_component
#print axioms raw_rank_two_proper_regular_beta_ineffective_order_two
#print axioms raw_rank_two_effective_compact_regular_beta_component_count
end CannasHarness.Smooth.Ch30ToricMultiplicity.Raw
