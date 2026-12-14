import CannasHarness.Chapter30ActualTransportedFixedOrbitAtlas
import CannasHarness.Chapter30ActualTransportedPhysicalInclusionSplit
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

namespace RankTwoTransportAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem ha : |(1/2:ℝ)| < (1:ℝ) := by norm_num
private def t : ↥(bookActualClockOpens Y 1) := bookActualMarkedAxisClock (1/2) ha 1

variable {G E F H M : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : M → Y} {hInv : ∀ (g : G) x, μ (g • x)=μ x} {c : Y}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "q₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "qt" => (bookBandOrbitClass G : Lt → Qt)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)

/-- At a genuinely nonzero marked physical clock, the native target
structures below are produced, not supplied. The last two equalities
check the original moment and class of a real physical representative. -/
theorem audit_rank_two_native_atlases_on_literal_axis
    [IsManifold IF ∞ L₀] [IsManifold IH ∞ Q₀]
    (P : BookActualMomentBandHomeo μ hInv c 1)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀)) (z : L₀) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    IsManifold IF ∞ Lt ∧ IsManifold IH ∞ Qt ∧ ContMDiff IF IH ∞ qt ∧
      μ (bookActualTransportedLevelDiffeomorph (F:=F) t P z).val = c + Pi.single 1 (1/2:ℝ) ∧
      bookActualTransportedFixedOrbitDiffeomorph (H:=H) t P (q₀ z) =
        qt (bookActualTransportedLevelDiffeomorph (F:=F) t P z) := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  refine ⟨book_actual_transported_level_manifold t P,
    book_actual_transported_fixed_orbit_manifold t P,
    (book_actual_transported_fixed_orbit_projection t P A₀).smoothClass, ?_, ?_⟩
  · exact P.clock z t
  · exact book_actual_transported_fixed_orbit_class t P z

section NativeInclusion
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c) Y (↥(bookActualClockOpens Y 1))

/-- Exercise the native left split on the physical inclusion into
(M), not on the map between the two transported abstract models. -/
theorem audit_rank_two_axis_original_inclusion_left_split
    (P : BookActualMomentBandHomeo μ hInv c 1)
    (hμ : Continuous μ)
    (hF : ContMDiff 𝓘(ℝ,F×Y) IE ∞ (bookActualPhysicalBandAmbient P))
    (hB :
      let U : Opens M := ⟨μ ⁻¹' Metric.ball c 1,Metric.isOpen_ball.preimage hμ⟩
      ContMDiff IE IF ∞ (fun z : U => (P.physical.symm z).1))
    (y : Lt) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    ∃ A : E →L[ℝ] F,
      A.comp (mfderiv IF IE (Subtype.val : Lt → M) y) = ContinuousLinearMap.id ℝ F :=
  book_actual_transported_level_inclusion_left_split t P hμ hF hB y

end NativeInclusion
end RankTwoTransportAudit

#print axioms bookActualTransportedLevelAtlas
#print axioms book_actual_transported_level_manifold
#print axioms bookActualTransportedLevelDiffeomorph
#print axioms book_actual_transported_level_same_homeomorph
#print axioms book_actual_transported_level_forward_value
#print axioms book_actual_transported_level_inverse_value
#print axioms book_actual_transported_level_inclusion_smooth
#print axioms book_actual_transported_level_smooth_embedding_topology
#print axioms book_actual_transported_level_inclusion_left_split
#print axioms bookActualTransportedFixedOrbitAtlas
#print axioms book_actual_transported_fixed_orbit_manifold
#print axioms bookActualTransportedFixedOrbitDiffeomorph
#print axioms book_actual_transported_fixed_orbit_same_homeomorph
#print axioms book_actual_transported_fixed_orbit_class
#print axioms book_actual_transported_fixed_orbit_inverse_class
#print axioms book_actual_transported_fixed_orbit_projection
#print axioms RankTwoTransportAudit.audit_rank_two_native_atlases_on_literal_axis
#print axioms RankTwoTransportAudit.audit_rank_two_axis_original_inclusion_left_split
end Cannas.ActualBookNearbyFree
