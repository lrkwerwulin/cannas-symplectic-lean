import CannasHarness.Chapter10GrayGivenFlowTransportRepair
import CannasHarness.Chapter10ClosedTimeNativeSectionExtension
import CannasHarness.Chapter18NativeLocalFlowGermRepair
import CannasHarness.CodexAIGCChapter06GrayTimeCutoff

/-!
# Gray stability from the original native closed-time hypotheses

Cannas da Silva, Theorem 10.5, printed pp.59–60 / PDF pp.67–68.
This assembles the actual native contact solver, genuine closed-time
section extension, two-sided jointly smooth local ODE germs,
compact-supported suspension globalization and exact positive
conformal transport including both original endpoints.

No solver, extension, local flow, complete flow, integrating isotopy,
uniqueness, chart compatibility or scalar transport provider is an
additional hypothesis of the final original-statement theorem.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10GrayStabilityComplete

open Ch10GrayMoserFieldsRepair Ch10GrayFlowCoordinateRepair
  Ch10GrayGivenFlowTransportRepair Ch10ClosedTimeNativeSectionExtension
  Ch18NativeLocalFlowGermRepair Ch06SuspendedFlowReadout Ch06GrayTimeCutoff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

local notation "IE" => 𝓘(ℝ, E)
local notation "IP" => 𝓘(ℝ, ℝ × E)

local instance chartedProd : ChartedSpace (ℝ × E) (ℝ × M) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ × M)
  infer_instance

local instance productManifold : IsManifold IP ∞ (ℝ × M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ, ℝ)) (I' := IE) ℝ M

/-- The actual original native time field integrates, with every
previous analytic provider supplied by a checked construction. -/
theorem native_closedStripIntegration
    (X : ℝ → (x : M) → TangentSpace IE x) (hX : NativeFieldSmoothOnTime X) :
    ∃ ρ : Isotopy E M, SolvesIsotopyOn ρ X (Ioo (0 : ℝ) 1) := by
  obtain ⟨W, hW, hSmooth⟩ := exists_native_closed_time_section_extension X hX
  have hCut := cutoffSuspension_smooth W hSmooth
  let V : SmoothVectorField (ℝ × E) (ℝ × M) :=
    ⟨suspended clockCutoff (cutoffField W), hCut⟩
  have hlocal (z : ℝ × M) := exists_localFlowGerm V z
  obtain ⟨ρ, hρ⟩ := timeDependentIsotopy_of_extendedSectionAndGerms W hSmooth hlocal
  refine ⟨ρ, ?_⟩
  intro t ht x
  have ht' : t ∈ Ioo (-1 : ℝ) 2 := by
    constructor <;> linarith [ht.1, ht.2]
  exact (hρ t ht' x).trans (hW t ⟨ht.1.le, ht.2.le⟩ (ρ.atTime t x))

/-- Cannas Theorem 10.5 with the exact frozen original native
statement, not a theorem conditional on an isotopy or extension. -/
theorem grayStability (α : ℝ → Form E M 1) : grayStabilityStatement α :=
  grayStability_of_closedStripFlow native_closedStripIntegration α

end CannasHarness.Smooth.Ch10GrayStabilityComplete
