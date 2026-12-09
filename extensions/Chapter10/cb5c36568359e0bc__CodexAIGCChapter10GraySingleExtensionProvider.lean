import CannasHarness.CodexAIGCChapter10GrayExtensionReduction
import CannasHarness.CannasSix.Ch18.RawSmoothManifoldFlowGerm

/-!
# Gray's Theorem 10.5 with only the closed-strip extension provider

The actual local smooth germs are supplied by the signed Picard
construction on the genuine manifold atlas. The only remaining input
is extending a closed-time smooth tangent section to an all-real
native smooth section, agreeing throughout the original interval.
No original contact-form extension, global trajectory, uniqueness,
diffeomorphism, regularity of time maps, transport, or chart calculus
is postulated here.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10GraySingleExtensionProvider

open Ch10GrayMoserField Ch10GrayExtensionReduction Ch18RawLocalGerm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,ℝ × E)

local instance chartedProd : ChartedSpace (ℝ × E) (ℝ × M) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ × M)
  infer_instance

local instance productManifold : IsManifold 𝓘(ℝ,ℝ × E) ∞ (ℝ × M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,ℝ)) (I' := IE) ℝ M

omit [T2Space M] [CompactSpace M] in
/-- The actual local-flow input follows from the native signed-time
Picard proof, with the exact product-space tangent carrier. -/
theorem native_localProductGerms :
    SmoothProductSectionsHaveLocalGerms (E := E) (M := M) := by
  intro V hV z
  let X : SmoothVectorField (ℝ × E) (ℝ × M) := ⟨V,hV⟩
  exact exists_localFlowGerm X z

/-- Original Gray clause reduced to the single concrete closed-strip
extension step, separated from all verified analytic/dynamical work. -/
theorem grayStability_of_closedTimeSectionExtension
    (hExt : ∀ X : ℝ → (x : M) → TangentSpace IE x,
      NativeFieldSmoothOnTime X → ClosedStripSectionExtends X)
    (α : ℝ → Form E M 1) :
    grayStabilityStatement α :=
  grayStability_of_nativeExtensionAndLocalGerms hExt native_localProductGerms α

end CannasHarness.Smooth.Ch10GraySingleExtensionProvider
