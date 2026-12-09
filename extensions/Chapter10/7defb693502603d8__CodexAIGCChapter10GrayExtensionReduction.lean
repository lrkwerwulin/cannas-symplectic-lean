import CannasHarness.CodexAIGCChapter10GrayGivenFlowTransport
import CannasHarness.CodexAIGCChapter06GrayTimeCutoff

/-!
# Exact outstanding providers for the original Gray stability statement

The original hypotheses on the genuine contact family are preserved.
Compact-global integration and conformal transport reduce to the
existence of (i) an all-real smooth extension of the closed-time
section and (ii) the genuine local smooth autonomous flow germs.
Neither these providers nor the original Gray theorem are axiomatized.
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10GrayExtensionReduction

open Ch10GrayClosedStrip Ch10GrayMoserField Ch10GrayGivenFlowTransport
open Ch10GrayFlowCoordinate Ch06CompactFlowUniformization
open Ch06SuspendedFlowReadout Ch06GrayTimeCutoff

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

/-- Only the actual closed-strip section has to be extended, not the
contact forms (or their contact conditions) outside the original interval. -/
def ClosedStripSectionExtends (X : ℝ → (x : M) → TangentSpace IE x) : Prop :=
  ∃ W : ℝ → (x : M) → TangentSpace IE x,
    (∀ t ∈ I, ∀ x : M, W t x = X t x) ∧
    ContMDiff IP 𝓘(ℝ,ℝ × E).tangent ∞
      (fun z ↦ (⟨z,suspended (fun _ ↦ 1) W z⟩ : TangentBundle IP (ℝ × M)))

/-- The genuine native local ODE input for smooth product sections,
without assuming complete or pre-integrated time maps. -/
def SmoothProductSectionsHaveLocalGerms : Prop :=
  ∀ Y : (z : ℝ × M) → TangentSpace IP z,
    ContMDiff IP 𝓘(ℝ,ℝ × E).tangent ∞
      (fun z ↦ (⟨z,Y z⟩ : TangentBundle IP (ℝ × M))) →
    ∀ z : ℝ × M, Nonempty (LocalFlowGerm Y z)

/-- Exact book theorem's conclusion under just the two still separate
native extension and local-flow providers. Compact global compatibility,
smooth invertibility, pointwise scalar transport and endpoints are proved. -/
theorem grayStability_of_nativeExtensionAndLocalGerms
    (hExt : ∀ X : ℝ → (x : M) → TangentSpace IE x,
      NativeFieldSmoothOnTime X → ClosedStripSectionExtends X)
    (hLocal : SmoothProductSectionsHaveLocalGerms (E := E) (M := M)) (α : ℝ → Form E M 1) :
    grayStabilityStatement α := by
  apply grayStability_of_closedStripFlow _ α
  intro X hX
  obtain ⟨W,hW,hS⟩ := hExt X hX
  have hGerms := hLocal (suspended clockCutoff (cutoffField W)) (cutoffSuspension_smooth W hS)
  obtain ⟨ρ,hρ⟩ := timeDependentIsotopy_of_extendedSectionAndGerms W hS hGerms
  refine ⟨ρ,?_⟩
  intro t ht x
  have hI : t ∈ I := ⟨ht.1.le,ht.2.le⟩
  have ht' : t ∈ Ioo (-1 : ℝ) 2 := by
    exact ⟨(by norm_num : (-1 : ℝ) < 0).trans ht.1,
      ht.2.trans (by norm_num : (1 : ℝ) < 2)⟩
  exact (hρ t ht' x).trans (hW t hI (ρ.atTime t x))

end CannasHarness.Smooth.Ch10GrayExtensionReduction
