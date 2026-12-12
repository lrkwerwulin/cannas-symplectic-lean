import CannasHarness.Chapter10GrayMoserFieldsRepair
import CannasHarness.Chapter10ClosedTimeNativeSectionExtension

/-!
# Native Gray–Moser fields together with the proved open-time extension

From the book's original smooth contact-family hypotheses on [0,1],
construct the actual intrinsic Reeb field, horizontal Moser field and
scalar coefficient, and extend the Moser field as a genuinely smooth
space-time tangent section on all real times. There is no supplied
closed-time solver, open-time extension or compatibility provider.

This combines the independent rank-one repair with the archived
coordinate arguments rechecked in a new narrow dependency closure.
The lost historical source files remain marked missing. Integration
into a global isotopy and conformal transport are not asserted here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10GrayExtendedMoserFields

open Ch10GrayMoserFieldsRepair Ch10GrayClosedStripRepair
  Ch10ClosedTimeNativeSectionExtension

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

/-- The original contact Moser equation and the missing native
all-real extension are both supplied, with no hypothesis weakened. -/
theorem exists_extended_moser_fields (α : ℝ → Form E M 1)
    (hα : Form.IsSmoothFamily α timeInterval)
    (hc : ∀ t ∈ timeInterval, Form.IsContactForm (α t)) :
    ∃ R X : ℝ → (x : M) → TangentSpace IE x, ∃ κ : ℝ → M → ℝ,
      ∃ W : ℝ → (x : M) → TangentSpace IE x,
      NativeFieldSmoothOnTime R ∧ NativeFieldSmoothOnTime X ∧
      NativeScalarSmoothOnTime (E := E) κ ∧
      (∀ t ∈ timeInterval, ∀ x : M, NativeSolvesPair α t x (R t x) (X t x)) ∧
      (κ = fun t x => nativeTimeCovector α t x (R t x)) ∧
      (∀ t ∈ timeInterval, ∀ x : M, W t x = X t x) ∧
      ContMDiff IP 𝓘(ℝ, ℝ × E).tangent ∞
        (fun z : ℝ × M =>
          (⟨z, (1, W z.1 z.2)⟩ : TangentBundle IP (ℝ × M))) := by
  obtain ⟨R, X, κ, hR, hX, hκ, hPair, hκeq⟩ := gray_moser_fields α hα hc
  obtain ⟨W, hW, hSmooth⟩ := exists_native_closed_time_section_extension X hX
  exact ⟨R, X, κ, W, hR, hX, hκ, hPair, hκeq, hW, hSmooth⟩

end CannasHarness.Smooth.Ch10GrayExtendedMoserFields
