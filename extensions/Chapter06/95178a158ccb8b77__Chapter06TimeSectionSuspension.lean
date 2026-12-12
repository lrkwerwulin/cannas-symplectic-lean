import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Native suspension from a jointly smooth spatial tangent map

This is the actual product-tangent equivalence, including its proved
smooth inverse. It lets the finite chart contributions be added and
rescaled as genuine sections of the space-time tangent bundle.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Bundle
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch06TimeSectionSuspension

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IS" => ModelWithCorners.prod (𝓘(ℝ, ℝ)) (𝓘(ℝ, E))
local notation "IP" => 𝓘(ℝ, ℝ × E)

local instance chartedProd : ChartedSpace (ℝ × E) (ℝ × M) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ × M)
  infer_instance

local instance productManifold : IsManifold IP ∞ (ℝ × M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IR) (I' := IE) ℝ M

/-- The suspended section is actually C∞ whenever its two component
maps to the original tangent bundles are C∞. -/
theorem suspended_smooth (a : ℝ × M → ℝ)
    (W : ℝ → (x : M) → TangentSpace IE x)
    (ha : ContMDiff IS IR ∞ a)
    (hW : ContMDiff IS 𝓘(ℝ, E).tangent ∞
      (fun z : ℝ × M => (⟨z.2, W z.1 z.2⟩ : TangentBundle IE M))) :
    ContMDiff IP 𝓘(ℝ, ℝ × E).tangent ∞
      (fun z : ℝ × M =>
        (⟨z, (a z, W z.1 z.2)⟩ : TangentBundle IP (ℝ × M))) := by
  have ht : ContMDiff IS 𝓘(ℝ, ℝ).tangent ∞
      (fun z : ℝ × M => (⟨z.1, a z⟩ : TangentBundle IR ℝ)) := by
    change ContMDiff IS 𝓘(ℝ, ℝ).tangent ∞
      ((tangentBundleModelSpaceDiffeomorph IR (⊤ : ℕ∞)).symm ∘
        fun z : ℝ × M => (z.1, a z))
    apply (tangentBundleModelSpaceDiffeomorph IR (⊤ : ℕ∞)).symm.contMDiff.comp
    rw [← modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk_space ha
  have hi : ContMDiff
      (ModelWithCorners.prod (𝓘(ℝ, ℝ).tangent) (𝓘(ℝ, E).tangent))
      (ModelWithCorners.tangent IS) ∞ (equivTangentBundleProd IR ℝ IE M).symm :=
    contMDiff_equivTangentBundleProd_symm
  have h := hi.comp (ht.prodMk hW)
  change ContMDiff IS (ModelWithCorners.tangent IS) ∞
      (fun z : ℝ × M =>
        (⟨z, (a z, W z.1 z.2)⟩ : TangentBundle IS (ℝ × M))) at h
  simpa only [← modelWithCornersSelf_prod] using h

end CannasHarness.Smooth.Ch06TimeSectionSuspension
