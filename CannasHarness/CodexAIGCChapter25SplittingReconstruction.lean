import CannasHarness.CodexAIGCChapter25ConnectionSplitting
import CannasHarness.CodexAIGCChapter23FreeRegular

/-! Cannas §25.1–2, PDF164:b006–009 and PDF165:b001–002, printed pp.156–157.
The splitting-to-connection reconstruction on actual tangent spaces:
the actual vertical inverse gives normalization, equivariance, and recovers P. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Filter
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine

variable {D G E M F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B]

open Ch23MomentImage

variable (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
  (P : TangentEndomorphism E M) (hP : IsEhresmannConnection (F := F) ψ π P)

include hπ in
private theorem splitting_fundamental_injective (p : M) :
    Function.Injective (fundamentalCLM ψ p) :=
  nativeOrbitDifferential_injective_of_free ψ p (fun g hg => by
    have hm : g ∈ ψ.stabilizer p := hg
    rw [hπ.free p] at hm
    exact hm)

include hπ in
private def splittingVerticalIso (p : M) : D ≃ₗ[ℝ] (verticalSpace (E := E) (F := F) π p) := by
  let L := (fundamentalCLM ψ p).toLinearMap
  have hm (X : D) : L X ∈ verticalSpace (E := E) (F := F) π p := by
    have hx : L X ∈ Set.range (fun X : TangentSpace 𝓘(ℝ,D) (1 : G) => ψ.fundamental X p) := ⟨X,rfl⟩
    rw [fundamental_image_eq_vertical ψ π hπ p] at hx
    exact hx
  refine LinearEquiv.ofBijective (L.codRestrict _ hm) ⟨?_,?_⟩
  · intro x y hxy
    exact splitting_fundamental_injective ψ π hπ p (congrArg Subtype.val hxy)
  · intro v
    have hv : v.val ∈ Set.range (fun X : TangentSpace 𝓘(ℝ,D) (1 : G) => ψ.fundamental X p) :=
      (fundamental_image_eq_vertical ψ π hπ p).symm ▸ v.property
    obtain ⟨X,hX⟩ := hv
    exact ⟨X,Subtype.ext hX⟩

include hP in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem splitting_verticalPart_mem (p : M) (v : E) :
    v - (show E from (P p : E →L[ℝ] E) v) ∈ verticalSpace (E := E) (F := F) π p := by
  rw [← hP.vertical p]
  change (P p : E →L[ℝ] E) (v - (show E from (P p : E →L[ℝ] E) v)) = 0
  rw [map_sub, hP.idempotent, sub_self]

/-- Actual coefficient field obtained by inverting the orbit derivative
on the vertical part. Smoothness is a separate assertion. -/
def splittingConnectionField : LieValuedOneForm E M D := fun p =>
  show E →L[ℝ] D from (((splittingVerticalIso ψ π hπ p).symm : _ →ₗ[ℝ] D).comp
    ((LinearMap.id - (P p : E →L[ℝ] E).toLinearMap).codRestrict _
      (splitting_verticalPart_mem ψ π P hP p))).toContinuousLinearMap

theorem splittingConnectionField_fundamental (p : M) (v : E) :
    fundamentalCLM ψ p (splittingConnectionField ψ π hπ P hP p v) =
      v - (show E from (P p : E →L[ℝ] E) v) := by
  let e := splittingVerticalIso ψ π hπ p
  let z : verticalSpace (F := F) π p :=
    ⟨v - (show E from (P p : E →L[ℝ] E) v),splitting_verticalPart_mem ψ π P hP p v⟩
  exact congrArg Subtype.val (e.apply_symm_apply z)

theorem splittingConnectionField_normalized (p : M) (X : D) :
    splittingConnectionField ψ π hπ P hP p (ψ.fundamental X p) = X := by
  apply splitting_fundamental_injective ψ π hπ p
  rw [splittingConnectionField_fundamental]
  have hv : (fundamentalCLM ψ p) X ∈ verticalSpace (E := E) (F := F) π p :=
    (splittingVerticalIso ψ π hπ p X).property
  rw [← hP.vertical p] at hv
  change (P p : E →L[ℝ] E) (ψ.fundamental X p) = 0 at hv
  rw [hv, sub_zero]; rfl

theorem splittingConnectionField_equivariant (g : G) (p : M) (v : E) :
    let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
    splittingConnectionField ψ π hπ P hP (ψ.action g p) (dg v) =
      adjointCLM (D := D) g (splittingConnectionField ψ π hπ P hP p v) := by
  let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
  change splittingConnectionField ψ π hπ P hP (ψ.action g p) (dg v) = _
  apply splitting_fundamental_injective ψ π hπ (ψ.action g p)
  rw [splittingConnectionField_fundamental]
  have he := action_derivative_fundamental ψ g p (splittingConnectionField ψ π hπ P hP p v)
  change dg (fundamentalCLM ψ p (splittingConnectionField ψ π hπ P hP p v)) =
    fundamentalCLM ψ (ψ.action g p) (adjointCLM (D := D) g (splittingConnectionField ψ π hπ P hP p v)) at he
  rw [← he, splittingConnectionField_fundamental, map_sub]
  exact congrArg (fun k : E => dg v - k) (hP.invariant g p v).symm

theorem splittingConnectionField_recovers_projector (p : M) :
    horizontalProjection ψ (splittingConnectionField ψ π hπ P hP) p = (P p : E →L[ℝ] E) := by
  ext v
  change v - fundamentalCLM ψ p (splittingConnectionField ψ π hπ P hP p v) = _
  rw [splittingConnectionField_fundamental, sub_sub_cancel]; rfl

#print axioms splittingConnectionField_normalized
#print axioms splittingConnectionField_equivariant
#print axioms splittingConnectionField_recovers_projector
end CannasHarness.Smooth.Ch25Curvature
