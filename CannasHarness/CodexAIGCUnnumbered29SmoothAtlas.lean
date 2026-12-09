import CannasHarness.CodexAIGCUnnumbered29VertexAtlas
import CannasHarness.CodexAIGCUnnumbered29TransitionSmooth
import Mathlib.Geometry.Manifold.IsManifold.Basic

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant
open Set
open scoped ContDiff Manifold
variable {d n : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}

theorem ch29VertexPartialHomeomorph_apply (c : Ch29VertexChartData v bounds)
    (u : ch29KernelOrbitQuotient v bounds)
    (hu : u ∈ ch29VertexQuotientPatch v bounds c.face) :
    ch29VertexPartialHomeomorph c u =
      (ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec ⟨u,hu⟩).1 := by
  change (ch29VertexHomeomorphSourceToTarget c ((ch29VertexSourceInclusion c).symm u)).1 = _
  have he : (ch29VertexSourceInclusion c).symm u = ⟨u,hu⟩ := by
    apply Subtype.ext
    apply (ch29VertexSourceInclusion c).right_inv
    simp only [ch29VertexSourceInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hu
  rw [he]
  rfl

theorem ch29VertexPartialHomeomorph_symm_apply (c : Ch29VertexChartData v bounds)
    (w : Fin n → ℂ) (hw : w ∈ ch29SliceCoordinateDomain v bounds c.face c.basis c.basis_spec) :
    (ch29VertexPartialHomeomorph c).symm w =
      ((ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec).symm ⟨w,hw⟩).1 := by
  change ((ch29VertexHomeomorphSourceToTarget c).symm ((ch29VertexTargetInclusion c).symm w)).1 = _
  have he : (ch29VertexTargetInclusion c).symm w = ⟨w,hw⟩ := by
    apply Subtype.ext
    apply (ch29VertexTargetInclusion c).right_inv
    simp only [ch29VertexTargetInclusion, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hw
  rw [he]
  rfl

/-- The partial chart transitions of the actual quotient atlas are smooth. -/
theorem ch29VertexPartialTransitions_smooth (c e : Ch29VertexChartData v bounds) :
    ContDiffOn ℝ ∞ ((ch29VertexPartialHomeomorph c).symm.trans (ch29VertexPartialHomeomorph e))
      ((ch29VertexPartialHomeomorph c).symm.trans (ch29VertexPartialHomeomorph e)).source := by
  have hm (w : Fin n → ℂ) (hw : w ∈
      ((ch29VertexPartialHomeomorph c).symm.trans (ch29VertexPartialHomeomorph e)).source) :
      w ∈ ch29TransitionDomain v bounds c.face e.face c.basis c.basis_spec ∧
        ((ch29VertexPartialHomeomorph c).symm.trans (ch29VertexPartialHomeomorph e)) w =
          ch29TransitionFormula v bounds c.face e.face c.basis e.basis c.basis_spec w := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      ch29VertexPartialHomeomorph_target, ch29VertexPartialHomeomorph_source] at hw
    have hq : ((ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec).symm
        ⟨w,hw.1⟩).1 ∈ ch29VertexQuotientPatch v bounds e.face := by
      rw [← ch29VertexPartialHomeomorph_symm_apply c w hw.1]
      exact hw.2
    have hD := (ch29TransitionDomain_iff_quotientPatch v bounds c.face e.face c.basis c.basis_spec
      ⟨w,hw.1⟩).mpr hq
    refine ⟨hD,?_⟩
    rw [OpenPartialHomeomorph.trans_apply, ch29VertexPartialHomeomorph_symm_apply c w hw.1,
      ch29VertexPartialHomeomorph_apply e _ hq]
    have he := ch29TransitionFormula_eq_quotientChart v bounds c.face e.face c.basis e.basis
      c.basis_spec e.basis_spec w hD
    let z : zeroLevel v bounds := ⟨ch29FillSlice v bounds c.face c.basis c.basis_spec w,
      (ch29FillSlice_positiveLevel v bounds c.face c.basis c.basis_spec w hD.1).1⟩
    let q := Quotient.mk (ch29KernelOrbitSetoid v bounds) z
    have heq :
        (⟨((ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec).symm
          ⟨w,hw.1⟩).1,hq⟩ : ch29VertexQuotientPatch v bounds e.face) =
        ⟨q,⟨z,hD.2,rfl⟩⟩ := by
      apply Subtype.ext
      change ((ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec).symm
        ⟨w,hw.1⟩).1 = q
      rw [ch29VertexQuotientHomeomorph_symm_apply]
      rfl
    rw [heq]
    exact he
  apply ContDiffOn.congr
    ((ch29TransitionFormula_smoothOn v bounds c.face e.face c.basis e.basis c.basis_spec).mono
      (fun w hw ↦ (hm w hw).1))
  exact fun w hw ↦ (hm w hw).2

/-- The actual quotient is a real smooth manifold for the vertex atlas.
This does not assert a symplectic form or Hamiltonian identity. -/
theorem ch29VertexIsManifold
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch29VertexChartedSpace hD hF
    IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ (ch29KernelOrbitQuotient v bounds) := by
  letI := ch29VertexChartedSpace hD hF
  apply isManifold_of_contDiffOn
  intro f g hf hg
  obtain ⟨c,rfl⟩ := hf
  obtain ⟨e,rfl⟩ := hg
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    Function.comp_id, Function.id_comp, preimage_id, inter_univ] using
    ch29VertexPartialTransitions_smooth c e

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch29VertexIsManifold
