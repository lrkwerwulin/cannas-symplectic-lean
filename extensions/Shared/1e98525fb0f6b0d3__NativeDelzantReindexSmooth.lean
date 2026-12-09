import CannasHarness.NativeDelzantReindexSlices

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Delzant

variable {n d d' : ℕ}
variable (v : Fin d → Fin n → ℤ) (c : Fin d → ℝ) (e : Fin d' ≃ Fin d)

theorem nativeReindex_halfspace :
    halfspacePolytope (v ∘ e) (c ∘ e) = halfspacePolytope v c := by
  ext x
  constructor
  · intro hx i
    have h := hx (e.symm i)
    change dualProjection v x (e (e.symm i)) ≤ c (e (e.symm i)) at h
    simpa only [e.apply_symm_apply] using h
  · intro hx i
    exact hx (e i)

def nativeReindex_vertexData (C : Ch29VertexChartData v c) :
    Ch29VertexChartData (v ∘ e) (c ∘ e) where
  point := C.point
  extreme := (nativeReindex_halfspace v c e).symm ▸ C.extreme
  face := nativeReindexFace e C.face
  basis := C.basis
  basis_spec := nativeReindexFace_basis v e C.face C.basis C.basis_spec
  active := fun j ↦ (C.active (e j)).trans (nativeReindexFace_mem_range e C.face j).symm

theorem nativeReindex_vertexChart_target (C : Ch29VertexChartData v c) :
    (ch29VertexPartialHomeomorph (nativeReindex_vertexData v c e C)).target =
      (ch29VertexPartialHomeomorph C).target := by
  rw [ch29VertexPartialHomeomorph_target,ch29VertexPartialHomeomorph_target]
  exact nativeReindex_sliceDomain v c e C.face C.basis C.basis_spec

theorem nativeReindex_vertexChart_inverse (C : Ch29VertexChartData v c)
    (z : Fin n → ℂ) (hz : z ∈ (ch29VertexPartialHomeomorph C).target) :
    nativeReindex_quotient v c e ((ch29VertexPartialHomeomorph C).symm z) =
      (ch29VertexPartialHomeomorph (nativeReindex_vertexData v c e C)).symm z := by
  have h := ch29VertexPartialHomeomorph_target C ▸ hz
  have h' := (nativeReindex_sliceDomain v c e C.face C.basis C.basis_spec).symm ▸ h
  rw [ch29VertexPartialHomeomorph_symm_apply C z h,
    ch29VertexPartialHomeomorph_symm_apply (nativeReindex_vertexData v c e C) z h']
  exact nativeReindex_vertexInverseChart v c e C.face C.basis C.basis_spec z h

private theorem nativeContMDiffOn_of_matchingCharts {E X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (F : X ≃ₜ Y) (a : OpenPartialHomeomorph X E) (b : OpenPartialHomeomorph Y E)
    (ha : a ∈ atlas E X) (hb : b ∈ atlas E Y) (hab : a.target = b.target)
    (h : ∀ z ∈ a.target, F (a.symm z) = b.symm z) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F a.source := by
  have hm : MapsTo F a.source b.source := by
    intro x hx
    have he := h (a x) (a.map_source hx)
    rw [a.left_inv hx] at he
    rw [he]
    exact b.map_target (hab ▸ a.map_source hx)
  apply (contMDiffOn_iff_of_mem_maximalAtlas' (IsManifold.subset_maximalAtlas ha)
    (IsManifold.subset_maximalAtlas hb) Subset.rfl hm).mpr
  apply contDiffOn_id.congr
  rintro _ ⟨x,hx,rfl⟩
  change b (F (a.symm (a x))) = a x
  rw [h (a x) (a.map_source hx),b.right_inv (hab ▸ a.map_source hx)]

/-- Both directions of the actual orbit homeomorphism are smooth in the
quotient's established vertex atlases, with matching chart maps equal
to the identity on their open coordinate domains. -/
def nativeReindex_quotient_diffeomorph
    (hD : IsDelzant (halfspacePolytope v c)) (hF : IsFacetPresentation v c)
    (hD' : IsDelzant (halfspacePolytope (v ∘ e) (c ∘ e)))
    (hF' : IsFacetPresentation (v ∘ e) (c ∘ e)) :
    letI := ch29VertexChartedSpace hD hF
    letI := ch29VertexChartedSpace hD' hF'
    (ch29KernelOrbitQuotient v c) ≃ₘ⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯
      (ch29KernelOrbitQuotient (v ∘ e) (c ∘ e)) := by
  letI := ch29VertexChartedSpace hD hF
  letI := ch29VertexChartedSpace hD' hF'
  letI := ch29VertexIsManifold hD hF
  letI := ch29VertexIsManifold hD' hF'
  let F := nativeReindex_quotient v c e
  refine { toEquiv := F.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · change ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ F
    intro x
    obtain ⟨C,hx⟩ := ch29VertexPartialHomeomorph_cover hD hF x
    let A := ch29VertexPartialHomeomorph C
    let B := ch29VertexPartialHomeomorph (nativeReindex_vertexData v c e C)
    have hs := nativeContMDiffOn_of_matchingCharts F A B ⟨C,rfl⟩ ⟨_,rfl⟩
      (nativeReindex_vertexChart_target v c e C).symm (nativeReindex_vertexChart_inverse v c e C)
    exact hs.contMDiffAt (A.open_source.mem_nhds hx)
  · change ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ F.symm
    intro y
    obtain ⟨C,hx⟩ := ch29VertexPartialHomeomorph_cover hD hF (F.symm y)
    let A := ch29VertexPartialHomeomorph C
    let B := ch29VertexPartialHomeomorph (nativeReindex_vertexData v c e C)
    have he : B.target = A.target := nativeReindex_vertexChart_target v c e C
    have he' (z : Fin n → ℂ) (hz : z ∈ B.target) : F.symm (B.symm z) = A.symm z :=
      F.symm_apply_eq.mpr ((nativeReindex_vertexChart_inverse v c e C z (he ▸ hz)).symm)
    have hsrc : y ∈ B.source := by
      have hm := nativeReindex_vertexChart_inverse v c e C (A (F.symm y)) (A.map_source hx)
      change F (A.symm (A (F.symm y))) = B.symm (A (F.symm y)) at hm
      rw [A.left_inv hx,F.apply_symm_apply] at hm
      rw [hm]
      exact B.map_target (he.symm ▸ A.map_source hx)
    have hs := nativeContMDiffOn_of_matchingCharts F.symm B A ⟨_,rfl⟩ ⟨C,rfl⟩ he he'
    exact hs.contMDiffAt (B.open_source.mem_nhds hsrc)

end CannasHarness.Delzant
