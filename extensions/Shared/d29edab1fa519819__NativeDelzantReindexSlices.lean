import CannasHarness.NativeDelzantReindexQuotient

set_option autoImplicit false
noncomputable section
open Set
namespace CannasHarness.Delzant

variable {n d d' : ℕ}

/-- Select exactly the old retained coordinates in the new row labels. -/
def nativeReindexFace (e : Fin d' ≃ Fin d) (face : Fin n ↪ Fin d) : Fin n ↪ Fin d' :=
  face.trans e.symm.toEmbedding

@[simp] theorem nativeReindexFace_apply (e : Fin d' ≃ Fin d) (face : Fin n ↪ Fin d)
    (i : Fin n) : e (nativeReindexFace e face i) = face i :=
  e.apply_symm_apply _

theorem nativeReindexFace_mem_range (e : Fin d' ≃ Fin d) (face : Fin n ↪ Fin d)
    (j : Fin d') : j ∈ range (nativeReindexFace e face) ↔ e j ∈ range face := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,(nativeReindexFace_apply e face i).symm⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,e.injective ((nativeReindexFace_apply e face i).trans hi)⟩

theorem nativeReindexFace_basis (v : Fin d → Fin n → ℤ) (e : Fin d' ≃ Fin d)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) :
    ∀ i, (v ∘ e) (nativeReindexFace e face i) = b i := by
  intro i
  change v (e (nativeReindexFace e face i)) = b i
  rw [nativeReindexFace_apply,hb]

variable (v : Fin d → Fin n → ℤ) (c : Fin d → ℝ) (e : Fin d' ≃ Fin d)
  (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
  (hb : ∀ i, v (face i) = b i)

local notation "face'" => nativeReindexFace e face
local notation "hb'" => nativeReindexFace_basis v e face b hb

theorem nativeReindex_sliceMoment (z : Fin n → ℂ) :
    ch29SliceMomentPoint (v ∘ e) (c ∘ e) face' b hb' z =
      ch29SliceMomentPoint v c face b hb z := by
  apply (ch29VertexNormalPairing_bijective v face b hb).1
  funext i
  have h := ch29SliceMomentPoint_spec (v ∘ e) (c ∘ e) face' b hb' z i
  change dualProjection v (ch29SliceMomentPoint (v ∘ e) (c ∘ e) face' b hb' z)
      (e (face' i)) = c (e (face' i)) - Real.pi * ‖z i‖ ^ 2 at h
  rw [nativeReindexFace_apply] at h
  change dualProjection v (ch29SliceMomentPoint (v ∘ e) (c ∘ e) face' b hb' z) (face i) =
    dualProjection v (ch29SliceMomentPoint v c face b hb z) (face i)
  exact h.trans (ch29SliceMomentPoint_spec v c face b hb z i).symm

theorem nativeReindex_sliceDomain :
    ch29SliceCoordinateDomain (v ∘ e) (c ∘ e) face' b hb' =
      ch29SliceCoordinateDomain v c face b hb := by
  ext z
  constructor
  · intro hz j hj
    have hj' : e.symm j ∉ range face' := fun hm ↦
      hj (by simpa only [e.apply_symm_apply] using (nativeReindexFace_mem_range e face (e.symm j)).mp hm)
    have h := hz (e.symm j) hj'
    change dualProjection v (ch29SliceMomentPoint (v ∘ e) (c ∘ e) face' b hb' z)
      (e (e.symm j)) < c (e (e.symm j)) at h
    rw [nativeReindex_sliceMoment v c e face b hb z,e.apply_symm_apply] at h
    exact h
  · intro hz j hj
    have hm : e j ∉ range face := fun h ↦ hj ((nativeReindexFace_mem_range e face j).mpr h)
    change dualProjection v (ch29SliceMomentPoint (v ∘ e) (c ∘ e) face' b hb' z)
      (e j) < c (e j)
    rw [nativeReindex_sliceMoment]
    exact hz (e j) hm

/-- The positive-real fill and hence the actual inverse coordinate slice
are independent of facet labels. -/
theorem nativeReindex_fillSlice (z : Fin n → ℂ) :
    ch29FillSlice (v ∘ e) (c ∘ e) face' b hb' z =
      ch29FillSlice v c face b hb z ∘ e := by
  classical
  funext j
  by_cases hj : j ∈ range face'
  · obtain ⟨i,rfl⟩ := hj
    rw [ch29FillSlice_retained,Function.comp_apply,nativeReindexFace_apply,ch29FillSlice_retained]
  · have hj' : e j ∉ range face := fun h ↦ hj ((nativeReindexFace_mem_range e face j).mpr h)
    rw [Function.comp_apply]
    unfold ch29FillSlice
    rw [dif_neg hj,dif_neg hj',nativeReindex_sliceMoment]
    rfl

theorem nativeReindex_vertexInverseChart
    (z : Fin n → ℂ) (hz : z ∈ ch29SliceCoordinateDomain v c face b hb) :
    nativeReindex_quotient v c e
      ((ch29VertexQuotientHomeomorph v c face b hb).symm ⟨z,hz⟩).val =
      ((ch29VertexQuotientHomeomorph (v ∘ e) (c ∘ e) face' b hb').symm
        ⟨z,(nativeReindex_sliceDomain v c e face b hb).symm ▸ hz⟩).val := by
  rw [ch29VertexQuotientHomeomorph_symm_apply,ch29VertexQuotientHomeomorph_symm_apply]
  change Quotient.mk _ (nativeReindex_zeroLevel v c e
      ⟨ch29FillSlice v c face b hb z,_⟩) =
    Quotient.mk _ ⟨ch29FillSlice (v ∘ e) (c ∘ e) face' b hb' z,_⟩
  apply congrArg (Quotient.mk _)
  exact Subtype.ext (nativeReindex_fillSlice v c e face b hb z).symm

end CannasHarness.Delzant
