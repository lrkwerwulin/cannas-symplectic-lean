import CannasHarness.CodexAIGCChapter24NativeEquivariantCutChart

/-! Restriction and inversion of an actual coordinate chart on its
literal disk face, also keeping the native ambient smoothness. -/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology
open Set

namespace CannasHarness.Smooth.Ch24FiniteSlice

/-- Restrict a genuine representation to its invariant disk. -/
@[reducible] def nativeModelDiskAction {H K : Type*} [Group H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (A : H → K →L[ℝ] K) (h1 : ∀ v, A 1 v = v) (hM : ∀ g h v, A (g*h) v = A g (A h v))
    (B : Set K) (hB : ∀ g, MapsTo (A g) B B) : MulAction H B where
  smul g v := ⟨A g v.val,hB g v.property⟩
  one_smul v := Subtype.ext (h1 v.val)
  mul_smul g h v := Subtype.ext (hM g h v.val)

section PureTopology

variable {M K V J : Type*} [TopologicalSpace M] [TopologicalSpace K] [TopologicalSpace V]

/-- The disk face in the literal level is homeomorphic to the
coordinate disk; both are given their existing subtype topologies. -/
def nativeDiskFaceHomeomorph (e : OpenPartialHomeomorph M (V × K))
    (μ : M → J) (b : J) (v₀ : V) (B : Set K)
    (hB : ∀ v ∈ B, (v₀,v) ∈ e.target)
    (hLevel : ∀ v ∈ B, μ (e.symm (v₀,v)) = b) :
    B ≃ₜ {x : {x : M // μ x = b} |
      x.val ∈ e.source ∧ (e x.val).1 = v₀ ∧ (e x.val).2 ∈ B} := by
  let X := {x : M // μ x = b}
  let S : Set X := {x | x.val ∈ e.source ∧ (e x.val).1 = v₀ ∧ (e x.val).2 ∈ B}
  let f : B → S := fun v ↦ ⟨⟨e.symm (v₀,v.val),hLevel _ v.property⟩,by
    have h := hB v.val v.property
    refine ⟨e.map_target h,?_⟩
    change (e (e.symm (v₀,v.val))).1 = v₀ ∧ (e (e.symm (v₀,v.val))).2 ∈ B
    rw [e.right_inv h]
    exact ⟨rfl,v.property⟩⟩
  let g : S → B := fun x ↦ ⟨(e x.val.val).2,x.property.2.2⟩
  have hRead : Continuous g := by
    have hC : Continuous (fun x : S ↦ e x.val.val) :=
      e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun x ↦ x.property.1)
    exact hC.snd.subtype_mk _
  have hWrite : Continuous f := by
    have hA : Continuous (fun v : B ↦ (v₀,v.val)) := continuous_const.prodMk continuous_subtype_val
    have hC := e.continuousOn_symm.comp_continuous hA (fun v ↦ hB _ v.property)
    exact (hC.subtype_mk _).subtype_mk _
  refine ⟨⟨f,g,?_,?_⟩,hWrite,hRead⟩
  · intro v
    apply Subtype.ext
    change (e (e.symm (v₀,v.val))).2 = v.val
    rw [e.right_inv (hB _ v.property)]
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change e.symm (v₀,(e x.val.val).2) = x.val.val
    have hp : (v₀,(e x.val.val).2) = e x.val.val := Prod.ext x.property.2.1.symm rfl
    exact (congrArg e.symm hp).trans (e.left_inv x.property.1)

theorem nativeDiskFaceHomeomorph_apply_val (e : OpenPartialHomeomorph M (V × K))
    (μ : M → J) (b : J) (v₀ : V) (B : Set K)
    (hB : ∀ v ∈ B, (v₀,v) ∈ e.target)
    (hLevel : ∀ v ∈ B, μ (e.symm (v₀,v)) = b) (v : B) :
    (nativeDiskFaceHomeomorph e μ b v₀ B hB hLevel v).val.val = e.symm (v₀,v.val) := rfl

theorem nativeDiskFaceHomeomorph_symm_apply_val (e : OpenPartialHomeomorph M (V × K))
    (μ : M → J) (b : J) (v₀ : V) (B : Set K)
    (hB : ∀ v ∈ B, (v₀,v) ∈ e.target)
    (hLevel : ∀ v ∈ B, μ (e.symm (v₀,v)) = b)
    (x : {x : {x : M // μ x = b} |
      x.val ∈ e.source ∧ (e x.val).1 = v₀ ∧ (e x.val).2 ∈ B}) :
    ((nativeDiskFaceHomeomorph e μ b v₀ B hB hLevel).symm x).val = (e x.val.val).2 := rfl

end PureTopology

section Smooth

variable {E M K V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Smoothness of the exact disk parametrization into the original
ambient manifold and of its coordinate reader on the whole chart
source. This is not merely a continuous model of the nonlinear face. -/
theorem nativeDiskFace_smooth (e : OpenPartialHomeomorph M (V × K))
    (he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,V × K) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,V × K) 𝓘(ℝ,E) ∞ e.symm e.target)
    (v₀ : V) (B : Set K) (hB : ∀ v ∈ B, (v₀,v) ∈ e.target) :
    ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ (fun v : K ↦ e.symm (v₀,v)) B ∧
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K) ∞ (fun x : M ↦ (e x).2) e.source := by
  have hA : ContDiff ℝ ∞ (fun v : K ↦ (v₀,v)) := contDiff_const.prodMk contDiff_id
  exact ⟨hi.comp hA.contMDiff.contMDiffOn hB,contDiff_snd.contMDiff.comp_contMDiffOn he⟩

end Smooth
end CannasHarness.Smooth.Ch24FiniteSlice
