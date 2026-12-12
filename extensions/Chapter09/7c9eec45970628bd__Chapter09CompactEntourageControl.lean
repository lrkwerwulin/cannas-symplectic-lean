import Mathlib.Topology.UniformSpace.Compact
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology UniformSpace Uniformity
open scoped SetRel
namespace CannasHarness.Smooth.Ch09CompactEntourageControl

/-- Uniform closeness to the entire compact image places a map in any genuine
open neighborhood of that image. The ordered pair is `(nearby, original)`. -/
theorem compact_range_entourage {X Y : Type*} [UniformSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (i : Y → X) (hi : Continuous i)
    (O : Set X) (hO : IsOpen O) (hImage : range i ⊆ O) :
    ∃ A ∈ 𝓤 X, ∀ f : Y → X, (∀ p, (f p, i p) ∈ A) → ∀ p, f p ∈ O := by
  have hN : O ∈ 𝓝ˢ (range i) := hO.mem_nhdsSet.mpr hImage
  obtain ⟨B, hB, hBO⟩ :=
    ((isCompact_range hi).nhdsSet_basis_uniformity (Filter.basis_sets _)).mem_iff.mp hN
  refine ⟨Prod.swap ⁻¹' B, tendsto_swap_uniformity hB, ?_⟩
  intro f hf p
  exact hBO (mem_iUnion₂.mpr ⟨i p, mem_range_self p, hf p⟩)

/-- Actual uniform continuity near a compact set, not an assumed globally
uniformly continuous extension. The nearby point is also kept inside O. -/
theorem compact_map_entourage {X Z : Type*} [UniformSpace X] [UniformSpace Z]
    (f : X → Z) (O : Set X) (hO : IsOpen O) (hf : ContinuousOn f O)
    (K : Set X) (hK : IsCompact K) (hKO : K ⊆ O)
    (B : Set (Z × Z)) (hB : B ∈ 𝓤 Z) :
    ∃ A ∈ 𝓤 X, ∀ x ∈ K, ∀ y, (y, x) ∈ A → y ∈ O ∧ (f y, f x) ∈ B := by
  obtain ⟨C, hC, hCs, hCC⟩ := comp_symm_mem_uniformity_sets hB
  let U : (x : X) → x ∈ K → Set X :=
    fun x _ => O ∩ f ⁻¹' (ball (f x) C)
  have hU : ∀ x hx, U x hx ∈ 𝓝 x := by
    intro x hx
    exact inter_mem (hO.mem_nhds (hKO hx))
      ((hf.continuousAt (hO.mem_nhds (hKO hx))) (ball_mem_nhds _ hC))
  obtain ⟨D, hD, hDU⟩ := lebesgue_number_lemma_nhds' hK hU
  refine ⟨Prod.swap ⁻¹' D, tendsto_swap_uniformity hD, ?_⟩
  intro x hx y hy
  obtain ⟨z, hz⟩ := hDU x hx
  have hxx : x ∈ ball x D := refl_mem_uniformity hD
  have hxy : y ∈ ball x D := hy
  have hxU := hz hxx
  have hyU := hz hxy
  refine ⟨hyU.1, hCC ?_⟩
  letI : SetRel.IsSymm C := hCs
  exact ⟨f z, SetRel.symm C hyU.2, hxU.2⟩

/-- The explicit compatible-uniformity version, preserving the ORIGINAL
underlying topological spaces rather than silently installing new ones. -/
theorem compact_range_entourage_compatible {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (u : UniformSpace X) (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace X))
    (i : Y → X) (hi : Continuous i) (O : Set X) (hO : IsOpen O)
    (hImage : range i ⊆ O) :
    ∃ A ∈ u.uniformity, ∀ f : Y → X, (∀ p, (f p, i p) ∈ A) → ∀ p, f p ∈ O := by
  have hi' : @Continuous Y X _ u.toTopologicalSpace i := by rw [hu]; exact hi
  have hO' : @IsOpen X u.toTopologicalSpace O := by rw [hu]; exact hO
  exact @compact_range_entourage X Y u _ _ i hi' O hO' hImage

/-- Compatible-uniformity near-compact control with both original topologies
checked explicitly. This is support for transferring actual C1 neighborhoods. -/
theorem compact_map_entourage_compatible {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z]
    (u : UniformSpace X) (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace X))
    (v : UniformSpace Z) (hv : v.toTopologicalSpace = (inferInstance : TopologicalSpace Z))
    (f : X → Z) (O : Set X) (hO : IsOpen O) (hf : ContinuousOn f O)
    (K : Set X) (hK : IsCompact K) (hKO : K ⊆ O)
    (B : Set (Z × Z)) (hB : B ∈ v.uniformity) :
    ∃ A ∈ u.uniformity, ∀ x ∈ K, ∀ y, (y, x) ∈ A → y ∈ O ∧ (f y, f x) ∈ B := by
  have hO' : @IsOpen X u.toTopologicalSpace O := by rw [hu]; exact hO
  have hf' : @ContinuousOn X Z u.toTopologicalSpace v.toTopologicalSpace f O := by
    rw [hu, hv]; exact hf
  have hK' : @IsCompact X u.toTopologicalSpace K := by rw [hu]; exact hK
  exact @compact_map_entourage X Z u v f O hO' hf' K hK' hKO B hB

#print axioms compact_range_entourage
#print axioms compact_map_entourage
#print axioms compact_range_entourage_compatible
#print axioms compact_map_entourage_compatible
end CannasHarness.Smooth.Ch09CompactEntourageControl
