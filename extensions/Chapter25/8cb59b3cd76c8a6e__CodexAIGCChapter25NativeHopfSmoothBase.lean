import CannasHarness.CodexAIGCChapter25NativeHopfTransition

/-! Install the proved affine transitions as a real smooth atlas
on the same projective quotient. The old Hopf projection is smooth
for this explicit atlas. These are scoped components, not conflicting
global projective instances. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

attribute [local instance] hopfProjectiveTopology

variable (n : ℕ)
local notation "S" => ReebUnitSphere n
local notation "Iₛ" => 𝓡 (2*n+1)
local notation "Iₕ" => 𝓘(ℝ,HopfAffine n)
local instance dimSphereHopfBase :
    Fact (Module.finrank ℝ (ReebSphereAmbient n) = (2*n+1)+1) := ⟨by simp⟩

def hopfProjectivePartialChart (i : Fin (n+1)) :
    OpenPartialHomeomorph (HopfProjective n) (HopfAffine n) where
  toFun := hopfAffineCoordinates n i
  invFun := hopfFromAffine n i
  source := hopfAffineDomain n i
  target := univ
  map_source' := fun _ _ ↦ mem_univ _
  map_target' := fun z _ ↦ hopfFromAffine_mem n i z
  left_inv' := hopfFromAffine_affineCoordinates n i
  right_inv' := fun z _ ↦ hopfAffineCoordinates_fromAffine n i z
  open_source := hopfAffineDomain_open n i
  open_target := isOpen_univ
  continuousOn_toFun := hopfAffineCoordinates_continuousOn n i
  continuousOn_invFun := (hopfFromAffine_continuous n i).continuousOn

@[reducible] def hopfProjectiveCharted : ChartedSpace (HopfAffine n) (HopfProjective n) where
  atlas := range (hopfProjectivePartialChart n)
  chartAt q := hopfProjectivePartialChart n (Classical.choose (hopfAffineDomains_cover n q))
  mem_chart_source q := Classical.choose_spec (hopfAffineDomains_cover n q)
  chart_mem_atlas _ := ⟨_,rfl⟩

attribute [local instance] hopfProjectiveCharted

theorem hopfProjectivePartialChart_overlap (i j : Fin (n+1)) :
    ((hopfProjectivePartialChart n i).symm.trans (hopfProjectivePartialChart n j)).source =
      (hopfOverlap n i j : Set (HopfAffine n)) := by
  rw [OpenPartialHomeomorph.trans_source]
  change univ ∩ hopfFromAffine n i ⁻¹' hopfAffineDomain n j = _
  rw [univ_inter]
  rfl

@[reducible] def hopfProjectiveSmooth : IsManifold Iₕ ∞ (HopfProjective n) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,preimage_id_eq,range_id,inter_univ,hopfProjectivePartialChart_overlap]
  intro z hz
  let f := fun x : HopfAffine n ↦ hopfAffineRatios n j (hopfAffineHom n i x)
  have h := hopfTransitionBase_contMDiff n i j ⟨z,hz⟩
  have h' : ContMDiffAt Iₕ Iₕ ∞ f z :=
    (contMDiffAt_subtype_iff (U := hopfOverlap n i j) (f := f) (x := ⟨z,hz⟩)).mp h
  exact (contMDiffAt_iff_contDiffAt.mp h').contDiffWithinAt

attribute [local instance] hopfProjectiveSmooth

theorem hopfProjectivization_contMDiff :
    ContMDiff Iₛ Iₕ ∞ (hopfProjectivization n) := by
  rw [contMDiff_iff_target]
  refine ⟨hopfProjection_continuous n,?_⟩
  intro q
  rw [extChartAt_coe,extChartAt_source]
  simp only [modelWithCornersSelf_coe,Function.id_comp]
  let i := Classical.choose (hopfAffineDomains_cover n q)
  let f : S → HopfAffine n := fun p ↦ hopfAffineRatios n i (complexCoordinates n p.val)
  change ContMDiffOn Iₛ Iₕ ∞ f ((hopfProjectivization n) ⁻¹' hopfAffineDomain n i)
  rw [← hopfTotalOpen_eq_preimage]
  intro p hp
  have h : ContMDiffAt Iₛ Iₕ ∞ f p :=
    (contMDiffAt_subtype_iff (U := hopfTotalOpen n i) (f := f) (x := ⟨p,hp⟩)).mp
      (hopfRatio_contMDiff n i ⟨p,hp⟩)
  exact h.contMDiffWithinAt

end CannasHarness.Smooth.Ch25Hopf
