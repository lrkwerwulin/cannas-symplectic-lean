import CannasHarness.Chapter28ActualOrbitSliceProductInverse
import Mathlib.Topology.Maps.Strict.Basic

/-! Openness of the actual saturated orbit map, from a true reduced
local product, without requiring the full G product to be injective. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology
namespace CannasHarness.Chapter28SectionSaturationOpenMap
variable {G X A N : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [TopologicalSpace A] [TopologicalSpace N]

/-- A genuine reduced-section local product makes G times an open slice
an open map, despite the nontrivial stabilizer in the full G parameter.
Only actual section continuity at its actual center is needed. -/
theorem isOpenMap_section_saturation (τ : A → G) (σ : N → X) (a0 : A)
    (hτ : ContinuousAt τ a0) (hτ0 : τ a0 = 1)
    (V : Set N) (hV : IsOpen V)
    (e : OpenPartialHomeomorph (A × N) X)
    (hCenter : ∀ v ∈ V, (a0,v) ∈ e.source)
    (hEq : EqOn e (fun z : A × N ↦ τ z.1 • σ z.2) e.source) :
    IsOpenMap (fun z : G × V ↦ z.1 • σ z.2.val) := by
  intro B hB
  let J : G × V → G × N := Prod.map id Subtype.val
  have hJ : IsOpenEmbedding J :=
    (IsOpenEmbedding.id (X := G)).prodMap hV.isOpenEmbedding_subtypeVal
  have hJB : IsOpen (J '' B) := hJ.isOpenMap _ hB
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨g,v⟩,hgv,rfl⟩
  let T : A × N → G × N := fun z ↦ (g*τ z.1,z.2)
  let W : Set (A × N) := interior (T ⁻¹' (J '' B)) ∩ e.source
  have hW : IsOpen W := isOpen_interior.inter e.open_source
  have hT : ContinuousAt T (a0,v.val) :=
    (continuousAt_const.mul (hτ.comp continuousAt_fst)).prodMk continuousAt_snd
  have htB : T (a0,v.val) ∈ J '' B := by
    refine ⟨(g,v),hgv,?_⟩
    change (g,v.val) = (g*τ a0,v.val)
    rw [hτ0,mul_one]
  have htW : (a0,v.val) ∈ W :=
    ⟨mem_interior_iff_mem_nhds.mpr (hT (hJB.mem_nhds htB)),hCenter v.val v.property⟩
  have hImage : IsOpen ((fun x : X ↦ g • x) '' (e '' W)) :=
    isOpenMap_smul g _ (e.isOpen_image_of_subset_source hW inter_subset_right)
  have hMem : g • σ v.val ∈ (fun x : X ↦ g • x) '' (e '' W) := by
    refine ⟨e (a0,v.val),⟨(a0,v.val),htW,rfl⟩,?_⟩
    rw [hEq (hCenter v.val v.property)]
    change g • (τ a0 • σ v.val) = _
    rw [hτ0,one_smul]
  apply mem_of_superset (hImage.mem_nhds hMem)
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  obtain ⟨b,hb,hbz⟩ := (interior_subset hz.1)
  refine ⟨b,hb,?_⟩
  have hg : b.1 = g*τ z.1 := congrArg Prod.fst hbz
  have hv : b.2.val = z.2 := congrArg Prod.snd hbz
  change b.1 • σ b.2.val = g • e z
  rw [hg,hv,hEq hz.2,mul_smul]

end CannasHarness.Chapter28SectionSaturationOpenMap
