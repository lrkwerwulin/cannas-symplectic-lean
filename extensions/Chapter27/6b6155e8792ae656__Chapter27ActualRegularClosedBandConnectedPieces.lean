import CannasHarness.Chapter27ActualCriticalClosedBandConnectedPieces
import CannasHarness.Chapter27ActualCompactRegularBandProduct
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8200000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualFiniteLevelStack
open Ch27RegularBandProduct Ch27RegularBandLift Ch27ActualRegularChart
universe u
variable {M : Type u} [TopologicalSpace M]

/-- Actual closed regular band from a true readout-preserving product:
closed compact connected pieces are the images of the ORIGINAL
reference fiber components times the entire actual interval, and their
literal level intersections never mix reference components. -/
theorem actual_regular_band_product_yields_layer [CompactSpace M] [T2Space M]
    (f : M → ℝ) (hf : Continuous f) (a b : ℝ) (hab : a≤b)
    [Finite (ConnectedComponents {x : M | f x=a})]
    (H : ({x : M | f x=a} × Icc a b) ≃ₜ {x : M | f x∈Icc a b})
    (hH : ∀ y, f (H y).1=y.2.1) :
    Nonempty (ActualClosedBandLayer f a b) := by
  classical
  let X := {x : M | f x=a}
  let J := ConnectedComponents X
  let T := Icc a b
  let B := {x : M | f x∈T}
  let K (i : J) := ConnectedComponents.mk ⁻¹' ({i} : Set J)
  let F : X × T → M := Subtype.val ∘ H
  have hFc : Continuous F := continuous_subtype_val.comp H.continuous
  have hFi : Injective F := Subtype.val_injective.comp H.injective
  let C (i : J) := F '' (K i ×ˢ (univ : Set T))
  have hX : IsClosed X := isClosed_singleton.preimage hf
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hX.isCompact
  letI : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp (isConnected_Icc hab)
  have hK (i : J) : IsClosed (K i) ∧ IsConnected (K i) := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
    change (IsClosed ((ConnectedComponents.mk) ⁻¹' {ConnectedComponents.mk x}) ∧
      IsConnected ((ConnectedComponents.mk) ⁻¹' {ConnectedComponents.mk x}))
    rw [connectedComponents_preimage_singleton]
    exact ⟨isClosed_connectedComponent,isConnected_connectedComponent⟩
  have hCc (i : J) : IsClosed (C i) :=
    ((((hK i).1.isCompact).prod isCompact_univ).image hFc).isClosed
  have hCco (i : J) : IsConnected (C i) :=
    (((hK i).2.prod isConnected_univ).image F hFc.continuousOn)
  have hD : Pairwise (Disjoint on C) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro q ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have he' : y=x := hFi he
    rw [he'] at hy
    exact hij ((mem_singleton_iff.mp hx.1).symm.trans (mem_singleton_iff.mp hy.1))
  have hCov : (⋃ i, C i) = f ⁻¹' T := by
    ext q
    constructor
    · intro hq
      obtain ⟨i,z,_hz,rfl⟩ := mem_iUnion.mp hq
      exact (H z).2
    · intro hq
      obtain ⟨z,hz⟩ := H.surjective ⟨q,hq⟩
      let i := ConnectedComponents.mk z.1
      exact mem_iUnion.mpr ⟨i,⟨z,⟨mem_singleton_iff.mpr rfl,mem_univ _⟩,congrArg Subtype.val hz⟩⟩
  refine ⟨⟨J,inferInstance,C,hCc,hCco,hD,hCov,?_⟩⟩
  intro i t ht
  let s : T := ⟨t,ht⟩
  have hEq : C i ∩ f ⁻¹' {t} = F '' (K i ×ˢ {s}) := by
    ext q
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hq⟩
      have hz2 : z.2=s :=
        Subtype.ext ((hH z).symm.trans (mem_singleton_iff.mp hq))
      exact ⟨z,⟨hz.1,mem_singleton_iff.mpr hz2⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨⟨z,⟨hz.1,mem_univ _⟩,rfl⟩,?_⟩
      have he : z.2=s := mem_singleton_iff.mp hz.2
      exact mem_singleton_iff.mpr ((hH z).trans (congrArg Subtype.val he))
  exact Or.inr (hEq ▸ (((hK i).2.prod isConnected_singleton).image F hFc.continuousOn))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The true scalar regularity assumptions alone supply actual
closed regular layer pieces; no finite component-census or product
hypothesis remains. -/
theorem actual_compact_regular_band_has_closed_connected_layer (f : M → ℝ)
    (hf : ContMDiff IE IR ∞ f) (a b : ℝ) (hab : a≤b)
    (hreg : ∀ x : M, f x∈Icc a b → mfderiv IE IR f x≠0) :
    Nonempty (ActualClosedBandLayer f a b) := by
  let K := f ⁻¹' ({a} : Set ℝ)
  have hB (q : M) (hq : q∈K) (A : Set M) (hA : IsOpen A) (hqA : q∈A) :
      ∃ W : Set M, IsOpen W ∧ q∈W ∧ W⊆A ∧ IsPathConnected (W∩K) := by
    have hqa : f q=a := mem_singleton_iff.mp hq
    have hqBand : f q∈Icc a b := by rw [hqa]; exact ⟨le_rfl,hab⟩
    obtain ⟨W,hW,hqW,hWA,_hProf,δ,hδ,H⟩ :=
      exists_actual_regular_local_level_topology f hf q (hreg q hqBand) A hA hqA
    refine ⟨W,hW,hqW,hWA,H a ?_⟩
    simpa only [hqa,sub_self,abs_zero] using hδ
  have hFin : Finite (ConnectedComponents K) :=
    (actual_closed_fiber_finite_clopen_components K (isClosed_singleton.preimage hf.continuous) hB).1
  letI : Finite (ConnectedComponents {x : M | f x=a}) := hFin
  obtain ⟨P,hP,_hP'⟩ := exists_actual_compact_regular_band_product f hf a b hab hreg
  exact actual_regular_band_product_yields_layer f hf.continuous a b hab P hP

#print axioms actual_regular_band_product_yields_layer
#print axioms actual_compact_regular_band_has_closed_connected_layer
end CannasHarness.Smooth.Ch27ActualFiniteLevelStack
