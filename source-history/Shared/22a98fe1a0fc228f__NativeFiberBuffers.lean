import CannasHarness.NativeFiberOverlap
import Mathlib.Topology.Separation.Regular

noncomputable section
open Set Filter Topology
namespace CannasHarness.NativeFiberBuffers
open NativeCompactFiberComponents

variable {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A finite family of disjoint closed sets in a normal space can be
simultaneously enclosed in pairwise disjoint open neighborhoods. -/
theorem exists_disjoint_open_buffers [Finite I] [NormalSpace X]
    (C : I → Set X) (hc : ∀ i, IsClosed (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) :
    ∃ U : I → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, C i ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  classical
  have h (i j : I) : ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧
      C i ⊆ A ∧ C j ⊆ B ∧ (i ≠ j → Disjoint A B) := by
    by_cases hij : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
        fun hn => (hn hij).elim⟩
    · obtain ⟨A,B,hA,hB,hi,hj,hAB⟩ := normal_separation (hc i) (hc j) (hd hij)
      exact ⟨A,B,hA,hB,hi,hj,fun _ => hAB⟩
  choose A B hA hB hCA hCB hSep using h
  let U (i : I) := ⋂ j, A i j ∩ B j i
  refine ⟨U,fun i => isOpen_iInter_of_finite (fun j => (hA i j).inter (hB j i)),
    fun i x hx => mem_iInter.mpr (fun j => ⟨hCA i j hx,hCB j i hx⟩),?_⟩
  intro i j hij
  exact (hSep i j hij).mono
    (fun _ hz => (mem_iInter.mp hz j).1) (fun _ hz => (mem_iInter.mp hz i).2)

theorem fiber_patch_eq_connectedComponent {F : Set X} {U : I → Set X}
    (ho : ∀ i, IsOpen (U i)) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hc : F ⊆ ⋃ i, U i) {i : I} (hp : IsPathConnected (F ∩ U i))
    (x : F) (hx : x.val ∈ U i) :
    connectedComponent x = (Subtype.val : F → X) ⁻¹' U i := by
  let S := (Subtype.val : F → X) ⁻¹' U i
  have hS : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp ?_, (ho i).preimage continuous_subtype_val⟩
    have he : Sᶜ = ⋃ j : {j // j ≠ i}, (Subtype.val : F → X) ⁻¹' U j.val := by
      ext z
      constructor
      · intro hz
        obtain ⟨j,hj⟩ := mem_iUnion.mp (hc z.property)
        have hji : j ≠ i := by
          intro e
          subst j
          exact hz hj
        exact mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩
      · intro hz hi
        obtain ⟨j,hj⟩ := mem_iUnion.mp hz
        exact (disjoint_left.mp (hd j.property)) hj hi
    rw [he]
    exact isOpen_iUnion fun j => (ho j.val).preimage continuous_subtype_val
  refine Subset.antisymm (hS.connectedComponent_subset hx) ?_
  intro z hz
  exact pathComponent_subset_component x ((joinedIn_iff_joined x.property z.property).mp
    ((hp.joinedIn x.val ⟨x.property,hx⟩ z.val ⟨z.property,hz⟩).mono inter_subset_left))

/-- Once the disjoint source-open patches have path-connected nearby
slices, closedness rules out new components not meeting the patches. -/
theorem eventually_exact_components {f : X → Y} {y : Y} (hf : IsClosedMap f)
    {U : I → Set X} (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hc : f ⁻¹' {y} ⊆ ⋃ i, U i)
    (hp : ∀ᶠ z in 𝓝 y, ∀ i, IsPathConnected (f ⁻¹' {z} ∩ U i)) :
    ∀ᶠ z in 𝓝 y,
      (f ⁻¹' {z} ⊆ ⋃ i, U i) ∧
      ∀ i, ∃ x : (f ⁻¹' {z}),
        connectedComponent x = (Subtype.val : (f ⁻¹' {z}) → X) ⁻¹' U i := by
  obtain ⟨W,hW,hy,hsub⟩ := exists_open_target_preimage_subset f hf y _ (isOpen_iUnion ho) hc
  filter_upwards [hW.mem_nhds hy,hp] with z hz hzp
  have hcov : f ⁻¹' {z} ⊆ ⋃ i, U i := by
    intro a ha
    have he : f a = z := ha
    exact hsub (show f a ∈ W from he.symm ▸ hz)
  refine ⟨hcov,fun i => ?_⟩
  obtain ⟨a,ha,hau⟩ := (hzp i).nonempty
  exact ⟨⟨a,ha⟩, fiber_patch_eq_connectedComponent ho hd hcov (hzp i) ⟨a,ha⟩ hau⟩

end CannasHarness.NativeFiberBuffers
