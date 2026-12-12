import Mathlib.Topology.LocallyFinite

/-! Closed bad overlaps can be removed for a genuinely locally finite
family, even when the original closed section has no compactness. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 720000
noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

theorem locallyFinite_inter_bis {X A : Type*} [TopologicalSpace X] {C : A → Set X}
    (hC : LocallyFinite C) :
    LocallyFinite (fun a : A × A => C a.1 ∩ C a.2) := by
  intro x
  obtain ⟨V,hV,hVF⟩ := hC x
  refine ⟨V,hV,(hVF.prod hVF).subset ?_⟩
  rintro a ⟨z,hzC,hzV⟩
  exact ⟨⟨z,hzC.1,hzV⟩,⟨z,hzC.2,hzV⟩⟩

theorem locallyFinite_glue_near_section {X Z Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Z]
    {π : Z → X} (hπ : Continuous π) {s : X → Z} (hs : LeftInverse π s) (K : Set X)
    (U C : ι → Set X) (V : ι → Set Z) (f : ι → Z → Y) (fallback : Z → Y)
    (hU : ∀ j, IsOpen (U j)) (hC : ∀ j, IsClosed (C j)) (hLF : LocallyFinite C)
    (hUC : ∀ j, U j ⊆ C j) (hV : ∀ j, IsOpen (V j)) (hCover : K ⊆ ⋃ j, U j)
    (hZero : ∀ j, MapsTo s (U j) (V j))
    (hMeet : ∀ j k, ∃ W : Set Z, IsOpen W ∧ MapsTo s (C j ∩ C k) W ∧ EqOn (f j) (f k) W) :
    ∃ (D : Set Z) (F : Z → Y), IsOpen D ∧ MapsTo s K D ∧
      D ⊆ ⋃ j, π ⁻¹' (U j) ∩ V j ∧
      ∀ j, EqOn F (f j) (D ∩ (π ⁻¹' (U j) ∩ V j)) := by
  classical
  choose W hWo hWzero hWeq using hMeet
  let P : ι → Set Z := fun j => π ⁻¹' (U j) ∩ V j
  let Bad : ι × ι → Set Z := fun a => π ⁻¹' (C a.1 ∩ C a.2) ∩ (W a.1 a.2)ᶜ
  let D : Set Z := (⋃ j, P j) \ (⋃ a, Bad a)
  have hPo (j : ι) : IsOpen (P j) := ((hU j).preimage hπ).inter (hV j)
  have hBad : LocallyFinite Bad :=
    ((locallyFinite_inter_bis hLF).preimage_continuous hπ).subset fun _ => inter_subset_left
  have hBc (a : ι × ι) : IsClosed (Bad a) :=
    (((hC a.1).inter (hC a.2)).preimage hπ).inter (hWo a.1 a.2).isClosed_compl
  have hDo : IsOpen D := (isOpen_iUnion hPo).sdiff (hBad.isClosed_iUnion hBc)
  have hD0 : MapsTo s K D := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hCover hx)
    have xj : s x ∈ P j := by
      refine ⟨?_,hZero j hj⟩
      change π (s x) ∈ U j
      rwa [hs x]
    refine ⟨mem_iUnion.2 ⟨j,xj⟩,?_⟩
    rintro hbad
    obtain ⟨⟨a,b⟩,hab⟩ := mem_iUnion.mp hbad
    have hX : π (s x) ∈ C a ∩ C b := hab.1
    rw [hs x] at hX
    exact hab.2 (hWzero a b hX)
  let F : Z → Y := fun z => if h : ∃ j, z ∈ P j then f h.choose z else fallback z
  refine ⟨D,F,hDo,hD0,sdiff_subset,?_⟩
  intro j z hz
  have hJ : z ∈ P j := hz.2
  have hex : ∃ u, z ∈ P u := ⟨j,hJ⟩
  let k := hex.choose
  have hK : z ∈ P k := hex.choose_spec
  have hX : z ∈ π ⁻¹' (C k ∩ C j) := ⟨hUC k hK.1,hUC j hJ.1⟩
  have hW : z ∈ W k j := by
    by_contra hout
    exact hz.1.2 (mem_iUnion.2 ⟨(k,j),hX,hout⟩)
  change (if h : ∃ j, z ∈ P j then f h.choose z else fallback z) = f j z
  rw [dif_pos hex]
  exact hWeq k j hW

#print axioms locallyFinite_inter_bis
#print axioms locallyFinite_glue_near_section
end CannasHarness.Smooth.Ch06RiemannianCoordinates
