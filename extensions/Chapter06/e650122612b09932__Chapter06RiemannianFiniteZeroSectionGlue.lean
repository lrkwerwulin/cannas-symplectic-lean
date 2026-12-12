import Mathlib.Topology.Compactness.Compact

/-! Finite zero-section gluing. Removing closed bad overlap regions
makes it possible to glue local maps that initially agree only on
open neighborhoods of the shared zero section. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

theorem finite_glue_near_section {X Z Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Z] [Finite ι]
    {π : Z → X} (hπ : Continuous π) {s : X → Z} (hs : LeftInverse π s) (K : Set X)
    (U C : ι → Set X) (V : ι → Set Z) (f : ι → Z → Y) (fallback : Z → Y)
    (hU : ∀ j, IsOpen (U j)) (hC : ∀ j, IsClosed (C j)) (hUC : ∀ j, U j ⊆ C j)
    (hV : ∀ j, IsOpen (V j)) (hCover : K ⊆ ⋃ j, U j)
    (hZero : ∀ j, MapsTo s (U j) (V j))
    (hMeet : ∀ j k, ∃ W : Set Z, IsOpen W ∧ MapsTo s (C j ∩ C k) W ∧ EqOn (f j) (f k) W) :
    ∃ (D : Set Z) (F : Z → Y), IsOpen D ∧ MapsTo s K D ∧
      D ⊆ ⋃ j, π ⁻¹' (U j) ∩ V j ∧
      ∀ j, EqOn F (f j) (D ∩ (π ⁻¹' (U j) ∩ V j)) := by
  classical
  choose W hWo hWzero hWeq using hMeet
  let P : ι → Set Z := fun j => π ⁻¹' (U j) ∩ V j
  let Bad : ι → ι → Set Z := fun j k => (π ⁻¹' (C j ∩ C k)) ∩ (W j k)ᶜ
  let AllBad : Set Z := ⋃ j, ⋃ k, Bad j k
  let D : Set Z := (⋃ j, P j) \ AllBad
  have hPo : ∀ j, IsOpen (P j) := fun j => ((hU j).preimage hπ).inter (hV j)
  have hBc : ∀ j k, IsClosed (Bad j k) :=
    fun j k => (((hC j).inter (hC k)).preimage hπ).inter (hWo j k).isClosed_compl
  have hBo : IsClosed AllBad := isClosed_iUnion_of_finite (fun j => isClosed_iUnion_of_finite (hBc j))
  have hDo : IsOpen D := (isOpen_iUnion hPo).sdiff hBo
  have hD0 : MapsTo s K D := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hCover hx)
    refine ⟨mem_iUnion.2 ⟨j,⟨?_,hZero j hj⟩⟩,?_⟩
    · change π (s x) ∈ U j
      rwa [hs x]
    · rintro hbad
      obtain ⟨a,ha⟩ := mem_iUnion.mp hbad
      obtain ⟨b,hb⟩ := mem_iUnion.mp ha
      have hX : π (s x) ∈ C a ∩ C b := hb.1
      rw [hs x] at hX
      exact hb.2 (hWzero a b hX)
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
    exact hz.1.2 (mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨j,hX,hout⟩⟩)
  change (if h : ∃ j, z ∈ P j then f h.choose z else fallback z) = f j z
  rw [dif_pos hex]
  exact hWeq k j hW

#print axioms finite_glue_near_section
end CannasHarness.Smooth.Ch06RiemannianCoordinates
