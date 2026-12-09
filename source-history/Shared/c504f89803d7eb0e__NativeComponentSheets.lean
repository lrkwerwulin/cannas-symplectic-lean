import CannasHarness.NativeRefinedPatches

noncomputable section
open Set Filter Topology
namespace CannasHarness.NativeComponentSheets
open NativeRefinedPatches

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Points of the quotient are the actual connected components of each fiber. -/
def Components (f : X → Y) := Σ z : Y, range (connectedComponent : (f ⁻¹' {z}) → Set (f ⁻¹' {z}))

def project (f : X → Y) (x : X) : Components f :=
  ⟨f x, ⟨connectedComponent ⟨x,rfl⟩, ⟨⟨x,rfl⟩,rfl⟩⟩⟩

instance (f : X → Y) : TopologicalSpace (Components f) :=
  TopologicalSpace.coinduced (project f) inferInstance

def base (f : X → Y) (a : Components f) : Y := a.1

omit [TopologicalSpace Y] in
theorem project_surjective (f : X → Y) : Function.Surjective (project f) := by
  rintro ⟨z,C⟩
  obtain ⟨⟨x,hx⟩,hC⟩ := C.property
  have h : f x = z := hx
  subst z
  use x
  apply congrArg (Sigma.mk (f x))
  exact Subtype.ext hC

theorem base_continuous {f : X → Y} (hf : Continuous f) : Continuous (base f) := by
  rw [continuous_def]
  intro s hs
  exact isOpen_coinduced.mpr (hs.preimage hf)

omit [TopologicalSpace Y] in
private theorem project_at {f : X → Y} {z : Y} (x : f ⁻¹' {z}) :
    project f x.val = Sigma.mk z ⟨connectedComponent x, ⟨x,rfl⟩⟩ := by
  obtain ⟨x,hx⟩ := x
  have h : f x = z := hx
  subst z
  rfl

omit [TopologicalSpace Y] in
theorem project_eq_at {f : X → Y} {z : Y} (x x' : f ⁻¹' {z}) :
    project f x.val = project f x'.val ↔ connectedComponent x = connectedComponent x' := by
  rw [project_at x,project_at x']
  constructor
  · intro h
    have he := (Sigma.mk.inj_iff.mp h).2
    exact congrArg Subtype.val (eq_of_heq he)
  · intro h
    exact congrArg (Sigma.mk z) (Subtype.ext h)

/-- A patch containing precisely one component of every fiber over W
descends to an open sheet; this does not assume the projection is open. -/
theorem sheet {f : X → Y} (hf : Continuous f) (hfo : IsOpenMap f)
    {W : Set Y} (hW : IsOpen W) {U : Set X} (hU : IsOpen U)
    (h : ∀ z ∈ W, ∃ a : f ⁻¹' {z}, connectedComponent a =
      (Subtype.val : (f ⁻¹' {z}) → X) ⁻¹' U) :
    let S := project f '' (U ∩ f ⁻¹' W)
    IsOpen S ∧ Set.BijOn (base f) S W ∧
      ∀ O : Set (Components f), IsOpen O → IsOpen (base f '' (O ∩ S)) := by
  dsimp only
  have sat : project f ⁻¹' (project f '' (U ∩ f ⁻¹' W)) = U ∩ f ⁻¹' W := by
    apply subset_antisymm _ (subset_preimage_image _ _)
    rintro x ⟨x',⟨hx',hz'⟩,he⟩
    have hz : f x' = f x := congrArg (base f) he
    have hxW : f x ∈ W := hz ▸ hz'
    obtain ⟨a,ha⟩ := h (f x) hxW
    let b : f ⁻¹' {f x} := ⟨x',hz⟩
    let c : f ⁻¹' {f x} := ⟨x,rfl⟩
    have hab : b ∈ connectedComponent a := by rw [ha]; exact hx'
    have hbc := (project_eq_at (f := f) b c).mp he
    have hac : c ∈ connectedComponent a := by
      rw [connectedComponent_eq hab,hbc]
      exact mem_connectedComponent
    rw [ha] at hac
    exact ⟨hac,hxW⟩
  have hs : IsOpen (project f '' (U ∩ f ⁻¹' W)) := by
    apply isOpen_coinduced.mpr
    rw [sat]
    exact hU.inter (hW.preimage hf)
  refine ⟨hs,⟨?_,?_,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨x',hx',rfl⟩ e
    obtain ⟨a,ha⟩ := h (f x) hx.2
    let b : f ⁻¹' {f x} := ⟨x,rfl⟩
    let c : f ⁻¹' {f x} := ⟨x',e.symm⟩
    have hb : b ∈ connectedComponent a := by rw [ha]; exact hx.1
    have hc : c ∈ connectedComponent a := by rw [ha]; exact hx'.1
    exact (project_eq_at (f := f) b c).mpr ((connectedComponent_eq hb).symm.trans (connectedComponent_eq hc))
  · intro z hz
    obtain ⟨a,ha⟩ := h z hz
    have hau : a.val ∈ U := by
      have hm : a ∈ connectedComponent a := mem_connectedComponent
      rw [ha] at hm
      exact hm
    have he : f a.val = z := a.property
    have hj : a.val ∈ f ⁻¹' W := by change f a.val ∈ W; rwa [he]
    exact ⟨project f a.val, ⟨a.val,⟨hau,hj⟩,rfl⟩,he⟩
  · intro O hO
    have he : base f '' (O ∩ project f '' (U ∩ f ⁻¹' W)) =
        f '' ((project f ⁻¹' O) ∩ (U ∩ f ⁻¹' W)) := by
      ext z
      constructor
      · rintro ⟨_,⟨hO',x,hx,rfl⟩,rfl⟩
        exact ⟨x,⟨hO',hx⟩,rfl⟩
      · rintro ⟨x,⟨hO',hx⟩,rfl⟩
        exact ⟨project f x,⟨hO',x,hx,rfl⟩,rfl⟩
    rw [he]
    exact hfo _ ((isOpen_coinduced.mp hO).inter (hU.inter (hW.preimage hf)))

/-- The actual component quotient has an evenly covered neighborhood
around each base point, allowing the empty family outside the image. -/
theorem local_sheets [CompactSpace X] [T2Space X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (hfo : IsOpenMap f)
    (hB : HasFiberChartBasis f) (y : Y) :
    let I := range (connectedComponent : (f ⁻¹' {y}) → Set (f ⁻¹' {y}))
    ∃ W : Set Y, y ∈ W ∧ IsOpen W ∧
      ∃ S : I → Set (Components f),
        Pairwise (fun i j => Disjoint (S i) (S j)) ∧
        (⋃ i, S i) = base f ⁻¹' W ∧
        ∀ i, IsOpen (S i) ∧ Set.BijOn (base f) (S i) W ∧
          ∀ O : Set (Components f), IsOpen O → IsOpen (base f '' (O ∩ S i)) := by
  dsimp only
  obtain ⟨V,hV,_,hd,he⟩ := stable_actual_components f hf hfo hB y
  obtain ⟨W,hW,hWo,hy⟩ := mem_nhds_iff.mp he
  let S := fun i => project f '' (V i ∩ f ⁻¹' W)
  have hS i := sheet hf hfo hWo (hV i) (fun z hz => (hW hz).2 i)
  refine ⟨W,hy,hWo,S,?_,?_,hS⟩
  · intro i j hij
    rw [disjoint_left]
    rintro p ⟨x,hx,rfl⟩ ⟨x',hx',e⟩
    have hz : f x' = f x := congrArg (base f) e
    obtain ⟨a,ha⟩ := (hW hx.2).2 i
    let b : f ⁻¹' {f x} := ⟨x,rfl⟩
    let c : f ⁻¹' {f x} := ⟨x',hz⟩
    have hb : b ∈ connectedComponent a := by rw [ha]; exact hx.1
    have hc : c ∈ connectedComponent a := by
      rw [connectedComponent_eq hb, ((project_eq_at c b).mp e).symm]
      exact mem_connectedComponent
    rw [ha] at hc
    exact (disjoint_left.mp (hd hij)) hc hx'.1
  · ext p
    constructor
    · intro hp
      obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hp
      exact hx.2
    · intro hp
      obtain ⟨x,rfl⟩ := project_surjective f p
      obtain ⟨i,hi⟩ := mem_iUnion.mp ((hW hp).1 (show x ∈ f ⁻¹' {f x} from rfl))
      exact mem_iUnion.mpr ⟨i,x,⟨hi,hp⟩,rfl⟩

end CannasHarness.NativeComponentSheets
