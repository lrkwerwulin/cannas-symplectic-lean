import CannasHarness.NativeCompactFiberComponents

noncomputable section
open Set Filter Topology
namespace CannasHarness.NativeFiberOverlap

variable {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def Overlap (F : Set X) (U : I → Set X) (i j : I) : Prop :=
  (F ∩ (U i ∩ U j)).Nonempty

theorem central_chain {F : Set X} {U : I → Set X} (hF : IsPreconnected F)
    (ho : ∀ i, IsOpen (U i)) (hc : F ⊆ ⋃ i, U i)
    (hn : ∀ i, (F ∩ U i).Nonempty) (i j : I) :
    Relation.ReflTransGen (Overlap F U) i j := by
  classical
  let R := Relation.ReflTransGen (Overlap F U) i
  by_contra hj
  have hj' : ¬ R j := hj
  let A := ⋃ k : {k // R k}, U k.val
  let B := ⋃ k : {k // ¬ R k}, U k.val
  have hAB : F ⊆ A ∪ B := by
    intro z hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hc hz)
    by_cases h : R k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k,h⟩,hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,h⟩,hk⟩)
  obtain ⟨a,ha,hai⟩ := hn i
  obtain ⟨b,hb,hbj⟩ := hn j
  have ha' : (F ∩ A).Nonempty := ⟨a,ha,mem_iUnion.mpr ⟨⟨i,Relation.ReflTransGen.refl⟩,hai⟩⟩
  have hb' : (F ∩ B).Nonempty := ⟨b,hb,mem_iUnion.mpr ⟨⟨j,hj'⟩,hbj⟩⟩
  obtain ⟨z,hz,hza,hzb⟩ := hF A B (isOpen_iUnion fun k => ho k.val)
    (isOpen_iUnion fun k => ho k.val) hAB ha' hb'
  obtain ⟨k,hk⟩ := mem_iUnion.mp hza
  obtain ⟨l,hl⟩ := mem_iUnion.mp hzb
  exact l.property (k.property.tail ⟨z,hz,hk,hl⟩)

theorem connected_slices_union {F : Set X} {U : I → Set X} [Nonempty I]
    (hp : ∀ i, IsPathConnected (F ∩ U i))
    (hchain : ∀ i j, Relation.ReflTransGen (Overlap F U) i j) :
    IsPathConnected (F ∩ ⋃ i, U i) := by
  classical
  have hsub (i : I) : F ∩ U i ⊆ F ∩ ⋃ i, U i :=
    fun _ h => ⟨h.1,mem_iUnion.mpr ⟨i,h.2⟩⟩
  let i₀ : I := Classical.choice inferInstance
  obtain ⟨z,hz⟩ := (hp i₀).nonempty
  refine ⟨z,hsub i₀ hz,?_⟩
  intro w hw
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw.2
  have aux : ∀ {k}, Relation.ReflTransGen (Overlap F U) i₀ k →
      ∀ y ∈ F ∩ U k, JoinedIn (F ∩ ⋃ i, U i) z y := by
    intro k hk
    induction hk with
    | refl =>
      intro y hy
      exact ((hp i₀).joinedIn z hz y hy).mono (hsub i₀)
    | @tail k l _ hkl ih =>
      intro y hy
      obtain ⟨a,ha,hak,hal⟩ := hkl
      exact (ih a ⟨ha,hak⟩).trans (((hp l).joinedIn a ⟨ha,hal⟩ y hy).mono (hsub l))
  exact aux (hchain i₀ j) w ⟨hw.1,hj⟩

theorem eventually_preserves_overlaps [Finite I] {f : X → Y} {y : Y}
    (hf : IsOpenMap f) {U : I → Set X} (ho : ∀ i, IsOpen (U i)) :
    ∀ᶠ z in 𝓝 y, ∀ i j, Overlap (f ⁻¹' {y}) U i j → Overlap (f ⁻¹' {z}) U i j := by
  let T := {p : I × I // Overlap (f ⁻¹' {y}) U p.1 p.2}
  let V (e : T) := f '' (U e.val.1 ∩ U e.val.2)
  have hV (e : T) : IsOpen (V e) := hf _ ((ho e.val.1).inter (ho e.val.2))
  have hmem : y ∈ ⋂ e, V e := by
    apply mem_iInter.mpr
    intro e
    obtain ⟨a,ha,haU⟩ := e.property
    exact ⟨a,haU,ha⟩
  filter_upwards [(isOpen_iInter_of_finite hV).mem_nhds hmem] with z hz i j hij
  obtain ⟨a,haU,haz⟩ := mem_iInter.mp hz (⟨(i,j),hij⟩ : T)
  exact ⟨a,haz,haU⟩

/-- A fixed finite family of open charts covering a central component
continues to give a single path-connected piece in nearby fibers, provided
the individual slices stay path-connected there. -/
theorem eventually_pathConnected_patch [Finite I] [Nonempty I]
    {f : X → Y} {y : Y} (hf : IsOpenMap f) {C : Set X}
    (hCy : C ⊆ f ⁻¹' {y}) (hC : IsPreconnected C)
    {U : I → Set X} (ho : ∀ i, IsOpen (U i)) (hc : C ⊆ ⋃ i, U i)
    (hn : ∀ i, (C ∩ U i).Nonempty)
    (hp : ∀ᶠ z in 𝓝 y, ∀ i, IsPathConnected (f ⁻¹' {z} ∩ U i)) :
    ∀ᶠ z in 𝓝 y, IsPathConnected (f ⁻¹' {z} ∩ ⋃ i, U i) := by
  filter_upwards [eventually_preserves_overlaps (y := y) hf ho, hp] with z hz hzp
  apply connected_slices_union hzp
  intro i j
  have hk := central_chain hC ho hc hn i j
  induction hk with
  | refl => exact Relation.ReflTransGen.refl
  | @tail k l _ hkl ih =>
    apply ih.tail
    apply hz k l
    obtain ⟨a,ha,haU⟩ := hkl
    exact ⟨a,hCy ha,haU⟩

end CannasHarness.NativeFiberOverlap
