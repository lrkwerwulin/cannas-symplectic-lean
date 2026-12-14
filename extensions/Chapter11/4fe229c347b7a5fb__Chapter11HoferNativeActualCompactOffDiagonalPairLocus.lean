import CannasHarness.Chapter11HoferNativeLemma20ActualRadialRoundEmbedding

/-! For a compact source, actual local injectivity gives a genuine
open neighborhood of the whole diagonal. The off-diagonal equal
pairs lie outside it, which is why they form a compact set. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
noncomputable section
open Set Function Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
variable {X Y : Type*}

def nativeHoferOffDiagonalEqualPairs (K : Set X) (f : X→Y) : Set (X×X) :=
  {q|q.1∈K ∧ q.2∈K ∧ q.1≠q.2 ∧ f q.1=f q.2}

theorem native_hofer_actual_compact_off_diagonal_pairs_and_open_diagonal_exclusion
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {f : X→Y} (hf : ContinuousOn f K)
    (hLocal : ∀ x∈K,∃ U : Set X,IsOpen U ∧ x∈U ∧ InjOn f (K∩U)) :
    ∃ G : Set (X×X),IsOpen G ∧ (∀ x∈K,(x,x)∈G) ∧
      Disjoint (nativeHoferOffDiagonalEqualPairs K f) G ∧
      IsCompact (nativeHoferOffDiagonalEqualPairs K f) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hC (x : K) : ∃ U : Set X,IsOpen U ∧ x.val∈U ∧ InjOn f (K∩U) := hLocal x.val x.prop
  choose U hO hSelf hInj using hC
  let G := ⋃ x : K,U x×ˢU x
  have hGo : IsOpen G := isOpen_iUnion (fun x=>(hO x).prod (hO x))
  have hDiag (x : X) (hx : x∈K) : (x,x)∈G :=
    mem_iUnion.mpr ⟨⟨x,hx⟩,hSelf ⟨x,hx⟩,hSelf ⟨x,hx⟩⟩
  have hDisj : Disjoint (nativeHoferOffDiagonalEqualPairs K f) G := by
    apply Set.disjoint_left.mpr
    intro q hq hqG
    obtain ⟨x,hx⟩ := mem_iUnion.mp hqG
    exact hq.2.2.1 (hInj x ⟨hq.1,hx.1⟩ ⟨hq.2.1,hx.2⟩ hq.2.2.2)
  let j : K×K→X×X := fun q=>(q.1.val,q.2.val)
  let F : K→Y := fun z=>f z.val
  have hF : Continuous F := continuousOn_iff_continuous_restrict.mp hf
  have hJ : Continuous j :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  let S : Set (K×K) := {q|F q.1=F q.2}∩(j ⁻¹' G)ᶜ
  have hS : IsCompact S :=
    ((isClosed_eq (hF.comp continuous_fst) (hF.comp continuous_snd)).inter
      (hGo.preimage hJ).isClosed_compl).isCompact
  have hImage : j '' S=nativeHoferOffDiagonalEqualPairs K f := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      refine ⟨p.1.prop,p.2.prop,?_,hp.1⟩
      intro he
      change p.1.val=p.2.val at he
      apply hp.2
      change (p.1.val,p.2.val)∈G
      rw [he]
      exact hDiag p.2.val p.2.prop
    · intro hq
      let p : K×K := (⟨q.1,hq.1⟩,⟨q.2,hq.2.1⟩)
      exact ⟨p,⟨hq.2.2.2,Set.disjoint_left.mp hDisj hq⟩,rfl⟩
  exact ⟨G,hGo,hDiag,hDisj,hImage ▸ hS.image hJ⟩

theorem native_hofer_actual_off_diagonal_pairs_finite_of_compact_and_local_isolation
    [TopologicalSpace X] {K : Set X} {f : X→Y}
    (hK : IsCompact (nativeHoferOffDiagonalEqualPairs K f))
    (hLoc : ∀ p∈nativeHoferOffDiagonalEqualPairs K f,∃ U : Set (X×X),
      IsOpen U ∧ p∈U ∧ ∀ q∈U,q∈nativeHoferOffDiagonalEqualPairs K f→q=p) :
    (nativeHoferOffDiagonalEqualPairs K f).Finite := by
  apply hK.finite
  rw [isDiscrete_iff_forall_exists_isOpen]
  intro p hp
  obtain ⟨U,hU,hpU,hOnly⟩ := hLoc p hp
  refine ⟨U,hU,?_⟩
  apply le_antisymm
  · intro q hq
    exact mem_singleton_iff.mpr (hOnly q hq.1 hq.2)
  · intro q hq
    rw [mem_singleton_iff.mp hq]
    exact ⟨hpU,hp⟩

theorem native_hofer_actual_off_diagonal_pairs_avoid_both_isolated_collar_preimages
    {K A : Set X} {f : X→Y} (hA : InjOn f A)
    (hIso : K∩f ⁻¹' (f '' A)=A) (q : X×X) (hq : q∈nativeHoferOffDiagonalEqualPairs K f) :
    q.1∉A ∧ q.2∉A := by
  constructor
  · intro hqA
    have hy : q.2∈K∩f ⁻¹' (f '' A) := ⟨hq.2.1,⟨q.1,hqA,hq.2.2.2⟩⟩
    rw [hIso] at hy
    exact hq.2.2.1 (hA hqA hy hq.2.2.2)
  · intro hqA
    have hx : q.1∈K∩f ⁻¹' (f '' A) := ⟨hq.1,⟨q.2,hqA,hq.2.2.2.symm⟩⟩
    rw [hIso] at hx
    exact hq.2.2.1 (hA hx hqA hq.2.2.2)

theorem native_hofer_actual_off_diagonal_pair_image_is_exact_double_value_set
    (K : Set X) (f : X→Y) :
    (fun q : X×X=>f q.1) '' nativeHoferOffDiagonalEqualPairs K f =
      {w|∃ x∈K,∃ y∈K,x≠y ∧ f x=w ∧ f y=w} := by
  ext w
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.1,hq.1,q.2,hq.2.1,hq.2.2.1,rfl,hq.2.2.2.symm⟩
  · rintro ⟨x,hx,y,hy,hne,hxW,hyW⟩
    exact ⟨(x,y),⟨hx,hy,hne,hxW.trans hyW.symm⟩,hxW⟩

#print axioms native_hofer_actual_compact_off_diagonal_pairs_and_open_diagonal_exclusion
#print axioms native_hofer_actual_off_diagonal_pairs_finite_of_compact_and_local_isolation
#print axioms native_hofer_actual_off_diagonal_pairs_avoid_both_isolated_collar_preimages
#print axioms native_hofer_actual_off_diagonal_pair_image_is_exact_double_value_set
end CannasHarness.Smooth.Ch11HoferNativeIntersection
