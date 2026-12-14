import CannasHarness.Chapter11HoferNativeActualCommonTargetDifference

/-! Uniform exclusion on the original compact collision-parameter
domain and exact gluing of local existent unique branches. Neither
step supplies local branches by assumption about cardinalities. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Function Filter Topology
open scoped Topology Filter
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection

variable {T X Z : Type*}
  [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z]

def nativeHoferMixedTimeCoincidence (K : Set X) (f g : T×X→Z) (t : T) : Set X :=
  {x|x∈K ∧ f (t,x)=g (t,x)}

theorem native_hofer_actual_uniform_nearby_time_separation_of_compact_source
    {t₀ : T} {I : Set T} {K : Set X} {f g : T×X→Z}
    (hI : IsOpen I) (ht₀ : t₀∈I) (hK : IsCompact K)
    (hf : ContinuousOn f (I×ˢK)) (hg : ContinuousOn g (I×ˢK))
    (hSep : ∀ p∈K,f (t₀,p)≠g (t₀,p)) :
    ∃ V : Set T,IsOpen V ∧ t₀∈V ∧ V⊆I ∧ ∀ t∈V,∀ p∈K,f (t,p)≠g (t,p) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let D : Set (T×K) := I×ˢuniv
  let j : T×K→T×X := fun q=>(q.1,q.2.val)
  let H : T×K→Z×Z := fun q=>(f (j q),g (j q))
  let W := D∩H ⁻¹' (diagonal Z)ᶜ
  have hj : Continuous j := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hjm : MapsTo j D (I×ˢK) := fun q hq=>⟨hq.1,q.2.prop⟩
  have hH : ContinuousOn H D := ((hf.comp hj.continuousOn hjm).prodMk (hg.comp hj.continuousOn hjm))
  have hW : IsOpen W := hH.isOpen_inter_preimage (hI.prod isOpen_univ) isClosed_diagonal.isOpen_compl
  have hBase : ({t₀}:Set T)×ˢ(univ:Set K)⊆W := by
    intro q hq
    have ht : q.1=t₀ := mem_singleton_iff.mp hq.1
    refine ⟨⟨ht ▸ ht₀,mem_univ _⟩,?_⟩
    change f (q.1,q.2.val)≠g (q.1,q.2.val)
    rw [ht]
    exact hSep q.2.val q.2.prop
  obtain ⟨V,Q,hV,_,htQ,hQ,hVQ⟩ :=
    generalized_tube_lemma (isCompact_singleton (x:=t₀)) isCompact_univ hW hBase
  refine ⟨V∩I,hV.inter hI,⟨htQ (mem_singleton t₀),ht₀⟩,inter_subset_right,?_⟩
  intro t hti p hp
  have hT : (t,(⟨p,hp⟩:K))∈W := hVQ ⟨hti.1,hQ (mem_univ _)⟩
  exact hT.2

theorem native_hofer_actual_no_new_mixed_pairs_outside_original_open_windows
    {t₀ : T} {I : Set T} {K U : Set X} {f g : T×X→Z}
    (hI : IsOpen I) (ht₀ : t₀∈I) (hK : IsCompact K) (hU : IsOpen U)
    (hf : ContinuousOn f (I×ˢK)) (hg : ContinuousOn g (I×ˢK))
    (hBase : nativeHoferMixedTimeCoincidence K f g t₀⊆U) :
    ∃ V : Set T,IsOpen V ∧ t₀∈V ∧ V⊆I ∧
      ∀ t∈V,nativeHoferMixedTimeCoincidence K f g t⊆U := by
  let K' := K∩Uᶜ
  have hK' : IsCompact K' := hK.inter_right hU.isClosed_compl
  have hm : I×ˢK'⊆I×ˢK := fun _ h=>⟨h.1,h.2.1⟩
  have hNot (x : X) (hx : x∈K') : f (t₀,x)≠g (t₀,x) :=
    fun h=>hx.2 (hBase ⟨hx.1,h⟩)
  obtain ⟨V,hV,hV₀,hVI,hSep⟩ := native_hofer_actual_uniform_nearby_time_separation_of_compact_source
    hI ht₀ hK' (hf.mono hm) (hg.mono hm) hNot
  refine ⟨V,hV,hV₀,hVI,?_⟩
  intro t ht p hp
  by_contra h
  exact hSep t ht p ⟨hp.1,h⟩ hp.2

theorem native_hofer_actual_finite_local_branches_glue_without_new_mixed_pairs
    [T2Space X] {t₀ : T} {I : Set T} {K : Set X} {f g : T×X→Z}
    (hI : IsOpen I) (ht₀ : t₀∈I) (hK : IsCompact K)
    (hf : ContinuousOn f (I×ˢK)) (hg : ContinuousOn g (I×ˢK))
    (hFinite : (nativeHoferMixedTimeCoincidence K f g t₀).Finite)
    (hLocal : ∀ p : nativeHoferMixedTimeCoincidence K f g t₀,
      ∃ (V : Set T) (U : Set X) (γ : T→X),IsOpen V ∧ t₀∈V ∧ IsOpen U ∧ p.val∈U ∧
        ContinuousOn γ V ∧ γ t₀=p.val ∧
        ∀ t∈V,γ t∈U ∧ ∀ q∈U,(q∈nativeHoferMixedTimeCoincidence K f g t↔q=γ t)) :
    let S := nativeHoferMixedTimeCoincidence K f g
    ∃ (V : Set T) (γ : S t₀→T→X),IsOpen V ∧ t₀∈V ∧ V⊆I ∧
      (∀ p,ContinuousOn (γ p) V ∧ γ p t₀=p.val) ∧
      ∀ t∈V,∃ e : S t₀ ≃ S t,(∀ p,(e p).val=γ p t) ∧
        (S t).Finite ∧ Nat.card (S t)=Nat.card (S t₀) := by
  classical
  let S := nativeHoferMixedTimeCoincidence K f g
  letI : Finite (S t₀) := hFinite.to_subtype
  choose V U γ hVo hV₀ hUo hpU hγ h0 hBr using hLocal
  obtain ⟨A,hA,hDis⟩ := hFinite.t2_separation
  let Ui (p : S t₀) := A p.val∩U p
  let Vi (p : S t₀) := V p∩(γ p) ⁻¹' A p.val
  have hUio (p : S t₀) : IsOpen (Ui p) := (hA p.val).2.inter (hUo p)
  have hUip (p : S t₀) : p.val∈Ui p := ⟨(hA p.val).1,hpU p⟩
  have hVio (p : S t₀) : IsOpen (Vi p) :=
    (hγ p).isOpen_inter_preimage (hVo p) (hA p.val).2
  have hVi₀ (p : S t₀) : t₀∈Vi p := ⟨hV₀ p,h0 p ▸ (hA p.val).1⟩
  let W := ⋃ p : S t₀,Ui p
  have hWo : IsOpen W := isOpen_iUnion hUio
  have hW : S t₀⊆W := fun p hp=>mem_iUnion.mpr ⟨⟨p,hp⟩,hUip ⟨p,hp⟩⟩
  obtain ⟨N,hNo,hN₀,hNI,hCover⟩ := native_hofer_actual_no_new_mixed_pairs_outside_original_open_windows
    hI ht₀ hK hWo hf hg hW
  have hEvt : ∀ᶠ t in 𝓝 t₀,∀ p : S t₀,t∈Vi p :=
    eventually_all.2 (fun p=>(hVio p).mem_nhds (hVi₀ p))
  obtain ⟨M,hMAll,hMo,hM₀⟩ := mem_nhds_iff.mp hEvt
  let L := N∩M
  refine ⟨L,γ,hNo.inter hMo,⟨hN₀,hM₀⟩,inter_subset_left.trans hNI,?_,?_⟩
  · intro p
    exact ⟨(hγ p).mono (fun _ ht=>(hMAll ht.2 p).1),h0 p⟩
  · intro t ht
    have hMem (p : S t₀) : γ p t∈Ui p :=
      ⟨(hMAll ht.2 p).2,(hBr p t (hMAll ht.2 p).1).1⟩
    let e₀ : S t₀→S t := fun p=>⟨γ p t,
      ((hBr p t (hMAll ht.2 p).1).2 (γ p t) (hMem p).2).mpr rfl⟩
    have hInj : Injective e₀ := by
      intro p q he
      by_contra hn
      have hPQ : p.val≠q.val := fun hv=>hn (Subtype.ext hv)
      have hD := hDis p.prop q.prop hPQ
      have he' : γ p t=γ q t := congrArg Subtype.val he
      exact Set.disjoint_left.mp hD (hMem p).1 (he'.symm ▸ (hMem q).1)
    have hSurj : Surjective e₀ := by
      intro q
      obtain ⟨p,hp⟩ := mem_iUnion.mp (hCover t ht.1 q.prop)
      have he := ((hBr p t (hMAll ht.2 p).1).2 q.val hp.2).mp q.prop
      exact ⟨p,Subtype.ext he.symm⟩
    let e := Equiv.ofBijective e₀ ⟨hInj,hSurj⟩
    exact ⟨e,fun _=>rfl,Finite.of_surjective e e.surjective,(Nat.card_congr e).symm⟩

#print axioms native_hofer_actual_uniform_nearby_time_separation_of_compact_source
#print axioms native_hofer_actual_no_new_mixed_pairs_outside_original_open_windows
#print axioms native_hofer_actual_finite_local_branches_glue_without_new_mixed_pairs
end CannasHarness.Smooth.Ch11HoferNativeIntersection
