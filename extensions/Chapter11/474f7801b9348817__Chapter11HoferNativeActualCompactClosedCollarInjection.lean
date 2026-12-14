import CannasHarness.Chapter11HoferNativeLemma20ActualRadialRoundEmbedding

/-! Compact top-face localization: whenever the map is actually
locally injective at the boundary and injective on the boundary
itself, there is one genuine closed upper collar of injectivity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000000
set_option synthInstance.maxHeartbeats 1550000
noncomputable section
open Set Filter Function Metric Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

def nativeHoferClosedUpperCollar {X : Type*} (K : Set X) (γ : X→ℝ) (r ε : ℝ) : Set X :=
  K∩{x|r-ε≤γ x}

theorem native_hofer_closed_upper_collar_subset_of_le
    {X : Type*} (K : Set X) (γ : X→ℝ) (r : ℝ) {ε η : ℝ} (h : ε≤η) :
    nativeHoferClosedUpperCollar K γ r ε⊆nativeHoferClosedUpperCollar K γ r η :=
  fun _ hx=>⟨hx.1,(sub_le_sub_left h r).trans hx.2⟩

theorem native_hofer_closed_upper_collar_compact
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {γ : X→ℝ} (hγ : Continuous γ) (r ε : ℝ) :
    IsCompact (nativeHoferClosedUpperCollar K γ r ε) :=
  hK.inter_right (isClosed_le continuous_const hγ)

theorem native_hofer_actual_locally_injective_top_face_yields_uniform_closed_collar
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {γ : X→ℝ} (hγ : Continuous γ) {r : ℝ}
    (hBound : ∀ x∈K,γ x≤r)
    {f : X→Y} (hf : ContinuousOn f K)
    (hB : InjOn f (K∩{x|γ x=r}))
    (hLoc : ∀ x∈K,γ x=r→∃ U : Set X,IsOpen U ∧ x∈U ∧ InjOn f U) :
    ∃ ε>0,InjOn f (nativeHoferClosedUpperCollar K γ r ε) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let B : Set X := K∩{x|γ x=r}
  have hLocal (z : B) : ∃ U : Set X,IsOpen U ∧ z.val∈U ∧ InjOn f U :=
    hLoc z.val z.property.1 z.property.2
  choose U hU hZ hI using hLocal
  let G : Set (K×K) := ⋃ z : B,((Subtype.val : K→X) ⁻¹' U z)×ˢ((Subtype.val : K→X) ⁻¹' U z)
  have hGo : IsOpen G := isOpen_iUnion (fun z => ((hU z).preimage continuous_subtype_val).prod
    ((hU z).preimage continuous_subtype_val))
  let F : K→Y := fun x=>f x.val
  have hF : Continuous F := continuousOn_iff_continuous_restrict.mp hf
  let Bad : Set (K×K) := {w|F w.1=F w.2}∩Gᶜ
  have hBad : IsCompact Bad :=
    ((isClosed_eq (hF.comp continuous_fst) (hF.comp continuous_snd)).inter hGo.isClosed_compl).isCompact
  let g : K×K→ℝ := fun w=>min (γ w.1.val) (γ w.2.val)
  have hg : Continuous g := (hγ.comp (continuous_subtype_val.comp continuous_fst)).min
    (hγ.comp (continuous_subtype_val.comp continuous_snd))
  have hGap (w : K×K) (hw : w∈Bad) : g w<r := by
    have hle : g w≤r := (min_le_left _ _).trans (hBound w.1.val w.1.property)
    refine lt_of_le_of_ne hle ?_
    intro he
    have hx : γ w.1.val=r := le_antisymm (hBound w.1.val w.1.property) (he.symm.trans_le (min_le_left _ _))
    have hy : γ w.2.val=r := le_antisymm (hBound w.2.val w.2.property) (he.symm.trans_le (min_le_right _ _))
    have hxy : w.1.val=w.2.val :=
      hB ⟨w.1.property,hx⟩ ⟨w.2.property,hy⟩ hw.1
    let z : B := ⟨w.1.val,w.1.property,hx⟩
    have h1 : w.1.val∈U z := hZ z
    have h2 : w.2.val∈U z := hxy ▸ h1
    exact hw.2 (mem_iUnion.mpr ⟨z,h1,h2⟩)
  obtain ⟨δ,hδ,hGapLower⟩ := hBad.exists_forall_le' (continuous_const.sub hg).continuousOn
    (fun w hw=>sub_pos.mpr (hGap w hw))
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro x hx y hy hxy
  let w : K×K := (⟨x,hx.1⟩,⟨y,hy.1⟩)
  have hw : w∈G := by
    by_contra hnot
    have hGe := hGapLower w ⟨hxy,hnot⟩
    change δ≤r-min (γ x) (γ y) at hGe
    have hMin : r-δ/2≤min (γ x) (γ y) := le_min hx.2 hy.2
    linarith only [hGe,hMin,hδ]
  obtain ⟨z,hz⟩ := mem_iUnion.mp hw
  exact hI z hz.1 hz.2 hxy

#print axioms native_hofer_closed_upper_collar_subset_of_le
#print axioms native_hofer_closed_upper_collar_compact
#print axioms native_hofer_actual_locally_injective_top_face_yields_uniform_closed_collar
end CannasHarness.Smooth.Ch11HoferNativeBubble
