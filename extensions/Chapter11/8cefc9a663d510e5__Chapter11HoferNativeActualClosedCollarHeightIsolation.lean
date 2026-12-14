import CannasHarness.Chapter11HoferNativeActualCompactClosedCollarInjection

/-! Strict interior height permits shrinking a genuine closed
injective collar until its image has no other preimage in the
whole original compact domain. This is a nested-collar argument:
it does not assume different radial directions have equal slopes. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Metric Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

theorem native_hofer_actual_height_gap_shrinks_closed_collar_to_isolated_embedding
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {γ : X→ℝ} (hγ : Continuous γ) {r b : ℝ}
    (hTop : ∀ x∈K,γ x≤r)
    {a : X→ℝ} (ha : ContinuousOn a K)
    (hBoundary : ∀ x∈K,γ x=r→a x=b)
    (hInterior : ∀ x∈K,γ x<r→a x<b)
    {f : X→Y} (hf : ContinuousOn f K)
    (hObs : ∀ {x y : X}, f x=f y→a x=a y)
    {η : ℝ} (hη : 0<η) (hInj : InjOn f (nativeHoferClosedUpperCollar K γ r η))
    {εmax : ℝ} (hεmax : 0<εmax) :
    ∃ ε>0,ε<εmax ∧
      IsEmbedding (fun x : nativeHoferClosedUpperCollar K γ r ε=>f x.val) ∧
      K∩f ⁻¹' (f '' nativeHoferClosedUpperCollar K γ r ε)=nativeHoferClosedUpperCollar K γ r ε := by
  let L := K∩{x|γ x≤r-η}
  have hL : IsCompact L := hK.inter_right (isClosed_le hγ continuous_const)
  have hLa : ContinuousOn a L := ha.mono inter_subset_left
  have hLgap (x : X) (hx : x∈L) : 0<b-a x :=
    sub_pos.mpr (hInterior x hx.1 (hx.2.trans_lt (sub_lt_self _ hη)))
  obtain ⟨d,hd,hInner⟩ := hL.exists_forall_le' (continuousOn_const.sub hLa) hLgap
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let aK : K→ℝ := fun x=>a x.val
  let gK : K→ℝ := fun x=>γ x.val
  let Low : Set K := {x|aK x≤b-d/2}
  have haK : Continuous aK := continuousOn_iff_continuous_restrict.mp ha
  have hgK : Continuous gK := hγ.comp continuous_subtype_val
  have hLow : IsCompact Low := (isClosed_le haK continuous_const).isCompact
  have hLowgap (x : K) (hx : x∈Low) : 0<r-gK x := by
    apply sub_pos.mpr
    refine lt_of_le_of_ne (hTop x.val x.property) ?_
    intro hE
    have hb := hBoundary x.val x.property hE
    have hLx : a x.val≤b-d/2 := hx
    linarith only [hb,hLx,hd]
  obtain ⟨μ,hμ,hOuter⟩ := hLow.exists_forall_le' (continuous_const.sub hgK).continuousOn hLowgap
  let ε := min (min η μ) εmax/2
  have hMin : 0<min (min η μ) εmax := lt_min (lt_min hη hμ) hεmax
  have hε : 0<ε := half_pos hMin
  have hεlt : ε<min (min η μ) εmax := half_lt_self hMin
  have hεη : ε<η := hεlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεμ : ε<μ := hεlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  let A := nativeHoferClosedUpperCollar K γ r ε
  have hAto : A⊆nativeHoferClosedUpperCollar K γ r η :=
    native_hofer_closed_upper_collar_subset_of_le K γ r hεη.le
  have hHigh (y : X) (hy : y∈A) : b-d/2<a y := by
    apply lt_of_not_ge
    intro hn
    let yK : K := ⟨y,hy.1⟩
    have hγy := hOuter yK (show yK∈Low from hn)
    change μ≤r-γ y at hγy
    have hAγ : r-ε≤γ y := hy.2
    linarith only [hγy,hAγ,hεμ]
  letI : CompactSpace A := isCompact_iff_compactSpace.mp (native_hofer_closed_upper_collar_compact hK hγ r ε)
  have hSub : A⊆K := inter_subset_left
  have hAR : Continuous (fun x : A=>f x.val) :=
    continuousOn_iff_continuous_restrict.mp (hf.mono hSub)
  have hfA : Injective (fun x : A=>f x.val) :=
    fun x y h=>Subtype.ext (hInj (hAto x.property) (hAto y.property) h)
  refine ⟨ε,hε,hεlt.trans_le (min_le_right _ _),(hAR.isClosedEmbedding hfA).isEmbedding,?_⟩
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := hx.2
    have hXbig : x∈nativeHoferClosedUpperCollar K γ r η := by
      refine ⟨hx.1,?_⟩
      change r-η≤γ x
      by_contra hnot
      have hLt : γ x<r-η := lt_of_not_ge hnot
      have hXL : x∈L := ⟨hx.1,hLt.le⟩
      have hp := hInner x hXL
      have hY := hHigh y hy
      have hEq := hObs hxy
      linarith only [hp,hY,hEq,hd]
    have hE : x=y := hInj hXbig (hAto hy) hxy.symm
    rw [hE]
    exact hy
  · intro x hx
    exact ⟨hx.1,mem_image_of_mem f hx⟩

#print axioms native_hofer_actual_height_gap_shrinks_closed_collar_to_isolated_embedding
end CannasHarness.Smooth.Ch11HoferNativeBubble
