import CannasHarness.Chapter28FinitePatchRoutes
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FunProp

/-! Construct actual continuous straight-segment lifts inside compact
moment-injective patches; construct a common positive time at an
actual open common endpoint neighborhood. Nothing is a supplied lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Topology
open scoped unitInterval
namespace CannasHarness.Chapter28CompactPatchSegmentLift
variable {X V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (f : X→V) (hf : Continuous f) (K : Set X) (hK : IsCompact K)
  (hInj : Set.InjOn f K) (hConv : Convex ℝ (f '' K))

def compactPatchMomentHomeomorph : K ≃ₜ (f '' K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ff : K→(f '' K) := fun x ↦ ⟨f x.val,⟨x.val,x.property,rfl⟩⟩
  have hff : Function.Bijective ff := by
    constructor
    · intro x y he
      exact Subtype.ext (hInj x.property y.property (congrArg Subtype.val he))
    · rintro ⟨v,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  let ee := Equiv.ofBijective ff hff
  have hc : Continuous ee := (hf.comp continuous_subtype_val).subtype_mk _
  exact hc.homeoOfEquivCompactToT2

omit [NormedSpace ℝ V] in
theorem compactPatchMomentHomeomorph_apply (x : K) :
    (compactPatchMomentHomeomorph f hf K hK hInj x).val=f x.val := rfl

omit [NormedSpace ℝ V] in
theorem compactPatchMomentHomeomorph_symm_apply (v : f '' K) :
    f ((compactPatchMomentHomeomorph f hf K hK hInj).symm v).val=v.val :=
  congrArg Subtype.val ((compactPatchMomentHomeomorph f hf K hK hInj).apply_symm_apply v)

def compactPatchSegment (x y : X) (hx : x∈K) (hy : y∈K) : Path x y where
  toFun t := ((compactPatchMomentHomeomorph f hf K hK hInj).symm
    ⟨AffineMap.lineMap (f x) (f y) (t : ℝ),hConv.lineMap_mem ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ t.property⟩).val
  continuous_toFun := by
    apply continuous_subtype_val.comp
    apply (compactPatchMomentHomeomorph f hf K hK hInj).symm.continuous.comp
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  source' := by
    apply hInj ((compactPatchMomentHomeomorph f hf K hK hInj).symm _).property hx
    rw [compactPatchMomentHomeomorph_symm_apply f hf K hK hInj]
    simp only [Set.Icc.coe_zero,AffineMap.lineMap_apply_zero]
  target' := by
    apply hInj ((compactPatchMomentHomeomorph f hf K hK hInj).symm _).property hy
    rw [compactPatchMomentHomeomorph_symm_apply f hf K hK hInj]
    simp only [Set.Icc.coe_one,AffineMap.lineMap_apply_one]

theorem compactPatchSegment_mem (x y : X) (hx : x∈K) (hy : y∈K) (t : I) :
    compactPatchSegment f hf K hK hInj hConv x y hx hy t∈K :=
  ((compactPatchMomentHomeomorph f hf K hK hInj).symm _).property

theorem compactPatchSegment_moment (x y : X) (hx : x∈K) (hy : y∈K) (t : I) :
    f (compactPatchSegment f hf K hK hInj hConv x y hx hy t)=
      AffineMap.lineMap (f x) (f y) (t : ℝ) :=
  compactPatchMomentHomeomorph_symm_apply f hf K hK hInj _

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Construct an actual SAME small positive parameter for two given
native paths with a common initial point and a true open neighborhood. -/
theorem exists_common_positive_path_time {a b c : X} (gamma : Path b a) (delta : Path b c)
    (U : Set X) (hU : IsOpen U) (hb : b∈U) :
    ∃t : ℝ,0<t ∧ t<1 ∧ gamma.extend t∈U ∧ delta.extend t∈U := by
  have hopen : IsOpen (gamma.extend ⁻¹' U ∩ delta.extend ⁻¹' U) :=
    (hU.preimage gamma.continuous_extend).inter (hU.preimage delta.continuous_extend)
  have hzero : (0 : ℝ)∈gamma.extend ⁻¹' U ∩ delta.extend ⁻¹' U := by
    simpa only [mem_inter_iff,mem_preimage,Path.extend_zero] using And.intro hb hb
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hzero)
  obtain ⟨t,ht0,ht⟩ := exists_between (lt_min hr zero_lt_one)
  have htr := (lt_min_iff.mp ht).1
  have ht1 := (lt_min_iff.mp ht).2
  have hmem : t∈Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht0]
    exact htr
  exact ⟨t,ht0,ht1,hBall hmem⟩

end CannasHarness.Chapter28CompactPatchSegmentLift
