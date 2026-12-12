import CannasHarness.Chapter30ActualOriginalCircleMoserData
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! True invariant compact support on the actual noncompact
moment-and-clock product. Both entire closed supports sit strictly
inside the genuine buffered spacetime regularity domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {δ ε : ℝ} {F Z : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IK" => ModelWithCorners.prod IH IR
local notation "N" => Z×nativeMomentInterval δ
local notation "L" => N×ℝ

local instance (priority := 10) nativeMoserCutoffProduct : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)

/-- A genuine spatial bump in the literal moment variable. -/
def actualNativeCircleMoserMomentBump (hε : 0<ε) : ContDiffBump (0:ℝ) :=
  ⟨ε/4,ε/2,by linarith,by linarith⟩

/-- Clock bump supported in [-1/2,3/2], identically one on
[-1/4,5/4], wholly inside (-1,2). -/
def actualNativeCircleMoserClockBump : ContDiffBump ((1/2):ℝ) :=
  ⟨3/4,1,by norm_num,by norm_num⟩

def actualNativeCircleMoserWeight (hε : 0<ε) (q : L) : ℝ :=
  actualNativeCircleMoserMomentBump hε (q.1.2:ℝ)*actualNativeCircleMoserClockBump q.2

def actualNativeCircleMoserCompactRegion (hε : 0<ε) : Set L :=
  ((univ : Set Z) ×ˢ ((Subtype.val : nativeMomentInterval δ→ℝ) ⁻¹'
    closedBall 0 (actualNativeCircleMoserMomentBump hε).rOut)) ×ˢ
      closedBall (1/2:ℝ) actualNativeCircleMoserClockBump.rOut

def actualNativeCircleMoserSpacetimeDomain (ε : ℝ) : Set L :=
  {q | q.2∈Ioo (-1:ℝ) 2 ∧ |(q.1.2:ℝ)|<ε}

theorem actual_native_circle_moser_spacetime_open :
    IsOpen (actualNativeCircleMoserSpacetimeDomain (δ:=δ) (Z:=Z) ε) := by
  exact (isOpen_Ioo.preimage continuous_snd).inter
    (isOpen_lt (continuous_abs.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
      continuous_const)

theorem actual_native_circle_moser_weight_smooth (hε : 0<ε) :
    ContMDiff IK IR ∞ (actualNativeCircleMoserWeight (δ:=δ) (Z:=Z) hε) := by
  have hx : ContMDiff IK IR ∞ (fun q : L => actualNativeCircleMoserMomentBump hε (q.1.2:ℝ)) :=
    (actualNativeCircleMoserMomentBump hε).contDiff.contMDiff.comp
      (actual_native_cylinder_time_smooth.comp contMDiff_fst)
  have ht : ContMDiff IK IR ∞ (fun q : L => actualNativeCircleMoserClockBump q.2) :=
    actualNativeCircleMoserClockBump.contDiff.contMDiff.comp contMDiff_snd
  have hm : ContDiff ℝ ∞ (fun p : ℝ×ℝ => p.1*p.2) := contDiff_fst.mul contDiff_snd
  exact hm.contMDiff.comp (hx.prodMk_space ht)

theorem actual_native_circle_moser_compact_region_closed (hε : 0<ε) :
    IsClosed (actualNativeCircleMoserCompactRegion (δ:=δ) (Z:=Z) hε) :=
  (isClosed_univ.prod (isClosed_closedBall.preimage continuous_subtype_val)).prod isClosed_closedBall

theorem actual_native_circle_moser_weight_tsupport (hε : 0<ε) :
    tsupport (actualNativeCircleMoserWeight (δ:=δ) (Z:=Z) hε)⊆actualNativeCircleMoserCompactRegion hε := by
  apply closure_minimal _ (actual_native_circle_moser_compact_region_closed hε)
  intro q hq
  have hx : (q.1.2:ℝ)∈support (actualNativeCircleMoserMomentBump hε) := by
    intro h
    exact hq (by simp [actualNativeCircleMoserWeight,h])
  have ht : q.2∈support actualNativeCircleMoserClockBump := by
    intro h
    exact hq (by simp [actualNativeCircleMoserWeight,h])
  have hx' : (q.1.2:ℝ)∈tsupport (actualNativeCircleMoserMomentBump hε) := subset_closure hx
  have ht' : q.2∈tsupport actualNativeCircleMoserClockBump := subset_closure ht
  rw [(actualNativeCircleMoserMomentBump hε).tsupport_eq] at hx'
  rw [actualNativeCircleMoserClockBump.tsupport_eq] at ht'
  exact ⟨⟨mem_univ _,hx'⟩,ht'⟩

omit [TopologicalSpace Z] in
theorem actual_native_circle_moser_compact_region_inside (hε : 0<ε) :
    actualNativeCircleMoserCompactRegion (δ:=δ) (Z:=Z) hε⊆actualNativeCircleMoserSpacetimeDomain ε := by
  intro q hq
  have hx : |(q.1.2:ℝ)|≤ε/2 := by
    have h : dist (q.1.2:ℝ) 0≤ε/2 := hq.1.2
    rwa [Real.dist_eq,sub_zero] at h
  have ht : |q.2-1/2|≤1 := by
    have h : dist q.2 (1/2)≤1 := hq.2
    rwa [Real.dist_eq] at h
  exact ⟨⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩,by linarith⟩

omit [TopologicalSpace Z] in
theorem actual_native_circle_moser_weight_one (hε : 0<ε) (q : L)
    (hx : |(q.1.2:ℝ)|≤ε/4) (ht : q.2∈Icc (-1/4:ℝ) (5/4)) :
    actualNativeCircleMoserWeight hε q=1 := by
  have hbx : (q.1.2:ℝ)∈closedBall 0 (actualNativeCircleMoserMomentBump hε).rIn := by
    change dist ((q.1.2:ℝ)) 0≤ε/4
    rwa [Real.dist_eq,sub_zero]
  have hbt : q.2∈closedBall (1/2:ℝ) actualNativeCircleMoserClockBump.rIn := by
    change dist q.2 (1/2)≤3/4
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [actualNativeCircleMoserWeight,(actualNativeCircleMoserMomentBump hε).one_of_mem_closedBall hbx,
    actualNativeCircleMoserClockBump.one_of_mem_closedBall hbt,one_mul]

theorem actual_native_circle_moser_compact_region_isCompact [CompactSpace Z] (hε : 0<ε) (hεδ : ε<δ) :
    IsCompact (actualNativeCircleMoserCompactRegion (δ:=δ) (Z:=Z) hε) := by
  let B := closedBall (0:ℝ) (actualNativeCircleMoserMomentBump hε).rOut
  let J := (Subtype.val : nativeMomentInterval δ→ℝ) ⁻¹' B
  have hB : (Subtype.val : nativeMomentInterval δ→ℝ) '' J=B := by
    apply subset_antisymm
    · exact image_preimage_subset _ _
    · intro x hx
      have ha : |x|≤ε/2 := by
        have h : dist x 0≤ε/2 := hx
        rwa [Real.dist_eq,sub_zero] at h
      have hxJ : x∈Ioo (-δ) δ := ⟨by linarith [(abs_le.mp ha).1],by linarith [(abs_le.mp ha).2]⟩
      exact ⟨⟨x,hxJ⟩,hx,rfl⟩
  have hJ : IsCompact J := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
    rw [hB]; exact isCompact_closedBall _ _)
  exact (isCompact_univ.prod hJ).prod (isCompact_closedBall _ _)

#print axioms actual_native_circle_moser_weight_smooth
#print axioms actual_native_circle_moser_weight_tsupport
#print axioms actual_native_circle_moser_compact_region_inside
#print axioms actual_native_circle_moser_weight_one
#print axioms actual_native_circle_moser_compact_region_isCompact
end CannasHarness.Smooth.Ch30ActualCircleCoupling
