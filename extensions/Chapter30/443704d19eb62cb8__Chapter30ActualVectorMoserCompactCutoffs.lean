import CannasHarness.Chapter30ActualVectorMoserPencilData
import CannasHarness.Chapter30ActualCircleMoserCompactCutoffs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Actual compactly supported spatial/time cutoffs on the entire
original vector moment product. The time bump is exactly the
already verified genuine scalar time bump; only space is generalized. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {I F Z : Type*} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] {r ε : ℝ}
local notation "Y" => I→ℝ
local notation "VA" => actualNativeVectorDomainBall Y r
local notation "N" => Z×VA
local notation "L" => N×ℝ
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IK" => ModelWithCorners.prod IH IR

def actualNativeVectorMoserMomentBump (hε : 0<ε) : ContDiffBump (0:Y) :=
  ⟨ε/4,ε/2,by linarith,by linarith⟩

def actualNativeVectorMoserWeight (hε : 0<ε) (q : L) : ℝ :=
  actualNativeVectorMoserMomentBump (I:=I) hε (q.1.2:Y)*actualNativeCircleMoserClockBump q.2

def actualNativeVectorMoserCompactRegion (hε : 0<ε) : Set L :=
  ((univ : Set Z) ×ˢ ((Subtype.val : VA→Y) ⁻¹'
    closedBall 0 (actualNativeVectorMoserMomentBump (I:=I) hε).rOut)) ×ˢ
      closedBall (1/2:ℝ) actualNativeCircleMoserClockBump.rOut

def actualNativeVectorMoserSpacetimeDomain (ε : ℝ) : Set L :=
  {q | q.2∈Ioo (-1:ℝ) 2 ∧ ‖(q.1.2:Y)‖<ε}

theorem actual_native_vector_moser_spacetime_open :
    IsOpen (actualNativeVectorMoserSpacetimeDomain (r:=r) (Z:=Z) (I:=I) ε) :=
  (isOpen_Ioo.preimage continuous_snd).inter
    (isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
      continuous_const)

theorem actual_native_vector_moser_weight_smooth (hε : 0<ε) :
    ContMDiff IK IR ∞ (actualNativeVectorMoserWeight (r:=r) (Z:=Z) (I:=I) hε) := by
  have hx₀ : ContMDiff IH IY ∞ (fun p : N => (p.2:Y)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_subtype_val.comp contMDiff_snd
  have hx : ContMDiff IK IR ∞ (fun q : L => actualNativeVectorMoserMomentBump (I:=I) hε (q.1.2:Y)) :=
    (actualNativeVectorMoserMomentBump (I:=I) hε).contDiff.contMDiff.comp (hx₀.comp contMDiff_fst)
  have ht : ContMDiff IK IR ∞ (fun q : L => actualNativeCircleMoserClockBump q.2) :=
    actualNativeCircleMoserClockBump.contDiff.contMDiff.comp contMDiff_snd
  have hm : ContDiff ℝ ∞ (fun p : ℝ×ℝ => p.1*p.2) := contDiff_fst.mul contDiff_snd
  exact hm.contMDiff.comp (hx.prodMk_space ht)

theorem actual_native_vector_moser_compact_region_closed (hε : 0<ε) :
    IsClosed (actualNativeVectorMoserCompactRegion (r:=r) (Z:=Z) (I:=I) hε) :=
  (isClosed_univ.prod (isClosed_closedBall.preimage continuous_subtype_val)).prod isClosed_closedBall

theorem actual_native_vector_moser_weight_tsupport (hε : 0<ε) :
    tsupport (actualNativeVectorMoserWeight (r:=r) (Z:=Z) (I:=I) hε)⊆actualNativeVectorMoserCompactRegion hε := by
  apply closure_minimal _ (actual_native_vector_moser_compact_region_closed hε)
  intro q hq
  have hx : (q.1.2:Y)∈support (actualNativeVectorMoserMomentBump (I:=I) hε) := by
    intro h
    exact hq (by simp [actualNativeVectorMoserWeight,h])
  have ht : q.2∈support actualNativeCircleMoserClockBump := by
    intro h
    exact hq (by simp [actualNativeVectorMoserWeight,h])
  have hx' : (q.1.2:Y)∈tsupport (actualNativeVectorMoserMomentBump (I:=I) hε) := subset_closure hx
  have ht' : q.2∈tsupport actualNativeCircleMoserClockBump := subset_closure ht
  rw [(actualNativeVectorMoserMomentBump (I:=I) hε).tsupport_eq] at hx'
  rw [actualNativeCircleMoserClockBump.tsupport_eq] at ht'
  exact ⟨⟨mem_univ _,hx'⟩,ht'⟩

omit [TopologicalSpace Z] in
theorem actual_native_vector_moser_compact_region_inside (hε : 0<ε) :
    actualNativeVectorMoserCompactRegion (r:=r) (Z:=Z) (I:=I) hε⊆actualNativeVectorMoserSpacetimeDomain ε := by
  intro q hq
  have hx : ‖(q.1.2:Y)‖≤ε/2 := by
    have h : dist (q.1.2:Y) 0≤ε/2 := hq.1.2
    rwa [dist_zero_right] at h
  have ht : |q.2-1/2|≤1 := by
    have h : dist q.2 (1/2)≤1 := hq.2
    rwa [Real.dist_eq] at h
  exact ⟨⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩,by linarith⟩

omit [TopologicalSpace Z] in
theorem actual_native_vector_moser_weight_one (hε : 0<ε) (q : L)
    (hx : ‖(q.1.2:Y)‖≤ε/4) (ht : q.2∈Icc (-1/4:ℝ) (5/4)) :
    actualNativeVectorMoserWeight hε q=1 := by
  have hbx : (q.1.2:Y)∈closedBall 0 (actualNativeVectorMoserMomentBump (I:=I) hε).rIn := by
    change dist ((q.1.2:Y)) 0≤ε/4
    rwa [dist_zero_right]
  have hbt : q.2∈closedBall (1/2:ℝ) actualNativeCircleMoserClockBump.rIn := by
    change dist q.2 (1/2)≤3/4
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [actualNativeVectorMoserWeight,(actualNativeVectorMoserMomentBump (I:=I) hε).one_of_mem_closedBall hbx,
    actualNativeCircleMoserClockBump.one_of_mem_closedBall hbt,one_mul]

theorem actual_native_vector_moser_compact_region_isCompact [CompactSpace Z] (hε : 0<ε) (hεr : ε<r) :
    IsCompact (actualNativeVectorMoserCompactRegion (r:=r) (Z:=Z) (I:=I) hε) := by
  let B := closedBall (0:Y) (actualNativeVectorMoserMomentBump (I:=I) hε).rOut
  let J := (Subtype.val : VA→Y) ⁻¹' B
  have hB : (Subtype.val : VA→Y) '' J=B := by
    apply subset_antisymm
    · exact image_preimage_subset _ _
    · intro x hx
      have hx' : dist x (0:Y)≤ε/2 := hx
      have hxJ : x∈actualNativeVectorDomainBall Y r := show dist x (0:Y)<r from by linarith
      exact ⟨⟨x,hxJ⟩,hx,rfl⟩
  have hJ : IsCompact J := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
    rw [hB]; exact isCompact_closedBall _ _)
  exact (isCompact_univ.prod hJ).prod (isCompact_closedBall _ _)

#print axioms actual_native_vector_moser_spacetime_open
#print axioms actual_native_vector_moser_weight_smooth
#print axioms actual_native_vector_moser_weight_tsupport
#print axioms actual_native_vector_moser_compact_region_inside
#print axioms actual_native_vector_moser_weight_one
#print axioms actual_native_vector_moser_compact_region_isCompact
end CannasHarness.Smooth.Ch30BookCircle
