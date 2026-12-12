import CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedCompactSpacetimeCutoff
open CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff

variable {D Y L H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace L] [ChartedSpace D L] [CompactSpace L]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
variable (R : H→* (Y≃L[ℝ]Y)) (hR : Continuous (fun g : H↦(R g).toContinuousLinearMap))
variable (A : Opens Y)

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IL" => 𝓘(ℝ,D)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IP" => ((IL).prod (IY))
local notation "IT" => ((IP).prod (IR))
local notation "M" => (L×A)

def actualMarkedClockBump : ContDiffBump ((1/2):ℝ) :=
  ⟨3/4,1,by norm_num,by norm_num⟩

theorem actualMarkedClockBump_one (t : ℝ) (ht : t∈Icc (-1/4:ℝ) (5/4)) :
    actualMarkedClockBump t=1 := by
  apply actualMarkedClockBump.one_of_mem_closedBall
  change dist t (1/2)≤3/4
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem actualMarkedClockBump_support_buffer :
    tsupport actualMarkedClockBump⊆Ioo (-1:ℝ) 2 := by
  rw [actualMarkedClockBump.tsupport_eq]
  intro t ht
  change dist t (1/2)≤1 at ht
  rw [Real.dist_eq,abs_le] at ht
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

include hR

/-- A true spatial Haar cutoff times a compact time plateau, on the
unchanged marked open product. Spacetime support is compact and
strictly inside the requested original domain; the same spatial
one-set works for the entire original zero orbit and time strip. -/
theorem exists_actualMarkedCompactSpacetimeCutoff
    (z : A) (hz : z.val=0) (V : Set A) (hV : IsOpen V) (hzV : z∈V) :
    ∃ b : Y→ℝ,∃ O : Set Y,
      IsOpen O ∧ (0:Y)∈O ∧ O⊆((Subtype.val : A→Y) '' V) ∧
      (∀ (g : H)(y : Y),R g y∈O ↔ y∈O) ∧
      (∀ (g : H)(y : Y),b (R g y)=b y) ∧
      let c : M×ℝ→ℝ := fun q↦b q.1.2.val * actualMarkedClockBump q.2
      ContMDiff IT IR ∞ c ∧ IsCompact (tsupport c) ∧
      tsupport c⊆{q : M×ℝ | q.1.2∈V ∧ q.2∈Ioo (-1:ℝ) 2} ∧
      ∀ q : M×ℝ,q.1.2.val∈O → q.2∈Icc (-1/4:ℝ) (5/4) → c q=1 := by
  let V₀ : Set Y := (Subtype.val : A→Y) '' V
  have hV₀ : IsOpen V₀ := A.isOpen.isOpenMap_subtype_val _ hV
  have hz₀ : (0:Y)∈V₀ := ⟨z,hzV,hz⟩
  obtain ⟨b,O,K,hb,hO,hzO,hOK,hK,hKV,hbK,hbOne,hOInv,hbInv⟩ :=
    exists_actualHaarInvariantTransverseCutoff R hR V₀ hV₀ hz₀
  let c : M×ℝ→ℝ := fun q↦b q.1.2.val * actualMarkedClockBump q.2
  let J : Set A := (Subtype.val : A→Y) ⁻¹' K
  let S : Set (M×ℝ) := ((univ : Set L) ×ˢ J) ×ˢ (tsupport actualMarkedClockBump)
  have hJK : (Subtype.val : A→Y) '' J=K := by
    apply subset_antisymm (image_preimage_subset _ _)
    intro y hy
    obtain ⟨q,_,hq⟩ := hKV hy
    exact ⟨q,(show q.val∈K from hq.symm ▸ hy),hq⟩
  have hJ : IsCompact J := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (hJK.symm ▸ hK)
  have hJC : IsClosed J := hK.isClosed.preimage continuous_subtype_val
  have hT : IsCompact (tsupport actualMarkedClockBump) := by
    rw [actualMarkedClockBump.tsupport_eq]
    exact isCompact_closedBall _ _
  have hS : IsCompact S := (isCompact_univ.prod hJ).prod hT
  have hSC : IsClosed S := (isClosed_univ.prod hJC).prod isClosed_closure
  have hcS : tsupport c⊆S := by
    apply closure_minimal _ hSC
    intro q hq
    have hqB : b q.1.2.val≠0 := fun h↦hq (by simp [c,h])
    have hqC : actualMarkedClockBump q.2≠0 := fun h↦hq (by simp [c,h])
    exact ⟨⟨mem_univ _,hbK (subset_closure hqB)⟩,subset_closure hqC⟩
  have hSin : S⊆{q : M×ℝ | q.1.2∈V ∧ q.2∈Ioo (-1:ℝ) 2} := by
    intro q hq
    obtain ⟨a,ha,he⟩ := hKV hq.1.2
    have hEq : a=q.1.2 := Subtype.ext he
    exact ⟨hEq ▸ ha,actualMarkedClockBump_support_buffer hq.2⟩
  have hb' : ContMDiff IT IR ∞ (fun q : M×ℝ↦b q.1.2.val) :=
    hb.contMDiff.comp (contMDiff_subtype_val.comp (contMDiff_snd.comp contMDiff_fst))
  have ht : ContMDiff IT IR ∞ (fun q : M×ℝ↦actualMarkedClockBump q.2) :=
    actualMarkedClockBump.contDiff.contMDiff.comp contMDiff_snd
  have hm : ContDiff ℝ ∞ (fun p : ℝ×ℝ↦p.1*p.2) := contDiff_fst.mul contDiff_snd
  have hc : ContMDiff IT IR ∞ c := hm.contMDiff.comp (hb'.prodMk_space ht)
  refine ⟨b,O,hO,hzO,hOK.trans hKV,hOInv,hbInv,hc,hS.of_isClosed_subset isClosed_closure hcS,
    hcS.trans hSin,?_⟩
  intro q hq ht₀
  change b q.1.2.val*actualMarkedClockBump q.2=1
  rw [hbOne _ hq,actualMarkedClockBump_one _ ht₀,one_mul]

end CannasHarness.Chapter28ActualMarkedCompactSpacetimeCutoff
