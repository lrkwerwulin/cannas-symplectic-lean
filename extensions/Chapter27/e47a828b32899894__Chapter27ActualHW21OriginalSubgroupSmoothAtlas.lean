import CannasHarness.Chapter27ActualHW21OriginalSubgroupComponentCharts
import Mathlib.LinearAlgebra.Projection

/-!
# Native smoothness of the true fixed-component atlas

The transition is the two genuine ambient smooth charts composed
with a linear inclusion and any genuine linear projection that is
the identity on the destination fixed subspace.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HW21OriginalFixed
open CannasHarness.Chapter29StandardCircleProductManifold

private def hw21Projection {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Submodule ℝ E) : E →L[ℝ] S :=
  let L := S.projectionOnto (Classical.choose S.exists_isCompl) (Classical.choose_spec S.exists_isCompl)
  ⟨L,L.continuous_of_finiteDimensional⟩

private theorem hw21Projection_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Submodule ℝ E) (x : S) :
    hw21Projection S x.val = x :=
  Submodule.projectionOnto_apply_left (Classical.choose_spec S.exists_isCompl) x

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompleteSpace E] [T2Space M] [FiniteDimensional ℝ E]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := standardCircleProductChartedSpace K
variable (ψ : SmoothAction (CircleProductModel K) (K → Circle) E M) (G : Subgroup (K → Circle))

private theorem hw21ComponentChart_projected (p : (HW21OriginalFix ψ G)) (q r : (HW21FixedComponent ψ G p))
    (hr : r ∈ (hw21ComponentChart ψ G p q).source) :
    hw21ComponentChart ψ G p q r =
      hw21ComponentModelEquiv ψ G p q (hw21Projection ((HW21FixedSpace ψ G q.val.val))
        ((hw21OriginalFixedCoordinates ψ G q.val).ambient r.val.val)) := by
  let L := hw21ComponentModelEquiv ψ G p q
  let y := L.symm (hw21ComponentChart ψ G p q r)
  have hy : y.val = (hw21OriginalFixedCoordinates ψ G q.val).ambient r.val.val :=
    hw21ComponentChart_forward_val ψ G p q r hr
  rw [← hy,hw21Projection_left]
  exact (L.apply_symm_apply _).symm

/-- True component transition is smooth at every point of the
actual overlap, not merely on model coordinate copies. -/
theorem hw21ComponentTransition_contDiffAt (p : (HW21OriginalFix ψ G)) (q r : (HW21FixedComponent ψ G p)) (x : (HW21FixedSpace ψ G p.val))
    (hx : x ∈ ((hw21ComponentChart ψ G p q).symm.trans (hw21ComponentChart ψ G p r)).source) :
    ContDiffAt ℝ ∞ (fun y => hw21ComponentChart ψ G p r ((hw21ComponentChart ψ G p q).symm y)) x := by
  let A := (hw21OriginalFixedCoordinates ψ G q.val).ambient
  let B := (hw21OriginalFixedCoordinates ψ G r.val).ambient
  let J := hw21ComponentCoordinateInclusion ψ G p q
  let P := hw21Projection ((HW21FixedSpace ψ G r.val.val))
  let L := hw21ComponentModelEquiv ψ G p r
  have hJ : ContMDiff (𝓘(ℝ, HW21FixedSpace ψ G p.val)) IM ∞ J := J.contDiff.contMDiff
  have hP : ContMDiff IM 𝓘(ℝ,(HW21FixedSpace ψ G r.val.val)) ∞ P := P.contDiff.contMDiff
  have hL : ContMDiff 𝓘(ℝ,(HW21FixedSpace ψ G r.val.val)) (𝓘(ℝ, HW21FixedSpace ψ G p.val)) ∞ L := L.contDiff.contMDiff
  have ht : J x ∈ A.target := hw21ComponentChart_target_ambient ψ G p q x hx.1
  have hA : ContMDiffAt IM IM ∞ A.symm (J x) :=
    (A.contMDiffOn_invFun _ ht).contMDiffAt (A.open_target.mem_nhds ht)
  have hs : A.symm (J x) ∈ B.source := by
    change (hw21OriginalFixedCoordinates ψ G q.val).ambient.symm
      (hw21ComponentCoordinateInclusion ψ G p q x) ∈ (hw21OriginalFixedCoordinates ψ G r.val).ambient.source
    rw [← hw21ComponentChart_inverse ψ G p q x hx.1]
    simpa only [OpenPartialHomeomorph.symm_symm,hw21ComponentChart_source,hw21FixedLocalChart_source,
      mem_preimage] using hx.2
  have hB : ContMDiffAt IM IM ∞ B (A.symm (J x)) :=
    (B.contMDiffOn _ hs).contMDiffAt (B.open_source.mem_nhds hs)
  have hF : ContMDiffAt (𝓘(ℝ, HW21FixedSpace ψ G p.val)) (𝓘(ℝ, HW21FixedSpace ψ G p.val)) ∞ (fun z => L (P (B (A.symm (J z))))) x :=
    hL.contMDiffAt.comp x (hP.contMDiffAt.comp x (hB.comp x (hA.comp x hJ.contMDiffAt)))
  apply hF.contDiffAt.congr_of_eventuallyEq
  filter_upwards [((hw21ComponentChart ψ G p q).symm.trans
    (hw21ComponentChart ψ G p r)).open_source.mem_nhds hx] with z hz
  have hsZ : (hw21ComponentChart ψ G p q).symm z ∈ (hw21ComponentChart ψ G p r).source := by
    simpa only [OpenPartialHomeomorph.symm_symm,mem_preimage] using hz.2
  rw [hw21ComponentChart_projected ψ G p r _ hsZ,hw21ComponentChart_inverse ψ G p q z hz.1]

/-- Each actual connected component has a constructed stock smooth
manifold atlas on its inherited topology. -/
theorem hw21Component_isManifold (p : (HW21OriginalFix ψ G)) :
    letI := hw21ComponentChartedSpace ψ G p
    IsManifold (𝓘(ℝ, HW21FixedSpace ψ G p.val)) ∞ ((HW21FixedComponent ψ G p)) := by
  letI := hw21ComponentChartedSpace ψ G p
  apply isManifold_of_contDiffOn
  intro c d hc hd
  change c ∈ Set.range (hw21ComponentChart ψ G p) at hc
  change d ∈ Set.range (hw21ComponentChart ψ G p) at hd
  obtain ⟨q,rfl⟩ := hc
  obtain ⟨r,rfl⟩ := hd
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_def,id_eq,
    Set.preimage_id,Set.range_id,Set.inter_univ]
  intro x hx
  exact (hw21ComponentTransition_contDiffAt ψ G p q r x hx).contDiffWithinAt

#print axioms hw21ComponentTransition_contDiffAt
#print axioms hw21Component_isManifold
end CannasHarness.Smooth.Ch27HW21OriginalFixed
