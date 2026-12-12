import CannasHarness.Chapter06ActualMaximalFlowStep
import Mathlib.Geometry.Manifold.LocalDiffeomorph

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section

open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ActualTimeFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "I2" => ModelWithCorners.prod IR (ModelWithCorners.prod IR IE)

theorem actualMaximalTimeFlowSmoothLoc_open (V : ActualTimeField E M) :
    IsOpen {z | ActualMaximalTimeFlowSmoothLoc V z} := by
  refine isOpen_iff_mem_nhds.mpr (fun z hz => ?_)
  obtain ⟨N,hN,hzN,hsub,hS⟩ := hz
  exact mem_of_superset (hN.mem_nhds hzN) (fun _ h => ⟨N,hN,h,hsub,hS⟩)

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]

/-- Every admissible terminal time is reached by persistence of smooth dependence along the
actual unique integral curve. A single local supplier never needs to last until the target. -/
theorem actualMaximalTimeFlowSmoothLoc_of_mem {V : ActualTimeField E M} (hV : SmoothTimeField V)
    {t s : ℝ} {x : M} (ht : t∈actualMaximalTimeDomain V s x) :
    ActualMaximalTimeFlowSmoothLoc V (t,s,x) := by
  let J := actualMaximalTimeDomain V s x
  let γ := actualMaximalTimeEval V s x
  let w : J → ℝ×ℝ×M := fun r => ((r:ℝ),s,x)
  let G : Set J := w ⁻¹' {z | ActualMaximalTimeFlowSmoothLoc V z}
  have hw : Continuous w :=
    continuous_subtype_val.prodMk (continuous_const.prodMk continuous_const)
  have hG : IsOpen G := (actualMaximalTimeFlowSmoothLoc_open V).preimage hw
  have hγ : Continuous (fun r : J => γ r) :=
    (actualMaximalTimeEval_smooth hV s x).continuousOn.restrict
  obtain ⟨hs,_⟩ := actualMaximalTimeDomain_initial hV s x
  have hsG : (⟨s,hs⟩ : J)∈G := by
    obtain ⟨a,b,U,hsI,hU,hx,⟨P⟩⟩ := exists_actual_local_two_time_flow V hV s x
    exact actualMaximalTimeFlowSmoothLoc_of_local hV isOpen_Ioo ordConnected_Ioo hU P hsI hsI hx
  have hclosed : IsClosed G := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    obtain ⟨a,b,U,hrI,hU,hrU,⟨P⟩⟩ := exists_actual_local_two_time_flow V hV (r:ℝ) (γ r)
    let O : Set J := (Subtype.val : J→ℝ) ⁻¹' Ioo a b ∩ (fun u : J => γ u) ⁻¹' U
    have hO : IsOpen O :=
      (isOpen_Ioo.preimage continuous_subtype_val).inter (hU.preimage hγ)
    have hrO : r∈O := ⟨hrI,hrU⟩
    apply mem_of_superset (hO.mem_nhds hrO)
    intro u hu hgu
    exact hr (actualMaximalTimeFlowSmoothLoc_step hV isOpen_Ioo ordConnected_Ioo hU
      P hrI hu.1 hu.2 hgu)
  letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_iff_ordConnected.mpr (actualMaximalTimeDomain_ordConnected V s x))
  have hall : G=univ := IsClopen.eq_univ ⟨hclosed,hG⟩ ⟨⟨s,hs⟩,hsG⟩
  have hfinal : (⟨t,ht⟩ : J)∈G := by simp only [hall,mem_univ]
  exact hfinal

theorem actualMaximalTimeFlow_open_and_jointly_smooth {V : ActualTimeField E M} (hV : SmoothTimeField V) :
    IsOpen (actualMaximalTimeFlowDomain V) ∧
      ContMDiffOn I2 IE ∞ (actualMaximalTimeFlowEval V) (actualMaximalTimeFlowDomain V) := by
  constructor
  · have hEq : actualMaximalTimeFlowDomain V = {z | ActualMaximalTimeFlowSmoothLoc V z} := by
      ext z
      constructor
      · intro hz
        exact actualMaximalTimeFlowSmoothLoc_of_mem hV
          (t:=z.1) (s:=z.2.1) (x:=z.2.2) hz
      · rintro ⟨N,_,hz,hsub,_⟩
        exact hsub hz
    rw [hEq]
    exact actualMaximalTimeFlowSmoothLoc_open V
  · intro z hz
    obtain ⟨N,hN,hm,_,hD⟩ := actualMaximalTimeFlowSmoothLoc_of_mem hV
      (t:=z.1) (s:=z.2.1) (x:=z.2.2) hz
    exact ((hD z hm).contMDiffAt (hN.mem_nhds hm)).contMDiffWithinAt

theorem actualMaximalTimeFlow_reverse {V : ActualTimeField E M} (hV : SmoothTimeField V)
    {t s : ℝ} {x : M} (ht : t∈actualMaximalTimeDomain V s x) :
    s∈actualMaximalTimeDomain V t (actualMaximalTimeEval V s x t) ∧
      actualMaximalTimeEval V t (actualMaximalTimeEval V s x t) s=x := by
  have h := actualMaximalTimeDomain_initial hV s x
  have hr := actualMaximalTimeDomain_recenter hV ht
  exact ⟨hr.1.symm ▸ h.1,(hr.2 h.1).trans h.2⟩

omit [FiniteDimensional ℝ E] in
theorem actualMaximalTimeFlow_agrees_with_global {V : ActualTimeField E M} (hV : SmoothTimeField V)
    (P : ActualGlobalTimeFlow V) (s : ℝ) (x : M) :
    actualMaximalTimeDomain V s x=univ ∧ ∀ t, actualMaximalTimeEval V s x t=P.eval t s x := by
  have h := actualMaximalTimeEval_extends hV isOpen_univ ordConnected_univ (mem_univ s)
    (fun r => P.eval r s x) (P.derivative s x) (P.diagonal s x)
  exact ⟨Subset.antisymm (subset_univ _) h.1,(fun t => h.2 (mem_univ t))⟩

/-- On the exact set of points that can reach the chosen time, the signed map is a
native partial diffeomorphism with reverse time as inverse. -/
def actualMaximalTimeFlowPartialDiffeomorph {V : ActualTimeField E M} (hV : SmoothTimeField V)
    (t s : ℝ) : PartialDiffeomorph IE IE M M ∞ := by
  have h := actualMaximalTimeFlow_open_and_jointly_smooth hV
  have inc (a b : ℝ) : ContMDiff IE I2 ∞ (fun x : M => (a,b,x)) :=
    contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)
  have hO (a b : ℝ) : IsOpen {x : M | a∈actualMaximalTimeDomain V b x} :=
    h.1.preimage (inc a b).continuous
  have hC (a b : ℝ) : ContMDiffOn IE IE ∞ (fun x : M => actualMaximalTimeEval V b x a)
      {x : M | a∈actualMaximalTimeDomain V b x} :=
    h.2.comp (inc a b).contMDiffOn (fun _ hx => hx)
  exact {
    toFun := fun x => actualMaximalTimeEval V s x t
    invFun := fun x => actualMaximalTimeEval V t x s
    source := {x | t∈actualMaximalTimeDomain V s x}
    target := {x | s∈actualMaximalTimeDomain V t x}
    map_source' := fun _ hx => (actualMaximalTimeFlow_reverse hV hx).1
    map_target' := fun _ hx => (actualMaximalTimeFlow_reverse hV hx).1
    left_inv' := fun _ hx => (actualMaximalTimeFlow_reverse hV hx).2
    right_inv' := fun _ hx => (actualMaximalTimeFlow_reverse hV hx).2
    open_source := hO t s
    open_target := hO s t
    contMDiffOn_toFun := hC t s
    contMDiffOn_invFun := hC s t
    }

#print axioms actualMaximalTimeFlowSmoothLoc_of_mem
#print axioms actualMaximalTimeFlow_open_and_jointly_smooth
#print axioms actualMaximalTimeFlow_reverse
#print axioms actualMaximalTimeFlow_agrees_with_global
#print axioms actualMaximalTimeFlowPartialDiffeomorph
end CannasHarness.Smooth.Ch06ActualTimeFlow
