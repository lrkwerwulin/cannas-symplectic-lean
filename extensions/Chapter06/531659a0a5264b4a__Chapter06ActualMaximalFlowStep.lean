import CannasHarness.Chapter06ActualMaximalTimeCurve

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section

open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ActualTimeFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "I2" => ModelWithCorners.prod IR (ModelWithCorners.prod IR IE)

/-- Domain in the original, signed (terminal time, initial time, initial point) variables. -/
def actualMaximalTimeFlowDomain (V : ActualTimeField E M) : Set (ℝ×ℝ×M) :=
  {z | z.1∈actualMaximalTimeDomain V z.2.1 z.2.2}

def actualMaximalTimeFlowEval (V : ActualTimeField E M) (z : ℝ×ℝ×M) : M :=
  actualMaximalTimeEval V z.2.1 z.2.2 z.1

def ActualMaximalTimeFlowSmoothLoc (V : ActualTimeField E M) (z : ℝ×ℝ×M) : Prop :=
  ∃ N : Set (ℝ×ℝ×M), IsOpen N ∧ z∈N ∧ N⊆actualMaximalTimeFlowDomain V ∧
    ContMDiffOn I2 IE ∞ (actualMaximalTimeFlowEval V) N

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem actualMaximalTimeEval_local_agrees {V : ActualTimeField E M} (hV : SmoothTimeField V)
    {I : Set ℝ} {U : Set M} (hO : IsOpen I) (hC : OrdConnected I)
    (P : ActualLocalTimeFlow V I U) {s : ℝ} {x : M} (hs : s∈I) (hx : x∈U) :
    I⊆actualMaximalTimeDomain V s x ∧
      EqOn (actualMaximalTimeEval V s x) (fun r => P.eval r s x) I :=
  actualMaximalTimeEval_extends hV hO hC hs _ (P.derivative s hs x hx) (P.diagonal s hs x hx)

theorem actualMaximalTimeFlowSmoothLoc_of_local {V : ActualTimeField E M} (hV : SmoothTimeField V)
    {I : Set ℝ} {U : Set M} (hO : IsOpen I) (hC : OrdConnected I) (hU : IsOpen U)
    (P : ActualLocalTimeFlow V I U) {t s : ℝ} {x : M} (ht : t∈I) (hs : s∈I) (hx : x∈U) :
    ActualMaximalTimeFlowSmoothLoc V (t,s,x) := by
  refine ⟨I×ˢ(I×ˢU),hO.prod (hO.prod hU),⟨ht,hs,hx⟩,?_,?_⟩
  · intro z hz
    exact (actualMaximalTimeEval_local_agrees hV hO hC P hz.2.1 hz.2.2).1 hz.1
  · apply P.jointly.congr
    intro z hz
    exact (actualMaximalTimeEval_local_agrees hV hO hC P hz.2.1 hz.2.2).2 hz.1

variable [FiniteDimensional ℝ E]

theorem actualMaximalTimeDomain_recenter {V : ActualTimeField E M} (hV : SmoothTimeField V)
    {s t : ℝ} {x : M} (ht : t∈actualMaximalTimeDomain V s x) :
    actualMaximalTimeDomain V t (actualMaximalTimeEval V s x t) =
        actualMaximalTimeDomain V s x ∧
      EqOn (actualMaximalTimeEval V t (actualMaximalTimeEval V s x t))
        (actualMaximalTimeEval V s x) (actualMaximalTimeDomain V s x) := by
  let y := actualMaximalTimeEval V s x t
  have hs := actualMaximalTimeDomain_initial hV s x
  obtain ⟨hP,hEq⟩ := actualMaximalTimeEval_extends (s:=t) (x:=y) hV
    (actualMaximalTimeDomain_open V s x) (actualMaximalTimeDomain_ordConnected V s x) ht
    (actualMaximalTimeEval V s x) (actualMaximalTimeEval_solves hV s x) rfl
  have hs' : s∈actualMaximalTimeDomain V t y := hP hs.1
  have he0 : actualMaximalTimeEval V t y s=x := (hEq hs.1).trans hs.2
  have hQ := (actualMaximalTimeEval_extends (s:=s) (x:=x) hV
    (actualMaximalTimeDomain_open V t y) (actualMaximalTimeDomain_ordConnected V t y) hs'
    (actualMaximalTimeEval V t y) (actualMaximalTimeEval_solves hV t y) he0).1
  exact ⟨Subset.antisymm hQ hP,hEq⟩

/-- Extend an already smooth neighborhood in the initial-pair variables by one actual local flow. -/
theorem actualMaximalTimeFlowSmoothLoc_step {V : ActualTimeField E M} (hV : SmoothTimeField V)
    {I : Set ℝ} {U : Set M} (hO : IsOpen I) (hC : OrdConnected I) (hU : IsOpen U)
    (P : ActualLocalTimeFlow V I U) {t u s : ℝ} {x : M}
    (ht : t∈I) (hu : u∈I) (hUx : actualMaximalTimeEval V s x u∈U)
    (hg : ActualMaximalTimeFlowSmoothLoc V (u,s,x)) :
    ActualMaximalTimeFlowSmoothLoc V (t,s,x) := by
  obtain ⟨N,hN,hmN,hNs,hD⟩ := hg
  let w : ℝ×ℝ×M → ℝ×ℝ×M := fun z => (u,z.2)
  have hw : ContMDiff I2 I2 ∞ w := contMDiff_const.prodMk contMDiff_snd
  let A : Set (ℝ×ℝ×M) := w ⁻¹' N
  have hA : IsOpen A := hN.preimage hw.continuous
  let f : ℝ×ℝ×M→M := actualMaximalTimeFlowEval V ∘ w
  have hf : ContMDiffOn I2 IE ∞ f A := hD.comp hw.contMDiffOn (fun _ h => h)
  let B : Set (ℝ×ℝ×M) := (A∩f ⁻¹' U)∩((Prod.fst : ℝ×ℝ×M→ℝ) ⁻¹' I)
  have hB : IsOpen B := (hf.continuousOn.isOpen_inter_preimage hA hU).inter
    (hO.preimage continuous_fst)
  have hq : (t,s,x)∈B := ⟨⟨hmN,hUx⟩,ht⟩
  have hBdata (z : ℝ×ℝ×M) (hz : z∈B) : z∈actualMaximalTimeFlowDomain V ∧
      actualMaximalTimeFlowEval V z=P.eval z.1 u (f z) := by
    have huD : u∈actualMaximalTimeDomain V z.2.1 z.2.2 := hNs hz.1.1
    have hr := actualMaximalTimeDomain_recenter hV huD
    have he := actualMaximalTimeEval_local_agrees hV hO hC P hu (show f z∈U from hz.1.2)
    have htD : z.1∈actualMaximalTimeDomain V u (f z) := he.1 hz.2
    have hxD : z.1∈actualMaximalTimeDomain V z.2.1 z.2.2 := hr.1 ▸ htD
    exact ⟨hxD,(hr.2 hxD).symm.trans (he.2 hz.2)⟩
  refine ⟨B,hB,hq,(fun z hz => (hBdata z hz).1),?_⟩
  have hRun : ContMDiffOn I2 I2 ∞ (fun z : ℝ×ℝ×M => (z.1,u,f z)) B :=
    contMDiff_fst.contMDiffOn.prodMk
      (contMDiff_const.contMDiffOn.prodMk (hf.mono (fun z hz => hz.1.1)))
  have hComp : ContMDiffOn I2 IE ∞ (fun z : ℝ×ℝ×M => P.eval z.1 u (f z)) B :=
    P.jointly.comp hRun (fun z hz => ⟨hz.2,hu,hz.1.2⟩)
  exact hComp.congr (fun z hz => (hBdata z hz).2)

#print axioms actualMaximalTimeDomain_recenter
#print axioms actualMaximalTimeFlowSmoothLoc_step
end CannasHarness.Smooth.Ch06ActualTimeFlow
