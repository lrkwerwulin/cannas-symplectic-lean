import CannasHarness.Chapter28NativeCyclicStratumComponentManifold
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCyclicStratumComponentTangent

open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumChartJets
open CannasHarness.Chapter28NativeCyclicStratumComponentCharts
open CannasHarness.Chapter28NativeCyclicStratumComponentManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable {S : Set M} {f : M → M}
local notation "K" => nativeCyclicStratumModel (E:=E) f
local notation "C" => connectedComponent
local notation "IE" => 𝓘(ℝ,E)
variable (A : (p : S) → ActualCyclicStratumChart (E:=E) S f p)

omit [ChartedSpace E M] [FiniteDimensional ℝ E] in
def cyclicStratumComponentInclusion (p : S) : C p → M := fun q ↦ ((q:S):M)

/-- The native component tangent map at q in the true q-chart is
the model change back to K_q followed by original tangent inclusion. -/
def cyclicStratumComponentInclusionJet (p : S) (q : C p) : K p →L[ℝ] E :=
  (Submodule.subtypeL (K q.1)).comp (cyclicStratumComponentModelEquiv A p q).symm.toContinuousLinearMap

theorem cyclicStratumComponentInclusion_hasMFDerivAt (p : S) (q : C p) :
    letI := cyclicStratumComponentChartedSpace A p
    HasMFDerivAt 𝓘(ℝ,K p) IE (cyclicStratumComponentInclusion p) q
      (cyclicStratumComponentInclusionJet A p q) := by
  letI := cyclicStratumComponentChartedSpace A p
  letI := cyclicStratumComponent_isManifold A p
  let c := cyclicStratumComponentChart A p q
  let L := cyclicStratumComponentModelEquiv A p q
  let j := cyclicStratumActualParameter (A q.1)
  have hq : q ∈ c.source := (cyclicStratumComponentChart_center A p q).1
  have hz : c q = 0 := (cyclicStratumComponentChart_center A p q).2
  have hcc : (extChartAt 𝓘(ℝ,K p) q : C p → K p) = c := rfl
  have hc : HasMFDerivAt 𝓘(ℝ,K p) 𝓘(ℝ,K p) c q (ContinuousLinearMap.id ℝ (K p)) := by
    rw [←hcc]
    exact ((mdifferentiableAt_extChartAt (I:=𝓘(ℝ,K p)) (x:=q)
      (mem_chart_source (K p) q)).hasMFDerivAt).congr_mfderiv (mfderiv_extChartAt_self (I:=𝓘(ℝ,K p)))
  have hL : HasMFDerivAt 𝓘(ℝ,K p) 𝓘(ℝ,K q.1) L.symm (c q) L.symm.toContinuousLinearMap :=
    L.symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have hLz : L.symm (c q) = 0 := by rw [hz,map_zero]
  have hj : HasMFDerivAt 𝓘(ℝ,K q.1) IE j (L.symm (c q)) (Submodule.subtypeL (K q.1)) :=
    hLz.symm ▸ cyclicStratumActualParameter_hasMFDerivAt (A q.1)
  have hComp := hj.comp q (hL.comp q hc)
  have hE : cyclicStratumComponentInclusion p =ᶠ[𝓝 q] j ∘ (L.symm ∘ c) := by
    filter_upwards [c.open_source.mem_nhds hq] with r hr
    have he := (cyclicStratumComponentChart_inverse A p q (c r) (c.map_source hr)).2
    change (c.symm (c r) : S) = _ at he
    rw [c.left_inv hr] at he
    exact congrArg (fun x : S ↦ (x:M)) he
  apply (hComp.congr_of_eventuallyEq hE).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem cyclicStratumComponentInclusion_mfderiv (p : S) (q : C p) :
    letI := cyclicStratumComponentChartedSpace A p
    (show K p →L[ℝ] E from mfderiv 𝓘(ℝ,K p) IE (cyclicStratumComponentInclusion p) q) =
      cyclicStratumComponentInclusionJet A p q := by
  letI := cyclicStratumComponentChartedSpace A p
  exact (cyclicStratumComponentInclusion_hasMFDerivAt A p q).mfderiv

theorem cyclicStratumComponentInclusionJet_injective (p : S) (q : C p) :
    Function.Injective (cyclicStratumComponentInclusionJet A p q) := by
  intro u v h
  apply (cyclicStratumComponentModelEquiv A p q).symm.injective
  apply Subtype.ext
  exact h

theorem cyclicStratumComponentInclusionJet_range (p : S) (q : C p) :
    LinearMap.range (cyclicStratumComponentInclusionJet A p q).toLinearMap = K q.1 := by
  ext v
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨w,rfl⟩
    exact ((cyclicStratumComponentModelEquiv A p q).symm w).property
  · intro hv
    let L := cyclicStratumComponentModelEquiv A p q
    let u : K q.1 := ⟨v,hv⟩
    exact ⟨L u,congrArg (fun w : K q.1 ↦ (w:E)) (L.symm_apply_apply u)⟩

#print axioms cyclicStratumComponentInclusion_hasMFDerivAt
#print axioms cyclicStratumComponentInclusion_mfderiv
#print axioms cyclicStratumComponentInclusionJet_injective
#print axioms cyclicStratumComponentInclusionJet_range
end CannasHarness.Chapter28NativeCyclicStratumComponentTangent
