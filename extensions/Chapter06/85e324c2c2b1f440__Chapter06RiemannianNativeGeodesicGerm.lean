import CannasHarness.Chapter06RiemannianActualChartMetric
import CannasHarness.Chapter06RiemannianExponentialEndpoint

/-! The actual native curve carried by the geodesic germ, with its
original manifold tangent velocity and original metric speed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

abbrev ActualChartSprayGerm (G : SmoothRiemannianMetric E M) (p : M) :=
  SprayFlowGerm (extChartAt IE p).target (chartGram G p) (extChartAt IE p p)

theorem exists_actualChartSprayGerm (G : SmoothRiemannianMetric E M) (p : M) :
    Nonempty (ActualChartSprayGerm G p) :=
  actual_spray_flow_germ (actual_chart_metric G p) ((extChartAt IE p).map_source (mem_extChartAt_source p))

def nativeGeodesicInChart {G : SmoothRiemannianMetric E M} {p : M} (A : ActualChartSprayGerm G p)
    (z : E × E) (t : ℝ) : M :=
  (extChartAt IE p).symm (A.unitPhase (t,z)).1

omit [T2Space M] in
theorem nativeGeodesicInChart_smooth {G : SmoothRiemannianMetric E M} {p : M}
    (A : ActualChartSprayGerm G p) {z : E × E} (hz : z ∈ A.unitDomain) :
    ContMDiffOn IR IE ∞ (nativeGeodesicInChart A z) (Ioo (-2:ℝ) 2) := by
  let c := extChartAt IE p
  have hJ : ContDiffOn ℝ ∞ (fun t : ℝ => (A.unitPhase (t,z)).1) (Ioo (-2:ℝ) 2) :=
    (A.unitPhase_smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun _ ht => ⟨ht,hz⟩)).fst
  exact (contMDiffOn_extChartAt_symm p).comp hJ.contMDiffOn (fun _ ht => A.unitPhase_stays hz ht)

omit [T2Space M] in
theorem nativeGeodesicInChart_velocity {G : SmoothRiemannianMetric E M} {p : M}
    (A : ActualChartSprayGerm G p) {z : E × E} (hz : z ∈ A.unitDomain)
    {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) :
    mfderiv IR IE (nativeGeodesicInChart A z) t (1 : ℝ) =
      chartFrame p (A.unitPhase (t,z)).2 (nativeGeodesicInChart A z t) := by
  let c := extChartAt IE p
  let q : ℝ → E := fun s => (A.unitPhase (s,z)).1
  let w : E := (A.unitPhase (t,z)).2
  have hq : HasDerivAt q w t := (A.unitPhase_solves hz ht).fst
  have hqi : q t ∈ c.target := A.unitPhase_stays hz ht
  have hc : MDifferentiableAt IE IE c.symm (q t) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hqi)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp t hc hq.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hq.hasFDerivAt.fderiv] at hd
  have hEq : mfderiv IR IE (nativeGeodesicInChart A z) t (1:ℝ) = mfderiv IE IE c.symm (q t) w := by
    have hVal := congrArg (fun L : ℝ →L[ℝ] E => L (1:ℝ)) hd
    change mfderiv IR IE (nativeGeodesicInChart A z) t (1:ℝ) =
      (show E →L[ℝ] E from mfderiv IE IE c.symm (q t)) ((1:ℝ) • w) at hVal
    rwa [one_smul] at hVal
  exact hEq.trans (chartFrame_eq_actual_dinverse p hqi w).symm

omit [T2Space M] in
theorem nativeGeodesicInChart_initial {G : SmoothRiemannianMetric E M} {p : M}
    (A : ActualChartSprayGerm G p) {z : E × E} (hz : z ∈ A.unitDomain) :
    let c := extChartAt IE p
    nativeGeodesicInChart A z 0 = c.symm z.1 ∧
      mfderiv IR IE (nativeGeodesicInChart A z) 0 (1 : ℝ) = chartFrame p z.2 (c.symm z.1) := by
  constructor
  · simp only [nativeGeodesicInChart,A.unitPhase_initial hz]
  · rw [nativeGeodesicInChart_velocity A hz (by constructor <;> norm_num)]
    exact congrArg (fun a : E × E => (show E from chartFrame p a.2 ((extChartAt IE p).symm a.1))) (A.unitPhase_initial hz)

/-- At all physical times, the original Riemannian quadratic speed
equals the original Riemannian norm squared of the initial vector. -/
theorem nativeGeodesicInChart_metric_energy {G : SmoothRiemannianMetric E M} {p : M}
    (A : ActualChartSprayGerm G p) {z : E × E} (hz : z ∈ A.unitDomain)
    {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) :
    let c := extChartAt IE p
    let q := nativeGeodesicInChart A z t
    let v := mfderiv IR IE (nativeGeodesicInChart A z) t (1 : ℝ)
    (G.metric q).bilinear v v =
      (G.metric (c.symm z.1)).bilinear (chartFrame p z.2 (c.symm z.1)) (chartFrame p z.2 (c.symm z.1)) := by
  rw [nativeGeodesicInChart_velocity A hz ht]
  exact A.unitPhase_energy (actual_chart_metric G p) hz ht

#print axioms exists_actualChartSprayGerm
#print axioms nativeGeodesicInChart_smooth
#print axioms nativeGeodesicInChart_velocity
#print axioms nativeGeodesicInChart_initial
#print axioms nativeGeodesicInChart_metric_energy

end CannasHarness.Smooth.Ch06RiemannianCoordinates
