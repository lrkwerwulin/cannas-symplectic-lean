import CannasHarness.Chapter06RiemannianNativeGeodesicGerm

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasRiemannianExponentialRaw
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [T2Space M] in
/-- The chart form is the original metric on the actual inverse chart derivative. -/
theorem raw_original_metric (G : SmoothRiemannianMetric E M) (p : M)
    (y u v : E) (hy : y ∈ (extChartAt IE p).target) :
    let c := extChartAt IE p
    chartGram G p y u v = (G.metric (c.symm y)).bilinear
      (mfderiv IE IE c.symm y u) (mfderiv IE IE c.symm y v) := by
  let q := (extChartAt IE p).symm y
  exact (chartGram_apply G p y u v).trans
    (congrArg₂ (fun (a b : TangentSpace IE q) => (G.metric q).bilinear a b)
      (chartFrame_eq_actual_dinverse p hy u) (chartFrame_eq_actual_dinverse p hy v))

/-- A genuine jointly smooth time-one family from only the original g
and a point. Holds on an open time interval containing [0,1]. -/
theorem raw_native_germ_with_energy (G : SmoothRiemannianMetric E M) (p : M) :
    ∃ A : ActualChartSprayGerm G p, (extChartAt IE p p,0) ∈ A.unitDomain ∧ IsOpen A.unitDomain ∧
      ContDiffOn ℝ ∞ A.unitPhase (Ioo (-2:ℝ) 2 ×ˢ A.unitDomain) ∧
      ∀ z ∈ A.unitDomain,
        let c := extChartAt IE p
        let γ : ℝ → M := fun t => c.symm (A.unitPhase (t,z)).1
        ContMDiffOn IR IE ∞ γ (Ioo (-2:ℝ) 2) ∧ γ 0 = c.symm z.1 ∧
        (mfderiv IR IE γ 0 (1:ℝ) = mfderiv IE IE c.symm z.1 z.2) ∧
        ∀ t ∈ Ioo (-2:ℝ) 2, (G.metric (γ t)).bilinear
          (mfderiv IR IE γ t (1:ℝ)) (mfderiv IR IE γ t (1:ℝ)) =
            (G.metric (γ 0)).bilinear (mfderiv IR IE γ 0 (1:ℝ)) (mfderiv IR IE γ 0 (1:ℝ)) := by
  obtain ⟨A⟩ := exists_actualChartSprayGerm G p
  refine ⟨A,A.zero_in_unitDomain,A.unitDomain_open,A.unitPhase_smooth,?_⟩
  intro z hz
  let c := extChartAt IE p
  let γ : ℝ → M := nativeGeodesicInChart A z
  change ContMDiffOn IR IE ∞ γ (Ioo (-2:ℝ) 2) ∧ γ 0 = c.symm z.1 ∧
    (mfderiv IR IE γ 0 (1:ℝ) = mfderiv IE IE c.symm z.1 z.2) ∧
    ∀ t ∈ Ioo (-2:ℝ) 2, (G.metric (γ t)).bilinear
      (mfderiv IR IE γ t (1:ℝ)) (mfderiv IR IE γ t (1:ℝ)) =
        (G.metric (γ 0)).bilinear (mfderiv IR IE γ 0 (1:ℝ)) (mfderiv IR IE γ 0 (1:ℝ))
  have hi := nativeGeodesicInChart_initial A hz
  have h0 : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have hz0 : z.1 ∈ c.target := by simpa only [A.unitPhase_initial hz] using A.unitPhase_stays hz h0
  refine ⟨nativeGeodesicInChart_smooth A hz, hi.1,
    hi.2.trans (chartFrame_eq_actual_dinverse p hz0 z.2),?_⟩
  intro t ht
  exact (nativeGeodesicInChart_metric_energy A hz ht).trans (nativeGeodesicInChart_metric_energy A hz h0).symm

/-- The actual endpoint-pair (q, γqv(1)) has invertible differential at
the zero, and the native IFT produces its inverse in the same coordinates. -/
theorem raw_endpoint_chart (G : SmoothRiemannianMetric E M) (p : M) :
    ∃ A : ActualChartSprayGerm G p,
      (∀ u w : E, fderiv ℝ (fun z : E × E => (A.unitPhase (1,z)).1)
        (extChartAt IE p p, 0) (u,w) = u+w) ∧
      ∃ D : OpenPartialHomeomorph (E × E) (E × E),
        (extChartAt IE p p,0) ∈ D.source ∧ (extChartAt IE p p,extChartAt IE p p) ∈ D.target ∧
        (D : (E × E) → E × E) = (fun z => (z.1,(A.unitPhase (1,z)).1)) ∧
        ContDiffAt ℝ ∞ D.symm (extChartAt IE p p,extChartAt IE p p) := by
  obtain ⟨A⟩ := exists_actualChartSprayGerm G p
  exact ⟨A,A.exp_deriv A.zero_in_unitDomain,A.endpointPair_localInverse A.zero_in_unitDomain⟩

#print axioms raw_original_metric
#print axioms raw_native_germ_with_energy
#print axioms raw_endpoint_chart
end CannasRiemannianExponentialRaw
