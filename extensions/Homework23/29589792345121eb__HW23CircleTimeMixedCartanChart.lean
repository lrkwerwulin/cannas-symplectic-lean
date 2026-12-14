import CannasHarness.HW23ActualCircleTimePullbackSlices

/-! Genuine Cartan mixed-term comparison in a chart, through evaluation
with one time vector. The minus sign comes from omitting a horizontal
slot after slot zero, not from a supplied Lie derivative identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
open ExteriorAlgebra Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IM

omit [FiniteDimensional ℝ E] in
theorem actualCircleTimeChart_contDiffAtZero
    (h : ContMDiff IP IM ∞ (circleTime M)) (x : M) {u : E}
    (hu : u ∈ (extChartAt IM x).target) :
    ContDiffAt ℝ 2 (actualCircleTimeChart M x) (0,u) := by
  apply actualCircleTimeChart_contDiffAt M h x 0 hu
  simpa [circleTime] using (extChartAt IM x).map_target hu

theorem actualTimeAlternatingPull_diffAtZero
    (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) (x : M) (s : invariantForms IM M)
    {u : E} (hu : u ∈ (extChartAt IM x).target) :
    DifferentiableAt ℝ (actualTimeAlternatingPull M n x s) (0,u) := by
  let g : ℝ × E → E := actualCircleTimeChart M x
  let om := chartNativeAlternating M n x s.val
  have hg : ContDiffAt ℝ 2 g (0,u) := actualCircleTimeChart_contDiffAtZero M h x hu
  have hw : DifferentiableAt ℝ om (g (0,u)) := by
    rw [show g (0,u) = u from actualCircleTimeChart_zero M x hu]
    exact ((chartNativeAlternating_smoothOn M n x s.val s.prop.1).contDiffAt
      ((standardExtChartTarget_open M x).mem_nhds hu)).differentiableAt (by simp)
  have hG : ContDiffAt ℝ 1 (fderiv ℝ g) (0,u) := hg.fderiv_right (by norm_num)
  exact (hw.comp _ (hg.differentiableAt (by simp))).continuousAlternatingMapCompContinuousLinearMap
    (hG.differentiableAt (by simp))

theorem actualTimeAlternatingPull_extDeriv_atZero
    (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) (x : M) (s : invariantForms IM M)
    {u : E} (hu : u ∈ (extChartAt IM x).target) :
    extDeriv (actualTimeAlternatingPull M n x s) (0,u) =
      actualTimeAlternatingPull M (n+1) x
        (invariantNativeExteriorDerivative M n (circleRotation_C2_of_nativeTime M h) s) (0,u) := by
  let g : ℝ × E → E := actualCircleTimeChart M x
  let om := chartNativeAlternating M n x s.val
  have hg : ContDiffAt ℝ 2 g (0,u) := actualCircleTimeChart_contDiffAtZero M h x hu
  have h0 : g (0,u) = u := actualCircleTimeChart_zero M x hu
  have hw : DifferentiableAt ℝ om (g (0,u)) := by
    rw [h0]
    exact ((chartNativeAlternating_smoothOn M n x s.val s.prop.1).contDiffAt
      ((standardExtChartTarget_open M x).mem_nhds hu)).differentiableAt (by simp)
  let b := invariantNativeExteriorDerivative M n (circleRotation_C2_of_nativeTime M h) s
  have hB : chartNativeAlternating M (n+1) x b.val (g (0,u)) = extDeriv om (g (0,u)) := by
    rw [h0]
    exact chartNativeAlternating_of_invariantNativeExteriorDerivative M n
      (circleRotation_C2_of_nativeTime M h) s x hu
  change extDeriv (fun p => (om (g p)).compContinuousLinearMap (fderiv ℝ g p)) (0,u) =
    (chartNativeAlternating M (n+1) x b.val (g (0,u))).compContinuousLinearMap (fderiv ℝ g (0,u))
  rw [hB]
  exact extDeriv_pullback hw hg (by simp)

theorem actualCartanMixed_chart_succ
    (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) (x : M) (s : invariantForms IM M)
    {u : E} (hu : u ∈ (extChartAt IM x).target) (v : Fin (n+1) → E) :
    chartNativeAlternating M (n+1) x
      (actualCartanContraction M h
        (invariantNativeExteriorDerivative M (n+1) (circleRotation_C2_of_nativeTime M h) s)).val u v =
      -chartNativeAlternating M (n+1) x
        (invariantNativeExteriorDerivative M n (circleRotation_C2_of_nativeTime M h)
          (actualCartanContraction M h s)).val u v := by
  let θ := actualTimeAlternatingPull M (n+1) x s
  let A := chartNativeAlternating M n x (actualCartanContraction M h s).val
  let w := oneTimeTuple v
  have hθ : DifferentiableAt ℝ θ (0,u) := actualTimeAlternatingPull_diffAtZero M h (n+1) x s hu
  have hA : DifferentiableAt ℝ A u :=
    ((chartNativeAlternating_smoothOn M n x (actualCartanContraction M h s).val
      (actualCartanContraction M h s).prop.1).contDiffAt
      ((standardExtChartTarget_open M x).mem_nhds hu)).differentiableAt (by simp)
  have hH : (fun t : ℝ => θ (t,u) (flowHorizontal ∘ v)) =ᶠ[𝓝 0]
      fun _ => θ (0,u) (flowHorizontal ∘ v) := by
    have e := actualTimeAlternatingPull_horizontal_germ M h (n+1) x s hu v
    filter_upwards [e] with t ht
    exact ht.trans e.eq_of_nhds.symm
  have hV (r : Fin n → E) : (fun q => θ (0,q) (oneTimeTuple r)) =ᶠ[𝓝 u] fun q => A q r := by
    filter_upwards [(standardExtChartTarget_open M x).mem_nhds hu] with q hq
    exact actualTimeAlternatingPull_oneTimeAtZero M h n x s hq r
  have hD : extDeriv θ (0,u) w = -extDeriv A u v :=
    derivative_oneTimeTuple_succ n θ A u hθ hA v hH hV
  have hPull := DFunLike.congr_fun (actualTimeAlternatingPull_extDeriv_atZero M h (n+1) x s hu) w
  rw [actualTimeAlternatingPull_oneTimeAtZero M h (n+1) x _ hu v] at hPull
  have hOut := chartNativeAlternating_of_invariantNativeExteriorDerivative M n
    (circleRotation_C2_of_nativeTime M h) (actualCartanContraction M h s) x hu
  rw [hOut]
  exact hPull.symm.trans hD

theorem actualCartanMixed_chart_zero
    (h : ContMDiff IP IM ∞ (circleTime M)) (x : M) (s : invariantForms IM M)
    {u : E} (hu : u ∈ (extChartAt IM x).target) (v : Fin 0 → E) :
    chartNativeAlternating M 0 x
      (actualCartanContraction M h
        (invariantNativeExteriorDerivative M 0 (circleRotation_C2_of_nativeTime M h) s)).val u v = 0 := by
  let θ := actualTimeAlternatingPull M 0 x s
  have hθ : DifferentiableAt ℝ θ (0,u) := actualTimeAlternatingPull_diffAtZero M h 0 x s hu
  have hH : (fun t : ℝ => θ (t,u) (fun i => Fin.elim0 i)) =ᶠ[𝓝 0]
      fun _ => θ (0,u) (fun i => Fin.elim0 i) := by
    have e := actualTimeAlternatingPull_horizontal_germ M h 0 x s hu v
    have hv : flowHorizontal ∘ v = fun (i : Fin 0) => Fin.elim0 i := by
      funext i; exact Fin.elim0 i
    rw [hv] at e
    filter_upwards [e] with t ht
    exact ht.trans e.eq_of_nhds.symm
  have eq := derivative_oneTimeTuple_zeroDegree θ u hθ hH
  have hV : (fun (i : Fin 0) => (Fin.elim0 i : E)) = v := by
    funext i; exact Fin.elim0 i
  rw [hV] at eq
  have hPull := DFunLike.congr_fun
    (actualTimeAlternatingPull_extDeriv_atZero M h 0 x s hu) (oneTimeTuple v)
  rw [actualTimeAlternatingPull_oneTimeAtZero M h 0 x _ hu v] at hPull
  exact hPull.symm.trans eq

#print axioms actualCircleTimeChart_contDiffAtZero
#print axioms actualTimeAlternatingPull_diffAtZero
#print axioms actualTimeAlternatingPull_extDeriv_atZero
#print axioms actualCartanMixed_chart_succ
#print axioms actualCartanMixed_chart_zero

end CannasHarness.HW23
