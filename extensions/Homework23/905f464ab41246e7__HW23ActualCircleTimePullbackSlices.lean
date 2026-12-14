import CannasHarness.HW23ActualCircleTimeChart

/-! Exact slices of the ordinary pullback under genuine circle-time in an
actual chart: horizontals are fixed by invariance, and the mixed time
slice at zero is precisely the original radian contraction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4300000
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

def actualTimeAlternatingPull (n : ℕ) (x : M) (s : invariantForms IM M) (p : ℝ × E) :
    (ℝ × E) [⋀^Fin n]→L[ℝ] ℝ :=
  (chartNativeAlternating M n x s.val (actualCircleTimeChart M x p)).compContinuousLinearMap
    (fderiv ℝ (actualCircleTimeChart M x) p)

theorem actualTimeAlternatingPull_horizontal_germ
    (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) (x : M) (s : invariantForms IM M)
    {u : E} (hu : u ∈ (extChartAt IM x).target) (v : Fin n → E) :
    (fun t : ℝ => actualTimeAlternatingPull M n x s (t,u) (flowHorizontal ∘ v)) =ᶠ[𝓝 0]
      fun _ => chartNativeAlternating M n x s.val u v := by
  let a := extChartAt IM x
  let p := a.symm u
  let b : ℝ → M := fun t => Circle.exp t • p
  let g : ℝ × E → E := actualCircleTimeChart M x
  have hp : p ∈ a.source := a.map_target hu
  have hp' : a p = u := a.right_inv hu
  have hb : ContinuousAt b 0 := (circleTimeOrbit_contMDiff M h p).continuous.continuousAt
  have hm : a.source ∈ 𝓝 (b 0) := by
    have he : b 0 = p := by simp [b]
    rw [he]
    exact extChartAt_source_mem_nhds' hp
  filter_upwards [hb.preimage_mem_nhds hm] with t ht
  let z := Circle.exp t
  let R : M → M := fun q => z • q
  let Rt : E → E := actualMapInCharts M R x x
  have hd : DifferentiableAt ℝ g (t,u) :=
    (actualCircleTimeChart_contDiffAt M h x t hu ht).differentiableAt (by simp)
  have hx : (fun q => pullNativeExterior M R q (s.val (R q))) = s.val := funext (s.prop.2 z)
  have hG := chartNativeAlternating_pull_germ M n s.val R (circleRotation_C2_of_nativeTime M h z)
    x x p hp ht
  rw [hx,hp'] at hG
  have hEval : (chartNativeAlternating M n x s.val (Rt u)).compContinuousLinearMap
        (fderiv ℝ Rt u) = chartNativeAlternating M n x s.val u := hG.eq_of_nhds.symm
  have htup : (fderiv ℝ g (t,u)) ∘ flowHorizontal ∘ v = (fderiv ℝ Rt u) ∘ v := by
    funext i
    exact fderiv_restrict_flowHorizontal g t u (v i) hd
  change chartNativeAlternating M n x s.val (g (t,u))
    ((fderiv ℝ g (t,u)) ∘ flowHorizontal ∘ v) = chartNativeAlternating M n x s.val u v
  rw [htup]
  exact DFunLike.congr_fun hEval v

omit [FiniteDimensional ℝ E] in
theorem actualTimeChart_fderiv_oneTimeTuple
    (h : ContMDiff IP IM ∞ (circleTime M)) (x : M) {u : E}
    (hu : u ∈ (extChartAt IM x).target) (n : ℕ) (v : Fin n → E) :
    (fderiv ℝ (actualCircleTimeChart M x) (0,u)) ∘ (oneTimeTuple v) =
      Fin.cons
        (mfderiv IM IM (extChartAt IM x) ((extChartAt IM x).symm u)
          (circleOrbitField IM M ((extChartAt IM x).symm u))) v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Function.comp_apply,oneTimeTuple,Fin.cons_zero] using actualCircleTimeChart_timeAtZero M h x hu
  · simpa only [Function.comp_apply,oneTimeTuple,Fin.cons_succ] using
      actualCircleTimeChart_horizontalAtZero M h x hu (v j)

theorem actualChartExterior_eval_contraction
    (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) (x : M)
    (s : invariantForms IM M) {u : E} (hu : u ∈ (extChartAt IM x).target) (v : Fin n → E) :
    chartNativeAlternating M (n+1) x s.val u
        (Fin.cons
          (mfderiv IM IM (extChartAt IM x) ((extChartAt IM x).symm u)
            (circleOrbitField IM M ((extChartAt IM x).symm u))) v) =
      chartNativeAlternating M n x (actualCartanContraction M h s).val u v := by
  let a := extChartAt IM x
  let p := a.symm u
  let B : TangentSpace IM p →L[ℝ] E := mfderiv IM IM a p
  let A : E →L[ℝ] TangentSpace IM p := mfderiv IM IM a.symm u
  let W : TangentSpace IM p := circleOrbitField IM M p
  have hInv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := IM) hu
  have hR : Set.range (IM : E → E) = Set.univ := by simp [modelWithCornersSelf_coe]
  rw [hR,mfderivWithin_univ] at hInv
  have hW : A (B W) = W := congrArg (fun L : TangentSpace IM p →L[ℝ] TangentSpace IM p => L W) hInv
  have hEq : (evalVector (B W)).comp A.toLinearMap.dualMap = evaluateTangent IM M W := by
    ext w
    change w (A (B W)) = w W
    rw [hW]
  change evaluateExteriorTuple (n+1) (Fin.cons (B W) v)
      (ExteriorAlgebra.map A.toLinearMap.dualMap (s.val p)) =
    evaluateExteriorTuple n v
      (ExteriorAlgebra.map A.toLinearMap.dualMap (fibreInsert (evaluateTangent IM M W) (s.val p)))
  simp only [evaluateExteriorTuple,Fin.tail_cons,Fin.cons_zero] 
  rw [← fibreInsert_natural,hEq]

theorem actualTimeAlternatingPull_oneTimeAtZero
    (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) (x : M) (s : invariantForms IM M)
    {u : E} (hu : u ∈ (extChartAt IM x).target) (v : Fin n → E) :
    actualTimeAlternatingPull M (n+1) x s (0,u) (oneTimeTuple v) =
      chartNativeAlternating M n x (actualCartanContraction M h s).val u v := by
  unfold actualTimeAlternatingPull
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,actualCircleTimeChart_zero M x hu,
    actualTimeChart_fderiv_oneTimeTuple M h x hu n v]
  exact actualChartExterior_eval_contraction M h n x s hu v

#print axioms actualTimeAlternatingPull_horizontal_germ
#print axioms actualTimeChart_fderiv_oneTimeTuple
#print axioms actualChartExterior_eval_contraction
#print axioms actualTimeAlternatingPull_oneTimeAtZero

end CannasHarness.HW23
