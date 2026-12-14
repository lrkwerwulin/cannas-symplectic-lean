import CannasHarness.HW23CircleTimeMixedCartanChart

/-! Transport the actual mixed time comparison to the original invariant
exterior algebra. The finite ordinary-degree sum is compared by the
actual zero and top endpoints, so mixed-degree inputs are included. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
noncomputable section
open ExteriorAlgebra
open scoped BigOperators Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IM

theorem invariantForms_eq_of_pure_chartEvaluations (n : ℕ) (a b : invariantForms IM M)
    (ha : a ∈ formDegree IM M (invariantForms IM M) n)
    (hb : b ∈ formDegree IM M (invariantForms IM M) n)
    (h : ∀ (p : M) (v : Fin n → E),
      chartNativeAlternating M n p a.val (extChartAt IM p p) v =
        chartNativeAlternating M n p b.val (extChartAt IM p p) v) :
    a = b := by
  apply Subtype.ext
  funext p
  let q := extChartAt IM p p
  have hc : chartNativeAlternating M n p a.val q = chartNativeAlternating M n p b.val q :=
    ContinuousAlternatingMap.ext (h p)
  have e : chartExterior M p a.val q = chartExterior M p b.val q :=
    exteriorTupleContinuous_inj n (chartExterior_homogeneous M n p a ha q)
      (chartExterior_homogeneous M n p b hb q) hc
  exact (chartExteriorAlg_out_in M p a).symm.trans
    ((congrArg (ExteriorAlgebra.map (chartOutLinear M p p).dualMap) e).trans (chartExteriorAlg_out_in M p b))

omit [IsManifold IM ∞ M] [MulAction Circle M] in
theorem chartNativeAlternating_neg (n : ℕ) (p : M) (a : Sections IM M) :
    chartNativeAlternating M n p (-a) = -chartNativeAlternating M n p a := by
  funext q
  let W : Sections IM M → E [⋀^Fin n]→L[ℝ] ℝ := fun s => chartNativeAlternating M n p s q
  have h : W ((-1:ℝ) • a) = (-1:ℝ) • W a :=
    congrFun (chartNativeAlternating_smul M n p (-1) a) q
  change W (-a) = -W a
  calc
    W (-a) = W ((-1:ℝ) • a) := congrArg W (neg_one_smul ℝ a).symm
    _ = (-1:ℝ) • W a := h
    _ = -W a := neg_one_smul ℝ (W a)

omit [IsManifold IM ∞ M] [MulAction Circle M] in
theorem chartNativeAlternating_zero (n : ℕ) (p : M) :
    chartNativeAlternating M n p (0 : Sections IM M) = 0 := by
  funext u
  unfold chartNativeAlternating
  rw [← chartExteriorAlg_apply,map_zero,map_zero]
  rfl

omit [FiniteDimensional ℝ E] in
theorem actualCartanContraction_lower_degree
    (h : ContMDiff IP IM ∞ (circleTime M)) {k : ℕ} {a : invariantForms IM M}
    (ha : a ∈ formDegree IM M (invariantForms IM M) k) :
    actualCartanContraction M h a ∈ formDegree IM M (invariantForms IM M) (k-1) :=
  invariantInsert_degree IM M _ _ _ ha

theorem actualCartanMixed_native_succ
    (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) (a : invariantForms IM M) :
    actualCartanContraction M h
      (invariantNativeExteriorDerivative M (n+1) (circleRotation_C2_of_nativeTime M h) a) =
      -invariantNativeExteriorDerivative M n (circleRotation_C2_of_nativeTime M h)
        (actualCartanContraction M h a) := by
  let d := fun k => invariantNativeExteriorDerivative M k (circleRotation_C2_of_nativeTime M h)
  let c := actualCartanContraction M h
  have hD (k : ℕ) (s : invariantForms IM M) : d k s ∈ formDegree IM M (invariantForms IM M) (k+1) :=
    invariantNativeExteriorDerivative_degree M k (circleRotation_C2_of_nativeTime M h) s
  have hA : c (d (n+1) a) ∈ formDegree IM M (invariantForms IM M) (n+1) :=
    actualCartanContraction_lower_degree M h (hD (n+1) a)
  have hB : -(d n (c a)) ∈ formDegree IM M (invariantForms IM M) (n+1) :=
    Submodule.neg_mem _ (hD n (c a))
  apply invariantForms_eq_of_pure_chartEvaluations M (n+1) _ _ hA hB
  intro p v
  change chartNativeAlternating M (n+1) p (c (d (n+1) a)).val (extChartAt IM p p) v =
    chartNativeAlternating M (n+1) p (-(d n (c a)).val) (extChartAt IM p p) v
  rw [chartNativeAlternating_neg M (n+1) p (d n (c a)).val]
  exact actualCartanMixed_chart_succ M h n p a ((extChartAt IM p).map_source (mem_extChartAt_source p)) v

theorem actualCartanMixed_native_zero
    (h : ContMDiff IP IM ∞ (circleTime M)) (a : invariantForms IM M) :
    actualCartanContraction M h
      (invariantNativeExteriorDerivative M 0 (circleRotation_C2_of_nativeTime M h) a) = 0 := by
  let A := actualCartanContraction M h
    (invariantNativeExteriorDerivative M 0 (circleRotation_C2_of_nativeTime M h) a)
  have hA : A ∈ formDegree IM M (invariantForms IM M) 0 :=
    actualCartanContraction_lower_degree M h
      (invariantNativeExteriorDerivative_degree M 0 (circleRotation_C2_of_nativeTime M h) a)
  apply invariantForms_eq_of_pure_chartEvaluations M 0 A 0 hA (Submodule.zero_mem _)
  intro p v
  change chartNativeAlternating M 0 p A.val (extChartAt IM p p) v =
    chartNativeAlternating M 0 p 0 (extChartAt IM p p) v
  rw [chartNativeAlternating_zero M 0 p]
  exact actualCartanMixed_chart_zero M h p a ((extChartAt IM p).map_source (mem_extChartAt_source p)) v

theorem actualCartanMixed_anticommute
    (h : ContMDiff IP IM ∞ (circleTime M)) (a : invariantForms IM M) :
    actualCartanOrdinary M h (actualCartanContraction M h a) =
      -actualCartanContraction M h (actualCartanOrdinary M h a) := by
  let d := actualCartanOrdinary M h
  let c := actualCartanContraction M h
  let N := Module.finrank ℝ E
  let hR := circleRotation_C2_of_nativeTime M h
  let D := fun k => invariantNativeExteriorDerivative M k hR
  let F := fun k => c (D k a)
  have hd (b : invariantForms IM M) : d b = ∑ k ∈ Finset.range (N+1), D k b := by
    simp only [d,actualCartanOrdinary,nativeOrdinaryD,N,D,LinearMap.sum_apply,
      invariantDByDegreeLinear_apply]
  have hcD : c (d a) = ∑ k ∈ Finset.range (N+1), F k := by
    rw [hd a,map_sum]
  have h0 : F 0 = 0 := actualCartanMixed_native_zero M h a
  have hTopD : D (N+1) a = 0 := by
    apply pureInvariantForms_aboveDimension_zero M (N+1+1) (by omega)
    exact invariantNativeExteriorDerivative_degree M (N+1) hR a
  have hTop : F (N+1) = 0 := by
    change c (D (N+1) a) = 0
    rw [hTopD,map_zero]
  have hShift : ∑ k ∈ Finset.range (N+1), F (k+1) = ∑ k ∈ Finset.range (N+1), F k := by
    rw [Finset.sum_range_succ (fun k => F (k+1)) N,hTop,add_zero,
      Finset.sum_range_succ' F N,h0,add_zero]
  change d (c a) = -c (d a)
  rw [hd (c a),hcD,← hShift,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have he : F (k+1) = -D k (c a) := actualCartanMixed_native_succ M h k a
  rw [he,neg_neg]

#print axioms invariantForms_eq_of_pure_chartEvaluations
#print axioms chartNativeAlternating_neg
#print axioms chartNativeAlternating_zero
#print axioms actualCartanContraction_lower_degree
#print axioms actualCartanMixed_native_succ
#print axioms actualCartanMixed_native_zero
#print axioms actualCartanMixed_anticommute

end CannasHarness.HW23
