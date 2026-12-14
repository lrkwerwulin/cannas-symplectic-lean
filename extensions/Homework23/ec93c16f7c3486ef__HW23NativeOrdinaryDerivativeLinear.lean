import CannasHarness.HW23ExteriorDegreesEvaluationVanishing
import CannasHarness.HW23NativeOrdinaryWedgeLeibniz

/-! Bundle the same true ordinary derivative as a linear map on all original
invariant exterior forms by summing its actual degree components. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5800000
noncomputable section
open ExteriorAlgebra
open scoped BigOperators Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)

omit [MulAction Circle M] [IsManifold IM ∞ M] in
theorem chartNativeAlternating_add (k : ℕ) (p : M) (a b : Sections IM M) :
    chartNativeAlternating M k p (a+b) =
      fun q => chartNativeAlternating M k p a q + chartNativeAlternating M k p b q := by
  funext q
  unfold chartNativeAlternating
  rw [← chartExteriorAlg_apply,map_add,chartExteriorAlg_apply,chartExteriorAlg_apply,map_add]

omit [MulAction Circle M] [IsManifold IM ∞ M] in
theorem chartNativeAlternating_smul (k : ℕ) (p : M) (r : ℝ) (a : Sections IM M) :
    chartNativeAlternating M k p (r • a) =
      fun q => r • chartNativeAlternating M k p a q := by
  funext q
  unfold chartNativeAlternating
  rw [← chartExteriorAlg_apply,map_smul,chartExteriorAlg_apply,map_smul]

def invariantDByDegreeLinear
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q)) (k : ℕ) : invariantForms IM M →ₗ[ℝ] invariantForms IM M where
  toFun := invariantNativeExteriorDerivative M k hR
  map_add' a b := by
    apply Subtype.ext
    funext p
    let q := extChartAt IM p p
    let K : EA (Module.Dual ℝ E) →ₐ[ℝ] EA (Module.Dual ℝ (TangentSpace IM p)) :=
      ExteriorAlgebra.map (chartOutLinear M p p).dualMap
    let P : (E [⋀^Fin (k+1)]→L[ℝ] ℝ) →ₗ[ℝ] EA (Module.Dual ℝ (TangentSpace IM p)) :=
      K.toLinearMap.comp (realizeAlternatingLinear (k+1))
    let W := fun s : Sections IM M => chartNativeAlternating M k p s
    have hA : DifferentiableAt ℝ (W a.val) q :=
      ContDiffAt.differentiableAt
        (chartNativeAlternating_smoothAt_of_germ M k p p (mem_extChartAt_source p) a.val (a.prop.1 p)) (by simp)
    have hB : DifferentiableAt ℝ (W b.val) q :=
      ContDiffAt.differentiableAt
        (chartNativeAlternating_smoothAt_of_germ M k p p (mem_extChartAt_source p) b.val (b.prop.1 p)) (by simp)
    change P (extDeriv (W (a.val+b.val)) q) = P (extDeriv (W a.val) q) + P (extDeriv (W b.val) q)
    have eq : W (a.val+b.val) = fun u => W a.val u + W b.val u :=
      chartNativeAlternating_add M k p _ _
    rw [eq,extDeriv_fun_add hA hB,map_add]
  map_smul' r a := by
    apply Subtype.ext
    funext p
    let q := extChartAt IM p p
    let K : EA (Module.Dual ℝ E) →ₐ[ℝ] EA (Module.Dual ℝ (TangentSpace IM p)) :=
      ExteriorAlgebra.map (chartOutLinear M p p).dualMap
    let P : (E [⋀^Fin (k+1)]→L[ℝ] ℝ) →ₗ[ℝ] EA (Module.Dual ℝ (TangentSpace IM p)) :=
      K.toLinearMap.comp (realizeAlternatingLinear (k+1))
    let W := fun s : Sections IM M => chartNativeAlternating M k p s
    change P (extDeriv (W (r • a.val)) q) = r • P (extDeriv (W a.val) q)
    have eq : W (r • a.val) = fun u => r • W a.val u := chartNativeAlternating_smul M k p r _
    have h : extDeriv (fun u => r • W a.val u) q = r • extDeriv (W a.val) q :=
      extDeriv_fun_smul r (W a.val)
    rw [eq,h,map_smul]

theorem invariantDByDegreeLinear_apply
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q)) (k : ℕ) (s : invariantForms IM M) :
    invariantDByDegreeLinear (E := E) M hR k s = invariantNativeExteriorDerivative M k hR s := rfl

theorem invariantDByDegreeLinear_wrongDegree
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q)) (n k : ℕ) (h : n ≠ k) (s : invariantForms IM M)
    (hs : s ∈ formDegree IM M (invariantForms IM M) k) :
    invariantDByDegreeLinear (E := E) M hR n s = 0 := by
  apply Subtype.ext
  funext p
  have hz : chartNativeAlternating M n p s.val = 0 := by
    funext q
    apply ContinuousAlternatingMap.ext
    intro v
    change evaluateExteriorTuple n v (chartExterior M p s.val q) = 0
    exact exteriorTuple_wrongDegree n (chartExterior_homogeneous M k p s hs q) h v
  change ExteriorAlgebra.map (chartOutLinear M p p).dualMap
    (realizeAlternatingLinear (n+1) (extDeriv (chartNativeAlternating M n p s.val)
      (extChartAt IM p p))) = 0
  rw [hz]
  have hD : extDeriv (0 : E → E [⋀^Fin n]→L[ℝ] ℝ) (extChartAt IM p p) = 0 := by
    have hz : ContinuousAlternatingMap.alternatizeUncurryFin (0 : E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℝ) = 0 := by
      rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,map_zero]
    simpa [extDeriv] using hz
  rw [hD,map_zero,map_zero]

theorem pureInvariantForms_aboveDimension_zero (k : ℕ) (hk : Module.finrank ℝ E < k)
    (s : invariantForms IM M) (hs : s ∈ formDegree IM M (invariantForms IM M) k) :
    s = 0 := by
  apply Subtype.ext
  funext p
  change (show EA (Module.Dual ℝ E) from s.val p) = 0
  let a : EA (Module.Dual ℝ E) := s.val p
  change a = 0
  exact actualExteriorAboveDimension_zero (show a ∈ ⋀[ℝ]^k (Module.Dual ℝ E) from hs p) hk

def nativeOrdinaryD
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q)) : invariantForms IM M →ₗ[ℝ] invariantForms IM M :=
  ∑ k ∈ Finset.range (Module.finrank ℝ E + 1), invariantDByDegreeLinear (E := E) M hR k

theorem nativeOrdinaryD_eq_sameDegree
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q)) (k : ℕ) (s : invariantForms IM M)
    (hs : s ∈ formDegree IM M (invariantForms IM M) k) :
    nativeOrdinaryD (E := E) M hR s = invariantNativeExteriorDerivative M k hR s := by
  by_cases hk : k ∈ Finset.range (Module.finrank ℝ E+1)
  · unfold nativeOrdinaryD
    simp only [LinearMap.sum_apply]
    rw [Finset.sum_eq_single k]
    · rfl
    · intro i _ h'i
      exact invariantDByDegreeLinear_wrongDegree M hR i k h'i s hs
    · exact fun h' => False.elim (h' hk)
  · have hgt : Module.finrank ℝ E < k := by simpa using hk
    rw [← invariantDByDegreeLinear_apply M hR, pureInvariantForms_aboveDimension_zero M k hgt s hs,
      map_zero,map_zero]

theorem nativeOrdinaryD_degree
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q)) {k : ℕ} {s : invariantForms IM M}
    (hs : s ∈ formDegree IM M (invariantForms IM M) k) :
    nativeOrdinaryD (E := E) M hR s ∈ formDegree IM M (invariantForms IM M) (k+1) := by
  rw [nativeOrdinaryD_eq_sameDegree M hR k s hs]
  exact invariantNativeExteriorDerivative_degree M k hR s

theorem nativeOrdinaryD_super
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q)) {k l : ℕ} {s t : invariantForms IM M}
    (hs : s ∈ formDegree IM M (invariantForms IM M) k)
    (ht : t ∈ formDegree IM M (invariantForms IM M) l) :
    nativeOrdinaryD (E := E) M hR (s*t) = nativeOrdinaryD (E := E) M hR s * t + (-1:ℝ)^k • (s * nativeOrdinaryD (E := E) M hR t) := by
  have hU : s*t ∈ formDegree IM M (invariantForms IM M) (k+l) :=
    fun p => fibre_wedge (hs p) (ht p)
  rw [nativeOrdinaryD_eq_sameDegree M hR (k+l) (s*t) hU,
    nativeOrdinaryD_eq_sameDegree M hR k s hs,nativeOrdinaryD_eq_sameDegree M hR l t ht]
  exact invariantNativeExteriorDerivative_wedge M k l hR s t hs ht

#print axioms chartNativeAlternating_add
#print axioms chartNativeAlternating_smul
#print axioms invariantDByDegreeLinear_apply
#print axioms invariantDByDegreeLinear_wrongDegree
#print axioms pureInvariantForms_aboveDimension_zero
#print axioms nativeOrdinaryD_eq_sameDegree
#print axioms nativeOrdinaryD_degree
#print axioms nativeOrdinaryD_super

end CannasHarness.HW23
