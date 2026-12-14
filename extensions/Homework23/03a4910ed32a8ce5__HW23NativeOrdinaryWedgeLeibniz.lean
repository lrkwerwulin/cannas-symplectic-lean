import CannasHarness.HW23ActualModelExteriorWedge

/-! Transfer the actual model wedge identity to the same original native
circle-invariant exterior sections for all ordinary degrees. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
noncomputable section
open ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] in
theorem chartExterior_homogeneous (n : ℕ) (x : M) (s : invariantForms IM M)
    (hs : s ∈ formDegree IM M (invariantForms IM M) n) (q : E) :
    chartExterior M x s.val q ∈ ⋀[ℝ]^n (Module.Dual ℝ E) := by
  let a := (extChartAt IM x).symm
  let L : E →ₗ[ℝ] TangentSpace IM (a q) := (mfderiv IM IM a q).toLinearMap
  change ExteriorAlgebra.map L.dualMap (s.val (a q)) ∈ ⋀[ℝ]^n (Module.Dual ℝ E)
  exact exteriorMap_homogeneous L.dualMap (hs (a q))

omit [FiniteDimensional ℝ E] in
theorem chartExteriorAlg_out_in (p : M) (s : invariantForms IM M) :
    ExteriorAlgebra.map (chartOutLinear M p p).dualMap
      (chartExterior M p s.val (extChartAt IM p p)) = s.val p := by
  let a := extChartAt IM p
  let q := a p
  have hp : p ∈ a.source := mem_extChartAt_source p
  have eq : a.symm q = p := a.left_inv hp
  let A : E →ₗ[ℝ] E := (show E →L[ℝ] E from mfderiv IM IM a.symm q).toLinearMap
  let B : E →ₗ[ℝ] E := chartOutLinear M p p
  let S : M → EA (Module.Dual ℝ E) := fun u => s.val u
  have hD := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := IM) hp
  have hR : Set.range (IM : E → E) = Set.univ := by simp [modelWithCornersSelf_coe]
  rw [hR,mfderivWithin_univ] at hD
  have he : A.comp B = LinearMap.id := by
    ext v
    exact congrArg (fun L : E →L[ℝ] E => L v) hD
  change (ExteriorAlgebra.map B.dualMap |>.comp (ExteriorAlgebra.map A.dualMap)) (S (a.symm q)) = S p
  rw [ExteriorAlgebra.map_comp_map,LinearMap.dualMap_comp_dualMap,he,LinearMap.dualMap_id,
    ExteriorAlgebra.map_id,eq]
  rfl

theorem invariantNativeExteriorDerivative_wedge (n m : ℕ)
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q))
    (s t : invariantForms IM M)
    (hs : s ∈ formDegree IM M (invariantForms IM M) n)
    (ht : t ∈ formDegree IM M (invariantForms IM M) m) :
    invariantNativeExteriorDerivative M (n+m) hR (s*t) =
      invariantNativeExteriorDerivative M n hR s * t +
        (-1:ℝ)^n • (s * invariantNativeExteriorDerivative M m hR t) := by
  apply Subtype.ext
  funext p
  let q := extChartAt IM p p
  let A := chartExterior M p s.val
  let B := chartExterior M p t.val
  let K : EA (Module.Dual ℝ E) →ₐ[ℝ] EA (Module.Dual ℝ (TangentSpace IM p)) :=
    ExteriorAlgebra.map (chartOutLinear M p p).dualMap
  have hdS : DifferentiableAt ℝ (chartNativeAlternating M n p s.val) q :=
    ContDiffAt.differentiableAt
      (chartNativeAlternating_smoothAt_of_germ M n p p (mem_extChartAt_source p) s.val (s.prop.1 p)) (by simp)
  have hdT : DifferentiableAt ℝ (chartNativeAlternating M m p t.val) q :=
    ContDiffAt.differentiableAt
      (chartNativeAlternating_smoothAt_of_germ M m p p (mem_extChartAt_source p) t.val (t.prop.1 p)) (by simp)
  have eq : chartExterior M p (s*t).val = fun u => A u * B u := by
    funext u
    change chartExterior M p (s.val * t.val) u = _
    rw [← chartExteriorAlg_apply,map_mul,chartExteriorAlg_apply,chartExteriorAlg_apply]
  have hd := chartExteriorD_super n m A B q
    (chartExterior_homogeneous M n p s hs) (chartExterior_homogeneous M m p t ht) hdS hdT
  have hA : K (A q) = s.val p := chartExteriorAlg_out_in M p s
  have hB : K (B q) = t.val p := chartExteriorAlg_out_in M p t
  change K (chartExteriorD (n+m) (chartExterior M p (s*t).val) q) =
    K (chartExteriorD n A q) * t.val p + (-1:ℝ)^n • (s.val p * K (chartExteriorD m B q))
  rw [eq,hd,map_add,map_smul,map_mul,map_mul,hA,hB]

#print axioms chartExterior_homogeneous
#print axioms chartExteriorAlg_out_in
#print axioms invariantNativeExteriorDerivative_wedge

end CannasHarness.HW23
