import CannasHarness.HW23ActualBookMovingTangent
import CannasHarness.HW23NativeCrossExteriorPullbackD
import CannasHarness.HW23ActualCartanDifferential

/-! Genuine restriction from the upstairs manifold to its literal
nonfixed open subset: the actual open inclusion pulls back the native
invariant exterior forms and intertwines the true radian contraction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
local notation "Forms" => invariantForms IM M

omit [FiniteDimensional ℝ E] in
private theorem movingRestrict_invariant
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (a : Forms) (g : Circle) (p : hw23ActualBookMovingOpen h) :
    let U := hw23ActualBookMovingOpen h
    let i : U → M := Subtype.val
    let P := hw23ActualExteriorPullback (E:=E) (F:=E) i
    rotationPull IM U g p (P a.val (g • p)) = P a.val p := by
  dsimp only
  let U := hw23ActualBookMovingOpen h
  let j : U → M := Subtype.val
  let L : E →ₗ[ℝ] E := (mfderiv IM IM j p).toLinearMap
  let L' : E →ₗ[ℝ] E := (mfderiv IM IM j (g • p)).toLinearMap
  let A : E →ₗ[ℝ] E := (mfderiv IM IM (fun q : U => g • q) p).toLinearMap
  let B : E →ₗ[ℝ] E := (mfderiv IM IM (fun q : M => g • q) (p : M)).toLinearMap
  have e : L'.comp A = B.comp L := LinearMap.ext fun v =>
    hw23ActualBookMoving_tangentIncl_smul h g p v
  change ((ExteriorAlgebra.map A.dualMap).comp (ExteriorAlgebra.map L'.dualMap))
    (a.val (g • (p : M))) = ExteriorAlgebra.map L.dualMap (a.val (p : M))
  rw [ExteriorAlgebra.map_comp_map,LinearMap.dualMap_comp_dualMap,e,
    ← LinearMap.dualMap_comp_dualMap,← ExteriorAlgebra.map_comp_map]
  exact congrArg (ExteriorAlgebra.map L.dualMap) (a.property.2 g (p : M))

omit [FiniteDimensional ℝ E] in
def hw23ActualBookMovingRestrictForms
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    Forms →ₐ[ℝ] invariantForms IM (hw23ActualBookMovingOpen h) := by
  let U := hw23ActualBookMovingOpen h
  let i : U → M := Subtype.val
  let P := hw23ActualExteriorPullback (E:=E) (F:=E) i
  have hi : ContMDiff IM IM ∞ i := contMDiff_subtype_val
  refine (P.comp (invariantForms IM M).val).codRestrict (invariantForms IM U) ?_
  intro a
  change (∀ p : U, P a.val ∈ germAlgebra IM U p) ∧
    (∀ (g : Circle) (p : U), rotationPull IM U g p (P a.val (g • p)) = P a.val p)
  refine ⟨?_, movingRestrict_invariant h a⟩
  intro p
  exact hw23ActualExteriorPullback_germ isOpen_univ hi.contMDiffOn (mem_univ p)
    (a.property.1 (p : M))

omit [FiniteDimensional ℝ E] in
theorem hw23ActualBookMovingRestrictForms_val
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (a : Forms) :
    (hw23ActualBookMovingRestrictForms h a).val =
      hw23ActualExteriorPullback (E:=E) (F:=E)
        (Subtype.val : hw23ActualBookMovingOpen h → M) a.val := rfl

omit [FiniteDimensional ℝ E] in
theorem hw23ActualBookMovingRestrictForms_grade
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    {n : ℕ} (a : Forms) (ha : a ∈ formDegree IM M Forms n) :
    hw23ActualBookMovingRestrictForms h a ∈
      formDegree IM (hw23ActualBookMovingOpen h)
        (invariantForms IM (hw23ActualBookMovingOpen h)) n := by
  intro p
  exact hw23ActualExteriorPullback_degree (E:=E) (F:=E)
    (Subtype.val : hw23ActualBookMovingOpen h → M) ha p

omit [FiniteDimensional ℝ E] in
theorem hw23ActualBookMovingRestrictForms_insertion
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (a : Forms) :
    hw23ActualBookMovingRestrictForms h
      (actualCartanContraction M (hw23StockCircle_time_smooth h) a) =
      actualCartanContraction (hw23ActualBookMovingOpen h)
        (hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth h))
        (hw23ActualBookMovingRestrictForms h a) := by
  apply Subtype.ext
  funext p
  let U := hw23ActualBookMovingOpen h
  let L : E →ₗ[ℝ] E := (mfderiv IM IM (Subtype.val : U → M) p).toLinearMap
  let x : E := circleOrbitField IM U p
  let y : E := circleOrbitField IM M (p : M)
  have hxy : L x = y := hw23ActualBookMoving_tangentIncl_orbit h p
  have e : (evalVector x).comp L.dualMap = evalVector y := by
    ext w
    change w (L x) = w y
    rw [hxy]
  change ExteriorAlgebra.map L.dualMap
      (fibreInsert (evalVector y) (a.val (p : M))) =
    fibreInsert (evalVector x) (ExteriorAlgebra.map L.dualMap (a.val (p : M)))
  rw [← e]
  exact fibreInsert_natural L.dualMap (evalVector x) (a.val (p : M))

#print axioms hw23ActualBookMovingRestrictForms_val
#print axioms hw23ActualBookMovingRestrictForms_grade
#print axioms hw23ActualBookMovingRestrictForms_insertion
end CannasHarness.HW23
