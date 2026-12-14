import CannasHarness.HW23ActualBasicExteriorSmoothDescent

/-! The reverse map is the literal projection pullback in the original
cotangent exterior algebra. It lands in the original smooth invariant
homogeneous model, is horizontal, and preserves the genuine wedge. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 24000
noncomputable section
open Set Function Topology TopologicalSpace Manifold ExteriorAlgebra
open scoped ContDiff Manifold
namespace CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "IB" => 𝓘(ℝ,B)
local notation "Forms" => invariantForms IM M
local notation "Pure" => formDegree IM M Forms
local notation "π" => hw23ActualCircleOrbitClass (M:=M)

def hw23ActualOrbitPullback (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (b : Q → EA (Module.Dual ℝ B)) : Sections IM M :=
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  hw23ActualExteriorPullback (E:=E) (F:=B) π b

theorem hw23ActualOrbitPullback_germ (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (b : Q → EA (Module.Dual ℝ B))
    (hb : letI := hw23ActualFreeCircleOrbitChartedSpace act free
      letI := hw23ActualFreeCircleOrbitIsManifold act free
      ∀ q, b ∈ germAlgebra IB Q q) (p : M) :
    hw23ActualOrbitPullback act free b ∈ germAlgebra IM M p := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  letI := hw23ActualFreeCircleOrbitIsManifold act free
  have hπ := hw23ActualCircleOrbitProjectionSmooth act free
  exact hw23ActualExteriorPullback_germ isOpen_univ hπ.contMDiffOn (mem_univ p) (hb (π p))

theorem hw23ActualOrbitPullback_invariant (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (b : Q → EA (Module.Dual ℝ B)) (g : Circle) (p : M) :
    rotationPull IM M g p (hw23ActualOrbitPullback act free b (g • p)) =
      hw23ActualOrbitPullback act free b p := by
  let d := hw23OriginalOrbitD act free p
  let d' := hw23OriginalOrbitD act free (g • p)
  let L := (mfderiv IM IM (fun q : M => g • q) p).toLinearMap
  have he := hw23OriginalOrbitD_rotation act free g p
  change d'.comp L = d at he
  change (ExteriorAlgebra.map L.dualMap |>.comp (ExteriorAlgebra.map d'.dualMap)) (b (π (g • p))) =
    ExteriorAlgebra.map d.dualMap (b (π p))
  rw [hw23ActualCircleOrbitClass_smul,ExteriorAlgebra.map_comp_map,LinearMap.dualMap_comp_dualMap,he]

def hw23ActualBasicExteriorPullback (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (b : Q → EA (Module.Dual ℝ B))
    (hG : letI := hw23ActualFreeCircleOrbitChartedSpace act free
      letI := hw23ActualFreeCircleOrbitIsManifold act free
      ∀ q, b ∈ germAlgebra IB Q q)
    (hD : ∀ q, b q ∈ ⋀[ℝ]^n (Module.Dual ℝ B)) : Pure n :=
  ⟨⟨hw23ActualOrbitPullback act free b,hw23ActualOrbitPullback_germ act free b hG,
      hw23ActualOrbitPullback_invariant act free b⟩,
    fun p => exteriorMap_homogeneous _ (hD (π p))⟩

theorem hw23ActualBasicExteriorPullback_horizontal (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (b : Q → EA (Module.Dual ℝ B))
    (hG : letI := hw23ActualFreeCircleOrbitChartedSpace act free
      letI := hw23ActualFreeCircleOrbitIsManifold act free
      ∀ q, b ∈ germAlgebra IB Q q)
    (hD : ∀ q, b q ∈ ⋀[ℝ]^n (Module.Dual ℝ B)) :
    hw23OriginalHorizontal (hw23ActualBasicExteriorPullback act free b hG hD) := by
  intro p u i hi
  let d := hw23OriginalOrbitD act free p
  let X : E := circleOrbitField IM M p
  change evaluateExteriorTuple n u (ExteriorAlgebra.map d.dualMap (b (π p))) = 0
  rw [evaluateExteriorTuple_natural]
  have hk : d.ker = ℝ ∙ X := (hw23ActualFreeCircleProjectionDifferential act free p).2
  have hm : X ∈ d.ker := hk.symm ▸ Submodule.mem_span_singleton_self X
  have hdu : (d ∘ u) i = 0 := by
    change d (u i) = 0
    rw [hi]
    exact hm
  let A := exteriorTupleAlternating n (b (π p))
  change A (d ∘ u) = 0
  have h := A.map_update_zero (d ∘ u) i
  rwa [← hdu,Function.update_eq_self] at h

theorem hw23ActualOrbitPullback_wedge (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (a b : Q → EA (Module.Dual ℝ B)) :
    hw23ActualOrbitPullback act free (a*b) =
      hw23ActualOrbitPullback act free a * hw23ActualOrbitPullback act free b := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  exact hw23ActualExteriorPullback_mul (E:=E) (F:=B) π a b

theorem hw23ActualBasicExteriorPullback_descend (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure n) (hor : hw23OriginalHorizontal a) :
    hw23ActualBasicExteriorPullback act free (hw23OriginalBasicFibre_descend act free a hor)
      (hw23OriginalBasicFibre_descend_germ act free a hor)
      (hw23OriginalBasicFibre_descend_degree act free a hor) = a := by
  apply Subtype.ext
  apply Subtype.ext
  exact funext (hw23OriginalBasicFibre_descend_pull act free a hor)

theorem hw23OriginalBasicFibre_descend_pullback (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (b : Q → EA (Module.Dual ℝ B))
    (hG : letI := hw23ActualFreeCircleOrbitChartedSpace act free
      letI := hw23ActualFreeCircleOrbitIsManifold act free
      ∀ q, b ∈ germAlgebra IB Q q)
    (hD : ∀ q, b q ∈ ⋀[ℝ]^n (Module.Dual ℝ B)) :
    hw23OriginalBasicFibre_descend act free (hw23ActualBasicExteriorPullback act free b hG hD)
      (hw23ActualBasicExteriorPullback_horizontal act free b hG hD) = b :=
  (hw23OriginalBasicFibre_descend_unique act free _ _ b hD (fun _ => rfl)).symm

#print axioms hw23ActualOrbitPullback_germ
#print axioms hw23ActualOrbitPullback_invariant
#print axioms hw23ActualBasicExteriorPullback_horizontal
#print axioms hw23ActualOrbitPullback_wedge
#print axioms hw23ActualBasicExteriorPullback_descend
#print axioms hw23OriginalBasicFibre_descend_pullback

end CannasHarness.HW23
