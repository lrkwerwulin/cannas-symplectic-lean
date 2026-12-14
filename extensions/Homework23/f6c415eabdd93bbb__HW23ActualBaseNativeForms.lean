import CannasHarness.HW23ActualBasicExteriorSmoothPullback
import CannasHarness.HW23CircleCartanMixedNative

/-! Package the exact homogeneous smooth forms on the single actual
orbit quotient. Horizontality is equivalent to the original Cartan
insertion being zero, including degree zero. No auxiliary form model. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 24000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra
open scoped ContDiff Manifold
namespace CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "IB" => 𝓘(ℝ,B)
local notation "Forms" => invariantForms IM M
local notation "Pure" => formDegree IM M Forms

abbrev HW23ActualBasePure
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :=
  {s : Q → EA (Module.Dual ℝ B) //
    (letI := hw23ActualFreeCircleOrbitChartedSpace act free
     letI := hw23ActualFreeCircleOrbitIsManifold act free
     ∀ q, s ∈ germAlgebra IB Q q) ∧ ∀ q, s q ∈ ⋀[ℝ]^n (Module.Dual ℝ B)}

def hw23ActualBasePure_pull
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) {n : ℕ}
    (b : HW23ActualBasePure act free n) : Pure n :=
  hw23ActualBasicExteriorPullback act free b.val b.property.1 b.property.2

def hw23ActualBasePure_descend
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) {n : ℕ}
    (a : Pure n) (ha : hw23OriginalHorizontal a) : HW23ActualBasePure act free n :=
  ⟨hw23OriginalBasicFibre_descend act free a ha,hw23OriginalBasicFibre_descend_germ act free a ha,
    hw23OriginalBasicFibre_descend_degree act free a ha⟩

theorem hw23ActualBasePure_pull_horizontal
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) {n : ℕ}
    (b : HW23ActualBasePure act free n) :
    hw23OriginalHorizontal (hw23ActualBasePure_pull act free b) :=
  hw23ActualBasicExteriorPullback_horizontal act free b.val b.property.1 b.property.2

theorem hw23ActualBasePure_pull_descend
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) {n : ℕ}
    (a : Pure n) (ha : hw23OriginalHorizontal a) :
    hw23ActualBasePure_pull act free (hw23ActualBasePure_descend act free a ha) = a :=
  hw23ActualBasicExteriorPullback_descend act free a ha

theorem hw23ActualBasePure_descend_pull
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) {n : ℕ}
    (b : HW23ActualBasePure act free n) :
    hw23ActualBasePure_descend act free (hw23ActualBasePure_pull act free b)
      (hw23ActualBasePure_pull_horizontal act free b) = b :=
  Subtype.ext (hw23OriginalBasicFibre_descend_pullback act free b.val b.property.1 b.property.2)

theorem hw23ActualBasePure_pull_injective
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) {n : ℕ} :
    Injective (hw23ActualBasePure_pull act free (n:=n)) := by
  intro a b e
  apply Subtype.ext
  funext q
  obtain ⟨p,rfl⟩ := Quotient.exists_rep q
  exact hw23ExteriorFibrePull_injective _ (hw23OriginalOrbitD_surjective act free p)
    (a.property.2 _) (b.property.2 _) (congrArg (fun u : Pure n => u.val.val p) e)

omit [ContinuousConstSMul Circle M] [T2Space M] in
theorem hw23OriginalHorizontal_iff_actualContraction
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) {n : ℕ} (a : Pure n) :
    hw23OriginalHorizontal a ↔ actualCartanContraction M h a.val = 0 := by
  cases n with
  | zero =>
    have hC : actualCartanContraction M h a.val = 0 :=
      invariantInsert_killZero IM M (circleOrbitField IM M) (circleOrbitField_smooth IM M h)
        (circleOrbitField_related IM M h (circleRotation_MDifferentiable_of_nativeTime M h))
        a.property
    exact ⟨fun _ => hC,fun _ _ _ i => Fin.elim0 i⟩
  | succ n =>
    rw [hw23OriginalHorizontal_iff_insert]
    constructor
    · intro hz
      apply Subtype.ext
      funext p
      exact hz p
    · intro hz p
      exact congrArg (fun w : Forms => w.val p) hz

#print axioms hw23ActualBasePure_pull_horizontal
#print axioms hw23ActualBasePure_pull_descend
#print axioms hw23ActualBasePure_descend_pull
#print axioms hw23ActualBasePure_pull_injective
#print axioms hw23OriginalHorizontal_iff_actualContraction

end CannasHarness.HW23
