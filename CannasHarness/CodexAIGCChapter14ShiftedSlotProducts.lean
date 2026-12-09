import CannasHarness.CodexAIGCChapter14SmoothSlotAction

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch14SmoothTypes
open Ch15CoordinateExtDeriv
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {k : ℕ}

/-- A product of shifted slot operators, acting intrinsically on forms. -/
def shiftedSlotProduct (J : AlmostComplexStructure E M) (roots : List ℂ)
    (a : ComplexForm E M k) : ComplexForm E M k :=
  match roots with
  | [] => a
  | r :: rest =>
    let b := shiftedSlotProduct J rest a
    sectionSlotAction J b - r • b

/-- Products of shifts, including the numerators of the Lagrange
interpolation projectors, preserve genuine chart smoothness. -/
theorem shiftedSlotProduct_smooth (J : AlmostComplexStructure E M) (roots : List ℂ)
    (a : ComplexForm E M k) (ha : a.IsSmooth) :
    (shiftedSlotProduct J roots a).IsSmooth := by
  induction roots with
  | nil => exact ha
  | cons r rest ih =>
    let b := shiftedSlotProduct J rest a
    have hb : b.IsSmooth := ih
    have hs := sectionSlotAction_smooth J b hb
    intro x
    refine ((hs x).sub ((hb x).const_smul r)).congr fun y _ => ?_
    change ComplexForm.inChart (sectionSlotAction J b) x y -
      r • ComplexForm.inChart b x y =
      ComplexForm.inChart (sectionSlotAction J b - r • b) x y
    ext v
    rfl

/-- On an actual pointwise slot eigenvector, a product of shifted
operators evaluates by its usual scalar polynomial. -/
theorem shiftedSlotProduct_apply_of_eigen (J : AlmostComplexStructure E M)
    (roots : List ℂ) (a : ComplexForm E M k) (x : M) (z : ℂ)
    (ha : sectionSlotAction J a x = z • a x) :
    shiftedSlotProduct J roots a x = (roots.map fun r => z - r).prod • a x := by
  induction roots with
  | nil => simp [shiftedSlotProduct]
  | cons r rest ih =>
    let b := shiftedSlotProduct J rest a
    let q := (rest.map fun t => z-t).prod
    change sectionSlotAction J b x - r • b x = ((z-r)*q) • a x
    have hb : b x = q • a x := ih
    let A : E [⋀^Fin k]→L[ℝ] ℂ := a x
    let B : E [⋀^Fin k]→L[ℝ] ℂ := b x
    let T := slotActionEnd (E := E) (k := k) (J.endomorphism x)
    change T B - r • B = ((z-r)*q) • A
    change B = q • A at hb
    change T A = z • A at ha
    rw [hb, map_smul]
    rw [ha, smul_smul, smul_smul]
    ext v
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring

#print axioms shiftedSlotProduct_smooth
#print axioms shiftedSlotProduct_apply_of_eigen
end CannasHarness.Smooth.Ch14SmoothTypes
