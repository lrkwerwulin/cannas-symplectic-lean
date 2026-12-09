import CannasHarness.CodexAIGCChapter14SmoothBidegreeDecomposition

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch14SmoothTypes
open Ch15CoordinateExtDeriv Set

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The intrinsic sum of insertions of J in one tangent argument. -/
def sectionSlotAction {k : ℕ} (J : AlmostComplexStructure E M) (a : ComplexForm E M k) :
    ComplexForm E M k := fun x => slotActionEnd (E := E) (J.endomorphism x) (a x)

set_option maxHeartbeats 700000 in
/-- The intrinsic slot action in actual tangent coordinates is the slot
action by the coordinate-conjugate endomorphism. -/
theorem sectionSlotAction_inChart {k : ℕ} (J : AlmostComplexStructure E M)
    (a : ComplexForm E M k) (x : M) (y : E) (hy : y ∈ (chartAt E x).target) :
    ComplexForm.inChart (sectionSlotAction J a) x y =
      slotActionEnd (TangentEndomorphism.inChart J.endomorphism x y)
        (ComplexForm.inChart a x y) := by
  let e := chartAt E x
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e (e.symm y)
  have ht : y ∈ (extChartAt 𝓘(ℝ,E) x).target := by
    simpa only [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id_eq,
      modelWithCornersSelf_coe, range_id, inter_univ, id_eq] using hy
  have hd : D.comp A = ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt
      (I := 𝓘(ℝ,E)) (x := x) ht
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
      mfderivWithin_univ] at h
    exact h
  have hl (v : E) : D (A v) = v := DFunLike.congr_fun hd v
  ext v
  change (slotActionEnd (E := E) (J.endomorphism (e.symm y)) (a (e.symm y))) (D ∘ v) =
    slotActionEnd (A.comp ((J.endomorphism (e.symm y)).comp D))
      ((a (e.symm y)).compContinuousLinearMap D) v
  simp only [slotActionEnd_apply, Ch15CoordinateExtDeriv.slotAction]
  refine Finset.sum_congr rfl fun i _ => ?_
  change a (e.symm y) (Function.update (D ∘ v) i (J.endomorphism (e.symm y) (D (v i)))) =
    a (e.symm y) (D ∘ Function.update v i (A (J.endomorphism (e.symm y) (D (v i)))))
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self, Function.comp_apply, hl]
  · simp only [Function.update_of_ne h, Function.comp_apply]

/-- The actual slot operator preserves smoothness for arbitrary almost
complex structures, in every degree. -/
theorem sectionSlotAction_smooth {k : ℕ} (J : AlmostComplexStructure E M)
    (a : ComplexForm E M k) (ha : a.IsSmooth) : (sectionSlotAction J a).IsSmooth := by
  intro x
  let L := ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM (ι := Fin k) ℂ
    (ContinuousLinearMap.id ℝ E)
  have h := (L.contDiff.comp_contDiffOn (ha x)).clm_apply (J.smooth x)
  refine h.congr fun y hy => ?_
  rw [sectionSlotAction_inChart J a x y hy]
  rfl

#print axioms sectionSlotAction_smooth
#print axioms sectionSlotAction_inChart
end CannasHarness.Smooth.Ch14SmoothTypes
