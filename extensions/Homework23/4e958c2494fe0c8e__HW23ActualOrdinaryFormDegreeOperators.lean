import CannasHarness.HW23ActualInvariantFormGradeProjection
import CannasHarness.HW23ActualCartanDifferential

/-! A native invariant form is the finite sum of its true homogeneous
exterior parts. On these parts the native d raises and genuine ι lowers the
ordinary form degree; no homogeneous total-degree assumption is needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 95000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped Manifold ContDiff
namespace CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Fms" => invariantForms IM M
local notation "Pure" => formDegree IM M Fms
local notation "N" => Module.finrank ℝ E

theorem hw23ActualFormGrade_finite (a : Fms) :
    (∑ i ∈ Finset.range (N+1), hw23ActualFormGrade i a) = a := by
  apply Subtype.ext
  funext p
  let Ev : Fms →ₗ[ℝ] EA (Module.Dual ℝ E) :=
    ⟨⟨fun b => b.val p,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let x : EA (Module.Dual ℝ E) := a.val p
  change Ev _ = x
  rw [map_sum]
  change (∑ i ∈ Finset.range (N+1), hw23FibreGradePart (Module.Dual ℝ E) i x) = x
  let s := (hw23FibreDegreeSeries (Module.Dual ℝ E) x).support
  have hsub : s ⊆ Finset.range (N+1) := by
    intro i hi
    apply Finset.mem_range.mpr
    by_contra h
    have hz : hw23FibreGradePart (Module.Dual ℝ E) i x = 0 :=
      actualExteriorAboveDimension_zero (hw23FibreGradePart_mem i x) (by omega)
    exact (Polynomial.mem_support_iff.mp hi) hz
  calc
    _ = ∑ i ∈ s, hw23FibreGradePart (Module.Dual ℝ E) i x :=
      (Finset.sum_subset hsub (fun i _ hi => Polynomial.notMem_support_iff.mp hi)).symm
    _ = x := hw23FibreGradePart_finite x

omit [FiniteDimensional ℝ E] in
theorem hw23ActualFormGrade_contraction
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (n : ℕ) (a : Fms) :
    hw23ActualFormGrade n (actualCartanContraction M h a) =
      actualCartanContraction M h (hw23ActualFormGrade (n+1) a) := by
  apply Subtype.ext
  funext p
  exact hw23FibreGradePart_insert (evaluateTangent IM M (circleOrbitField IM M p)) n (a.val p)

theorem hw23ActualFormGrade_ordinaryD
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (n : ℕ) (a : Fms) :
    hw23ActualFormGrade (n+1) (actualCartanOrdinary M h a) =
      actualCartanOrdinary M h (hw23ActualFormGrade n a) := by
  let d := actualCartanOrdinary M h
  let r := circleRotation_C2_of_nativeTime M h
  let a' := ∑ i ∈ Finset.range (N+1), hw23ActualFormGrade i a
  have rehearse : a' = a := hw23ActualFormGrade_finite a
  suffices he : hw23ActualFormGrade (n+1) (d a') = d (hw23ActualFormGrade n a') by
    simpa only [rehearse] using he
  dsimp only [a']
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha := hw23ActualFormGrade_mem i a
  have hd : d (hw23ActualFormGrade i a) ∈ Pure (i+1) := nativeOrdinaryD_degree M r ha
  by_cases he : i=n
  · subst i
    rw [hw23ActualFormGrade_of_same hd,hw23ActualFormGrade_of_same ha]
  · rw [hw23ActualFormGrade_of_other hd (show i+1 ≠ n+1 by omega),
      hw23ActualFormGrade_of_other ha he,map_zero]

#print axioms hw23ActualFormGrade_finite
#print axioms hw23ActualFormGrade_contraction
#print axioms hw23ActualFormGrade_ordinaryD
end CannasHarness.HW23
