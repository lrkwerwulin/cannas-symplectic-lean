import CannasHarness.HW23ExteriorFibreGradeProjection
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Finite reconstruction in the original exterior algebra and commutation
of its true degree projection with cotangent pullback and insertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open ExteriorAlgebra Polynomial
namespace CannasHarness.HW23
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

private def hw23ExteriorTagsAtOne (V : Type) [AddCommGroup V] [Module ℝ V] :
    (EA V)[X] →+* EA V :=
  Polynomial.eval₂RingHom' (RingHom.id (EA V)) 1 (fun a => Commute.one_right a)

private theorem hw23ExteriorTagsAtOne_eq (a : EA V) :
    hw23ExteriorTagsAtOne V (hw23FibreDegreeSeries V a) = a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes,Polynomial.algebraMap_apply]
    change (C (algebraMap ℝ (EA V) r)).eval₂ (RingHom.id _) 1 = _
    rw [eval₂_C,RingHom.id_apply]
  | ι v =>
    rw [hw23FibreDegreeSeries_gen]
    change (monomial 1 (ι ℝ v)).eval₂ (RingHom.id _) 1 = _
    rw [eval₂_monomial,RingHom.id_apply,one_pow,mul_one]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | mul a b ha hb => rw [map_mul,map_mul,ha,hb]

theorem hw23FibreGradePart_finite (a : EA V) :
    (∑ i ∈ (hw23FibreDegreeSeries V a).support, hw23FibreGradePart V i a) = a := by
  have h := hw23ExteriorTagsAtOne_eq a
  change (hw23FibreDegreeSeries V a).eval₂ (RingHom.id _) 1 = a at h
  rw [eval₂_eq_sum, Polynomial.sum_def] at h
  change (∑ i ∈ (hw23FibreDegreeSeries V a).support, (hw23FibreDegreeSeries V a).coeff i) = a
  simpa only [RingHom.id_apply,one_pow,mul_one] using h

private theorem tags_exteriorMap (L : V →ₗ[ℝ] W) (a : EA V) :
    hw23FibreDegreeSeries W (ExteriorAlgebra.map L a) =
      (hw23FibreDegreeSeries V a).map (ExteriorAlgebra.map L).toRingHom := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp only [AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.map_C]
    exact congrArg C ((ExteriorAlgebra.map L).commutes r).symm
  | ι v =>
    rw [ExteriorAlgebra.map_apply_ι,hw23FibreDegreeSeries_gen,hw23FibreDegreeSeries_gen,
      Polynomial.map_monomial]
    exact congrArg (monomial 1) (ExteriorAlgebra.map_apply_ι L v).symm
  | add a b ha hb => simp only [map_add,Polynomial.map_add,ha,hb]
  | mul a b ha hb => simp only [map_mul,Polynomial.map_mul,ha,hb]


theorem hw23FibreGradePart_exteriorMap (L : V →ₗ[ℝ] W) (n : ℕ) (a : EA V) :
    hw23FibreGradePart W n (ExteriorAlgebra.map L a) =
      ExteriorAlgebra.map L (hw23FibreGradePart V n a) := by
  change (hw23FibreDegreeSeries W (ExteriorAlgebra.map L a)).coeff n = _
  rw [tags_exteriorMap,Polynomial.coeff_map]
  rfl

private theorem grade_insert_pure (v : Module.Dual ℝ V) {i j : ℕ} {a : EA V}
    (ha : a ∈ ⋀[ℝ]^i V) :
    hw23FibreGradePart V j (fibreInsert v a) =
      fibreInsert v (hw23FibreGradePart V (j+1) a) := by
  cases i with
  | zero =>
    rw [fibreInsert_zero_degree v ha,hw23FibreGradePart_of_other ha (by omega),map_zero,map_zero]
  | succ i =>
    have h : fibreInsert v a ∈ ⋀[ℝ]^i V := by
      simpa only [Nat.add_sub_cancel] using fibreInsert_degree v ha
    by_cases he : i=j
    · subst j
      rw [hw23FibreGradePart_of_same h,hw23FibreGradePart_of_same ha]
    · rw [hw23FibreGradePart_of_other h he,hw23FibreGradePart_of_other ha
        (show i+1 ≠ j+1 by omega),map_zero]

theorem hw23FibreGradePart_insert (v : Module.Dual ℝ V) (n : ℕ) (a : EA V) :
    hw23FibreGradePart V n (fibreInsert v a) =
      fibreInsert v (hw23FibreGradePart V (n+1) a) := by
  let a' := ∑ i ∈ (hw23FibreDegreeSeries V a).support, hw23FibreGradePart V i a
  have hh : a' = a := hw23FibreGradePart_finite a
  suffices he : hw23FibreGradePart V n (fibreInsert v a') =
      fibreInsert v (hw23FibreGradePart V (n+1) a') by simpa only [hh] using he
  dsimp only [a']
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    grade_insert_pure v (hw23FibreGradePart_mem i a)

#print axioms hw23FibreGradePart_finite
#print axioms hw23FibreGradePart_exteriorMap
#print axioms hw23FibreGradePart_insert
end CannasHarness.HW23
