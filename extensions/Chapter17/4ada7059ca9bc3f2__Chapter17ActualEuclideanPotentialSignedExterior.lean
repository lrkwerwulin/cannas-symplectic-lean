import CannasHarness.Chapter17ActualEuclideanNativePositiveTensor
import CannasHarness.Chapter14ActualNativeOneExteriorTwoSlots

/-! Literal scalar Wirtinger and one-form exterior operators yield the
printed real Euclidean Kähler form on the very same native model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1950000
noncomputable section
open Set Function ChartedSpace Module
open scoped ContDiff Manifold BigOperators TensorProduct ComplexConjugate
namespace CannasHarness.Chapter17ActualEuclideanPotential
open Chapter17ActualKahlerGlobal Ch17ActualKahlerProduct Chapter14ActualComplexification
open Ch17ActualFlatComplexTorus

variable {n : ℕ}
local notation "V" => Model n

def euclideanBarFixedSlot (v : V) : V →L[ℂ] ℂ :=
  ∑ j : Fin n, ((conj (v j)) • ContinuousLinearMap.proj j)

theorem euclidean_bar_fixed_slot_value (v z : V) :
    euclideanBarFixedSlot v z = ∑ j : Fin n, (z j * conj (v j)) := by
  unfold euclideanBarFixedSlot
  rw [sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_comm (conj (v j)) (z j)

theorem euclidean_bar_scalar_real_slots (a z v : V) :
    cxActualNativeOneValue V (cxActualAtlasFormInChart V V a
      (cxNativeRealPotentialBar V V (euclideanRealPotential n)).val z) (realLift V v) =
      euclideanBarFixedSlot v z := by
  let B := (Basis.ofVectorSpace ℝ V).baseChange ℂ
  let P := cxNativeRealPotentialAsZero V V (euclideanRealPotential n)
  let c : V → ℂ := fun y => (euclideanPotential n y : ℂ)
  have hz : z ∈ (chartAt V a).target := Set.mem_univ _
  have H := cx_actual_native_bar_scalar_chart_eval V V B a P z hz v
  change _ = (1/2 : ℂ) * (fderiv ℝ c z v + Complex.I * fderiv ℝ c z (Complex.I • v)) at H
  change _ = euclideanBarFixedSlot v z
  change cxActualNativeOneValue V (cxActualAtlasFormInChart V V a
    (cxActualNativeDolbeaultDifferential V V 0 0 P).val z) (realLift V v) = _
  rw [H]
  dsimp only [c]
  rw [euclideanPotential_complex_derivative,euclideanPotential_complex_derivative,
    Complex.ofReal_sum,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  rw [euclidean_bar_fixed_slot_value]
  simp only [Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem euclidean_bar_scalar_chart_derivative (a z u v : V) :
    fderiv ℝ (cxActualRealLiftOneChart V V (Basis.ofVectorSpace ℝ V) a
      (cxNativeRealPotentialBar V V (euclideanRealPotential n)).val) z u v =
        euclideanBarFixedSlot v u := by
  let A := cxActualRealLiftOneChart V V (Basis.ofVectorSpace ℝ V) a
    (cxNativeRealPotentialBar V V (euclideanRealPotential n)).val
  let L := (euclideanBarFixedSlot v).restrictScalars ℝ
  have hA : DifferentiableAt ℝ A z := by
    have hz : z ∈ (chartAt V a).target := Set.mem_univ _
    have h := cx_actual_real_lift_one_chart_norm_smooth V V (Basis.ofVectorSpace ℝ V) a
      (cxNativeRealPotentialBar V V (euclideanRealPotential n)).val
      (cxNativeRealPotentialBar V V (euclideanRealPotential n)).property.1
    exact (h.contDiffAt ((chartAt V a).open_target.mem_nhds hz)).differentiableAt (by simp)
  have he : (fun y => A y v) = (L : V → ℂ) := funext fun y =>
    (cx_actual_real_lift_one_chart_eval V V (Basis.ofVectorSpace ℝ V) a
      (cxNativeRealPotentialBar V V (euclideanRealPotential n)).val y v).trans
      (euclidean_bar_scalar_real_slots a y v)
  rw [← cx_actual_one_fixed_clm_eval_fderiv hA u v,he,L.hasFDerivAt.fderiv]
  rfl

theorem euclidean_d_bar_scalar_eq_partial_field :
    let b := cxNativeRealPotentialBar V V (euclideanRealPotential n)
    (cxActualNativeSmoothExterior V V
      (cxActualNativeTypeInclusionLinear V V (0 : Fin 2) b)).val =
    (cxActualNativePartialLinear V V (0 : Fin 2) b).val := by
  intro b
  have h := cx_actual_native_linear_exterior_pure_split V V (0 : Fin 2) b
  have hp : cxActualNativeBarPartialLinear V V (0 : Fin 2) b = 0 :=
    DFunLike.congr_fun (cx_actual_native_dolbeault_differential_square_zero V V 0 0)
      (cxNativeRealPotentialAsZero V V (euclideanRealPotential n))
  rw [hp,
    map_zero,zero_add] at h
  exact congrArg Subtype.val h

theorem euclidean_potential_chart_real_pair (a z : V) (u : Fin 2 → V) :
    cxActualAtlasFormInChart V V a (cxNativeKahlerPotentialForm V V (euclideanRealPotential n)).val z
      (fun j => realLift V (u j)) =
        (flatEuclideanOmega n (u 0) (u 1) : ℂ) := by
  let b := cxNativeRealPotentialBar V V (euclideanRealPotential n)
  let w := cxActualNativeTypeInclusionLinear V V (0 : Fin 2) b
  let P := cxActualNativePartialLinear V V (0 : Fin 2) b
  have hz : z ∈ (chartAt V a).target := Set.mem_univ _
  have h₁ := cx_actual_native_d_one_chart_two_slots V V (Basis.ofVectorSpace ℝ V) a w z hz u
  dsimp only at h₁
  have h₂ : (cxActualNativeSmoothExterior V V w).val = P.val :=
    euclidean_d_bar_scalar_eq_partial_field
  rw [h₂] at h₁
  change _ = fderiv ℝ (cxActualRealLiftOneChart V V (Basis.ofVectorSpace ℝ V) a b.val) z (u 0) (u 1) -
    fderiv ℝ (cxActualRealLiftOneChart V V (Basis.ofVectorSpace ℝ V) a b.val) z (u 1) (u 0) at h₁
  rw [euclidean_bar_scalar_chart_derivative,euclidean_bar_scalar_chart_derivative] at h₁
  change cxActualAtlasFormInChart V V a ((Complex.I/2) • P.val) z
    (fun j => realLift V (u j)) = _
  rw [cx_actual_atlas_form_in_chart_smul,AlternatingMap.smul_apply,smul_eq_mul,h₁,
    euclidean_bar_fixed_slot_value,euclidean_bar_fixed_slot_value,← Finset.sum_sub_distrib,
    flatEuclideanOmega_complex_wedge_normalization]
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

theorem euclidean_native_global_potential (n : ℕ) :
    cxKahlerIsGlobalPotential (euclideanNativeKahler n) (euclideanRealPotential n) := by
  let W := cxKahlerGeneralEleven (euclideanNativeKahler n)
  let P := cxNativeKahlerPotentialForm (Model n) (Model n) (euclideanRealPotential n)
  change W = P
  apply Subtype.ext
  funext z
  apply cx_actual_native_alt_chart_coordinates_injective (Model n) (Model n) 2 z z (mem_chart_source _ _)
  change cxActualAtlasFormInChart (Model n) (Model n) z W.val z =
    cxActualAtlasFormInChart (Model n) (Model n) z P.val z
  apply cx_actual_alt_ext_on_real_lifts (Basis.ofVectorSpace ℝ (Model n))
  intro u
  have h := cx_kahler_general_intrinsic_chart_on_real (euclideanNativeKahler n) z z
    (mem_univ _) u
  change cxActualAtlasFormInChart (Model n) (Model n) z W.val z
    (fun j => realLift (Model n) (u j)) = _ at h
  have hOmega : (euclideanNativeKahler n).omega = euclideanNativePairing n := rfl
  rw [hOmega,euclidean_native_chart_pairing] at h
  exact h.trans (euclidean_potential_chart_real_pair z z u).symm

theorem euclidean_native_has_global_proper_potential (n : ℕ) :
    cxKahlerHasGlobalProperPotential (euclideanNativeKahler n) :=
  ⟨euclideanRealPotential n,euclideanPotential_compact_preimages n,euclidean_native_global_potential n⟩

#print axioms euclidean_bar_scalar_real_slots
#print axioms euclidean_bar_scalar_chart_derivative
#print axioms euclidean_d_bar_scalar_eq_partial_field
#print axioms euclidean_potential_chart_real_pair
#print axioms euclidean_native_global_potential
#print axioms euclidean_native_has_global_proper_potential

end CannasHarness.Chapter17ActualEuclideanPotential
