import CannasHarness.Chapter11ActualSurfaceCharacteristicCoordinate
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! If one actual diagonal derivative of a surface vector field is
nonzero, replacing that coordinate by the corresponding component
of the field has an invertible derivative. The other coordinate is
unaltered, with a literal coordinate axis for the first equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5300000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Function
open scoped ContDiff

def actualCharacteristicOtherCoord (i : Fin 2) : Fin 2 := i.succAbove (0 : Fin 1)

theorem actual_characteristic_other_coord_ne (i : Fin 2) :
    actualCharacteristicOtherCoord i ≠ i :=
  i.succAbove_ne (0 : Fin 1)

theorem actual_characteristic_other_coord_unique {i j : Fin 2} (h : j ≠ i) :
    j = actualCharacteristicOtherCoord i := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  have hk : k = 0 := Subsingleton.elim _ _
  rw [hk]
  rfl

theorem actual_surface_basis_at_coordinate (i j : Fin 2) :
    actualSurfaceBasis i j = if j = i then 1 else 0 := by
  rw [actualSurfaceBasis,Pi.basisFun_apply,Pi.single_apply]

def actualCharacteristicZeroAxis (i : Fin 2) (t : ℝ) : ActualSurfaceCoord :=
  t • actualSurfaceBasis (actualCharacteristicOtherCoord i)

theorem actual_characteristic_zero_axis_pivot (i : Fin 2) (t : ℝ) :
    actualCharacteristicZeroAxis i t i = 0 := by
  change t * actualSurfaceBasis (actualCharacteristicOtherCoord i) i = 0
  rw [actual_surface_basis_at_coordinate,if_neg (actual_characteristic_other_coord_ne i).symm,mul_zero]

theorem actual_characteristic_zero_axis_retained (i : Fin 2) (t : ℝ) :
    actualCharacteristicZeroAxis i t (actualCharacteristicOtherCoord i) = t := by
  change t * actualSurfaceBasis (actualCharacteristicOtherCoord i) (actualCharacteristicOtherCoord i) = t
  rw [actual_surface_basis_at_coordinate,if_pos rfl,mul_one]

theorem actual_characteristic_zero_axis_reconstruct (i : Fin 2) (v : ActualSurfaceCoord)
    (h : v i = 0) :
    actualCharacteristicZeroAxis i (v (actualCharacteristicOtherCoord i)) = v := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [actual_characteristic_zero_axis_pivot,h]
  · rw [actual_characteristic_other_coord_unique hj,actual_characteristic_zero_axis_retained]

def actualCharacteristicZeroReplacement (W : ActualSurfaceCoord → ActualSurfaceCoord) (i : Fin 2)
    (v : ActualSurfaceCoord) : ActualSurfaceCoord :=
  Function.update v i (W v i)

theorem actual_characteristic_zero_replacement_pivot
    (W : ActualSurfaceCoord → ActualSurfaceCoord) (i : Fin 2) (v : ActualSurfaceCoord) :
    actualCharacteristicZeroReplacement W i v i = W v i :=
  Function.update_self (β := fun _ : Fin 2 => ℝ) i (W v i) v

theorem actual_characteristic_zero_replacement_retains
    (W : ActualSurfaceCoord → ActualSurfaceCoord) {i j : Fin 2} (hji : j ≠ i) (v : ActualSurfaceCoord) :
    actualCharacteristicZeroReplacement W i v j = v j :=
  Function.update_of_ne (β := fun _ : Fin 2 => ℝ) hji (W v i) v

def actualCharacteristicReplacementLinear (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord)
    (i : Fin 2) : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord :=
  ContinuousLinearMap.pi (fun j => if j = i then (ContinuousLinearMap.proj i).comp D
    else ContinuousLinearMap.proj j)

theorem actual_characteristic_replacement_linear_pivot (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord)
    (i : Fin 2) (v : ActualSurfaceCoord) :
    actualCharacteristicReplacementLinear D i v i = D v i := by
  rw [actualCharacteristicReplacementLinear,ContinuousLinearMap.pi_apply,if_pos rfl,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]

theorem actual_characteristic_replacement_linear_retains (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord)
    {i j : Fin 2} (hji : j ≠ i) (v : ActualSurfaceCoord) :
    actualCharacteristicReplacementLinear D i v j = v j := by
  rw [actualCharacteristicReplacementLinear,ContinuousLinearMap.pi_apply,if_neg hji,
    ContinuousLinearMap.proj_apply]

theorem actual_characteristic_replacement_linear_injective
    (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) (i : Fin 2)
    (hD : D (actualSurfaceBasis i) i ≠ 0) :
    Function.Injective (actualCharacteristicReplacementLinear D i) := by
  let L := actualCharacteristicReplacementLinear D i
  have hKer (v : ActualSurfaceCoord) (hv : L v = 0) : v = 0 := by
    have hOther (j : Fin 2) (hj : j ≠ i) : v j = 0 := by
      have h := congrArg (fun z : ActualSurfaceCoord => z j) hv
      change actualCharacteristicReplacementLinear D i v j = 0 at h
      rwa [actual_characteristic_replacement_linear_retains D hj] at h
    have heq : v = v i • actualSurfaceBasis i := by
      funext j
      change v j = v i * actualSurfaceBasis i j
      rw [actual_surface_basis_at_coordinate]
      by_cases hj : j = i
      · rw [if_pos hj,hj,mul_one]
      · rw [if_neg hj,hOther j hj,mul_zero]
    have hp := congrArg (fun z : ActualSurfaceCoord => z i) hv
    change actualCharacteristicReplacementLinear D i v i = 0 at hp
    rw [actual_characteristic_replacement_linear_pivot] at hp
    have hS : D (v i • actualSurfaceBasis i) i = 0 :=
      (congrArg (fun z : ActualSurfaceCoord => D z i) heq).symm.trans hp
    rw [map_smul] at hS
    change v i * D (actualSurfaceBasis i) i = 0 at hS
    have hi : v i = 0 := (mul_eq_zero.mp hS).resolve_right hD
    rw [heq,hi,zero_smul]
  intro v w hvw
  exact sub_eq_zero.mp (hKer (v-w) (by rw [map_sub,hvw,sub_self]))

def actualCharacteristicReplacementLinearEquiv (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord)
    (i : Fin 2) (hD : D (actualSurfaceBasis i) i ≠ 0) :
    ActualSurfaceCoord ≃L[ℝ] ActualSurfaceCoord :=
  let L := actualCharacteristicReplacementLinear D i
  let hi := actual_characteristic_replacement_linear_injective D i hD
  (LinearEquiv.ofBijective L.toLinearMap ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv

theorem actual_characteristic_replacement_linear_equiv_coe (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord)
    (i : Fin 2) (hD : D (actualSurfaceBasis i) i ≠ 0) :
    ((actualCharacteristicReplacementLinearEquiv D i hD) : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) =
      actualCharacteristicReplacementLinear D i := by
  ext v j
  rfl

theorem actual_characteristic_replacement_has_derivative
    {W : ActualSurfaceCoord → ActualSurfaceCoord} {x : ActualSurfaceCoord}
    (hW : DifferentiableAt ℝ W x) (i : Fin 2) :
    HasFDerivAt (actualCharacteristicZeroReplacement W i)
      (actualCharacteristicReplacementLinear (fderiv ℝ W x) i) x := by
  apply hasFDerivAt_pi'.2
  intro j
  by_cases hj : j = i
  · subst j
    have h₁ : (fun v => actualCharacteristicZeroReplacement W i v i) = fun v => W v i :=
      funext (actual_characteristic_zero_replacement_pivot W i)
    have h₂ : (ContinuousLinearMap.proj i).comp
        (actualCharacteristicReplacementLinear (fderiv ℝ W x) i) =
        (ContinuousLinearMap.proj i).comp (fderiv ℝ W x) := by
      ext v
      exact actual_characteristic_replacement_linear_pivot _ i v
    rw [h₁,h₂]
    exact (hasFDerivAt_pi'.1 hW.hasFDerivAt) i
  · have h₁ : (fun v => actualCharacteristicZeroReplacement W i v j) = fun v => v j :=
      funext (actual_characteristic_zero_replacement_retains W hj)
    have h₂ : (ContinuousLinearMap.proj j).comp
        (actualCharacteristicReplacementLinear (fderiv ℝ W x) i) = ContinuousLinearMap.proj j := by
      ext v
      exact actual_characteristic_replacement_linear_retains _ hj v
    rw [h₁,h₂]
    exact hasFDerivAt_apply j x

theorem actual_characteristic_replacement_smooth_on
    {W : ActualSurfaceCoord → ActualSurfaceCoord} {U : Set ActualSurfaceCoord}
    (hW : ContDiffOn ℝ ∞ W U) (i : Fin 2) :
    ContDiffOn ℝ ∞ (actualCharacteristicZeroReplacement W i) U := by
  apply contDiffOn_pi.2
  intro j
  by_cases hj : j = i
  · subst j
    rw [show (fun v => actualCharacteristicZeroReplacement W i v i) = fun v => W v i from
      funext (actual_characteristic_zero_replacement_pivot W i)]
    exact (contDiff_apply ℝ ℝ i).comp_contDiffOn hW
  · rw [show (fun v => actualCharacteristicZeroReplacement W i v j) = fun v => v j from
      funext (actual_characteristic_zero_replacement_retains W hj)]
    exact (contDiff_apply ℝ ℝ j).contDiffOn

#print axioms actual_characteristic_zero_axis_reconstruct
#print axioms actual_characteristic_replacement_linear_injective
#print axioms actualCharacteristicReplacementLinearEquiv
#print axioms actual_characteristic_replacement_has_derivative
#print axioms actual_characteristic_replacement_smooth_on
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
