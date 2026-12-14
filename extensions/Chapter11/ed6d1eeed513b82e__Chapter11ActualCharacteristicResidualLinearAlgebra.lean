import CannasHarness.Chapter11ActualCharacteristicZeroChartAlgebra

/-! The determinant of the true two-coordinate derivative is unchanged
by switching both row and column to the same pivot order. A vector
solving the complete replacement-row equation gives the exact remaining
row as determinant over the selected diagonal. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6100000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Set Function

theorem actual_surface_any_coordinate_basis_ne_zero (i : Fin 2) :
    actualSurfaceBasis i ≠ 0 :=
  (Pi.basisFun ℝ (Fin 2)).ne_zero i

theorem actual_surface_coordinate_expansion_in_pivot_order (i : Fin 2) (u : ActualSurfaceCoord) :
    u i • actualSurfaceBasis i +
      u (actualCharacteristicOtherCoord i) • actualSurfaceBasis (actualCharacteristicOtherCoord i) = u := by
  fin_cases i
  · have h : actualCharacteristicOtherCoord (0 : Fin 2) = 1 := by decide
    change u 0 • actualSurfaceBasis 0 +
      u (actualCharacteristicOtherCoord 0) • actualSurfaceBasis (actualCharacteristicOtherCoord 0) = u
    rw [h]
    exact actual_surface_coordinate_expansion u
  · have h : actualCharacteristicOtherCoord (1 : Fin 2) = 0 := by decide
    change u 1 • actualSurfaceBasis 1 +
      u (actualCharacteristicOtherCoord 1) • actualSurfaceBasis (actualCharacteristicOtherCoord 1) = u
    rw [h,add_comm]
    exact actual_surface_coordinate_expansion u

theorem actual_surface_derivative_det_is_true_pivot_minor
    (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) (i : Fin 2) :
    let j := actualCharacteristicOtherCoord i
    D.det = D (actualSurfaceBasis i) i * D (actualSurfaceBasis j) j -
      D (actualSurfaceBasis j) i * D (actualSurfaceBasis i) j := by
  have h : D.det = D (actualSurfaceBasis 0) 0 * D (actualSurfaceBasis 1) 1 -
      D (actualSurfaceBasis 1) 0 * D (actualSurfaceBasis 0) 1 := by
    change D.toLinearMap.det = _
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)) D.toLinearMap,Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply,Pi.basisFun_repr,ContinuousLinearMap.coe_coe,actualSurfaceBasis]
  rw [h]
  fin_cases i
  · rfl
  · change _ = D (actualSurfaceBasis 1) 1 * D (actualSurfaceBasis 0) 0 -
        D (actualSurfaceBasis 0) 1 * D (actualSurfaceBasis 1) 0
    ring

theorem actual_characteristic_replacement_axis_linear_constraints
    (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) (i : Fin 2) (u : ActualSurfaceCoord)
    (hAxis : actualCharacteristicReplacementLinear D i u =
      actualSurfaceBasis (actualCharacteristicOtherCoord i)) :
    D u i = 0 ∧ u (actualCharacteristicOtherCoord i) = 1 := by
  let j := actualCharacteristicOtherCoord i
  have hp := congrArg (fun z : ActualSurfaceCoord => z i) hAxis
  have hr := congrArg (fun z : ActualSurfaceCoord => z j) hAxis
  rw [actual_characteristic_replacement_linear_pivot,actual_surface_basis_at_coordinate,
    if_neg (actual_characteristic_other_coord_ne i).symm] at hp
  rw [actual_characteristic_replacement_linear_retains D (actual_characteristic_other_coord_ne i),
    actual_surface_basis_at_coordinate, if_pos rfl] at hr
  exact ⟨hp,hr⟩

theorem actual_characteristic_residual_row_eq_det_div_true_diagonal
    (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) (i : Fin 2) (u : ActualSurfaceCoord)
    (hDiag : D (actualSurfaceBasis i) i ≠ 0)
    (hAxis : actualCharacteristicReplacementLinear D i u =
      actualSurfaceBasis (actualCharacteristicOtherCoord i)) :
    D u (actualCharacteristicOtherCoord i) = D.det / D (actualSurfaceBasis i) i := by
  let j := actualCharacteristicOtherCoord i
  let a := D (actualSurfaceBasis i) i
  let b := D (actualSurfaceBasis j) i
  let c := D (actualSurfaceBasis i) j
  let d := D (actualSurfaceBasis j) j
  have ha : a ≠ 0 := hDiag
  obtain ⟨hP,hJ⟩ := actual_characteristic_replacement_axis_linear_constraints D i u hAxis
  have hu : u i • actualSurfaceBasis i + actualSurfaceBasis j = u := by
    have hh := actual_surface_coordinate_expansion_in_pivot_order i u
    rw [hJ,one_smul] at hh
    exact hh
  have hR (k : Fin 2) : D u k = u i * D (actualSurfaceBasis i) k + D (actualSurfaceBasis j) k := by
    have hh := congrArg (fun z : ActualSurfaceCoord => D z k) hu
    rw [map_add,map_smul] at hh
    exact hh.symm
  have hPivot : u i * a + b = 0 := (hR i).symm.trans hP
  have hProd : u i * a = -b := eq_neg_of_add_eq_zero_left hPivot
  change D u j = D.det / a
  rw [hR,show D.det = a*d - b*c from actual_surface_derivative_det_is_true_pivot_minor D i]
  change u i * c + d = (a*d-b*c) / a
  apply (eq_div_iff ha).2
  calc
    (u i * c + d) * a = (u i * a) * c + a*d := by ring
    _ = a*d - b*c := by rw [hProd]; ring

theorem actual_characteristic_residual_flat_kernel_is_axis_tangent
    (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) (i : Fin 2) (u : ActualSurfaceCoord)
    (hDiag : D (actualSurfaceBasis i) i ≠ 0)
    (hAxis : actualCharacteristicReplacementLinear D i u =
      actualSurfaceBasis (actualCharacteristicOtherCoord i))
    (hFlat : D u (actualCharacteristicOtherCoord i) = 0) :
    D.toLinearMap.ker = Submodule.span ℝ {u} := by
  let j := actualCharacteristicOtherCoord i
  let L := actualCharacteristicReplacementLinear D i
  have hI := actual_characteristic_replacement_linear_injective D i hDiag
  obtain ⟨hP,_⟩ := actual_characteristic_replacement_axis_linear_constraints D i u hAxis
  apply le_antisymm
  · intro v hv
    change D v = 0 at hv
    rw [Submodule.mem_span_singleton]
    refine ⟨v j,hI ?_⟩
    change L (v j • u) = L v
    rw [map_smul,show L u = actualSurfaceBasis j from hAxis]
    funext k
    by_cases hk : k = i
    · subst k
      change v j * actualSurfaceBasis j i = actualCharacteristicReplacementLinear D i v i
      rw [actual_surface_basis_at_coordinate,if_neg (actual_characteristic_other_coord_ne i).symm,
        mul_zero,actual_characteristic_replacement_linear_pivot,hv]
      rfl
    · rw [actual_characteristic_other_coord_unique hk]
      change v j * actualSurfaceBasis j j =
        actualCharacteristicReplacementLinear D i v j
      rw [actual_surface_basis_at_coordinate,if_pos rfl,mul_one,
        actual_characteristic_replacement_linear_retains D (actual_characteristic_other_coord_ne i)]
  · rw [Submodule.span_le]
    intro v hv
    have huv : v = u := hv
    subst v
    change D u = 0
    funext k
    by_cases hk : k = i
    · subst k
      exact hP
    · rw [actual_characteristic_other_coord_unique hk]
      exact hFlat

#print axioms actual_surface_derivative_det_is_true_pivot_minor
#print axioms actual_characteristic_replacement_axis_linear_constraints
#print axioms actual_characteristic_residual_row_eq_det_div_true_diagonal
#print axioms actual_characteristic_residual_flat_kernel_is_axis_tangent
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
