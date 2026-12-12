import CannasHarness.Chapter16DolbeaultElimination

/-! Actual coordinate-update and diagonal-evaluation calculus for native
finite-dimensional real-Frechet bar-partials. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16CoordinateDbarCalculus
open Ch16CauchyKernel Ch16MixedDbarDerivatives Ch16CauchyParameterDerivatives
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem dbarAlong_add_direction (f : E → ℂ) (v w x : E) :
    dbarAlong f (v+w) x = dbarAlong f v x + dbarAlong f w x := by
  unfold dbarAlong
  rw [barEvaluation_apply,barEvaluation_apply,barEvaluation_apply]
  rw [map_add,smul_add,map_add]
  ring

theorem dbarAlong_zero_direction (f : E → ℂ) (x : E) : dbarAlong f 0 x = 0 := by
  unfold dbarAlong
  rw [barEvaluation_apply]
  simp only [smul_zero,map_zero,mul_zero,add_zero]

/-- Actual chain rule along a complex-linear coordinate map. -/
theorem dbarAlong_comp_complexLinear (f : F → ℂ) (L : E →L[ℂ] F) (v x : E)
    (hf : DifferentiableAt ℝ f (L x)) :
    dbarAlong (fun y => f (L y)) v x = dbarAlong f (L v) (L x) := by
  have hh := hf.hasFDerivAt.comp x (L.restrictScalars ℝ).hasFDerivAt
  have hD : fderiv ℝ (fun y => f (L y)) x =
      (fderiv ℝ f (L x)).comp (L.restrictScalars ℝ) := hh.fderiv
  unfold dbarAlong
  rw [hD,barEvaluation_apply,barEvaluation_apply]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',map_smul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev CoordSpace (ι : Type*) := ι → ℂ

def coordinate (i : ι) : CoordSpace ι := Pi.single i 1

def updateLinear (i : ι) : ((CoordSpace ι) × ℂ) →L[ℂ] (CoordSpace ι) :=
  ContinuousLinearMap.pi fun j => if j=i then ContinuousLinearMap.snd ℂ _ _
    else (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ _ _)

omit [Fintype ι] in
theorem updateLinear_apply (i : ι) (p : CoordSpace ι) (z : ℂ) :
    updateLinear i (p,z) = Function.update p i z := by
  ext j
  by_cases h : j=i
  · subst j
    simp [updateLinear]
  · simp [updateLinear,h]

omit [Fintype ι] in
theorem updateLinear_apply_all (i : ι) (q : CoordSpace ι × ℂ) :
    updateLinear i q = Function.update q.1 i q.2 := updateLinear_apply i q.1 q.2

omit [Fintype ι] in
theorem updateLinear_parameter (i j : ι) :
    updateLinear i (coordinate j,0) = if j=i then 0 else coordinate j := by
  rw [updateLinear_apply]
  split_ifs with h
  · subst j
    ext k
    by_cases hk : k=i
    · subst k; simp [coordinate]
    · simp [coordinate,Function.update_of_ne hk,Pi.single_eq_of_ne hk]
  · ext k
    by_cases hk : k=i
    · subst k; simp [coordinate,Pi.single_eq_of_ne (Ne.symm h)]
    · simp [Function.update_of_ne hk]

omit [Fintype ι] in
theorem updateLinear_spatial (i : ι) : updateLinear i (0,1) = coordinate i := by
  rw [updateLinear_apply]
  ext j
  by_cases h : j=i
  · subst j; simp [coordinate]
  · simp [coordinate,Function.update_of_ne h,Pi.single_eq_of_ne h]

def diagonalLinear (i : ι) : (CoordSpace ι) →L[ℂ] (CoordSpace ι × ℂ) :=
  (ContinuousLinearMap.id ℂ _).prod (ContinuousLinearMap.proj i)

omit [Fintype ι] [DecidableEq ι] in
theorem diagonalLinear_apply (i : ι) (p : CoordSpace ι) :
    diagonalLinear i p = (p,p i) := rfl

omit [Fintype ι] in
theorem diagonalLinear_coordinate (i j : ι) :
    diagonalLinear i (coordinate j) =
      (coordinate j,0) + if j=i then (0,1) else 0 := by
  simp only [diagonalLinear_apply,coordinate]
  split_ifs with h
  · subst j; simp
  · simp [Pi.single_eq_of_ne (Ne.symm h)]

def updatedData (f : CoordSpace ι → ℂ) (i : ι) (p : CoordSpace ι) (z : ℂ) : ℂ :=
  f (Function.update p i z)

/-- Actual parameter derivative of replacing one coordinate. The
replaced parameter coordinate disappears; all others remain genuine. -/
theorem updatedData_parameter_dbar (f : CoordSpace ι → ℂ) (i j : ι)
    (p : CoordSpace ι) (z : ℂ)
    (hf : DifferentiableAt ℝ f (Function.update p i z)) :
    parameterDbar (updatedData f i) (coordinate j) p z =
      if j=i then 0 else dbarAlong f (coordinate j) (Function.update p i z) := by
  rw [← dbarAlong_parameter]
  have he : Function.uncurry (updatedData f i) = fun q => f (updateLinear i q) := by
    funext q
    rw [updateLinear_apply]
    rfl
  rw [he,dbarAlong_comp_complexLinear f (updateLinear i) _ _
    (by simpa only [updateLinear_apply] using hf),updateLinear_parameter,updateLinear_apply]
  split_ifs with h
  · exact dbarAlong_zero_direction f _
  · rfl

/-- Actual derivative of evaluating the parameterized primitive at its
own i-th coordinate; no formal independent-coordinate premise. -/
theorem diagonal_parameter_dbar (u : CoordSpace ι → ℂ → ℂ) (i j : ι) (p : CoordSpace ι)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (p,p i)) :
    dbarAlong (fun q => u q (q i)) (coordinate j) p =
      parameterDbar u (coordinate j) p (p i) +
        if j=i then dbarScalar (u p) (p i) else 0 := by
  have he : (fun q => u q (q i)) = fun q => Function.uncurry u (diagonalLinear i q) := rfl
  rw [he,dbarAlong_comp_complexLinear (Function.uncurry u) (diagonalLinear i) _ _ hu,
    diagonalLinear_coordinate,dbarAlong_add_direction,dbarAlong_parameter,diagonalLinear_apply]
  split_ifs with h
  · rw [dbarAlong_spatial u p (p i) hu]
  · rw [dbarAlong_zero_direction]

/-- A coordinate directional bar-partial is exactly the ordinary actual
scalar Wirtinger derivative of the coordinate-update slice. -/
theorem dbarAlong_coordinate_eq_slice (f : CoordSpace ι → ℂ) (i : ι) (p : CoordSpace ι)
    (hf : DifferentiableAt ℝ f p) :
    dbarScalar (fun z => f (Function.update p i z)) (p i) = dbarAlong f (coordinate i) p := by
  have hMap : updateLinear i (p,p i) = p := by rw [updateLinear_apply,Function.update_eq_self]
  have he : Function.uncurry (updatedData f i) = fun q => f (updateLinear i q) := by
    funext q
    rw [updateLinear_apply_all]
    rfl
  have hdf : DifferentiableAt ℝ f (updateLinear i (p,p i)) := hMap.symm ▸ hf
  have hd : DifferentiableAt ℝ (Function.uncurry (updatedData f i)) (p,p i) := by
    rw [he]
    exact hdf.comp (p,p i) ((updateLinear i).restrictScalars ℝ).differentiableAt
  have hh := dbarAlong_comp_complexLinear f (updateLinear i) (0,1) (p,p i) hdf
  rw [← he,dbarAlong_spatial (updatedData f i) p (p i) hd,updateLinear_spatial,hMap] at hh
  exact hh

#print axioms dbarAlong_comp_complexLinear
#print axioms updatedData_parameter_dbar
#print axioms diagonal_parameter_dbar
#print axioms dbarAlong_coordinate_eq_slice
end CannasHarness.Smooth.Ch16CoordinateDbarCalculus
