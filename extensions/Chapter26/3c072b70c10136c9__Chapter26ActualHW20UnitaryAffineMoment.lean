import CannasHarness.Chapter26ActualHW20UnitaryPivotOrbit

/-! A real affine-coordinate Hamilton equation for the true original
unitary one-parameter action, using the actual fixed-pivot lift and its jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 940000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex ContinuousLinearMap
open scoped Matrix Matrix.Norms.Operator InnerProductSpace ComplexConjugate
open scoped CannasHarness.Smooth.Ch25HW19Unitary
namespace CannasHarness.Smooth.Ch26HW20Hopf
open Ch25HW19Unitary

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin (n+1))
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "M" => Matrix (Fin (n+1)) (Fin (n+1)) ℂ
local notation "K" => UnitaryModel (Fin (n+1))
local notation "IP" => inner ℂ
local instance : NormedAddCommGroup K := (skewAdjoint.submodule ℝ M).normedAddCommGroup
local instance : NormedSpace ℝ K :=
  inferInstanceAs (NormedSpace ℝ ↥(skewAdjoint.submodule ℝ M))

private def pivotInsert (i : Fin (n+1)) (c : ℂ) (u : Fin n → ℂ) : Fin (n+1) → ℂ :=
  Fin.insertNth (α := fun _ : Fin (n+1) => ℂ) i c u

@[simp] private theorem pivotInsert_same (i : Fin (n+1)) (c : ℂ) (u : Fin n → ℂ) :
    pivotInsert i c u i = c := Fin.insertNth_apply_same (α := fun _ : Fin (n+1) => ℂ) i c u

@[simp] private theorem pivotInsert_read (i : Fin (n+1)) (c : ℂ) (u : Fin n → ℂ) (j : Fin n) :
    pivotInsert i c u (i.succAbove j) = u j :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin (n+1) => ℂ) i c u j

/-- Linear insertion of a zero component at the pivot, the true
linear part of the affine homogeneous representative. -/
def bookChartInsert (i : Fin (n+1)) : A →L[ℂ] E :=
  ({toFun := fun w => WithLp.toLp 2 (pivotInsert i (0:ℂ) (fun j => w j))
    map_add' := by
      intro u v
      apply PiLp.ext
      intro k
      change pivotInsert i (0:ℂ) (fun j => u j + v j) k =
        pivotInsert i (0:ℂ) (fun j => u j) k + pivotInsert i (0:ℂ) (fun j => v j) k
      rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j,rfl⟩ <;> simp
    map_smul' := by
      intro c u
      apply PiLp.ext
      intro k
      change pivotInsert i (0:ℂ) (fun j => c*u j) k = c*pivotInsert i (0:ℂ) (fun j => u j) k
      rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j,rfl⟩ <;> simp } : A →ₗ[ℂ] E).toContinuousLinearMap

theorem bookChartInsert_pivot (i : Fin (n+1)) (u : A) : bookChartInsert i u i = 0 :=
  pivotInsert_same _ _ _

theorem bookChartInsert_read (i : Fin (n+1)) (u : A) (j : Fin n) :
    bookChartInsert i u (i.succAbove j) = u j :=
  pivotInsert_read _ _ _ _

def bookChartRep (i : Fin (n+1)) (w : A) : E :=
  WithLp.toLp 2 (pivotInsert i (1:ℂ) (fun _ => 0)) + bookChartInsert i w

theorem bookChartRep_pivot (i : Fin (n+1)) (w : A) : bookChartRep i w i = 1 := by
  change pivotInsert i (1:ℂ) (fun _ => 0) i + bookChartInsert i w i = 1
  rw [pivotInsert_same,bookChartInsert_pivot,add_zero]

theorem bookChartRep_read (i : Fin (n+1)) (w : A) (j : Fin n) :
    bookChartRep i w (i.succAbove j) = w j := by
  change pivotInsert i (1:ℂ) (fun _ => 0) (i.succAbove j) + bookChartInsert i w (i.succAbove j) = w j
  rw [pivotInsert_read,bookChartInsert_read,zero_add]

theorem bookChartRep_pivot_ne (i : Fin (n+1)) (w : A) :
    bookChartRep i w i ≠ 0 := by rw [bookChartRep_pivot]; exact one_ne_zero

theorem bookChartRep_drop (i : Fin (n+1)) (w : A) :
    bookPivotDrop i (bookChartRep i w) = w := by
  apply PiLp.ext
  intro j
  exact bookChartRep_read i w j

theorem bookChartRep_normalization (i : Fin (n+1)) (z : E) (hi : z i ≠ 0) :
    bookChartRep i (bookDehomog i z) = bookPivotNormalize i z := by
  apply PiLp.ext
  intro k
  rcases Fin.eq_self_or_eq_succAbove i k with he | ⟨j,he⟩
  · rw [he]
    exact (bookChartRep_pivot i _).trans (bookPivotNormalize_pivot i z hi).symm
  · rw [he]
    exact bookChartRep_read i (bookDehomog i z) j

theorem bookDehomog_chartRep (i : Fin (n+1)) (w : A) :
    bookDehomog i (bookChartRep i w) = w := by
  apply PiLp.ext
  intro j
  change bookDehomog i (bookChartRep i w) j = w j
  rw [bookDehomog_apply,bookChartRep_read,bookChartRep_pivot,div_one]

theorem bookChartRep_hasFDerivAt_real (i : Fin (n+1)) (w : A) :
    HasFDerivAt (bookChartRep i) ((bookChartInsert i).restrictScalars ℝ) w :=
  ((bookChartInsert i).restrictScalars ℝ).hasFDerivAt.const_add _

theorem bookDehomog_chartRep_right_jet (i : Fin (n+1)) (w u : A) :
    fderiv ℝ (bookDehomog i) (bookChartRep i w) (bookChartInsert i u) = u := by
  apply PiLp.ext
  intro j
  change (fderiv ℝ (bookDehomog i) (bookChartRep i w) (bookChartInsert i u)) j = u j
  rw [fderiv_bookDehomog_real_eval i _ _ (bookChartRep_pivot_ne i w) j]
  simp only [bookChartInsert_read,bookChartRep_pivot,mul_one,bookChartInsert_pivot,
    mul_zero,sub_zero,one_pow,div_one]

/-- The literal normalized inner-product moment on the actual affine chart. -/
def bookAffineUnitaryMoment (i : Fin (n+1)) (X : K) (w : A) : ℝ :=
  rayHamiltonian (ambientUnitaryGenerator X) (bookChartRep i w)

theorem bookAffineUnitaryMoment_formula (i : Fin (n+1)) (X : K) (w : A) :
    bookAffineUnitaryMoment i X w =
      -(1/2) * (IP (bookChartRep i w) (ambientUnitaryGenerator X (bookChartRep i w))).im /
        (‖w‖^2+1) := by
  unfold bookAffineUnitaryMoment rayHamiltonian
  rw [bookPivotBookFSDen i (bookChartRep i w) (bookChartRep_pivot i w),bookChartRep_drop]
  rfl

theorem bookAffineUnitaryMoment_value_on_ray (i : Fin (n+1)) (X : K) (z : E) (hi : z i ≠ 0) :
    bookAffineUnitaryMoment i X (bookDehomog i z) = rayHamiltonian (ambientUnitaryGenerator X) z := by
  rw [bookAffineUnitaryMoment,bookChartRep_normalization i z hi,bookPivotNormalize,
    rayHamiltonian_const_scale _ _ _ (inv_ne_zero hi) (pivot_ne_zero_ambient i z hi)]

/-- Exact Hamilton equation for the original U(n+1) action in every
native affine chart, with no hypothesis on the real tangent direction. -/
theorem homework20_3_unitary_affine_hamiltonian_equation (i : Fin (n+1)) (X : K) (w u : A) :
    fderiv ℝ (bookAffineUnitaryMoment i X) w u =
      (bookAffineFSKernel w (deriv (bookUnitaryPivotOrbit i X (bookChartRep i w)) 0) u).im := by
  let z := bookChartRep i w
  have hi : z i ≠ 0 := bookChartRep_pivot_ne i w
  have h := ((rayHamiltonian_differentiableAt (ambientUnitaryGenerator X) z
    (pivot_ne_zero_ambient i z hi)).hasFDerivAt.comp w (bookChartRep_hasFDerivAt_real i w))
  have h' : HasFDerivAt (bookAffineUnitaryMoment i X)
      ((fderiv ℝ (rayHamiltonian (ambientUnitaryGenerator X)) z).comp
        ((bookChartInsert i).restrictScalars ℝ)) w := h
  rw [h'.fderiv]
  change fderiv ℝ (rayHamiltonian (ambientUnitaryGenerator X)) z (bookChartInsert i u) = _
  rw [originalUnitary_moment_local_homogeneous i X z (bookChartInsert i u) hi]
  change (bookAffineFSKernel (bookDehomog i (bookChartRep i w))
    (deriv (bookUnitaryPivotOrbit i X (bookChartRep i w)) 0)
    (fderiv ℝ (bookDehomog i) (bookChartRep i w) (bookChartInsert i u))).im = _
  rw [bookDehomog_chartRep,bookDehomog_chartRep_right_jet]

#print axioms bookChartRep_hasFDerivAt_real
#print axioms bookChartRep_normalization
#print axioms bookAffineUnitaryMoment_formula
#print axioms bookAffineUnitaryMoment_value_on_ray
#print axioms homework20_3_unitary_affine_hamiltonian_equation
end CannasHarness.Smooth.Ch26HW20Hopf
