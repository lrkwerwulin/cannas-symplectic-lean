import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Actual Euclidean inverse-square potential of Cannas §19.1.
The exact derivative is taken only away from a collision. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section
open Set
open scoped BigOperators InnerProductSpace
namespace CannasHarness.Chapter19ActualInverseSquarePotential

abbrev Position := EuclideanSpace ℝ (Fin 3)
abbrev Phase := Position × Position

def potential (κ : ℝ) (q : Position) : ℝ := κ / ‖q‖
def potentialGradient (κ : ℝ) (q : Position) : Position :=
  (-κ / ‖q‖^3) • q
def force (κ : ℝ) (q : Position) : Position := (κ / ‖q‖^3) • q

private def evalCoord (i : Fin 3) : Position →L[ℝ] ℝ :=
  PiLp.proj (p := (2 : ENNReal)) (β := fun _ : Fin 3 ↦ ℝ) i

def dotMap (q : Position) : Position →L[ℝ] ℝ :=
  ∑ i : Fin 3, (q i) • evalCoord i

theorem dotMap_eq_inner (q v : Position) : dotMap q v = ⟪q,v⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp [dotMap, evalCoord, mul_comm]

private theorem hasFDerivAt_norm_sq (q : Position) :
    HasFDerivAt (fun x : Position ↦ ‖x‖^2) ((2:ℝ) • dotMap q) q := by
  have h (i : Fin 3) :
      HasFDerivAt (fun x : Position ↦ (evalCoord i x)^2)
        ((2*q i) • evalCoord i) q := by
    have h' := ((evalCoord i).hasFDerivAt (x := q)).pow 2
    apply h'.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    norm_num [evalCoord,nsmul_eq_mul,smul_eq_mul]
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ h i)
  have he : (fun x : Position ↦ ∑ i : Fin 3, (evalCoord i x)^2) =
      (fun x : Position ↦ ‖x‖^2) := by
    funext x
    exact (EuclideanSpace.real_norm_sq_eq x).symm
  rw [he] at hs
  apply hs.congr_fderiv
  rw [dotMap, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]

private def positiveSquare : OpenPartialHomeomorph ℝ ℝ where
  toFun x := x^2
  invFun := Real.sqrt
  source := Ioi 0
  target := Ioi 0
  map_source' x hx := by change 0 < x at hx; change 0 < x^2; positivity
  map_target' y hy := Real.sqrt_pos.2 hy
  left_inv' x hx := by
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hx]
  right_inv' y hy := Real.sq_sqrt hy.le
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  continuousOn_toFun := (continuous_id.pow 2).continuousOn
  continuousOn_invFun := Real.continuous_sqrt.continuousOn

private theorem sqrt_deriv_positive {s : ℝ} (hs : 0 < s) :
    HasDerivAt Real.sqrt (2*Real.sqrt s)⁻¹ s := by
  have hd : HasDerivAt (fun x : ℝ ↦ x^2) (2*Real.sqrt s) (Real.sqrt s) := by
    have h := (hasDerivAt_id (Real.sqrt s)).mul (hasDerivAt_id (Real.sqrt s))
    change HasDerivAt (fun x : ℝ ↦ x*x) _ (Real.sqrt s) at h
    simpa [pow_two,two_mul] using h
  exact positiveSquare.hasDerivAt_symm hs
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hs).ne') hd

theorem true_norm_derivative {q : Position} (hq : q ≠ 0) :
    HasFDerivAt (fun x : Position ↦ ‖x‖) (‖q‖⁻¹ • dotMap q) q := by
  have hp : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hs : 0 < ‖q‖^2 := by positivity
  have h := (sqrt_deriv_positive hs).comp_hasFDerivAt q (hasFDerivAt_norm_sq q)
  have he : Real.sqrt ∘ (fun x : Position ↦ ‖x‖^2) = (fun x : Position ↦ ‖x‖) := by
    funext x
    simp
  rw [he] at h
  apply h.congr_fderiv
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hp.le,smul_smul]
  congr 1
  field_simp [hp.ne']

/-- Actual derivative of the printed inverse-radius potential. -/
theorem true_potential_derivative (κ : ℝ) {q : Position} (hq : q ≠ 0) :
    HasFDerivAt (potential κ) ((-κ / ‖q‖^3) • dotMap q) q := by
  have hr : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have ho := (hasDerivAt_inv hr).const_mul κ
  have h := ho.comp_hasFDerivAt q (true_norm_derivative hq)
  change HasFDerivAt (fun x : Position ↦ κ * ‖x‖⁻¹) _ q at h
  have he : potential κ = (fun x : Position ↦ κ * ‖x‖⁻¹) :=
    funext (fun x ↦ div_eq_mul_inv κ ‖x‖)
  rw [he]
  apply h.congr_fderiv
  rw [smul_smul]
  congr 1
  field_simp [hr]

/-- This is the actual Euclidean gradient characterization by the
inner product, not an externally assumed central force. -/
theorem true_potential_gradient_pairing (κ : ℝ) {q : Position} (hq : q ≠ 0) (v : Position) :
    fderiv ℝ (potential κ) q v = ⟪potentialGradient κ q,v⟫_ℝ := by
  rw [(true_potential_derivative κ hq).fderiv]
  simp [potentialGradient,dotMap_eq_inner,real_inner_smul_left]

theorem force_is_minus_gradient (κ : ℝ) (q : Position) :
    force κ q = -potentialGradient κ q := by
  simp [force,potentialGradient,neg_div]

theorem force_has_exact_inverse_square_norm (κ : ℝ) {q : Position} (hq : q ≠ 0) :
    ‖force κ q‖ = |κ| / ‖q‖^2 := by
  have hp : 0 < ‖q‖ := norm_pos_iff.mpr hq
  rw [force,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp 3)]
  field_simp [hp.ne']

/-- A negative Newtonian potential coefficient is genuinely attractive. -/
theorem negative_coefficient_points_inward {κ : ℝ} (hκ : κ < 0)
    {q : Position} (hq : q ≠ 0) : ⟪force κ q,q⟫_ℝ < 0 := by
  rw [force,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hκ (pow_pos (norm_pos_iff.mpr hq) 3))
    (pow_pos (norm_pos_iff.mpr hq) 2)


/-- Literal kinetic-plus-potential energy, with q followed by p. -/
def phaseEnergy (m κ : ℝ) (x : Phase) : ℝ :=
  ‖x.2‖^2 / (2*m) + potential κ x.1
def canonicalPair (x y : Phase) : ℝ :=
  ⟪x.1,y.2⟫_ℝ - ⟪y.1,x.2⟫_ℝ
def physicalPhaseVector (m κ : ℝ) (x : Phase) : Phase :=
  (m⁻¹ • x.2, force κ x.1)

/-- Canonical contraction at the actual Kepler energy and original
physical vector; the sign of the force is derived, not assumed. -/
theorem actual_inverse_square_Hamilton_pairing {m : ℝ} (hm : m ≠ 0) (κ : ℝ)
    {x : Phase} (hq : x.1 ≠ 0) (v : Phase) :
    canonicalPair (physicalPhaseVector m κ x) v = fderiv ℝ (phaseEnergy m κ) x v := by
  let k := ContinuousLinearMap.snd ℝ Position Position
  let q := ContinuousLinearMap.fst ℝ Position Position
  have hk : HasFDerivAt (fun s : Phase ↦ ‖s.2‖^2 / (2*m))
      ((2*m)⁻¹ • (((2:ℝ) • dotMap x.2).comp k)) x := by
    have h := ((hasFDerivAt_norm_sq x.2).comp x k.hasFDerivAt).const_mul ((2*m)⁻¹)
    have he : (fun s : Phase ↦ (2*m)⁻¹ * ‖s.2‖^2) = (fun s ↦ ‖s.2‖^2 / (2*m)) := by
      funext s
      rw [div_eq_mul_inv,mul_comm]
    rw [← he]
    exact h
  have hq' : HasFDerivAt (fun s : Phase ↦ potential κ s.1)
      (((-κ / ‖x.1‖^3) • dotMap x.1).comp q) x :=
    (true_potential_derivative κ hq).comp x q.hasFDerivAt
  have h := hk.add hq'
  change HasFDerivAt (phaseEnergy m κ) _ x at h
  rw [h.fderiv]
  simp only [canonicalPair,physicalPhaseVector,force,real_inner_smul_left,
    real_inner_smul_right,add_apply,smul_apply,ContinuousLinearMap.comp_apply,k,q,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',dotMap_eq_inner,smul_eq_mul,neg_div]
  have he : (2*m)⁻¹ * 2 = m⁻¹ := by field_simp [hm]
  rw [real_inner_comm v.1 x.1, ← mul_assoc, he]
  ring

#print axioms actual_inverse_square_Hamilton_pairing
#print axioms true_norm_derivative
#print axioms true_potential_derivative
#print axioms true_potential_gradient_pairing
#print axioms force_has_exact_inverse_square_norm
#print axioms negative_coefficient_points_inward
end CannasHarness.Chapter19ActualInverseSquarePotential
