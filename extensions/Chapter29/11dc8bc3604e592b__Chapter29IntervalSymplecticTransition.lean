import CannasHarness.Chapter29IntervalLocalSymplectic

/-!
# Actual inversion-transition compatibility of the interval local forms

The differential of the genuine chart inversion is computed natively.
The local bilinear forms already derived from actual normalized slices
are proved to agree under this actual differential on the exact overlap.
Global smooth-form gluing and the smooth reduction identity are distinct.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalSymplecticTransition
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalProjectiveTopology
open CannasHarness.Chapter29IntervalProjectiveAtlas
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalLocalSymplectic

local instance : TopologicalSpace CP1 := canonicalProjectiveTopology

/-- Complex multiplication scales real plane area by its actual norm square. -/
theorem planeArea_mul (c h k : ℂ) :
    planeArea (c*h) (c*k) = ‖c‖^2 * planeArea h k := by
  simp only [planeArea,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
  ring

/-- The actual real Frechet derivative of the actual inversion map. -/
theorem inversion_fderiv_apply {z : ℂ} (hz : z ≠ 0) (h : ℂ) :
    fderiv ℝ (Inv.inv : ℂ → ℂ) z h = (-(z⁻¹)^2)*h := by
  rw [fderiv_inv' (𝕜 := ℝ) hz]
  simp only [neg_apply,ContinuousLinearMap.mulLeftRight_apply]
  ring

/-- Exact coefficient compensation for the actual differential of inversion. -/
theorem inversion_coefficient (a b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    localCoefficient a b z⁻¹ * ‖-(z⁻¹)^2‖^2 = localCoefficient a b z := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  simp only [localCoefficient,denominator_eq,norm_inv,norm_neg,norm_pow]
  field_simp [hn]
  ring

/-- The two actually computed local forms agree under the actual native
inversion differential on their genuine punctured-plane overlap. -/
theorem localForm_inversion_pullback (a b : ℝ) {z : ℂ} (hz : z ≠ 0) (h k : ℂ) :
    localForm a b z⁻¹
      (fderiv ℝ (Inv.inv : ℂ → ℂ) z h)
      (fderiv ℝ (Inv.inv : ℂ → ℂ) z k) = localForm a b z h k := by
  rw [inversion_fderiv_apply hz h,inversion_fderiv_apply hz k]
  unfold localForm
  rw [planeArea_mul,←mul_assoc,inversion_coefficient a b hz]

theorem localBilinear_inversion_pullback (a b : ℝ) {z : ℂ} (hz : z ≠ 0) (h k : ℂ) :
    localBilinear a b z⁻¹
      (fderiv ℝ (Inv.inv : ℂ → ℂ) z h)
      (fderiv ℝ (Inv.inv : ℂ → ℂ) z k) = localBilinear a b z h k := by
  simp only [localBilinear_apply]
  exact localForm_inversion_pullback a b hz h k

/-- Compatibility is for the native charts of the original kernel quotient,
not merely for an unrelated inversion function. -/
theorem actualOrbitTransition_pullback {a b : ℝ} (hab : a < b) (i : Fin 2)
    {z : ℂ} (hz : z ≠ 0) (h k : ℂ) :
    localBilinear a b (orbitChart hab (other i) ((orbitChart hab i).symm z))
      (fderiv ℝ (fun w : ℂ ↦ orbitChart hab (other i) ((orbitChart hab i).symm w)) z h)
      (fderiv ℝ (fun w : ℂ ↦ orbitChart hab (other i) ((orbitChart hab i).symm w)) z k) =
        localBilinear a b z h k := by
  have he : (fun w : ℂ ↦ orbitChart hab (other i) ((orbitChart hab i).symm w)) = Inv.inv :=
    orbitChart_other_transition hab i
  rw [he,congrFun he z]
  exact localBilinear_inversion_pullback a b hz h k

theorem actualProjectiveTransition_pullback (a b : ℝ) (i : Fin 2)
    {z : ℂ} (hz : z ≠ 0) (h k : ℂ) :
    localBilinear a b (affineChart (other i) ((affineChart i).symm z))
      (fderiv ℝ (fun w : ℂ ↦ affineChart (other i) ((affineChart i).symm w)) z h)
      (fderiv ℝ (fun w : ℂ ↦ affineChart (other i) ((affineChart i).symm w)) z k) =
        localBilinear a b z h k := by
  have he : (fun w : ℂ ↦ affineChart (other i) ((affineChart i).symm w)) = Inv.inv :=
    transition_other i
  rw [he,congrFun he z]
  exact localBilinear_inversion_pullback a b hz h k

end CannasHarness.Chapter29IntervalSymplecticTransition
