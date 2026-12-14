import CannasHarness.Chapter17ActualFlatTorusMetricLocalIsometry
import CannasHarness.Chapter17ActualFlatTorusNativeKahlerTensor
import Mathlib.Data.Complex.BigOperators

/-! Native tangent-wise Euclidean Hermitian and Riemannian forms on the
same actual torus. Their positive Gram form is the same Hilbert norm
used in the genuine quotient metric above, not the model Pi sup norm. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

noncomputable section
open Set Function
open scoped Manifold ContDiff ComplexConjugate BigOperators

namespace CannasHarness.Ch17ActualFlatComplexTorus

variable {n : ℕ}
local notation "I₀" => 𝓘(ℝ,FlatTorusComplexPlane n)

def flatEuclideanMetric (n : ℕ) :
    FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n →L[ℝ] ℝ :=
  (flatEuclideanOmega n).bilinearComp (ContinuousLinearMap.id ℝ _) (flatEuclideanJ n)

theorem flatEuclideanMetric_slots (u v : FlatTorusComplexPlane n) :
    flatEuclideanMetric n u v = ∑ j : Fin n, ((u j).re*(v j).re+(u j).im*(v j).im) := by
  change flatEuclideanOmega n u (flatEuclideanJ n v) = _
  rw [flatEuclideanOmega_slots]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [flatEuclideanJ_apply,Complex.I_mul_re,Complex.I_mul_im]
  ring

theorem flatEuclideanHermitian_slots (u v : FlatTorusComplexPlane n) :
    inner ℂ ((flatTorusHilbertReadout n).symm u) ((flatTorusHilbertReadout n).symm v) =
      ∑ j : Fin n, v j * conj (u j) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rfl

theorem flatEuclideanMetric_re_hilbert (u v : FlatTorusComplexPlane n) :
    (inner ℂ ((flatTorusHilbertReadout n).symm u) ((flatTorusHilbertReadout n).symm v)).re =
       flatEuclideanMetric n u v := by
  rw [flatEuclideanHermitian_slots,Complex.re_sum,flatEuclideanMetric_slots]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem flatEuclideanOmega_im_hilbert (u v : FlatTorusComplexPlane n) :
    (inner ℂ ((flatTorusHilbertReadout n).symm u) ((flatTorusHilbertReadout n).symm v)).im =
       flatEuclideanOmega n u v := by
  rw [flatEuclideanHermitian_slots,Complex.im_sum,flatEuclideanOmega_slots]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

def flatTorusNativeMetric (L : FlatTorusMark n) (p : ActualFlatComplexTorus L) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  let Ω : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n →L[ℝ] ℝ := flatTorusNativeOmega L p
  let J : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n := flatTorusNativeJ L p
  show FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n →L[ℝ] ℝ from
    Ω.bilinearComp (ContinuousLinearMap.id ℝ (FlatTorusComplexPlane n)) J

def flatTorusNativeHilbertReadout (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u : TangentSpace I₀ p) : FlatTorusHilbert n :=
  (flatTorusHilbertReadout n).symm (flatTorusNativeReadout L p u)

def flatTorusNativeHermitian (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u v : TangentSpace I₀ p) : ℂ :=
  inner ℂ (flatTorusNativeHilbertReadout L p u) (flatTorusNativeHilbertReadout L p v)

theorem flatTorusNativeMetric_formula (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u v : TangentSpace I₀ p) :
    flatTorusNativeMetric L p u v = flatTorusNativeOmega L p u (flatTorusNativeJ L p v) := rfl

theorem flatTorusNativeHermitian_re (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u v : TangentSpace I₀ p) :
    (flatTorusNativeHermitian L p u v).re = flatTorusNativeMetric L p u v := by
  unfold flatTorusNativeHermitian flatTorusNativeHilbertReadout
  rw [flatEuclideanMetric_re_hilbert,flatTorusNativeMetric_formula,flatTorusNativeOmega_slots,
    flatTorusNativeJ_readout]
  rfl

theorem flatTorusNativeHermitian_im (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u v : TangentSpace I₀ p) :
    (flatTorusNativeHermitian L p u v).im = flatTorusNativeOmega L p u v := by
  unfold flatTorusNativeHermitian flatTorusNativeHilbertReadout
  rw [flatEuclideanOmega_im_hilbert,flatTorusNativeOmega_slots]

theorem flatTorusNativeHermitian_symm (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u v : TangentSpace I₀ p) :
    conj (flatTorusNativeHermitian L p v u) = flatTorusNativeHermitian L p u v :=
  inner_conj_symm _ _

theorem flatTorusNativeHilbertReadout_J (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u : TangentSpace I₀ p) :
    flatTorusNativeHilbertReadout L p (flatTorusNativeJ L p u) =
      Complex.I • flatTorusNativeHilbertReadout L p u := by
  unfold flatTorusNativeHilbertReadout
  rw [flatTorusNativeJ_readout]
  apply PiLp.ext
  intro j
  exact flatEuclideanJ_apply _ j

theorem flatTorusNativeHermitian_J (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u v : TangentSpace I₀ p) :
    flatTorusNativeHermitian L p (flatTorusNativeJ L p u) v =
      -Complex.I * flatTorusNativeHermitian L p u v ∧
    flatTorusNativeHermitian L p u (flatTorusNativeJ L p v) =
      Complex.I * flatTorusNativeHermitian L p u v := by
  unfold flatTorusNativeHermitian
  rw [flatTorusNativeHilbertReadout_J,flatTorusNativeHilbertReadout_J,
    inner_smul_left,inner_smul_right]
  simp

theorem flatTorusNativeMetric_symm (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u v : TangentSpace I₀ p) :
    flatTorusNativeMetric L p u v = flatTorusNativeMetric L p v u := by
  rw [← flatTorusNativeHermitian_re,← flatTorusNativeHermitian_re,
    ← flatTorusNativeHermitian_symm L p u v,Complex.conj_re]

theorem flatTorusNativeMetric_pos (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u : TangentSpace I₀ p) (hu : u ≠ 0) :
    0 < flatTorusNativeMetric L p u u := by
  rw [flatTorusNativeMetric_formula]
  exact flatTorusNativeOmega_J_positive L p u hu

theorem flatTorusNativeMetric_J_isometry (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u v : TangentSpace I₀ p) :
    flatTorusNativeMetric L p (flatTorusNativeJ L p u) (flatTorusNativeJ L p v) =
      flatTorusNativeMetric L p u v :=
  flatTorusNativeOmega_J_invariant L p u (flatTorusNativeJ L p v)

theorem flatTorusNativeMetric_norm_sq (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u : TangentSpace I₀ p) :
    flatTorusNativeMetric L p u u = ‖flatTorusNativeHilbertReadout L p u‖ ^ 2 := by
  rw [← flatTorusNativeHermitian_re]
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) (flatTorusNativeHilbertReadout L p u)).symm

theorem flatTorusNativeHilbertReadout_actual_pullback (L : FlatTorusMark n)
    (z u : FlatTorusComplexPlane n) :
    flatTorusNativeHilbertReadout L (flatTorusProjection L z) (mfderiv I₀ I₀ (flatTorusProjection L) z u) =
      (flatTorusHilbertReadout n).symm u := by
  unfold flatTorusNativeHilbertReadout
  rw [← flatTorusNativeFrame_projection_exact]
  congr 1
  exact congrArg (fun D : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n => D u)
    (flatTorusNativeFrame_exact_inverse L (flatTorusProjection L z)).1

theorem flatTorusNativeHermitian_actual_pullback (L : FlatTorusMark n)
    (z u v : FlatTorusComplexPlane n) :
    let D := mfderiv I₀ I₀ (flatTorusProjection L) z
    flatTorusNativeHermitian L (flatTorusProjection L z) (D u) (D v) =
      inner ℂ ((flatTorusHilbertReadout n).symm u) ((flatTorusHilbertReadout n).symm v) := by
  simp only [flatTorusNativeHermitian,flatTorusNativeHilbertReadout_actual_pullback]

/-- Ordinary complex scalar multiplication transported by the real derivative frame.
The following derivative identity verifies that this is the original complex chart action. -/
def flatTorusNativeScalar (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (c : ℂ) (u : TangentSpace I₀ p) : TangentSpace I₀ p :=
  flatTorusNativeFrame L p (c • flatTorusNativeReadout L p u)

theorem flatTorusNativeScalar_original_projection (L : FlatTorusMark n)
    (z u : FlatTorusComplexPlane n) (c : ℂ) :
    let D := mfderiv I₀ I₀ (flatTorusProjection L) z
    flatTorusNativeScalar L (flatTorusProjection L z) c (D u) = D (c • u) := by
  let p := flatTorusProjection L z
  unfold flatTorusNativeScalar
  rw [← flatTorusNativeFrame_projection_exact]
  have h : flatTorusNativeReadout L p (flatTorusNativeFrame L p u) = u :=
    congrArg (fun D : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n => D u)
      (flatTorusNativeFrame_exact_inverse L p).1
  change flatTorusNativeFrame L p (c • flatTorusNativeReadout L p (flatTorusNativeFrame L p u)) =
    flatTorusNativeFrame L p (c • u)
  rw [h]

theorem flatTorusNativeScalar_I (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u : TangentSpace I₀ p) :
    flatTorusNativeScalar L p Complex.I u = flatTorusNativeJ L p u := rfl

theorem flatTorusNativeHilbertReadout_scalar (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (c : ℂ) (u : TangentSpace I₀ p) :
    flatTorusNativeHilbertReadout L p (flatTorusNativeScalar L p c u) =
      c • flatTorusNativeHilbertReadout L p u := by
  unfold flatTorusNativeHilbertReadout flatTorusNativeScalar
  let v := c • flatTorusNativeReadout L p u
  have h : flatTorusNativeReadout L p (flatTorusNativeFrame L p v) = v :=
    congrArg (fun D : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n => D v)
      (flatTorusNativeFrame_exact_inverse L p).1
  change (flatTorusHilbertReadout n).symm (flatTorusNativeReadout L p (flatTorusNativeFrame L p v)) = _
  rw [h]
  apply PiLp.ext
  intro j
  rfl

theorem flatTorusNativeHermitian_sesquilinear (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (c : ℂ) (u v : TangentSpace I₀ p) :
    flatTorusNativeHermitian L p (flatTorusNativeScalar L p c u) v =
      conj c * flatTorusNativeHermitian L p u v ∧
    flatTorusNativeHermitian L p u (flatTorusNativeScalar L p c v) =
      c * flatTorusNativeHermitian L p u v := by
  unfold flatTorusNativeHermitian
  constructor
  · rw [flatTorusNativeHilbertReadout_scalar,inner_smul_left]
  · rw [flatTorusNativeHilbertReadout_scalar,inner_smul_right]

theorem flatTorusNativeMetric_actual_pullback (L : FlatTorusMark n)
    (z u v : FlatTorusComplexPlane n) :
    let D := mfderiv I₀ I₀ (flatTorusProjection L) z
    flatTorusNativeMetric L (flatTorusProjection L z) (D u) (D v) =
      flatEuclideanMetric n u v := by
  let D : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n :=
    mfderiv I₀ I₀ (flatTorusProjection L) z
  change flatTorusNativeMetric L (flatTorusProjection L z) (D u) (D v) = flatEuclideanMetric n u v
  exact (flatTorusNativeHermitian_re L (flatTorusProjection L z) (D u) (D v)).symm.trans
    ((congrArg Complex.re (flatTorusNativeHermitian_actual_pullback L z u v)).trans
      (flatEuclideanMetric_re_hilbert u v))

def flatTorusNativeChartMetric (L : FlatTorusMark n) (a z : FlatTorusComplexPlane n) :
    FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n →L[ℝ] ℝ :=
  let C := (flatTorusBoxChart L a).symm
  let D : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n := mfderiv I₀ I₀ C z
  let g : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n →L[ℝ] ℝ := flatTorusNativeMetric L (C z)
  g.bilinearComp D D

theorem flatTorusNativeChartMetric_constant (L : FlatTorusMark n) (a z : FlatTorusComplexPlane n) :
    flatTorusNativeChartMetric L a z = flatEuclideanMetric n := by
  have hπ : ((flatTorusBoxChart L a).symm : FlatTorusComplexPlane n → ActualFlatComplexTorus L) =
      flatTorusProjection L := funext (flatTorusBoxChart_inverse_literal L a)
  ext u v
  change flatTorusNativeMetric L ((flatTorusBoxChart L a).symm z)
    (mfderiv I₀ I₀ (flatTorusBoxChart L a).symm z u)
    (mfderiv I₀ I₀ (flatTorusBoxChart L a).symm z v) = flatEuclideanMetric n u v
  rw [hπ]
  exact flatTorusNativeMetric_actual_pullback L z u v

theorem flatTorusNativeChartMetric_smooth_and_D_zero (L : FlatTorusMark n)
    (a : FlatTorusComplexPlane n) :
    ContDiff ℝ ∞ (flatTorusNativeChartMetric L a) ∧
    ∀ z, fderiv ℝ (flatTorusNativeChartMetric L a) z = 0 := by
  rw [show flatTorusNativeChartMetric L a = fun _ => flatEuclideanMetric n
    from funext (flatTorusNativeChartMetric_constant L a)]
  exact ⟨contDiff_const,fun _ => fderiv_const_apply _⟩

#print axioms flatEuclideanMetric_slots
#print axioms flatEuclideanHermitian_slots
#print axioms flatEuclideanMetric_re_hilbert
#print axioms flatEuclideanOmega_im_hilbert
#print axioms flatTorusNativeHermitian_re
#print axioms flatTorusNativeHermitian_im
#print axioms flatTorusNativeHermitian_symm
#print axioms flatTorusNativeHilbertReadout_J
#print axioms flatTorusNativeHermitian_J
#print axioms flatTorusNativeMetric_symm
#print axioms flatTorusNativeMetric_pos
#print axioms flatTorusNativeMetric_J_isometry
#print axioms flatTorusNativeMetric_norm_sq
#print axioms flatTorusNativeHilbertReadout_actual_pullback
#print axioms flatTorusNativeHermitian_actual_pullback
#print axioms flatTorusNativeScalar_original_projection
#print axioms flatTorusNativeScalar_I
#print axioms flatTorusNativeHilbertReadout_scalar
#print axioms flatTorusNativeHermitian_sesquilinear
#print axioms flatTorusNativeMetric_actual_pullback
#print axioms flatTorusNativeChartMetric_constant
#print axioms flatTorusNativeChartMetric_smooth_and_D_zero

end CannasHarness.Ch17ActualFlatComplexTorus
