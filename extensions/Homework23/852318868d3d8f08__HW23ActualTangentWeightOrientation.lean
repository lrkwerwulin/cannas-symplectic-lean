import CannasHarness.HW23ActualFixedPointTangent
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The signed weight on a real orthonormal plane transforms by the
actual orientation determinant, not an assumed sign parameter. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Complex Function
open scoped InnerProductSpace ComplexConjugate

namespace CannasHarness.Smooth.HW23ActualTangentWeightOrientation

/-- The real oriented area in the ordered frame (1,i). -/
def planeArea (z w : ℂ) : ℝ :=
  z.re * w.im - z.im * w.re

private theorem realLinearPlaneCoordinates (A : ℂ →ₗ[ℝ] ℂ) (z : ℂ) :
    A z = (z.re : ℂ) * A 1 + (z.im : ℂ) * A I := by
  have hz : z.re • (1 : ℂ) + z.im • I = z := by simp [Complex.real_smul]
  calc
    A z = A (z.re • (1 : ℂ) + z.im • I) := congrArg A hz.symm
    _ = _ := by rw [map_add,map_smul,map_smul]; rfl

/-- This is the stock determinant, with the actual orientation from the
ordered real frame `(1,i)`, not a surrogate sign. -/
theorem planeArea_basis_eq_det (A : ℂ →ₗ[ℝ] ℂ) :
    planeArea (A 1) (A I) = LinearMap.det A := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [planeArea,LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,mul_comm]

/-- The true real area scales by the actual determinant on all vectors. -/
theorem planeArea_realLinear (A : ℂ →ₗ[ℝ] ℂ) (z w : ℂ) :
    planeArea (A z) (A w) = LinearMap.det A * planeArea z w := by
  rw [← planeArea_basis_eq_det,realLinearPlaneCoordinates A z,realLinearPlaneCoordinates A w]
  simp only [planeArea,add_re,add_im,re_ofReal_mul,im_ofReal_mul]
  ring

private theorem planeArea_smul_right (z w : ℂ) (r : ℝ) :
    planeArea z (r • w) = r * planeArea z w := by
  simp only [planeArea,smul_re,smul_im]
  ring

private theorem planeArea_i_right (z : ℂ) :
    planeArea z (I * z) = normSq z := by
  simp only [planeArea,mul_im,mul_re,I_re,I_im,normSq_apply]
  ring

/-- A real orthogonal change of frame has determinant exactly +1 or -1,
computed by the Gram identity for its two actual orthonormal columns. -/
theorem orthogonalPlane_det_signed (A : ℂ ≃ₗᵢ[ℝ] ℂ) :
    LinearMap.det A.toLinearEquiv.toLinearMap = 1 ∨
      LinearMap.det A.toLinearEquiv.toLinearMap = -1 := by
  rw [← planeArea_basis_eq_det]
  apply sq_eq_one_iff.mp
  let a := A 1
  let b := A I
  have ha : normSq a = 1 := by
    rw [normSq_eq_norm_sq,show ‖a‖ = ‖(1 : ℂ)‖ from A.norm_map 1]
    simp
  have hb : normSq b = 1 := by
    rw [normSq_eq_norm_sq,show ‖b‖ = ‖I‖ from A.norm_map I]
    simp
  have hab : a.re * b.re + a.im * b.im = 0 := by
    have h := A.inner_map_map 1 I
    change ⟪a,b⟫_ℝ = ⟪(1 : ℂ),I⟫_ℝ at h
    rw [Complex.inner,Complex.inner] at h
    simp only [mul_re,conj_re,conj_im,one_re,one_im,I_re,I_im] at h
    linarith
  change planeArea a b ^ 2 = 1
  calc
    planeArea a b ^ 2 = normSq a * normSq b - (a.re * b.re + a.im * b.im)^2 := by
      simp only [planeArea,normSq_apply]
      ring
    _ = 1 := by rw [ha,hb,hab]; norm_num

theorem orthogonalPlane_det_abs (A : ℂ ≃ₗᵢ[ℝ] ℂ) :
    |LinearMap.det A.toLinearEquiv.toLinearMap| = 1 := by
  rcases orthogonalPlane_det_signed A with h | h <;> simp [h]

/-- Compare actual infinitesimal vectors in different frames by applying
the oriented area functional, without classifying the frame change as
complex-linear or conjugate-linear a second time. -/
theorem orthogonalPlane_signed_generator_covariance (A : ℂ ≃ₗᵢ[ℝ] ℂ) (n m : ℝ)
    (h : A (n • I) = m • (I * A 1)) :
    m = LinearMap.det A.toLinearEquiv.toLinearMap * n := by
  have hh := congrArg (planeArea (A 1)) h
  rw [planeArea_smul_right,planeArea_i_right] at hh
  have ha : normSq (A 1) = 1 := by rw [normSq_eq_norm_sq,A.norm_map]; simp
  rw [ha,mul_one] at hh
  change planeArea (A 1) (A.toLinearEquiv.toLinearMap (n • I)) = m at hh
  have harea := planeArea_realLinear A.toLinearEquiv.toLinearMap (1 : ℂ) (n • I)
  rw [planeArea_smul_right] at harea
  have hunit : planeArea (1 : ℂ) I = 1 := by simp [planeArea]
  rw [hunit,mul_one] at harea
  exact hh.symm.trans harea

#print axioms planeArea_realLinear
#print axioms orthogonalPlane_det_signed
#print axioms orthogonalPlane_signed_generator_covariance

section ActualFixed

open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open scoped Manifold ContDiff

local notation "IR" => 𝓘(ℝ,ℝ)

local instance : ChartedSpace ℝ RadianCircle :=
  actualAddCircleChartedSpace (2 * Real.pi) Real.two_pi_pos

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [AddAction RadianCircle M]
  (p : M)
  (act : ContMDiff ((IR).prod I) I ∞ (fun gp : RadianCircle × M => gp.1 +ᵥ gp.2))
  (fixed : ∀ g : RadianCircle, g +ᵥ p = p)
  (normInvariant : ∀ g v, ‖actualFixedTangent I p g v‖ = ‖v‖)

/-- The signed observed weight is the imaginary component of the
derivative of the true tangent trajectory of the frame's unit vector. -/
def actualFixedFrameWeight (e : E ≃ₗᵢ[ℝ] ℂ) : ℝ :=
  (deriv (fun t : ℝ => e (actualFixedTangent I p (t : RadianCircle) (e.symm 1))) 0).im

include act fixed normInvariant in
theorem actualFixedFrameWeight_integer (e : E ≃ₗᵢ[ℝ] ℂ) :
    ∃ n : ℤ, actualFixedFrameWeight I p e = (n : ℝ) ∧
      ∀ v : E, HasDerivAt (fun t : ℝ => e (actualFixedTangent I p (t : RadianCircle) v))
        ((n : ℂ) * Complex.I * e v) 0 := by
  obtain ⟨n,_,hd⟩ := actualFixedTangentPlane_signedIntegerWeight I p act fixed e normInvariant
  refine ⟨n,?_,hd⟩
  unfold actualFixedFrameWeight
  rw [(hd (e.symm 1)).deriv,e.apply_symm_apply,mul_one]
  simp [mul_im]

include act fixed normInvariant in
/-- For the very same native differentiated action, an orthonormal
frame changes the sign precisely by its actual determinant. The
absolute weight is independent of the frame. -/
theorem actualFixedFrameWeight_change (e f : E ≃ₗᵢ[ℝ] ℂ) :
    let A := e.symm.trans f
    let δ := LinearMap.det A.toLinearEquiv.toLinearMap
    (δ = 1 ∨ δ = -1) ∧
    actualFixedFrameWeight I p f = δ * actualFixedFrameWeight I p e ∧
    |actualFixedFrameWeight I p f| = |actualFixedFrameWeight I p e| := by
  let A := e.symm.trans f
  obtain ⟨n,hn,he⟩ := actualFixedFrameWeight_integer I p act fixed normInvariant e
  obtain ⟨m,hm,hf⟩ := actualFixedFrameWeight_integer I p act fixed normInvariant f
  let v := e.symm (1 : ℂ)
  have fe : ∀ z : E, A (e z) = f z := fun z => by simp [A]
  have hd' := (A.toLinearIsometry.toContinuousLinearMap.hasFDerivAt).comp 0 (he v).hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => f (actualFixedTangent I p (t : RadianCircle) v))
      (A ((n : ℂ) * Complex.I * e v)) 0 := by
    have h := hd'.hasDerivAt
    change HasDerivAt (fun t : ℝ => A (e (actualFixedTangent I p (t : RadianCircle) v)))
      _ 0 at h
    simp only [fe,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply_one] at h
    exact h
  have h := hd.unique (hf v)
  have hv : e v = 1 := e.apply_symm_apply _
  have hv' : A 1 = f v := rfl
  rw [hv,mul_one,← hv'] at h
  have hh : A ((n : ℝ) • Complex.I) = (m : ℝ) • (Complex.I * A 1) := by
    simpa [Complex.real_smul,mul_assoc] using h
  have hc := orthogonalPlane_signed_generator_covariance A (n : ℝ) (m : ℝ) hh
  have hweight : actualFixedFrameWeight I p f =
      LinearMap.det A.toLinearEquiv.toLinearMap * actualFixedFrameWeight I p e := by
    rw [hm,hn]
    exact hc
  refine ⟨orthogonalPlane_det_signed A,hweight,?_⟩
  rw [hweight,abs_mul,orthogonalPlane_det_abs,one_mul]

#print axioms actualFixedFrameWeight_integer
#print axioms actualFixedFrameWeight_change

end ActualFixed

end CannasHarness.Smooth.HW23ActualTangentWeightOrientation
