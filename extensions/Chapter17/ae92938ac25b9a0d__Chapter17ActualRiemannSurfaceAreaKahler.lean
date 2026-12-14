import CannasHarness.Chapter17ActualKahlerSplitHermitian
import CannasHarness.Chapter17ActualRiemannSurfaceAreaCharts

/-! The original area-form assertion on the same actual Riemann surface.
A smooth nowhere-zero two-form is closed and nondegenerate; positive
complex orientation makes it Kähler for the specified analytic atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

noncomputable section
open Set Function
open scoped Manifold ContDiff Topology ComplexConjugate

namespace CannasHarness.Ch17RiemannSurface
open Ch17ActualKahlerProduct

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
local notation "IR" => 𝓘(ℝ,ℂ)

theorem nativeRiemannSurface_area_coefficient_zero_iff (A : NativePairing ℂ M)
    (hs : NativeSurfaceSkew A) (p : M) : nativeSurfaceAreaCoefficient A p = 0 ↔ A p = 0 := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change A p u v = 0
    have hcoord : A p u v = nativeSurfaceAreaCoefficient A p * complexAreaDet u v :=
      complexAreaPairing_coordinate (A p) (hs p) u v
    rw [hcoord,h,zero_mul]
  · intro h
    change A p (1 : ℂ) Complex.I = 0
    simp [h]

/-- All signed exterior slots vanish, for any smooth skew two-form. -/
theorem nativeRiemannSurface_area_closed (A : NativePairing ℂ M)
    (hs : NativeSurfaceSkew A) (hA : NativeChartSmooth A) : NativeChartClosed A := by
  intro a z hz u v w
  have hd : DifferentiableAt ℝ (nativeChartPairing A a) z :=
    ((hA a z hz).contDiffAt ((chartAt ℂ a).open_target.mem_nhds hz)).differentiableAt (by simp)
  apply complexSurface_top_exterior_zero (nativeChartPairing A a) _ z u v w hd
  intro x s t
  let D : ℂ →L[ℝ] ℂ := mfderiv IR IR (chartAt ℂ a).symm x
  change A ((chartAt ℂ a).symm x) (D s) (D t) = -A ((chartAt ℂ a).symm x) (D t) (D s)
  exact hs _ _ _

/-- Not even orientation positivity is needed for the underlying symplectic assertion. -/
theorem nativeRiemannSurface_area_symplectic [IsManifold 𝓘(ℂ,ℂ) ω M] (A : NativePairing ℂ M)
    (hs : NativeSurfaceSkew A) (hA : NativeChartSmooth A) (h₀ : ∀ p, A p ≠ 0) :
    IsManifold IR ∞ M ∧ NativeChartClosed A ∧
      (∀ p (u : TangentSpace IR p), A p u u = 0) ∧
      (∀ p (u : TangentSpace IR p), (∀ v : TangentSpace IR p, A p u v = 0) → u = 0) := by
  refine ⟨nativeRealManifoldOfComplex, nativeRiemannSurface_area_closed A hs hA,?_,?_⟩
  · intro p u
    linarith [hs p u u]
  · intro p u hu
    exact complexAreaPairing_nondegenerate (A p) (hs p)
      (mt (nativeRiemannSurface_area_coefficient_zero_iff A hs p).mp (h₀ p)) u hu

theorem nativeRiemannSurface_area_preserves_J (A : NativePairing ℂ M)
    (hs : NativeSurfaceSkew A) (p : M) (u v : TangentSpace IR p) :
    A p (tangentJ p u) (tangentJ p v) = A p u v := by
  let x : ℂ := u
  let y : ℂ := v
  let B : RealPairing ℂ := A p
  have hB : ∀ u v, B u v = -B v u := hs p
  change B (Complex.I * x) (Complex.I * y) = B x y
  rw [complexAreaPairing_coordinate B hB (Complex.I * x) (Complex.I * y),
    complexAreaPairing_coordinate B hB x y,complexAreaDet_J_J]

theorem nativeRiemannSurface_area_positive_J (A : NativePairing ℂ M)
    (hs : NativeSurfaceSkew A) (h₀ : ∀ p, 0 < nativeSurfaceAreaCoefficient A p)
    (p : M) (u : TangentSpace IR p) (hu : u ≠ 0) : 0 < A p u (tangentJ p u) := by
  let x : ℂ := u
  let B : RealPairing ℂ := A p
  have hB : ∀ u v, B u v = -B v u := hs p
  change 0 < B x (Complex.I * x)
  rw [complexAreaPairing_coordinate B hB x (Complex.I * x),complexAreaDet_self_J]
  exact mul_pos (h₀ p) (complexAreaSumSquares_pos hu)

section GivenAnalyticAtlas
variable [IsManifold 𝓘(ℂ,ℂ) ω M]

/-- This is the supplied positive area form itself, on the original charts
and original complex structure, not an independently chosen tensor. -/
def nativeRiemannSurfaceAreaKahler (A : NativePairing ℂ M) (hs : NativeSurfaceSkew A)
    (hA : NativeChartSmooth A) (hpos : NativeSurfaceComplexPositive A) :
    NativeKahlerTensor ℂ M where
  complexAtlas := inferInstance
  omega := A
  smooth := hA
  closed := nativeRiemannSurface_area_closed A hs hA
  skew := hs
  J_invariant := nativeRiemannSurface_area_preserves_J A hs
  positive := nativeRiemannSurface_area_positive_J A hs
    ((nativeSurface_area_complex_positive_iff A hs).mp hpos)

theorem nativeRiemannSurfaceAreaKahler_omega (A : NativePairing ℂ M) (hs : NativeSurfaceSkew A)
    (hA : NativeChartSmooth A) (hpos : NativeSurfaceComplexPositive A) :
    (nativeRiemannSurfaceAreaKahler A hs hA hpos).omega = A := rfl

theorem nativeRiemannSurfaceAreaKahler_gram (A : NativePairing ℂ M) (hs : NativeSurfaceSkew A)
    (hA : NativeChartSmooth A) (hpos : NativeSurfaceComplexPositive A) (p : M) (u v : ℂ) :
    (nativeRiemannSurfaceAreaKahler A hs hA hpos).gram p u v =
      nativeSurfaceAreaCoefficient A p * (u.re * v.re + u.im * v.im) := by
  let B : RealPairing ℂ := A p
  have hB : ∀ u v, B u v = -B v u := hs p
  change B u (Complex.I * v) = B 1 Complex.I * (u.re * v.re + u.im * v.im)
  rw [complexAreaPairing_coordinate B hB u (Complex.I * v)]
  simp only [complexAreaDet,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

theorem nativeRiemannSurfaceAreaKahler_hermitian (A : NativePairing ℂ M) (hs : NativeSurfaceSkew A)
    (hA : NativeChartSmooth A) (hpos : NativeSurfaceComplexPositive A) (p : M) (u v : ℂ) :
    (nativeRiemannSurfaceAreaKahler A hs hA hpos).hermitian p u v =
      (nativeSurfaceAreaCoefficient A p : ℂ) * (conj u * v) := by
  apply Complex.ext
  · change (nativeRiemannSurfaceAreaKahler A hs hA hpos).gram p u v = _
    rw [nativeRiemannSurfaceAreaKahler_gram]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
    ring
  · let B : RealPairing ℂ := A p
    have hB : ∀ u v, B u v = -B v u := hs p
    change B u v = ((B 1 Complex.I : ℂ) * (conj u * v)).im
    rw [complexAreaPairing_coordinate B hB u v]
    simp only [complexAreaDet,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im]
    ring

end GivenAnalyticAtlas

#print axioms nativeRiemannSurface_area_coefficient_zero_iff
#print axioms nativeRiemannSurface_area_closed
#print axioms nativeRiemannSurface_area_symplectic
#print axioms nativeRiemannSurface_area_preserves_J
#print axioms nativeRiemannSurface_area_positive_J
#print axioms nativeRiemannSurfaceAreaKahler
#print axioms nativeRiemannSurfaceAreaKahler_omega
#print axioms nativeRiemannSurfaceAreaKahler_gram
#print axioms nativeRiemannSurfaceAreaKahler_hermitian

end CannasHarness.Ch17RiemannSurface
