import CannasHarness.Chapter17ActualRiemannSurfaceRealAreaAlgebra

/-! The real orientations of actual complex one-dimensional charts,
and the exact area coefficient on the original atlas, using the genuine
forward and inverse manifold derivatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 512

noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace CannasHarness.Ch17RiemannSurface
open Ch17ActualKahlerProduct

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
local notation "IR" => 𝓘(ℝ,ℂ)

def nativeSurfaceAreaCoefficient (A : NativePairing ℂ M) (p : M) : ℝ :=
  A p (1 : ℂ) Complex.I

def NativeSurfaceSkew (A : NativePairing ℂ M) : Prop :=
  ∀ p u v, A p u v = -A p v u

/-- The positive orientation is tested in the actual complex charts. -/
def NativeSurfaceComplexPositive (A : NativePairing ℂ M) : Prop :=
  ∀ a z, z ∈ (chartAt ℂ a).target → 0 < nativeChartPairing A a z 1 Complex.I

section Analytic

variable [IsManifold 𝓘(ℂ,ℂ) ω M]

theorem nativeSurface_forwardChart_complex_scalar (a p : M)
    (hp : p ∈ (chartAt ℂ a).source) :
    let D : ℂ →L[ℝ] ℂ := mfderiv IR IR (chartAt ℂ a) p
    D 1 ≠ 0 ∧ ∀ u : ℂ, D u = u * D 1 := by
  letI : IsManifold IR ∞ M := nativeRealManifoldOfComplex
  let C := chartAt ℂ a
  let D : ℂ →L[ℝ] ℂ := mfderiv IR IR C p
  let d : ℂ →L[ℂ] ℂ := fderiv ℂ ((chartAt ℂ p).symm.trans C) ((chartAt ℂ p) p)
  have hD : D = d.restrictScalars ℝ := nativeRealChartDerivative_complex (ChartedSpace.chart_mem_atlas a) hp
  have hi : Injective D := (mdifferentiable_chart (I:=IR) a).mfderiv_injective hp
  change D 1 ≠ 0 ∧ ∀ u : ℂ, D u = u * D 1
  constructor
  · intro hz
    exact one_ne_zero (hi (by simpa only [map_zero] using hz))
  · intro u
    rw [hD]
    change d u = u * d 1
    have h := d.map_smul u (1 : ℂ)
    change d (u * 1) = u * d 1 at h
    simpa only [mul_one] using h

theorem nativeSurface_inverseChart_complex_scalar (a : M) (z : ℂ)
    (hz : z ∈ (chartAt ℂ a).target) :
    let D : ℂ →L[ℝ] ℂ := mfderiv IR IR (chartAt ℂ a).symm z
    D 1 ≠ 0 ∧ ∀ u : ℂ, D u = u * D 1 := by
  letI : IsManifold IR ∞ M := nativeRealManifoldOfComplex
  let C := chartAt ℂ a
  let p := C.symm z
  let D : ℂ →L[ℝ] ℂ := mfderiv IR IR C.symm z
  let R : ℂ →L[ℝ] ℂ := mfderiv IR IR C p
  have hp : p ∈ C.source := C.map_target hz
  have hM := mdifferentiable_chart (I:=IR) a
  have h₀ : R.comp D = ContinuousLinearMap.id ℝ ℂ := hM.comp_symm_deriv hz
  have hInv (w : ℂ) : R (D w) = w :=
    congrArg (fun F : ℂ →L[ℝ] ℂ => F w) h₀
  have hRi : Injective R := hM.mfderiv_injective hp
  have hR : ∀ u : ℂ, R u = u * R 1 := (nativeSurface_forwardChart_complex_scalar a p hp).2
  change D 1 ≠ 0 ∧ ∀ u : ℂ, D u = u * D 1
  constructor
  · intro hD
    have h := hInv 1
    rw [hD,R.map_zero] at h
    exact zero_ne_one h
  · intro u
    apply hRi
    rw [hInv,hR (u * D 1),mul_assoc,← hR (D 1),hInv,mul_one]

theorem nativeSurface_chartTransition_positive (a b : M) (z : ℂ)
    (hz : z ∈ (chartAt ℂ a).target)
    (hb : (chartAt ℂ a).symm z ∈ (chartAt ℂ b).source) :
    let D := fderiv ℝ ((chartAt ℂ a).symm.trans (chartAt ℂ b)) z
    0 < complexAreaDet (D 1) (D Complex.I) := by
  letI : IsManifold IR ∞ M := nativeRealManifoldOfComplex
  let C := chartAt ℂ a
  let B := chartAt ℂ b
  let p := C.symm z
  let E : ℂ →L[ℝ] ℂ := mfderiv IR IR B p
  let F : ℂ →L[ℝ] ℂ := mfderiv IR IR C.symm z
  have hC : MDifferentiableAt IR IR C.symm z :=
    (mdifferentiable_chart (I:=IR) a).mdifferentiableAt_symm hz
  have hB : MDifferentiableAt IR IR B p :=
    (mdifferentiable_chart (I:=IR) b).mdifferentiableAt hb
  have h₀ : (mfderiv IR IR (B ∘ C.symm) z : ℂ →L[ℝ] ℂ) = E.comp F := mfderiv_comp z hB hC
  rw [mfderiv_eq_fderiv] at h₀
  change 0 < complexAreaDet (fderiv ℝ (B ∘ C.symm) z 1) (fderiv ℝ (B ∘ C.symm) z Complex.I)
  rw [h₀]
  obtain ⟨hE, hE'⟩ : E 1 ≠ 0 ∧ ∀ v : ℂ, E v = v * E 1 :=
    nativeSurface_forwardChart_complex_scalar b p hb
  obtain ⟨hF, hF'⟩ : F 1 ≠ 0 ∧ ∀ v : ℂ, F v = v * F 1 :=
    nativeSurface_inverseChart_complex_scalar a z hz
  change 0 < complexAreaDet (E (F 1)) (E (F Complex.I))
  rw [hE' (F 1),hE' (F Complex.I),hF' Complex.I,mul_assoc]
  have hpos := complexAreaSumSquares_pos (mul_ne_zero hF hE)
  have hdet := complexAreaDet_self_J (F 1 * E 1)
  rwa [← hdet] at hpos

theorem nativeSurface_area_in_actual_chart (A : NativePairing ℂ M) (hA : NativeSurfaceSkew A)
    (a : M) (z : ℂ) (hz : z ∈ (chartAt ℂ a).target) (u v : ℂ) :
    let D : ℂ →L[ℝ] ℂ := mfderiv IR IR (chartAt ℂ a).symm z
    nativeChartPairing A a z u v = nativeSurfaceAreaCoefficient A ((chartAt ℂ a).symm z) *
      (((D 1).re ^ 2 + (D 1).im ^ 2) * complexAreaDet u v) := by
  let C := chartAt ℂ a
  let p := C.symm z
  let D : ℂ →L[ℝ] ℂ := mfderiv IR IR C.symm z
  have hd : ∀ w : ℂ, D w = w * D 1 := (nativeSurface_inverseChart_complex_scalar a z hz).2
  let L : RealPairing ℂ := A p
  have hL : ∀ u v, L u v = -L v u := hA p
  change L (D u) (D v) = L 1 Complex.I *
    (((D 1).re ^ 2 + (D 1).im ^ 2) * complexAreaDet u v)
  rw [complexAreaPairing_coordinate L hL,hd u,hd v,complexAreaDet_mul]

theorem nativeSurface_area_complex_positive_iff (A : NativePairing ℂ M) (hA : NativeSurfaceSkew A) :
    NativeSurfaceComplexPositive A ↔ ∀ p, 0 < nativeSurfaceAreaCoefficient A p := by
  constructor
  · intro h p
    let C := chartAt ℂ p
    let z := C p
    have hs : p ∈ C.source := mem_chart_source ℂ p
    have hz : z ∈ C.target := C.map_source hs
    have h₀ := h p z hz
    have ht : C.symm z = p := C.left_inv hs
    let D : ℂ →L[ℝ] ℂ := mfderiv IR IR C.symm z
    have heq : nativeChartPairing A p z 1 Complex.I =
        nativeSurfaceAreaCoefficient A (C.symm z) *
          (((D 1).re ^ 2 + (D 1).im ^ 2) * complexAreaDet 1 Complex.I) :=
      nativeSurface_area_in_actual_chart A hA p z hz 1 Complex.I
    rw [heq,ht,complexAreaDet_one_I,mul_one] at h₀
    exact pos_of_mul_pos_left h₀
      (complexAreaSumSquares_pos (nativeSurface_inverseChart_complex_scalar p z hz).1).le
  · intro h a z hz
    rw [nativeSurface_area_in_actual_chart A hA a z hz,complexAreaDet_one_I,mul_one]
    exact mul_pos (h _) (complexAreaSumSquares_pos (nativeSurface_inverseChart_complex_scalar a z hz).1)

end Analytic

#print axioms nativeSurface_forwardChart_complex_scalar
#print axioms nativeSurface_inverseChart_complex_scalar
#print axioms nativeSurface_chartTransition_positive
#print axioms nativeSurface_area_in_actual_chart
#print axioms nativeSurface_area_complex_positive_iff

end CannasHarness.Ch17RiemannSurface
