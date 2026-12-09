import CannasHarness.CodexAIGCChapter21SphereSmoothRotation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Cannas da Silva §21.4, PDF 137:b009: the infinitesimal axial rotation
on the actual sphere, before identifying a symplectic area form. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch21SphereRotation
open Ch18Pendulum

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨by simp⟩

/-- The actual real-parameter orbit of the smooth circle action. -/
theorem orbit_contMDiff (x : Sphere) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (rotationOrbit x) := by
  have h := rotate_contMDiff.comp
    ((contMDiff_circleExp (m := ∞)).prodMk (contMDiff_const (c := x)))
  simpa only [Function.comp_def, rotate_exp] using h

/-- The intrinsic tangent vector obtained by differentiating the orbit at zero. -/
def axialGenerator (x : Sphere) : TangentSpace (𝓡 2) x :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (rotationOrbit x) 0 (1 : ℝ)

private theorem orbit_ambient_hasDerivAt (x : Sphere) :
    HasDerivAt (fun t : ℝ ↦ (rotationOrbit x t).val)
      (WithLp.toLp 2 ![-x.val 1, x.val 0, 0] : Ambient) 0 := by
  have hc := Real.hasDerivAt_cos 0
  have hs := Real.hasDerivAt_sin 0
  have hp : HasDerivAt
      (fun t : ℝ ↦ ![Real.cos t * x.val 0 - Real.sin t * x.val 1,
        Real.sin t * x.val 0 + Real.cos t * x.val 1, x.val 2])
      ![-x.val 1, x.val 0, 0] 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [Pi.sub_def] using (hc.mul_const (x.val 0)).sub (hs.mul_const (x.val 1))
    · simpa [Pi.add_def] using (hs.mul_const (x.val 0)).add (hc.mul_const (x.val 1))
    · exact hasDerivAt_const 0 (x.val 2)
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt 0 hp

/-- The differential of the actual sphere inclusion sends the intrinsic
generator to the ambient vector (-y,x,0). This holds also at both poles. -/
theorem inclusion_mfderiv_axialGenerator (x : Sphere) :
    mfderiv (𝓡 2) 𝓘(ℝ, Ambient) (fun y : Sphere ↦ y.val) x (axialGenerator x) =
      WithLp.toLp 2 ![-x.val 1, x.val 0, 0] := by
  have hi : ContMDiff (𝓡 2) 𝓘(ℝ, Ambient) ∞ (fun y : Sphere ↦ y.val) :=
    contMDiff_coe_sphere
  have hcomp := mfderiv_comp (0 : ℝ)
    (hi.mdifferentiableAt (by simp))
    ((orbit_contMDiff x).mdifferentiableAt (by simp))
  have hv := congrArg (fun L : ℝ →L[ℝ] Ambient ↦ L 1) hcomp
  rw [mfderiv_eq_fderiv] at hv
  change (fderiv ℝ (fun t ↦ (rotationOrbit x t).val) 0) 1 = _ at hv
  rw [(orbit_ambient_hasDerivAt x).hasFDerivAt.fderiv] at hv
  change (ContinuousLinearMap.toSpanSingleton ℝ _ : ℝ →L[ℝ] Ambient) 1 =
    (mfderiv (𝓡 2) 𝓘(ℝ, Ambient) (fun y : Sphere ↦ y.val) (rotationOrbit x 0) :
      Ch18Pendulum.Model →L[ℝ] Ambient) (axialGenerator x) at hv
  have he := congrArg (fun p : Sphere ↦
    mfderiv (𝓡 2) 𝓘(ℝ, Ambient) (fun y : Sphere ↦ y.val) p (axialGenerator x))
    (rotationOrbit_zero x)
  exact he.symm.trans (hv.symm.trans (one_smul ℝ (WithLp.toLp 2 ![-x.val 1, x.val 0, 0] : Ambient)))

#print axioms orbit_contMDiff
#print axioms axialGenerator
#print axioms inclusion_mfderiv_axialGenerator
end CannasHarness.Smooth.Ch21SphereRotation
