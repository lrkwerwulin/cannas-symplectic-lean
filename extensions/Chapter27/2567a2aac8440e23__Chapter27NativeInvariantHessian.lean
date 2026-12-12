import CannasHarness.Chapter27OriginalMomentHessianKernel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27InvariantHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual native Hessian invariance follows by TWICE differentiating a
true local invariance under a genuine continuous linear automorphism.
A Hessian-preservation identity is not an assumption. -/
theorem native_hessian_invariant_of_local_invariance (f : E → ℝ)
    {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (A : E ≃L[ℝ] E)
    (hAU : MapsTo A U U) (hInv : ∀ y ∈ U, f (A y) = f y)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hH : HasFDerivAt (fderiv ℝ f) H 0) :
    ∀ u v : E, H (A u) (A v) = H u v := by
  have hdf : (fun y => (fderiv ℝ f (A y)).comp A.toContinuousLinearMap) =ᶠ[𝓝 (0 : E)]
      fderiv ℝ f := by
    filter_upwards [hU.mem_nhds h0] with y hy
    have hFA : DifferentiableAt ℝ f (A y) :=
      ((hf (A y) (hAU hy)).contDiffAt (hU.mem_nhds (hAU hy))).differentiableAt (by simp)
    have hd := (hFA.hasFDerivAt.comp y A.toContinuousLinearMap.hasFDerivAt).fderiv
    have hEq : f ∘ A =ᶠ[𝓝 y] f := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hInv z hz
    exact hd.symm.trans hEq.fderiv_eq
  have hH0 : HasFDerivAt (fderiv ℝ f) H (A 0) := by simpa only [map_zero] using hH
  have hComp := hH0.comp (0 : E) A.toContinuousLinearMap.hasFDerivAt
  let C : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip A.toContinuousLinearMap
  have hP := C.hasFDerivAt.comp (0 : E) hComp
  have hSame : HasFDerivAt (fderiv ℝ f) (C.comp (H.comp A.toContinuousLinearMap)) 0 :=
    hP.congr_of_eventuallyEq hdf.symm
  have hOp : C.comp (H.comp A.toContinuousLinearMap) = H := hSame.unique hH
  intro u v
  exact congrArg (fun K : E →L[ℝ] E →L[ℝ] ℝ => K u v) hOp

/-- The actual native second derivative is symmetric from true C-infinity,
not a supplied self-adjoint/Hessian-symmetry witness. -/
theorem native_hessian_symmetric (f : E → ℝ) {U : Set E} (hU : IsOpen U)
    (h0 : (0 : E) ∈ U) (hf : ContDiffOn ℝ ∞ f U) (u v : E) :
    fderiv ℝ (fderiv ℝ f) 0 u v = fderiv ℝ (fderiv ℝ f) 0 v u :=
  ((hf 0 h0).contDiffAt (hU.mem_nhds h0)).isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top) u v

#print axioms native_hessian_symmetric
#print axioms native_hessian_invariant_of_local_invariance
end CannasHarness.Smooth.Ch27InvariantHessian
