import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! Actual derivative injectivity for a native diffeomorphism,
proved by differentiating its genuine left inverse. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeMoser

theorem nativeActualDiffeomorph_derivative_injective
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N]
    (d : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,F)⟯ N) (p : M) :
    Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) d p) := by
  let L : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) d p
  let R : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) d.symm (d p)
  have h := mfderiv_comp p ((d.symm.contMDiff (d p)).mdifferentiableAt (by simp))
    ((d.contMDiff p).mdifferentiableAt (by simp))
  have he : (d.symm : N → M) ∘ (d : M → N) = id := funext d.symm_apply_apply
  rw [he,mfderiv_id] at h
  have hL : Function.LeftInverse R L := fun u ↦ (DFunLike.congr_fun h u).symm
  exact hL.injective

end CannasHarness.Smooth.Ch30NativeMoser

#print axioms CannasHarness.Smooth.Ch30NativeMoser.nativeActualDiffeomorph_derivative_injective
