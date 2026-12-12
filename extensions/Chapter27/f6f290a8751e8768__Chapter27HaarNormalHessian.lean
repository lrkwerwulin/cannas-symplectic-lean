import CannasHarness.Chapter27ActualHaarNormalComplement
import Mathlib.LinearAlgebra.Dual.Lemmas
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
namespace CannasHarness.Smooth.Ch27HaarNormal
open Ch27MorseFixed Ch27HaarFixedTangent
variable {G : Type} {E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Actual restriction of the original native Hessian to the actual Haar
kernel, not a separately chosen nondegenerate normal form. -/
def actualNormalHessian (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    actualHaarNormal R hR →L[ℝ] actualHaarNormal R hR →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (actualHaarNormal R hR) E ℝ).flip
    (actualHaarNormal R hR).subtypeL).comp (B.comp (actualHaarNormal R hR).subtypeL)

omit [CompleteSpace E] in
theorem actualNormalHessian_apply (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : actualHaarNormal R hR) :
    actualNormalHessian R hR B u v = B (u : E) (v : E) := rfl

/-- Genuine normal nondegeneracy from the actual original Hessian kernel
and symmetry. No normal nondegeneracy or complementary summand is input. -/
theorem actualNormalHessian_nondegenerate (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v, B u v = B v u)
    (hker : ∀ u : E, B u = 0 ↔ u ∈ fixedVectorSubspace R)
    (u : actualHaarNormal R hR)
    (hu : ∀ v : actualHaarNormal R hR, actualNormalHessian R hR B u v = 0) : u = 0 := by
  have hz (v : E) : B (u : E) v = 0 := by
    have hk : B (haarFixedProjectionCLM R hR v : E) = 0 :=
      (hker _).mpr (haarFixedProjectionCLM R hR v).2
    have hp : B (u : E) (haarFixedProjectionCLM R hR v : E) = 0 :=
      (hB _ _).trans (congrArg (fun b : E →L[ℝ] ℝ => b (u : E)) hk)
    have hn := hu (actualNormalPart R hR v)
    change B (u : E) (v - (haarFixedProjectionCLM R hR v : E)) = 0 at hn
    rw [map_sub,hp,sub_zero] at hn
    exact hn
  have hf : (u : E) ∈ fixedVectorSubspace R := (hker _).mp (ContinuousLinearMap.ext hz)
  have hid := haarFixedProjectionCLM_fixed R hR ⟨u,hf⟩
  have hn : haarFixedProjectionCLM R hR (u : E) = 0 := u.2
  apply Subtype.ext
  have hh : (⟨(u : E),hf⟩ : fixedVectorSubspace R) = 0 := hid.symm.trans hn
  exact congrArg (fun v : fixedVectorSubspace R => (v : E)) hh

/-- Genuine continuous flat isomorphism for any finite-dimensional
nondegenerate continuous bilinear operator, using its ACTUAL values. -/
def actualBilinearFlatEquiv {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] (B : N →L[ℝ] N →L[ℝ] ℝ)
    (hND : ∀ u : N, (∀ v : N, B u v = 0) → u = 0) : N ≃L[ℝ] (N →L[ℝ] ℝ) := by
  have hi : Function.Injective B := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hND
    intro z
    have hh := congrArg (fun b : N →L[ℝ] ℝ => b z) (map_sub B u v)
    rw [huv,sub_self] at hh
    exact hh
  have hd : Module.finrank ℝ N = Module.finrank ℝ (N →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := N)).symm.trans
      (LinearMap.toContinuousLinearMap : Module.Dual ℝ N ≃ₗ[ℝ] (N →L[ℝ] ℝ)).finrank_eq
  exact (B.toLinearMap.linearEquivOfInjective hi hd).toContinuousLinearEquiv

theorem actualBilinearFlatEquiv_apply {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] (B : N →L[ℝ] N →L[ℝ] ℝ)
    (hND : ∀ u : N, (∀ v : N, B u v = 0) → u = 0) (u v : N) :
    actualBilinearFlatEquiv B hND u v = B u v := rfl

#print axioms actualNormalHessian
#print axioms actualNormalHessian_apply
#print axioms actualNormalHessian_nondegenerate
#print axioms actualBilinearFlatEquiv
#print axioms actualBilinearFlatEquiv_apply
end CannasHarness.Smooth.Ch27HaarNormal
