import CannasHarness.CodexAIGCChapter27MomentHessianParity
import CannasHarness.CodexAIGCChapter27NativeInertiaFromSpectral
import CannasHarness.CodexAIGCChapter27NormalInertiaCongruence

set_option autoImplicit false
noncomputable section
open ChartedSpace QuadraticForm
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27RangedInertiaParity

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27MomentHessianParity
open CannasHarness.Chapter27NativeInertiaFromSpectral
open CannasHarness.Chapter27NormalInertiaCongruence

/-- Forget only the norms, retaining the actual values of the bilinear form. -/
def rangeBilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : Submodule ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    N →ₗ[ℝ] Module.Dual ℝ N :=
  LinearMap.mk₂ ℝ (fun (u v : N) ↦ B (u : E) (v : E))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem actual_range_inertia_even (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (Z : TorusVector n) (p : M)
      (_hp : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q Z) p : E →L[ℝ] ℝ) = 0),
      let x := chartAt E p p
      let N := (fderiv ℝ (fundamentalInChart ψ Z p) x).toLinearMap.range
      let B := fderiv ℝ (fderiv ℝ (componentInChart μ Z p)) x
      let Q := LinearMap.BilinMap.toQuadraticMap (rangeBilinear N B)
      Even (sigPos Q) ∧ Even (sigNeg Q) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ Z p hp x N B Q
  obtain ⟨A,T,hAs,hAp,_,_,hPair,hSelf,hNeg,hPos⟩ :=
    actualMomentHessian_even_signed_spectral_dimensions n ψ w μ hm hψ Z p hp
  obtain ⟨hePos,heNeg⟩ := intrinsic_inertia_eq_spectral (rangeBilinear N A)
    (rangeBilinear N B) T (fun u v ↦ hAs u v)
    (fun u hu ↦ hAp u (fun h ↦ hu (Subtype.ext h))) hPair hSelf
  exact ⟨hePos.symm ▸ hPos, heNeg.symm ▸ hNeg⟩

/-- A positive scale of an actual congruent form has the same two even
signatures. In particular this applies to the factor 1/2 of the Morse height. -/
theorem even_inertia_of_scaled_coordinates {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (C B : QuadraticForm ℝ V) (a : V ≃ₗ[ℝ] V) (s : ℝ) (hs : 0 < s)
    (h : ∀ x, C x = B (a x)) (hB : Even (sigPos B) ∧ Even (sigNeg B)) :
    Even (sigPos (s • C)) ∧ Even (sigNeg (s • C)) := by
  have e : QuadraticMap.Equivalent C B :=
    ⟨{ toLinearEquiv := a, map_app' := fun x ↦ (h x).symm }⟩
  have e' := (equivalent_pos_smul C hs).trans e
  exact ⟨e'.sigPos_eq.symm ▸ hB.1, e'.sigNeg_eq.symm ▸ hB.2⟩

end CannasHarness.Smooth.Ch27RangedInertiaParity
