import CannasHarness.CodexAIGCChapter27HamiltonianLocalHeight
import CannasHarness.CodexAIGCChapter27ZeroFieldPairingDerivative

set_option autoImplicit false
open ChartedSpace Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27ContractionLocalHeight

open Ch27HamiltonianLocalHeight Ch27ZeroFieldPairingDerivative Ch27CriticalHeight

variable {E F V M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 3 M]

/-- Preferred-chart moment contraction supplies the signed Hessian
required by the critical height model. The pairing observes the
chosen moment sign, so the algebraic step can use sign (+1). -/
theorem localHeightModelAt_of_critical_chart_contraction
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 h) (p : M)
    (κ : OpenPartialHomeomorph M (F × V)) (hp : p ∈ κ.source) {u : F}
    (hu : κ p = (u, 0))
    (hκ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × V) 3 κ κ.source)
    (hκs : ContMDiffOn 𝓘(ℝ,F × V) 𝓘(ℝ,E) 3 κ.symm κ.target)
    (hcrit : ∀ q ∈ κ.source, (κ q).2 = 0 → mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h q = 0)
    (A : E →L[ℝ] E) (omega : E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    (homega : ∀ x y, omega x y = -omega y x) (hnd : ∀ x, (∀ y, omega x y = 0) → x = 0)
    (hs : ∀ x y, omega (A x) y + omega x (A y) = 0)
    (hdim : Module.finrank ℝ A.ker = Module.finrank ℝ F)
    {v : E → E} {Ω : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Q : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (hv : HasFDerivAt v A ((chartAt E p) p))
    (hΩ : HasFDerivAt Ω Q ((chartAt E p) p))
    (hzero : v ((chartAt E p) p) = 0)
    (hvalue : Ω ((chartAt E p) p) = omega)
    (hm : let e := chartAt E p
          fderiv ℝ (h ∘ e.symm) =ᶠ[𝓝 (e p)] fun x ↦ Ω x (v x)) :
    LocalHeightModelAt h p := by
  let Ωlin : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp omega.toLinearMap
  apply localHeightModelAt_of_hamiltonian_critical_chart hh p κ hp hu hκ hκs hcrit
    A.toLinearMap Ωlin hA homega hnd hs hdim 1 (Or.inl rfl)
  dsimp only
  intro x y
  rw [hessian_eq_pairing_linearized_field hv hΩ hzero hm, hvalue, one_mul]
  rfl

end CannasHarness.Smooth.Ch27ContractionLocalHeight
