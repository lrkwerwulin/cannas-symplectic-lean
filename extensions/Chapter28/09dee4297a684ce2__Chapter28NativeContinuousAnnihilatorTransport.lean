import CannasHarness.Chapter28ActualProductCouplingPotential
import CannasHarness.Chapter28RawCanonicalOrbitFiber

/-! Actual continuous-dual native annihilator compared with the exact
algebraic annihilator, and the canonical transverse momentum coordinate.
No arbitrary equal-dimension coordinate equivalence is chosen. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeContinuousAnnihilatorTransport
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28RawCanonicalOrbitFiber
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable (ψ : SmoothAction D G E M) (p : M)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)

/-- Literal algebraic annihilator to continuous dual annihilator:
finite-dimensional continuity is derived, evaluation unchanged. -/
def nativeAnnihilatorAlgebraicContinuous : (K).dualAnnihilator ≃ₗ[ℝ] AnnK where
  toFun ell := ⟨ell.val.toContinuousLinearMap,by
    intro b
    exact ((Submodule.mem_dualAnnihilator ell.val).mp ell.property) b.val b.property⟩
  invFun ell := ⟨ell.val.toLinearMap,by
    apply (Submodule.mem_dualAnnihilator ell.val.toLinearMap).mpr
    intro b hb
    exact ell.property ⟨b,hb⟩⟩
  left_inv ell := by apply Subtype.ext; rfl
  right_inv ell := by apply Subtype.ext; rfl
  map_add' a b := by apply Subtype.ext; rfl
  map_smul' r a := by apply Subtype.ext; rfl

omit [FiniteDimensional ℝ E] in
/-- Its evaluation is the original covector, not a sign/scale change. -/
theorem nativeAnnihilatorAlgebraicContinuous_apply (ell : (K).dualAnnihilator) (a : D) :
    (nativeAnnihilatorAlgebraicContinuous ψ p ell).val a = ell.val a := rfl

variable {ψ p}
  {B : LinearMap.BilinForm ℝ E} (S : ActualCanonicalOrbitFiber ψ p B) (hn : B.Nondegenerate)

/-- Actual positive transverse momentum is a native continuous linear
isomorphism onto literal ann(K), not a dimensional identification. -/
def canonicalContinuousMomentum : S.T ≃L[ℝ] AnnK := by
  let e : S.T ≃ₗ[ℝ] AnnK := (momentumCoordinates S hn).trans (nativeAnnihilatorAlgebraicContinuous ψ p)
  have h := LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := S.T) (F := AnnK) e
  exact h

/-- Exact original native symplectic momentum pairing and its sign. -/
theorem canonicalContinuousMomentum_apply (t : S.T) (a : D) :
    (canonicalContinuousMomentum S hn t).val a =
      B (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1 a) t.val := rfl

/-- Inverse transport is actual original transverse momentum inversion. -/
theorem canonicalContinuousMomentum_inverse_pairing (ell : AnnK) (a : D) :
    B (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1 a)
      ((canonicalContinuousMomentum S hn).symm ell).val = ell.val a := by
  have h := canonicalContinuousMomentum_apply S hn ((canonicalContinuousMomentum S hn).symm ell) a
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

end CannasHarness.Chapter28NativeContinuousAnnihilatorTransport
