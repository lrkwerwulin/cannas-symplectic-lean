import CannasHarness.CodexAIGCChapter30SymplecticReferenceDensity
import CannasHarness.CodexAIGCChapter30NativeLiouvillePositiveDeterminant

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open ContinuousLinearMap Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch03Product

open Ch17HodgeCovector Ch17IntegratedAdjoint Ch30LocalDHDensity Ch30NativeMoser

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual checked top shuffle on a nondegenerate two-tensor is
nonzero, using the earlier exact signed top-coefficient theorem. -/
theorem fiberWedgePower_top_ne_zero {m : ℕ}
    (c : Basis (Fin (2*m)) ℝ E) (A : AlternatingFiber E 2)
    (hA : ∀ u : E, (∀ v : E, A ![u,v] = 0) → u = 0) :
    fiberWedgePower c A m ≠ 0 := by
  have hp := Real.sqrt_pos.mpr (nativeDensitySkew_det_pos c A hA)
  rw [nativeDensity_matches_nondegenerate c A hA] at hp
  intro hz
  rw [nativeSignedTopCoefficient,hz] at hp
  simp at hp


end CannasHarness.Smooth.Ch03Product
