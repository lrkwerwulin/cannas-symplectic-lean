import CannasHarness.Chapter26ActualHW20NativeCPReduction

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 6200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Module
open scoped Manifold ContDiff InnerProductSpace

namespace CannasHW20OriginalReductionRAW
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch26HW20Hopf
open CannasHarness.Smooth.Ch26HW20NativeCP
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

local instance rawSphereReal (m : ℕ) : InnerProductSpace ℝ (RoundC m) :=
  InnerProductSpace.rclikeToReal ℂ (RoundC m)
local instance rawSphereDimension (m : ℕ) : Fact (finrank ℝ (RoundC m) = (2*m+1)+1) := ⟨by
  rw [finrank_real_of_complex,finrank_euclideanSpace,Fintype.card_fin]
  omega⟩

/-- Literal original zero level, circle quotient, native symplectic
identification, and original flat sphere restriction. -/
theorem rawOriginalHW20_2_nativeReduction (n : ℕ) :
    let F := HW20CPModel n
    let P := HW20NativeCP n
    let Q := MulAction.orbitRel.Quotient Circle {z : RoundC n // bookRoundMoment n z = 0}
    let I := 𝓘(ℝ,F)
    (∀ p : HW20MomentZero n, Function.Surjective (fderiv ℝ (bookRoundMoment n) p.val)) ∧
    (∀ (g : Circle) (p : HW20MomentZero n), g • p = p → g = 1) ∧
    ∃ d : Q ≃ₘ⟮I,I⟯ P,
      ∃ wRed : SymplecticForm F Q, ∃ wFS : SymplecticForm F P,
        IsSymplectomorphism wRed wFS d ∧
        (∀ p : HW20MomentZero n,
          d (Quotient.mk (MulAction.orbitRel Circle (HW20MomentZero n)) p) = hw20CPProjection n p.val) ∧
        (∀ p : BookRoundSphere n, Function.Surjective
          (mfderiv (𝓡 (2*n+1)) I (hw20SphereToReduction n) p)) ∧
        (∀ (p : BookRoundSphere n) (u v : TangentSpace (𝓡 (2*n+1)) p),
          Form.eval₂ (Form.pullback (hw20SphereToReduction n) wRed.form) p u v =
            bookStandardOmegaEval (bookSphereInclD n p u) (bookSphereInclD n p v)) :=
  ⟨hw20MomentZero_regular n,hw20MomentZero_circle_free n,hw20ActualReductionDiffeo n,
    hw20ActualReducedSymplectic n,hw20OriginalFubiniStudy n,hw20ActualReduction_isSymplectomorphism n,
    hw20ActualReductionDiffeo_mk n,hw20SphereToReduction_submersive n,hw20ActualReducedSymplectic_pullback n⟩

/-- The exact original homogeneous log, anti-holomorphic derivative,
and i/2 curvature in the same projective form as the quotient proof. -/
theorem rawOriginalHW20_2_homogeneousLog (n : ℕ) (z : RoundC n) (hz : z ≠ 0) :
    (∀ v : RoundC n, homogeneousBar z ![v] =
      (fderiv ℝ homogeneousLog z v +
        Complex.I * fderiv ℝ homogeneousLog z (Complex.I • v))/2) ∧
    Form.pullback (hw20CPProjection n) (hw20OriginalFubiniStudy n).form z =
      Complex.reCLM.compContinuousAlternatingMap ((Complex.I/2) • extDeriv homogeneousBar z) :=
  ⟨fun v => homogeneousBar_is_delBar z v hz,hw20NativeCPFS_homogeneous_pullback z hz⟩

#print axioms rawOriginalHW20_2_nativeReduction
#print axioms rawOriginalHW20_2_homogeneousLog
end CannasHW20OriginalReductionRAW
