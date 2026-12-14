import CannasHarness.Chapter22ActualSO3CotangentSymplectic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix
open scoped Matrix ContDiff Manifold Topology
namespace CannasHarness.RAW.Chapter22ActualSO3CotangentSymplectic

open CannasHarness.Chapter22ActualSO3CotangentLift
  CannasHarness.Chapter22ActualSO3CotangentExterior
  CannasHarness.Chapter22ActualSO3CotangentSymplectic

local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))

private def e0 : Position := EuclideanSpace.basisFun (Fin 3) ℝ 0

/-- A literal position/covector coordinate pair has the book's positive
value after every actual rotation's genuine tangent map. -/
theorem original_cotangent_rotation_preserves_positive_pair (g : SO3) (q : NativeCotangent) :
    let d := mfderiv IT IT (nativeCotangentRotation g) q
    nativeCanonicalTwo (nativeCotangentRotation g q)
      ![d ((e0,0) : W),d ((0,rieszCovector e0) : W)] = 1 := by
  dsimp only
  rw [nativeCanonicalTwo_rotation_pair,nativeCanonicalTwo_eval]
  change inner ℝ e0 e0 - 0 = 1
  rw [sub_zero]
  change inner ℝ e0 (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 1
  rw [EuclideanSpace.inner_basisFun_real]
  simp [e0,EuclideanSpace.basisFun_apply]

#print axioms original_cotangent_rotation_preserves_positive_pair
end CannasHarness.RAW.Chapter22ActualSO3CotangentSymplectic
