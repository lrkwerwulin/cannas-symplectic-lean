import CannasHarness.Chapter22ActualRealDilationOrbitGeometry

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace CannasHarness.RAW.Chapter22ActualRealDilationOrbitGeometry

open CannasHarness.Chapter22ActualRealDilationOrbitGeometry
local notation "J" => 𝓘(ℝ,ℝ)

theorem raw_original_dilation_signed_orbit_diffeomorphism (x : ℝ) (hx : x ≠ 0) :
    ∃ e : ℝ ≃ₘ⟮J,J⟯ signedDilationOrbit x,
      (∀ t : ℝ, (e t).val = Real.exp t*x ∧
        HasDerivAt (fun t : ℝ => Real.exp t*x) (Real.exp t*x) t) ∧
      (∀ y : signedDilationOrbit x, e.symm y = Real.log (y.val/x) ∧
        HasDerivAt (fun r : ℝ => Real.log (r/x)) (1/y.val) y.val ∧
        ∀ t : ℝ, e.symm (dilationOnOrbit x t y) = t + e.symm y) := by
  refine ⟨realDilationOrbitDiffeomorph x hx,?_,?_⟩
  · intro t
    exact ⟨realDilationOrbitDiffeomorph_apply x hx t,realDilate_time_hasDerivAt x t⟩
  · intro y
    exact ⟨realDilationOrbitDiffeomorph_symm_apply x hx y,orbitLogClock_hasDerivAt x hx y,
      fun t => orbitLogClock_equivariant x t y⟩

theorem raw_original_joint_evaluation_differential (p : ℝ × ℝ) :
    ∃ L : (ℝ × ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun z : ℝ × ℝ => Real.exp z.1*z.2) L p ∧
      ∀ v : ℝ × ℝ, L v = Real.exp p.1*(v.1*p.2+v.2) :=
  ⟨realDilationDifferential p,realDilate_joint_hasFDerivAt p,realDilationDifferential_eval p⟩

#print axioms raw_original_dilation_signed_orbit_diffeomorphism
#print axioms raw_original_joint_evaluation_differential

end CannasHarness.RAW.Chapter22ActualRealDilationOrbitGeometry
