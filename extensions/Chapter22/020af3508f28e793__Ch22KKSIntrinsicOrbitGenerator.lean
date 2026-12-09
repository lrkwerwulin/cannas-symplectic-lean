import CannasHarness.Ch22NativeGroupOrbitDerivative

/-! Cannas HW17(4),(5), printed 139/PDF147:b003. Intrinsic tangent
generators of the actual smooth orbit evaluation from its right
translates. They are independent of the chosen orbit lift, surjective
on each true tangent space, and have the original Ad-frame readout. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch22KKSIntrinsicOrbitGenerator
open Ch22NativeGroupOrbitDerivative Ch23NativeOrbitRank

variable {D R G O : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup R] [NormedSpace ℝ R]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace O] [ChartedSpace R O]

/-- Actual right multiplication on the actual real smooth group. -/
def groupRight (g : G) : G ≃ₘ⟮𝓘(ℝ,D),𝓘(ℝ,D)⟯ G where
  toEquiv := Equiv.mulRight g
  contMDiff_toFun := contMDiff_id.mul contMDiff_const
  contMDiff_invFun := contMDiff_id.mul contMDiff_const

/-- Intrinsic generator in the native model at π(g), the derivative
of the orbit curve as the left group factor varies from the unit. -/
def rightGenerator (π : G → O) (g : G) : D →L[ℝ] TangentSpace 𝓘(ℝ,R) (π g) :=
  mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) (fun h => π (h*g)) (1 : G)

theorem rightGenerator_surjective (π : G → O) (hπ : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ π)
    (g : G) (hS : Surjective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) π g)) :
    Surjective (rightGenerator (D := D) (R := R) π g) := by
  let e := groupRight (D := D) g
  let J : D ≃L[ℝ] D := e.mfderivToContinuousLinearEquiv (by simp) (1:G)
  have hc : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) (π ∘ (e : G → G)) (1:G) =
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) π (e 1)).comp (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (e : G → G) (1:G)) :=
    mfderiv_comp _ (hπ.mdifferentiableAt (x := e 1) (by simp)) (e.contMDiff_toFun.mdifferentiableAt (by simp))
  rw [show e (1:G) = g from one_mul g] at hc
  intro a
  obtain ⟨b,hb⟩ := hS a
  refine ⟨J.symm b,?_⟩
  have h := congrArg (fun C : D →L[ℝ] R => C (J.symm b)) hc
  change rightGenerator (D := D) (R := R) π g (J.symm b) =
    mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) π g (J (J.symm b)) at h
  rw [J.apply_symm_apply] at h
  exact h.trans hb

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- As a native operator on the original orbit tangent, the generator
does not depend on which group representative of the orbit point is
used. The proof compares the actual entire orbit maps first. -/
theorem rightGenerator_eq_of_same_orbit_lift {V : Type*} [MulAction G V]
    (π : G → O) (j : O → V) (hj : Injective j) (ξ : V)
    (hπ : ∀ k : G, j (π k) = k • ξ)
    (g k : G) (h : π g = π k) :
    (show D →L[ℝ] R from rightGenerator (D := D) (R := R) π g) =
    (show D →L[ℝ] R from rightGenerator (D := D) (R := R) π k) := by
  have he : (fun u : G => π (u*g)) = fun u => π (u*k) := by
    funext u
    apply hj
    rw [hπ,hπ,mul_smul,mul_smul,← hπ g,← hπ k,h]
  unfold rightGenerator
  rw [he]

/-- The native tangent of left multiplication and the exact adjoint
readout after right multiplication compose to the same derivative.
There is no assumed smooth action on the intrinsic orbit. -/
theorem derivative_left_frame_eq_rightGenerator_adjoint
    (π : G → O) (hπ : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ π) (g : G) (X : D) :
    mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) π g (leftTangentContinuous (D := D) g X) =
      rightGenerator (D := D) (R := R) π g (adjointContinuous (D := D) g X) := by
  let e := leftTranslation (D := D) g
  let a := conjugationDiffeomorph (D := D) g
  let r : G → O := fun h => π (h*g)
  have hr : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ r :=
    hπ.comp (contMDiff_id.mul contMDiff_const)
  have hfun : π ∘ (e : G → G) = r ∘ (a : G → G) := by
    funext h
    change π (g*h) = π ((g*h*g⁻¹)*g)
    rw [mul_assoc (g*h),inv_mul_cancel,mul_one]
  have hL : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) (π ∘ (e : G → G)) (1:G) =
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) π (e 1)).comp (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (e : G → G) (1:G)) :=
    mfderiv_comp _ (hπ.mdifferentiableAt (x := e 1) (by simp)) (e.contMDiff_toFun.mdifferentiableAt (by simp))
  have hR : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) (r ∘ (a : G → G)) (1:G) =
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) r (a 1)).comp (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (a : G → G) (1:G)) :=
    mfderiv_comp _ (hr.mdifferentiableAt (x := a 1) (by simp)) (a.contMDiff_toFun.mdifferentiableAt (by simp))
  rw [hfun] at hL
  have h := hL.symm.trans hR
  rw [show e 1 = g from mul_one g,show a 1 = (1:G) by change g*1*g⁻¹ = 1; simp] at h
  exact congrArg (fun C : D →L[ℝ] R => C X) h

end CannasHarness.Smooth.Ch22KKSIntrinsicOrbitGenerator
