import CannasHarness.Ch22NativeAdjointDifferential
import CannasHarness.Ch22KKSIntrinsicOrbitGenerator

/-! Cannas HW17(2),(4),(5), p.139/PDF147:b003. The literal real
infinitesimal coadjoint formula holds for the actual native manifold
derivative and its restriction to the true intrinsic orbit tangent.
Only the given smooth immersion/projection and their original
representative identity are used. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch22KKSIntrinsicOrbitPairing
open Ch22NativeCoadjointAction Ch22NativeAdjointBracket
  Ch22NativeAdjointDifferential Ch22KKSIntrinsicOrbitGenerator

variable {D G R O : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [TopologicalSpace O] [ChartedSpace R O]

omit [CompleteSpace D] in
/-- HW17(1) as the actual manifold derivative of the native operator
map at the identity, rather than only an auxiliary coordinate curve. -/
theorem adjoint_mfderiv_at_unit (X Y : D) :
    (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] D) (adjointCLM (D := D)) (1:G) X) Y =
      tangentBracket (G := G) X Y := by
  let γ := unitVelocityCurve (G := G) X
  let A : G → D →L[ℝ] D := adjointCLM (D := D)
  obtain ⟨dA,hdA,hBr⟩ := adjoint_operator_derivative_at_unit (G := G) X
  have hγ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 :=
    (unitVelocityCurve_smoothAt (G := G) X).mdifferentiableAt (by simp)
  have hc : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D →L[ℝ] D) (A ∘ γ) 0 =
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] D) A (γ 0)).comp (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0) :=
    mfderiv_comp (0:ℝ) ((adjointCLM_contMDiff (D := D)).mdifferentiableAt (x := γ 0) (by simp)) hγ
  rw [mfderiv_eq_fderiv,show γ 0 = (1:G) from unitVelocityCurve_zero X] at hc
  have he := congrArg (fun L : ℝ →L[ℝ] (D →L[ℝ] D) => L 1 Y) hc
  change deriv (fun t => adjointCLM (D := D) (γ t)) 0 Y =
    (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] D) A (1:G)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 (show ℝ from 1))) Y at he
  rw [hdA.deriv,show mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 (show ℝ from 1) = X from unitVelocityCurve_derivative (G := G) X] at he
  exact he.symm.trans (hBr Y)

/-- The printed infinitesimal coadjoint pairing is a statement about
the genuine map derivative, not merely about one auxiliary curve. -/
theorem coadjoint_mfderiv_at_unit (ξ : D →L[ℝ] ℝ) (X Y : D) :
    (show D →L[ℝ] ℝ from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ) (fun g : G => coadjoint g ξ) (1:G) X) Y =
      ξ (tangentBracket (G := G) Y X) := by
  let γ := unitVelocityCurve (G := G) X
  let p : G → (D →L[ℝ] ℝ) := fun g => coadjoint g ξ
  have hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ p :=
    coadjoint_contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hγ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 :=
    (unitVelocityCurve_smoothAt (G := G) X).mdifferentiableAt (by simp)
  have hc : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D →L[ℝ] ℝ) (p ∘ γ) 0 =
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ) p (γ 0)).comp (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0) :=
    mfderiv_comp (0:ℝ) (hp.mdifferentiableAt (x := γ 0) (by simp)) hγ
  rw [mfderiv_eq_fderiv,show γ 0 = (1:G) from unitVelocityCurve_zero X] at hc
  have he := congrArg (fun L : ℝ →L[ℝ] (D →L[ℝ] ℝ) => L 1 Y) hc
  change deriv (fun t => coadjoint (γ t) ξ) 0 Y =
    (show D →L[ℝ] ℝ from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ) p (1:G)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 (show ℝ from 1))) Y at he
  rw [show mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 (show ℝ from 1) = X from unitVelocityCurve_derivative (G := G) X] at he
  exact he.symm.trans (coadjoint_unit_curve_derivative ξ X Y)

/-- Literal KKS infinitesimal readout for the actual embedding's
differential on the intrinsic orbit generator. This supplies the
coordinate hInf input after chart transport; no abstract surrogate
infinitesimal tangent is used. -/
theorem embedded_rightGenerator_pairing
    (π : G → O) (j : O → D →L[ℝ] ℝ) (ξ : D →L[ℝ] ℝ)
    (hπ : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ π)
    (hj : ContMDiff 𝓘(ℝ,R) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ j)
    (hVal : ∀ k : G, j (π k) = coadjoint k ξ)
    (g : G) (X Y : D) :
    (show D →L[ℝ] ℝ from mfderiv 𝓘(ℝ,R) 𝓘(ℝ,D →L[ℝ] ℝ) j (π g)
      (rightGenerator (R := R) π g X)) Y =
      j (π g) (tangentBracket (G := G) Y X) := by
  let r : G → O := fun h => π (h*g)
  have hr : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ r :=
    hπ.comp (contMDiff_id.mul contMDiff_const)
  letI : MulAction G (D →L[ℝ] ℝ) := coadjointAction
  have he : j ∘ r = fun k : G => coadjoint k (j (π g)) := by
    funext k
    change j (π (k*g)) = coadjoint k (j (π g))
    rw [hVal,hVal]
    exact mul_smul k g ξ
  have hc : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ) (j ∘ r) (1:G) =
      (mfderiv 𝓘(ℝ,R) 𝓘(ℝ,D →L[ℝ] ℝ) j (r 1)).comp (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) r (1:G)) :=
    mfderiv_comp (1:G) (hj.mdifferentiableAt (x := r 1) (by simp)) (hr.mdifferentiableAt (by simp))
  rw [he,show r (1:G) = π g from congrArg π (one_mul g)] at hc
  have h := congrArg (fun C : D →L[ℝ] (D →L[ℝ] ℝ) => C X Y) hc
  exact h.symm.trans (coadjoint_mfderiv_at_unit (G := G) (j (π g)) X Y)


/-- A single intrinsic generator on each actual tangent fiber, defined
by any right section on points. Such a section need not be smooth. -/
def intrinsicGenerator (π : G → O) (lift : O → G) (q : O) :
    D →L[ℝ] TangentSpace 𝓘(ℝ,R) q :=
  rightGenerator (D := D) (R := R) π (lift q)

omit [CompleteSpace D] in
/-- The actual infinitesimal generator can be evaluated at every
original group representative, independently of the chosen lift. -/
theorem intrinsicGenerator_at_lift
    (π : G → O) (j : O → D →L[ℝ] ℝ) (hJ : Injective j)
    (ξ : D →L[ℝ] ℝ) (hVal : ∀ k, j (π k) = coadjoint k ξ)
    (lift : O → G) (hLift : RightInverse lift π) (g : G) :
    intrinsicGenerator (D := D) (R := R) π lift (π g) = rightGenerator (D := D) (R := R) π g := by
  letI : MulAction G (D →L[ℝ] ℝ) := coadjointAction
  exact rightGenerator_eq_of_same_orbit_lift (D := D) (R := R) π j hJ ξ hVal (lift (π g)) g (hLift _)

omit [CompleteSpace D] in
/-- Surjectivity of genuine orbit projection derivatives implies a
surjective pointwise intrinsic generator in the actual native atlas. -/
theorem intrinsicGenerator_surjective
    (π : G → O) (lift : O → G) (hπ : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ π)
    (hSub : ∀ g, Surjective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) π g)) (q : O) :
    Surjective (intrinsicGenerator (D := D) (R := R) π lift q) :=
  rightGenerator_surjective π hπ (lift q) (hSub (lift q))

/-- The exact original pairing on the group's actual orbit tangent
holds at every point from one and the same intrinsic generator. -/
theorem intrinsicGenerator_pairing
    (π : G → O) (j : O → D →L[ℝ] ℝ) (ξ : D →L[ℝ] ℝ)
    (hπ : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ π)
    (hj : ContMDiff 𝓘(ℝ,R) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ j)
    (hVal : ∀ k : G, j (π k) = coadjoint k ξ)
    (lift : O → G) (hLift : RightInverse lift π) (q : O) (X Y : D) :
    (show D →L[ℝ] ℝ from mfderiv 𝓘(ℝ,R) 𝓘(ℝ,D →L[ℝ] ℝ) j q
      (intrinsicGenerator (R := R) π lift q X)) Y =
      j q (tangentBracket (G := G) Y X) := by
  have h := embedded_rightGenerator_pairing π j ξ hπ hj hVal (lift q) X Y
  change (show R →L[ℝ] (D →L[ℝ] ℝ) from mfderiv 𝓘(ℝ,R) 𝓘(ℝ,D →L[ℝ] ℝ) j (π (lift q)))
    (rightGenerator (R := R) π (lift q) X) Y = j (π (lift q)) (tangentBracket (G := G) Y X) at h
  rw [hLift q] at h
  exact h

end CannasHarness.Smooth.Ch22KKSIntrinsicOrbitPairing
