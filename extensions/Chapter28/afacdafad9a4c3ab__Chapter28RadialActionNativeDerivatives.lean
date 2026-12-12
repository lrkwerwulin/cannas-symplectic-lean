import CannasHarness.Chapter28ActualRelativeHomotopyCandidate

/-! Exact original-action derivative identities for the actual quotient
radial homotopy. Global algebraic equivariance covers BOTH valid and
fallback branches; native derivatives are claimed only on valid windows.
No noninvertible contraction is called an isotopy or diffeomorphism. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RadialActionNativeDerivatives
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualAssociatedRadialMaps
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualRelativeHomotopyCandidate
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (T : ActualTopologicalAssociatedTube ψ p C)

/-- All-time algebraic G equivariance, even outside valid scaling; the
fallback uses the actual zero orbit and is equally equivariant. -/
theorem radialMap_alltime_G_equivariant (t : ℝ) (a : G) (q : TubeQuotient T) :
    radialMap T t (quotientAction T a q) = quotientAction T a (radialMap T t q) := by
  classical
  induction q using Quotient.inductionOn with
  | h x =>
    let z : G × normalOpen T := x
    change radialMap T t (quotientAction T a (tubeProjection T (z.1,z.2))) =
      quotientAction T a (radialMap T t (tubeProjection T (z.1,z.2)))
    rw [quotientAction_representative]
    change radialRepresentative T t (a*z.1,z.2) = quotientAction T a (radialRepresentative T t (z.1,z.2))
    by_cases ht : t • z.2.val ∈ T.normalDomain
    · simp only [radialRepresentative,dif_pos ht]
      rw [quotientAction_representative]
    · simp only [radialRepresentative,dif_neg ht]
      rw [quotientAction_representative]

/-- Actual action by a fixed G element is a native diffeomorphism; this
says nothing false about invertibility of radialMap at time zero. -/
def nativeQuotientActionDiffeomorph (a : G) :
    letI := tubeChartedSpace T
    Diffeomorph I I (TubeQuotient T) (TubeQuotient T) ∞ := by
  letI := tubeChartedSpace T
  exact {
    toFun := quotientAction T a
    invFun := quotientAction T a⁻¹
    left_inv := fun q ↦ by rw [← quotientAction_mul,inv_mul_cancel,quotientAction_one]
    right_inv := fun q ↦ by rw [← quotientAction_mul,mul_inv_cancel,quotientAction_one]
    contMDiff_toFun := (quotientAction_smooth T).comp (contMDiff_const.prodMk contMDiff_id)
    contMDiff_invFun := (quotientAction_smooth T).comp (contMDiff_const.prodMk contMDiff_id) }

/-- Native derivative of the genuine action diffeomorphism, not an
independent selected frame or assumed linear representation. -/
def nativeActionDifferential (a : G) (q : TubeQuotient T) : E ≃L[ℝ] E := by
  letI := tubeChartedSpace T
  exact (nativeQuotientActionDiffeomorph T a).mfderivToContinuousLinearEquiv (by simp) q

/-- Its underlying map is literally native mfderiv. -/
theorem nativeActionDifferential_actual (a : G) (q : TubeQuotient T) :
    letI := tubeChartedSpace T
    (nativeActionDifferential T a q).toContinuousLinearMap = mfderiv I I (quotientAction T a) q := rfl

section ValidWindow
variable [LieGroup 𝓘(ℝ,D) ∞ G]
variable (P : ActualRadialOrbitTube ψ p C)

/-- True native temporal derivative transforms under original G action,
proved by differentiating the ALL-time identity, including at endpoints. -/
theorem radialVelocity_equivariant (t : ℝ) (ht : |t| ≤ 1) (a : G) (q : TubeQuotient P.tube) :
    radialVelocity P.tube t (quotientAction P.tube a q) =
      nativeActionDifferential P.tube a (radialMap P.tube t q) (radialVelocity P.tube t q) := by
  letI := tubeChartedSpace P.tube
  let f : ℝ → TubeQuotient P.tube := fun s ↦ radialMap P.tube s q
  let A := nativeQuotientActionDiffeomorph P.tube a
  have hf : ContMDiffAt 𝓘(ℝ,ℝ) I ∞ f t :=
    (radial_joint_native_smooth P t ht q).comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  have hEq : (fun s : ℝ ↦ radialMap P.tube s (quotientAction P.tube a q)) = A.toEquiv ∘ f :=
    funext (fun s ↦ radialMap_alltime_G_equivariant P.tube s a q)
  have hd := mfderiv_comp t (A.contMDiff_toFun.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [← hEq] at hd
  have hv := congrArg (fun B : ℝ →L[ℝ] E ↦ B (1 : ℝ)) hd
  change radialVelocity P.tube t (quotientAction P.tube a q) =
    nativeActionDifferential P.tube a (radialMap P.tube t q) (radialVelocity P.tube t q) at hv
  exact hv

/-- Actual native spatial derivative intertwining identity. -/
theorem radialSpatialDifferential_equivariant (t : ℝ) (ht : |t| ≤ 1)
    (a : G) (q : TubeQuotient P.tube) (v : E) :
    radialSpatialDifferential P.tube t (quotientAction P.tube a q) (nativeActionDifferential P.tube a q v) =
      nativeActionDifferential P.tube a (radialMap P.tube t q) (radialSpatialDifferential P.tube t q v) := by
  letI := tubeChartedSpace P.tube
  let H := radialMap P.tube t
  let A := nativeQuotientActionDiffeomorph P.tube a
  have hH : ContMDiff I I ∞ H := radialMap_smooth P.tube P.uniform t (P.balanced t ht)
  have hEq : H ∘ A.toEquiv = A.toEquiv ∘ H := funext (fun q ↦ radialMap_alltime_G_equivariant P.tube t a q)
  have hL := mfderiv_comp q (hH.mdifferentiableAt (by simp)) (A.contMDiff_toFun.mdifferentiableAt (by simp))
  have hR := mfderiv_comp q (A.contMDiff_toFun.mdifferentiableAt (by simp)) (hH.mdifferentiableAt (by simp))
  rw [hEq] at hL
  have h := congrArg (fun B : E →L[ℝ] E ↦ B v) (hL.symm.trans hR)
  change radialSpatialDifferential P.tube t (quotientAction P.tube a q)
      (nativeActionDifferential P.tube a q v) =
    nativeActionDifferential P.tube a (radialMap P.tube t q)
      (radialSpatialDifferential P.tube t q v) at h
  exact h
end ValidWindow
end CannasHarness.Chapter28RadialActionNativeDerivatives
