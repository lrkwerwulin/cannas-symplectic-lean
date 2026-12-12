import CannasHarness.Chapter28OriginalTubeRelativePrimitive

/-! Actual original invariant relative primitive and full-H basic lift.
Whole-tube original symplectic preservation is explicit: preservation
only along the orbit at p is NOT silently strengthened. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold Interval
namespace CannasHarness.Chapter28InvariantOriginalOrbitPrimitive
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28RadialActionNativeDerivatives
open CannasHarness.Chapter28ActualRelativeCandidateInvariance
open CannasHarness.Chapter28ActualRelativeLiftBasic
open CannasHarness.Chapter28FlatActualOrbitHomotopy
open CannasHarness.Chapter28FlatOrbitIntegralInvariance
open CannasHarness.Chapter28OriginalTubeRelativePrimitive
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (P : ActualRadialOrbitTube ψ p C)

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- The native tangent of the actual original tube map intertwines the
original action derivatives, not an independently supplied frame. -/
theorem actualTubeOriginalMap_action_derivative (a : G) (q : TubeQuotient P.tube) (v : E) :
    letI := tubeChartedSpace P.tube
    (mfderiv I I (actualTubeOriginalMap P) (quotientAction P.tube a q) : E →L[ℝ] E)
        (nativeActionDifferential P.tube a q v) =
      (mfderiv I I (ψ.action a) (actualTubeOriginalMap P q) : E →L[ℝ] E)
        ((mfderiv I I (actualTubeOriginalMap P) q : E →L[ℝ] E) v) := by
  letI := tubeChartedSpace P.tube
  have hA : ContMDiff I I ∞ (quotientAction P.tube a) :=
    (quotientAction_smooth P.tube).comp (contMDiff_const.prodMk contMDiff_id)
  have hψ : ContMDiff I I ∞ (ψ.action a) := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have he : actualTubeOriginalMap P ∘ quotientAction P.tube a = ψ.action a ∘ actualTubeOriginalMap P :=
    funext (quotientAction_identification P.tube a)
  have h1 := mfderiv_comp q ((actualTubeOriginalMap_smooth P).mdifferentiableAt (by simp))
    (hA.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp q (hψ.mdifferentiableAt (by simp))
    ((actualTubeOriginalMap_smooth P).mdifferentiableAt (by simp))
  rw [he] at h1
  exact congrArg (fun A : E →L[ℝ] E ↦ A v) (h1.symm.trans h2)

/-- Literal lift by the original native quotient differential. -/
def flatPrimitiveLift (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (z : G × normalOpen P.tube) : (D × N) [⋀^Fin 1]→L[ℝ] ℝ := by
  letI := tubeChartedSpace P.tube
  exact (flatOrbitIntegral P beta (tubeProjection P.tube z)).compContinuousLinearMap
    (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection P.tube) z)

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Native vertical annihilation uses the actual kernel of dπ. -/
theorem flatPrimitiveLift_vertical
    (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (z : G × normalOpen P.tube) (v : D × N)
    (hv : letI := tubeChartedSpace P.tube;
      (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection P.tube) z : (D × N) →L[ℝ] E) v = 0) :
    flatPrimitiveLift P beta z ![v] = 0 := by
  letI := tubeChartedSpace P.tube
  change (flatOrbitIntegral P beta (tubeProjection P.tube z))
    (fun i : Fin 1 ↦ (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection P.tube) z : (D × N) →L[ℝ] E) (![v] i)) = 0
  have ha : (fun i : Fin 1 ↦ (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) I (tubeProjection P.tube) z : (D × N) →L[ℝ] E) (![v] i)) = 0 := by
    funext i
    fin_cases i
    exact hv
  rw [ha]
  exact ContinuousAlternatingMap.map_zero _

/-- Invariance of the lifted ACTUAL integral under every element of the
actual full stabilizer, not just the connected stabilizer or its Lie algebra. -/
theorem flatPrimitiveLift_full_H_invariant
    (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ↥(ψ.stabilizer p)) (z : G × normalOpen P.tube) (v : D × N) :
    flatPrimitiveLift P beta (nativeAssociatedMap P.tube h z) ![nativeAssociatedDifferential P.tube h z v] =
      flatPrimitiveLift P beta z ![v] := by
  letI := tubeChartedSpace P.tube
  simp only [flatPrimitiveLift,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [nativeAssociatedMap_projection]
  apply congrArg (flatOrbitIntegral P beta (tubeProjection P.tube z))
  funext i
  fin_cases i
  exact nativeAssociatedDifferential_projection P.tube h z v

section OriginalSymplectic
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Original whole-tube preservation gives invariance of its actual
quotient pullback by the proved native tangent intertwining identity. -/
theorem actualTubeOriginalForm_invariant (eta : SymplecticForm E M)
    (hPreserve : ∀ (a : G) (x : M) (u v : E),
      eta.form (ψ.action a x) ![mfderiv I I (ψ.action a) x u,mfderiv I I (ψ.action a) x v] = eta.form x ![u,v]) :
    ActualActionInvariantTwo P (actualTubeOriginalForm P eta) := by
  letI := tubeChartedSpace P.tube
  intro a q u v
  change eta.form (actualTubeOriginalMap P (quotientAction P.tube a q))
    (fun i : Fin 2 ↦ (mfderiv I I (actualTubeOriginalMap P) (quotientAction P.tube a q) : E →L[ℝ] E)
      (![nativeActionDifferential P.tube a q u,nativeActionDifferential P.tube a q v] i)) =
    eta.form (actualTubeOriginalMap P q)
      (fun i : Fin 2 ↦ (mfderiv I I (actualTubeOriginalMap P) q : E →L[ℝ] E) (![u,v] i))
  have ha : actualTubeOriginalMap P (quotientAction P.tube a q) = ψ.action a (actualTubeOriginalMap P q) :=
    quotientAction_identification P.tube a q
  have hl : (fun i : Fin 2 ↦ (mfderiv I I (actualTubeOriginalMap P) (quotientAction P.tube a q) : E →L[ℝ] E)
      (![nativeActionDifferential P.tube a q u,nativeActionDifferential P.tube a q v] i)) =
      ![mfderiv I I (ψ.action a) (actualTubeOriginalMap P q)
          ((mfderiv I I (actualTubeOriginalMap P) q : E →L[ℝ] E) u),
        mfderiv I I (ψ.action a) (actualTubeOriginalMap P q)
          ((mfderiv I I (actualTubeOriginalMap P) q : E →L[ℝ] E) v)] := by
    funext i
    fin_cases i
    · exact actualTubeOriginalMap_action_derivative P a q u
    · exact actualTubeOriginalMap_action_derivative P a q v
  have hr : (fun i : Fin 2 ↦ (mfderiv I I (actualTubeOriginalMap P) q : E →L[ℝ] E) (![u,v] i)) =
      ![(mfderiv I I (actualTubeOriginalMap P) q : E →L[ℝ] E) u,
        (mfderiv I I (actualTubeOriginalMap P) q : E →L[ℝ] E) v] := by
    funext i
    fin_cases i <;> rfl
  exact (congrArg₂ (fun (x : M) (ts : Fin 2 → E) ↦ eta.form x ts) ha hl).trans
    ((hPreserve a (actualTubeOriginalMap P q) _ _).trans
      (congrArg (fun ts : Fin 2 → E ↦ eta.form (actualTubeOriginalMap P q) ts) hr).symm)

/-- The constructed primitive of the ORIGINAL η is invariant under the
actual G action. No invariant primitive is assumed or averaged afterwards. -/
theorem original_flat_primitive_invariant (eta : SymplecticForm E M)
    (hPreserve : ∀ (a : G) (x : M) (u v : E),
      eta.form (ψ.action a x) ![mfderiv I I (ψ.action a) x u,mfderiv I I (ψ.action a) x v] = eta.form x ![u,v])
    (a : G) (q : TubeQuotient P.tube) :
    oneFormPullback (nativeActionDifferential P.tube a q)
      (flatOrbitIntegral P (actualTubeOriginalForm P eta) (quotientAction P.tube a q)) =
      flatOrbitIntegral P (actualTubeOriginalForm P eta) q :=
  flatOrbitIntegral_action_pullback P _ (actualTubeOriginalForm_invariant P eta hPreserve) a q
end OriginalSymplectic
end CannasHarness.Chapter28InvariantOriginalOrbitPrimitive
