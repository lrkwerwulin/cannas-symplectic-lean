import CannasHarness.Chapter30ActualSliceLevelNativeTangentKernel
import CannasHarness.Chapter30ActualAdaptedPhaseLevelTangentQuotient

/-! Join the smooth literal slice level and the actual tangent
quotient at its unit-phase representative. For the original
Hamiltonian phase cover the moment factorization, slice rank, and
upstairs moment-map equation are produced by the checked signed
cover, not postulated as new data. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3550000
noncomputable section
open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceLevelAtlas
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualPhaseTangentReduction

variable {G D B X E N : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "K" => ActualStandardLevelCoordinates B TD
local notation "IK" => 𝓘(ℝ,K)

/-- The actual level atlas and pointwise identification are linked
through the derivative of the literal level inclusion. -/
theorem actual_adapted_phase_level_tangent_comparison
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (f : G×X→TD) (m : X→TD) (hm : ContMDiff IB Iμ ∞ m)
    (hFact : f=m∘(Prod.snd : G×X→X)) (c : TD)
    (hRank : ∀ x : ActualNativeFixedLevel m c,Surjective (mfderiv IB Iμ m x.val : B→L[ℝ]TD))
    (w : letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
         letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
         SymplecticForm E (G×X)) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    let hDim := actual_native_fixed_level_standard_finrank m c hRank
    letI := actualNativeFixedLevelChartedSpace m hm c hRank hDim
    IsManifold IK ∞ (ActualNativeFixedLevel m c) ∧
    ContMDiff IK IB ∞ (Subtype.val : ActualNativeFixedLevel m c→X) ∧
    ∀ (hHam : IsMomentMap Ψ w f) (x : ActualNativeFixedLevel m c),
      let p : G×X := ((1:G),x.val)
      ∃ e : ActualNativePhaseReducedTangent Ψ w f hHam p ≃ₗ[ℝ] K,
        ∀ u : actualNativePhaseLevelJetModule (E:=E) f p,
          (mfderiv IK IB (Subtype.val : ActualNativeFixedLevel m c→X) x : K→L[ℝ]B)
              (e (Submodule.Quotient.mk u)) =
            (mfderiv IE IB (Prod.snd : G×X→X) p : E→L[ℝ]B) u.val := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  let Ψ := actualPhaseCoverSmoothAction hmul q hq
  let hDim := actual_native_fixed_level_standard_finrank m c hRank
  letI := actualNativeFixedLevelChartedSpace m hm c hRank hDim
  refine ⟨actual_native_fixed_level_isManifold m hm c hRank hDim,
    actual_native_fixed_level_inclusion_smooth m hm c hRank hDim,fun hHam x=>?_⟩
  obtain ⟨e,hE⟩ := actual_adapted_phase_level_tangent_quotient hmul q hq f m hm hFact x.val w hHam
  let A := actualNativeFixedLevelInclusionJetKernelEquiv m hm c hRank hDim x
  refine ⟨e.trans A.symm.toLinearEquiv,fun u=>?_⟩
  change (mfderiv IK IB (Subtype.val : ActualNativeFixedLevel m c→X) x : K→L[ℝ]B)
    (A.symm (e (Submodule.Quotient.mk u)))=_
  rw [←actual_native_fixed_level_inclusion_jet_kernel_equiv_apply m hm c hRank hDim x]
  change (A (A.symm (e (Submodule.Quotient.mk u)))).val=_
  rw [A.apply_symm_apply]
  exact hE u

#print axioms actual_adapted_phase_level_tangent_comparison
end CannasHarness.Smooth.Ch30ActualSliceLevelAtlas
