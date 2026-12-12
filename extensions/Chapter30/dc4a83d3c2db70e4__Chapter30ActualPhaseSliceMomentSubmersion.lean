import CannasHarness.Chapter30ActualOriginalPhaseMomentFactor
import CannasHarness.Chapter30ActualPhaseProjectionEverywhereRegular

/-! The actual transverse slice moment is a genuine full-rank native
map everywhere on the phase window. Rank upstairs is proved by the
real orbit jet, and the signed moment factorization then transfers
rank through the literal second projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreePhaseReduction
open Ch30IndependentUpstairsDensity

variable {G D B X E M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace D G] [TopologicalSpace X] [ChartedSpace B X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem actual_native_phase_slice_moment_submersion
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (s : X→M) (F : G×X→M) (hF : IsLocalDiffeomorph IP IE ∞ F)
    (hPhase : F=fun t=>ψ.action t.1 (s t.2)) :
    ContMDiff IB Iμ ∞ (μ∘s) ∧
      ∀ x : X,Surjective (mfderiv IB Iμ (μ∘s) x : B→L[ℝ]TD) := by
  have hN : ContMDiff IB Iμ ∞ (μ∘s) :=
    hμ.smooth.comp (actual_original_phase_slice_inclusion_smooth ψ s F hPhase hF.contMDiff)
  refine ⟨hN,fun x=>?_⟩
  let p : G×X := ((1:G),x)
  have hF' : IsLocalDiffeomorph IP IE ∞ (fun t : G×X=>ψ.action t.1 (s t.2)) := hPhase ▸ hF
  have hReg : Surjective (mfderiv IE Iμ μ (F p) : E→L[ℝ]TD) := by
    rw [hPhase]
    exact actual_original_moment_regular_on_native_phase_product ψ w μ hμ s hF' hmul p.1 p.2
  let A : (D×B)≃L[ℝ]E := hF.mfderivToContinuousLinearEquiv (by simp) p
  have hdf : (mfderiv IP Iμ (μ∘F) p : (D×B)→L[ℝ]TD) =
      (mfderiv IE Iμ μ (F p) : E→L[ℝ]TD).comp A.toContinuousLinearMap :=
    mfderiv_comp p (hμ.smooth.mdifferentiableAt (by simp)) (hF.mdifferentiable (by simp) p)
  have hProd : Surjective (mfderiv IP Iμ (μ∘F) p : (D×B)→L[ℝ]TD) := by
    rw [hdf]
    exact hReg.comp A.surjective
  have hs : ContMDiff IP IB ∞ (Prod.snd : G×X→X) := contMDiff_snd
  have hFact := actual_original_phase_moment_factors ψ w μ hμ s F hPhase
  have hd : (mfderiv IP Iμ (μ∘F) p : (D×B)→L[ℝ]TD) =
      (mfderiv IB Iμ (μ∘s) x : B→L[ℝ]TD).comp (mfderiv IP IB (Prod.snd : G×X→X) p) := by
    rw [hFact]
    exact mfderiv_comp p (hN.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  intro a
  obtain ⟨u,hu⟩ := hProd a
  refine ⟨(mfderiv IP IB (Prod.snd : G×X→X) p) u,?_⟩
  rw [hd] at hu
  exact hu

#print axioms actual_native_phase_slice_moment_submersion
end CannasHarness.Smooth.Ch30ActualFreePhaseReduction
