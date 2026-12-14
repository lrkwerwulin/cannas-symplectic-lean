import CannasHarness.Chapter28ActualBookSignedAmbientClockPreservation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold ContinuousLinearMap
open scoped ContDiff Manifold

open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28ActualBookSignedAmbientClockPullback
open CannasHarness.Chapter28ActualBookSignedAmbientClockPreservation
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhasePairing
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IT" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- Both a negative fractional real time readout and the exact
formerly required ambient finite-phase condition follow from closure
and the signed original moment equation, without supplying either
preservation or nondegeneracy. -/
theorem raw_actual_book_signed_ambient_negative_clock_and_fixing_pairing
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : M) (u v : E) :
    actualBookAmbientClockPullbackPair z Ω p u v (-(1:ℝ)/3) = Ω p u v ∧
      HasDerivAt (actualBookAmbientClockPullbackPair z Ω p u v) 0 (-(1:ℝ)/3) ∧
      actualBookProperOrderPhasePreserves z m Ω := by
  have h := actualBookOriginalClockPreservesPairing_of_closed_signedHamiltonian z hAct
    μ hμ Ω hHam hAlt hSmooth hClosed
  exact ⟨h (-(1:ℝ)/3) p u v,
    actualBookAmbientClockPullbackPair_hasDerivAt_zero_allTimes z hAct μ hμ Ω hHam hAlt hSmooth hClosed p u v (-(1:ℝ)/3),
    actualBookOriginalClockPreservesPairing_fixingPhase z m Ω h⟩

#print axioms raw_actual_book_signed_ambient_negative_clock_and_fixing_pairing
