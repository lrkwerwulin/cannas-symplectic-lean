import CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitSmoothClosed

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold Matrix
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitSmoothClosed
open Cannas.ActualBookNearbyFree
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelPairing
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28ClockOrbitCommonModel
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChartedSpace
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitIsManifold
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitPointwisePairing
open CannasHarness.Chapter28ClockOrbitExactDescentBridge
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhasePairing
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28ActualBookSignedAmbientClockPullback
open CannasHarness.Chapter28ActualBookSignedAmbientClockPreservation
open CannasHarness.Chapter28ActualAmbientAlternatingCoefficientClosure
open CannasHarness.Chapter28ClockOrbitCenteredExteriorDescent

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [T2Space M] [CompactSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IT" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "K" => ActualBookProperOrderLinearModel (E:=E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n


/-- On the actual order-two native quotient, at every point of every
true native target, the same quotient coefficient is jointly C∞
and its actual three-slot signed exterior vanishes. -/
theorem raw_actual_book_order_two_same_quotient_smooth_closed
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z 2) (q : connectedComponent p) :
    let hm : 0<2 := by decide
    let hPres := actualBookOriginalClockPreservesPairing_of_closed_signedHamiltonian z hAct μ hμ Ω hHam hAlt hSmooth hClosed
    let hΩ := actualBookOriginalClockPreservesPairing_fixingPhase z 2 Ω hPres
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let L := nativeScalarHeightLevel H q
    let Kq := NativeScalarHeightKernel (E:=K z 2 p) H q
    let τ : ℝ := 1/(2:ℝ)
    let P := ClockOrbitCommonModel Kq
    let Q := ClockOrbitQuotient (AddCircle τ) L
    letI := actualBookProperOrderScalarLevelOrbitChartedSpace z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    let η := actualBookProperOrderScalarLevelOrbitPairing z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    ∀ (b : Q) (y : P), y ∈ (chartAt P b).target →
      ContDiffWithinAt ℝ ∞ (bookActualNativeTwoInChart η b) (chartAt P b).target y ∧
        bookActualRealTwoExterior (bookActualNativeTwoInChart η b) y = 0 := by
  let hm : 0<2 := by decide
  let hPres := actualBookOriginalClockPreservesPairing_of_closed_signedHamiltonian z hAct μ hμ Ω hHam hAlt hSmooth hClosed
  let hΩ := actualBookOriginalClockPreservesPairing_fixingPhase z 2 Ω hPres
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let L := nativeScalarHeightLevel H q
  let Kq := NativeScalarHeightKernel (E:=K z 2 p) H q
  let τ : ℝ := 1/(2:ℝ)
  let P := ClockOrbitCommonModel Kq
  let Q := ClockOrbitQuotient (AddCircle τ) L
  letI := actualBookProperOrderScalarLevelOrbitChartedSpace z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let η := actualBookProperOrderScalarLevelOrbitPairing z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  change ∀ (b : Q) (y : P), y ∈ (chartAt P b).target →
      ContDiffWithinAt ℝ ∞ (bookActualNativeTwoInChart η b) (chartAt P b).target y ∧
        bookActualRealTwoExterior (bookActualNativeTwoInChart η b) y = 0
  intro b y hy
  obtain ⟨hs,hc,_⟩ := actualBookProperOrderScalarLevelOrbitPairing_smooth_closed z 2 hm hAct μ hμ Ω hHam hAlt
    hND hSmooth hClosed p q
  exact ⟨hs b y hy,hc b y hy⟩

#print axioms raw_actual_book_order_two_same_quotient_smooth_closed
