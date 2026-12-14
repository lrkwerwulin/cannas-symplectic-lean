import CannasHarness.Chapter28ActualAmbientAlternatingCoefficientClosure
import CannasHarness.Chapter28ClockOrbitCenteredExteriorDescent
import CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitPointwisePairing
import CannasHarness.Chapter28ActualBookSignedAmbientClockPreservation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold Matrix
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitSmoothClosed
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


/-- On the unchanged actual scalar-level orbit quotient, the exact
previously constructed pointwise tensor has C∞ native alternating
coefficients and zero signed native exterior in every true chart.
Only the original chartwise smoothness and cyclic closure are
assumed in addition to the original Hamiltonian regularity data.
The needed clock invariance and even the older fixing-phase
hypothesis are derived on the same original ambient tensor. -/
theorem actualBookProperOrderScalarLevelOrbitPairing_smooth_closed
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m) (q : connectedComponent p) :
    let hPres := actualBookOriginalClockPreservesPairing_of_closed_signedHamiltonian z hAct μ hμ Ω hHam hAlt hSmooth hClosed
    let hΩ := actualBookOriginalClockPreservesPairing_fixingPhase z m Ω hPres
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let L := nativeScalarHeightLevel H q
    let Kq := NativeScalarHeightKernel (E:=K z m p) H q
    let τ : ℝ := 1/(m:ℝ)
    let P := ClockOrbitCommonModel Kq
    let Q := ClockOrbitQuotient (AddCircle τ) L
    letI := actualBookProperOrderScalarLevelOrbitChartedSpace z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    let π : L → Q := clockOrbitProjection (AddCircle τ)
    let j : L → M := fun x => cyclicStratumComponentInclusion p (x:connectedComponent p)
    let η := actualBookProperOrderScalarLevelOrbitPairing z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    let Ωa := actualAmbientClockAlternatingTwo Ω hAlt
    BookNativeTwoSmoothInCharts η ∧ BookNativeTwoClosedInCharts η ∧
      bookNativeTwoPullback (E:=Kq) (F:=P) π η = bookNativeTwoPullback (E:=Kq) (F:=E) j Ωa := by
  let hPres := actualBookOriginalClockPreservesPairing_of_closed_signedHamiltonian z hAct μ hμ Ω hHam hAlt hSmooth hClosed
  let hΩ := actualBookOriginalClockPreservesPairing_fixingPhase z m Ω hPres
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let Kq := NativeScalarHeightKernel (E:=K z m p) H q
  let τ : ℝ := 1/(m:ℝ)
  let P := ClockOrbitCommonModel Kq
  let Q := ClockOrbitQuotient (AddCircle τ) L
  letI := actualBookProperOrderScalarLevelOrbitChartedSpace z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let π : L → Q := clockOrbitProjection (AddCircle τ)
  let j : L → M := fun x => cyclicStratumComponentInclusion p (x:connectedComponent p)
  let η := actualBookProperOrderScalarLevelOrbitPairing z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let Ωa := actualAmbientClockAlternatingTwo Ω hAlt
  let IK := 𝓘(ℝ,Kq)
  let IP := 𝓘(ℝ,P)
  have hM : IsManifold IP ∞ Q :=
    actualBookProperOrderScalarLevelOrbit_isManifold z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  letI := clockOrbitBookTaggedChartedSpace (G:=AddCircle τ) (X:=L) (P:=P)
  letI : IsManifold IP ∞ (BookBandOrbitQuotient (Multiplicative (AddCircle τ)) L) := hM
  let A := actualBookProperOrderScalarLevelOrbitProjectionData z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let β := actualBookProperOrderScalarLevelAlternatingRestriction z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let W := actualBookProperOrderScalarLevelPairing z m hm hAct μ hμ Ω hHam hΩ hND p q
  have hj : ContMDiff IK IE ∞ j := (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).2.2
  have hβ : β = bookNativeTwoPullback (E:=Kq) (F:=E) j Ωa := by
    funext r
    apply ContinuousAlternatingMap.ext
    intro v
    let J : Kq →L[ℝ] E := mfderiv IK IE j r
    change W r (v 0) (v 1) = Ω (j r) (J (v 0)) (J (v 1))
    exact actualBookProperOrderScalarLevelPairing_apply z m hm hAct μ hμ Ω hHam hΩ hND p q r (v 0) (v 1)
  have hηβ : bookNativeTwoPullback (E:=Kq) (F:=P) π η = β :=
    (actualBookProperOrderScalarLevelOrbitPairing_pointwise z m hm hAct μ hμ Ω hHam hAlt hΩ hND
      hPres p q).2.1
  have hη : bookNativeTwoPullback (E:=Kq) (F:=P) π η = bookNativeTwoPullback (E:=Kq) (F:=E) j Ωa :=
    hηβ.trans hβ
  have hΩa : BookNativeTwoSmoothInCharts Ωa := actualAmbientClockAlternatingTwo_chart_smooth Ω hAlt hSmooth
  have hΩad (x : M) : bookActualRealTwoExterior (bookActualNativeTwoInChart Ωa x) (chartAt E x x) = 0 :=
    actualAmbientClockAlternatingTwo_chart_center_closed Ω hAlt hSmooth x (hClosed x)
  exact ⟨book_actual_fixed_orbit_two_smooth_from_original A j hj Ωa hΩa η hη,
    clock_fixedOrbit_two_closed_of_ambient_chart_centers A j hj Ωa hΩa hΩad η hη,hη⟩

#print axioms actualBookProperOrderScalarLevelOrbitPairing_smooth_closed
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitSmoothClosed
