import CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
import CannasHarness.Chapter28NativeCyclicComponentPairingChartReadout

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookOrderComponentSmoothPairing
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28NativeCyclicFixedPairing
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumComponentCharts
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28NativeCyclicComponentPairingChartReadout
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [T2Space M] [CompactSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "K" => ActualBookProperOrderLinearModel (E:=E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- Literal two-slot coordinate family from the already constructed
pointwise pairing and the exact installed native component chart. -/
def actualBookProperOrderComponentPairingCoefficients (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (p : S z m) (q : connectedComponent p) :
    K z m p → K z m p →L[ℝ] K z m p →L[ℝ] ℝ :=
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  cyclicNativeBilinearInChart (actualBookProperOrderComponentPairing z m hm hAct Ω p)
    (chartAt (K z m p) q)

/-- The same original coefficient in the actual component chart is
the true ambient coefficient precomposed with the very same fixed
linear readout in its base and both tangent inputs. -/
theorem actualBookProperOrderComponentPairingCoefficients_readout (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (p : S z m) (q : connectedComponent p) (x : K z m p)
    (hx : letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
      x ∈ (chartAt (K z m p) q).target) :
    let A := actualBookProperOrderCyclicCharts (E:=E) (M:=M) z m hm hAct
    let J := cyclicStratumComponentInclusionJet A p q
    J x ∈ (A q.1).ambient.target ∧
      actualBookProperOrderComponentPairingCoefficients z m hm hAct Ω p q x =
        cyclicBilinearPullback (cyclicNativeBilinearInChart Ω (A q.1).ambient (J x)) J := by
  let A := actualBookProperOrderCyclicCharts (E:=E) (M:=M) z m hm hAct
  have hx' : x ∈ (cyclicStratumComponentChart A p q).target := hx
  exact ⟨(cyclicStratumComponent_chart_parameter A p q x hx').1,
    cyclicStratumComponent_pairing_chart_readout A Ω p q x hx'⟩

/-- The literal pullback from the accepted pointwise module is C∞
in every actual native chart of the same original connected
component, as a full continuous bilinear coefficient family. -/
theorem actualBookProperOrderComponentPairing_nativeSmooth (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (hΩ : CyclicNativeBilinearChartSmooth Ω) (p : S z m) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    CyclicNativeBilinearChartSmooth (actualBookProperOrderComponentPairing z m hm hAct Ω p) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  intro q
  exact cyclicStratumComponent_pairing_chart_contDiffOn
    (actualBookProperOrderCyclicCharts (E:=E) (M:=M) z m hm hAct) Ω hΩ p q

#print axioms actualBookProperOrderComponentPairingCoefficients_readout
#print axioms actualBookProperOrderComponentPairing_nativeSmooth
end CannasHarness.Chapter28ActualBookOrderComponentSmoothPairing
