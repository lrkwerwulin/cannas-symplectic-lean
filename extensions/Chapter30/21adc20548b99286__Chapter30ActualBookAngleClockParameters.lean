import CannasHarness.Chapter30NativeOpenChartComposition
import CannasHarness.Chapter30ActualBookEuclideanRectangleMarginal
import CannasHarness.Chapter30ActualPrincipalAngleSeam
import CannasHarness.Chapter30ActualPrincipalCouplingChart

/-! Actual ordinary Euclidean coordinates for the base chart,
the open circle angle, and the original moment clock. The
ground chart is the original atlas chartAt, restricted to the
chosen authentic principal chart base patch. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {n : ℕ} {B : Type*} [TopologicalSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2*n))) B]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (2*n))) ∞ B]
local notation "E" => EuclideanSpace ℝ (Fin (2*n))
local notation "V" => EuclideanSpace ℝ (Fin (2*(n+1)))
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IS" => ModelWithCorners.prod IP IR

omit [IsManifold IE ∞ B] in
def bookActualPrincipalBaseDomain (U : Opens B) (b : B) : Set E :=
  (chartAt E b).target∩(chartAt E b).symm ⁻¹' U

omit [IsManifold IE ∞ B] in
theorem book_actual_principal_base_domain_open (U : Opens B) (b : B) :
    IsOpen (bookActualPrincipalBaseDomain (n:=n) U b) :=
  (chartAt E b).symm.continuousOn.isOpen_inter_preimage (chartAt E b).open_target U.2

omit [IsManifold IE ∞ B] in
def bookActualRestrictedInverseBaseChart (U : Opens B) (hU : Nonempty U) (b : B) :
    OpenPartialHomeomorph E U :=
  (chartAt E b).symm.trans (U.openPartialHomeomorphSubtypeCoe hU).symm

omit [IsManifold IE ∞ B] in
theorem book_actual_restricted_base_chart_source (U : Opens B) (hU : Nonempty U) (b : B) :
    (bookActualRestrictedInverseBaseChart (n:=n) U hU b).source=bookActualPrincipalBaseDomain (n:=n) U b := by
  simp [bookActualRestrictedInverseBaseChart,bookActualPrincipalBaseDomain]

theorem book_actual_restricted_base_chart_smooth (U : Opens B) (hU : Nonempty U) (b : B) :
    ContMDiffOn IE IE ∞ (bookActualRestrictedInverseBaseChart (n:=n) U hU b)
      (bookActualRestrictedInverseBaseChart (n:=n) U hU b).source := by
  refine @book_open_chart_contMDiffOn_trans E E E E B U
    _ _ _ _ _ _ _ _ _ _ _ _
    (chartAt E b).symm (U.openPartialHomeomorphSubtypeCoe hU).symm ?_ ?_
  · exact contMDiffOn_chart_symm
  · rw [OpenPartialHomeomorph.symm_source,Opens.openPartialHomeomorphSubtypeCoe_target]
    exact book_open_chart_inverse_subtype_smooth U hU

omit [IsManifold IE ∞ B] in
theorem book_actual_restricted_base_chart_apply (U : Opens B) (hU : Nonempty U) (b : B)
    (y : E) (hy : y∈bookActualPrincipalBaseDomain (n:=n) U b) :
    ((bookActualRestrictedInverseBaseChart (n:=n) U hU b) y:B)=(chartAt E b).symm y :=
  book_open_chart_inverse_subtype_apply U hU _ hy.2

@[reducible] private def bookOriginalTurnExists : Nonempty actualBookOpenTurn := ⟨actualBookHalfTurn⟩

@[reducible] private def bookOriginalMomentIntervalExists (c : ℝ) (hc : 0<c) : Nonempty (nativeMomentInterval c) :=
  ⟨⟨0,⟨neg_lt_zero.mpr hc,hc⟩⟩⟩

omit [IsManifold IE ∞ B] in
/-- Genuine parameter chart obtained by composing the exact
ambient Euclidean split with the actual base inverse chart
and the two open subtype inverses. -/
def actualBookAngleClockParameters (U : Opens B) (hU : Nonempty U) (b : B) (c : ℝ) (hc : 0<c) :
    OpenPartialHomeomorph V ((U×actualBookOpenTurn)×nativeMomentInterval c) :=
  (bookAmbientAngleClockCoordinates n).toHomeomorph.toOpenPartialHomeomorph.trans
    (((bookActualRestrictedInverseBaseChart (n:=n) U hU b).prod
      (actualBookOpenTurn.openPartialHomeomorphSubtypeCoe bookOriginalTurnExists).symm).prod
      ((nativeMomentInterval c).openPartialHomeomorphSubtypeCoe
        (bookOriginalMomentIntervalExists c hc)).symm)

omit [IsManifold IE ∞ B] in
theorem actual_book_angle_clock_parameter_source
    (U : Opens B) (hU : Nonempty U) (b : B) (c : ℝ) (hc : 0<c) :
    (actualBookAngleClockParameters (n:=n) U hU b c hc).source=
      bookAmbientAngleClockCoordinates n ⁻¹'
        ((bookActualPrincipalBaseDomain (n:=n) U b×ˢIoo 0 1)×ˢIoo (-c) c) := by
  simp [actualBookAngleClockParameters,
    book_actual_restricted_base_chart_source,actualBookOpenTurn,nativeMomentInterval]

omit [IsManifold IE ∞ B] in
theorem actual_book_angle_clock_parameter_apply
    (U : Opens B) (hU : Nonempty U) (b : B) (c : ℝ) (hc : 0<c)
    (x : V) (hx : x∈(actualBookAngleClockParameters (n:=n) U hU b c hc).source) :
    let y := bookAmbientAngleClockCoordinates n x
    let q := actualBookAngleClockParameters (n:=n) U hU b c hc x
    (q.1.1:B)=(chartAt E b).symm y.1.1 ∧ (q.1.2:ℝ)=y.1.2 ∧ (q.2:ℝ)=y.2 := by
  rw [actual_book_angle_clock_parameter_source] at hx
  let y := bookAmbientAngleClockCoordinates n x
  have hB : y.1.1∈bookActualPrincipalBaseDomain (n:=n) U b := hx.1.1
  have hA : y.1.2∈actualBookOpenTurn := hx.1.2
  have hT : y.2∈nativeMomentInterval c := hx.2
  exact ⟨book_actual_restricted_base_chart_apply (n:=n) U hU b _ hB,
    book_open_chart_inverse_subtype_apply actualBookOpenTurn bookOriginalTurnExists _ hA,
    book_open_chart_inverse_subtype_apply _ (bookOriginalMomentIntervalExists c hc) _ hT⟩

theorem actual_book_angle_clock_parameter_smooth
    (U : Opens B) (hU : Nonempty U) (b : B) (c : ℝ) (hc : 0<c) :
    ContMDiffOn IV IS ∞ (actualBookAngleClockParameters (n:=n) U hU b c hc)
      (actualBookAngleClockParameters (n:=n) U hU b c hc).source := by
  let e := bookActualRestrictedInverseBaseChart (n:=n) U hU b
  let a := (actualBookOpenTurn.openPartialHomeomorphSubtypeCoe bookOriginalTurnExists).symm
  let t := ((nativeMomentInterval c).openPartialHomeomorphSubtypeCoe
    (bookOriginalMomentIntervalExists c hc)).symm
  let g := (e.prod a).prod t
  let l := bookAmbientAngleClockCoordinates n
  let L := l.toHomeomorph.toOpenPartialHomeomorph
  have hE : ContMDiffOn IE IE ∞ e e.source := book_actual_restricted_base_chart_smooth (n:=n) U hU b
  have hA : ContMDiffOn IR IR ∞ a a.source := by
    change ContMDiffOn IR IR ∞ a ((actualBookOpenTurn.openPartialHomeomorphSubtypeCoe bookOriginalTurnExists).target)
    rw [Opens.openPartialHomeomorphSubtypeCoe_target]
    exact book_open_chart_inverse_subtype_smooth _ bookOriginalTurnExists
  have hT : ContMDiffOn IR IR ∞ t t.source := by
    change ContMDiffOn IR IR ∞ t (((nativeMomentInterval c).openPartialHomeomorphSubtypeCoe
      (bookOriginalMomentIntervalExists c hc)).target)
    rw [Opens.openPartialHomeomorphSubtypeCoe_target]
    exact book_open_chart_inverse_subtype_smooth _ (bookOriginalMomentIntervalExists c hc)
  have hG : ContMDiffOn IS IS ∞ g g.source := (hE.prodMap hA).prodMap hT
  let B₀ : V→L[ℝ] E := (ContinuousLinearMap.fst ℝ E ℝ).comp
    ((ContinuousLinearMap.fst ℝ (E×ℝ) ℝ).comp l.toContinuousLinearMap)
  let A₀ : V→L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ E ℝ).comp
    ((ContinuousLinearMap.fst ℝ (E×ℝ) ℝ).comp l.toContinuousLinearMap)
  let T₀ : V→L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (E×ℝ) ℝ).comp l.toContinuousLinearMap
  have hB₀ : ContMDiff IV IE ∞ B₀ := B₀.contDiff.contMDiff
  have hA₀ : ContMDiff IV IR ∞ A₀ := A₀.contDiff.contMDiff
  have hT₀ : ContMDiff IV IR ∞ T₀ := T₀.contDiff.contMDiff
  have hL : ContMDiff IV IS ∞ l := (hB₀.prodMk hA₀).prodMk hT₀
  intro x hx
  change ContMDiffWithinAt IV IS ∞ (L.trans g) (L.trans g).source x
  change x∈(L.trans g).source at hx
  rw [OpenPartialHomeomorph.trans_source] at hx
  exact ((hG.contMDiffAt (g.open_source.mem_nhds hx.2)).comp x hL.contMDiffAt).contMDiffWithinAt

#print axioms book_actual_principal_base_domain_open
#print axioms book_actual_restricted_base_chart_apply
#print axioms actual_book_angle_clock_parameter_source
#print axioms actual_book_angle_clock_parameter_apply
#print axioms actual_book_angle_clock_parameter_smooth
end CannasHarness.Smooth.Ch30BookCircle
