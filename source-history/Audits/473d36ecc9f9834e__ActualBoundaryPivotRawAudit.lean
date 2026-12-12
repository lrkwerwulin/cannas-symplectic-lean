import CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
open scoped Manifold ContDiff
namespace ActualBoundaryPivotRawAudit
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter29ActualBoundaryPivotGauge
open CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse
open CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
  {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
local notation "NN" => ActualBoundaryNonpivot Gamma normal bounds P S B
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "N0" => (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "U" => actualBoundaryLevelWindow Gamma normal bounds P S B
local notation "W" => actualBoundaryPivotWindow Gamma normal bounds Z0 R0 h0 P S B
local notation "M" => actualBoundaryPivotMoment Gamma normal bounds Z0 R0 h0 P S B
local notation "fill" => actualBoundaryPivotFill Gamma normal bounds Z0 R0 h0 P S B
local notation "gg" => actualBoundaryPositiveGauge Gamma normal bounds Z0 P S B
local notation "normZ" => actualBoundaryNormalizedLevelPoint Gamma normal bounds Z0 P S B
local notation "move" => actualBoundaryLevelWindowRotate Gamma normal bounds Z0 P S B
local notation "secZ" => actualBoundaryPivotZeroSection Gamma normal bounds Z0 R0 h0 P S B
local notation "readW" => actualBoundaryPivotGaugeRead Gamma normal bounds Z0 R0 h0 P S B
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "V" => actualBoundaryQuotientWindow Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "readQ" => actualBoundaryQuotientRead Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "secQ" => actualBoundaryQuotientSection Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "chart" => actualBoundaryPivotQuotientHomeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
example (x : D→L[ℝ]ℝ) (hx : x∈P) :
    Nonempty (ActualBoundaryPivotData (n:=n) Gamma normal bounds P S x) :=
  exists_actual_boundary_pivots Gamma normal bounds P S hCompact hPrim hCharts x hx
example (hx : xi∈P) (i : NN) : xi (normal i.val.val).val<bounds i.val.val :=
  actualBoundaryNonpivot_strict Gamma normal bounds P S B hx i
example : N0≃ₜ*(NN→Circle) := actualBoundaryPivotKernelHomeomorph Gamma normal bounds Z0 P S B
example (t : NN→Circle) (i : NN) :
    ((actualBoundaryPivotKernelHomeomorph Gamma normal bounds Z0 P S B).symm t).val i.val=t i :=
  actualBoundaryPivotKernelHomeomorph_inverse_nonpivot Gamma normal bounds Z0 P S B t i
example : ContDiff ℝ ∞ M := actualBoundaryPivotMoment_contDiff Gamma normal bounds Z0 R0 h0 P S B
example (hx : xi∈P) : ∃w : Fin n→ℂ,w∈W∧M w=xi :=
  actualBoundaryPivotWindow_has_original_value Gamma normal bounds Z0 R0 h0 P S B hx
example (w : W) (k : Fin n) : fill w.val (B.pivot.index k)=w.val k :=
  actualBoundaryPivotFill_pivot Gamma normal bounds Z0 R0 h0 P S B w.val k
example (w : W) (i : NN) : 0<(fill w.val i.val).re∧(fill w.val i.val).im=0 :=
  actualBoundaryPivotFill_nonpivot_positive Gamma normal bounds Z0 R0 h0 P S B w.val w.property i
example (w : W) (i : S.indices) : Complex.normSq ((secZ w).val i)=2*(bounds i.val-M w.val (normal i.val).val) :=
  actualBoundaryPivotFill_norms Gamma normal bounds Z0 R0 h0 P S B w.val w.property i
example : Continuous gg := actualBoundaryPositiveGauge_continuous Gamma normal bounds Z0 P S B
example (z : U) (g : N0) : gg (move g z)*g=gg z :=
  actualBoundaryPositiveGauge_mul_on_orbit Gamma normal bounds Z0 P S B g z
example (z : U) (g : N0) : readW (move g z)=readW z :=
  actualBoundaryPivotGaugeRead_orbit_invariant Gamma normal bounds Z0 R0 h0 P S B g z
example (z : U) : secZ (readW z)=normZ z :=
  actualBoundaryPivotZeroSection_gaugeRead Gamma normal bounds Z0 R0 h0 P S B z
example : IsOpen V ∧ IsOpen W := ⟨
  actualBoundaryQuotientWindow_open Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B,
  actualBoundaryPivotWindow_open Gamma normal bounds Z0 R0 h0 P S B⟩
example (z : Z) : pi0 z∈V↔z∈U :=
  actualBoundaryQuotientWindow_preimage_mem Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B z
example : IsQuotientMap ((V).restrictPreimage pi0) :=
  actualBoundaryQuotientProjection_isQuotientMap Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
example : V≃ₜW := chart
example (b : V) : secQ (readQ b)=b :=
  actualBoundaryQuotientSection_read Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B b
example (w : W) : muQ (secQ w).val=M w.val :=
  actualBoundaryQuotientSection_moment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B w
example (hx : xi∈P) (b : Q0) (hb : muQ b=xi) : b∈V :=
  actualBoundaryQuotientWindow_contains_fiber Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B hx b hb

-- Boundary calibration:these coordinates do not discard true active zeros.
theorem pivot_zero_iff_active (b : V) (k : Fin n) :
    (chart b).val k=0↔muQ b.val (normal (B.pivot.index k).val).val=bounds (B.pivot.index k).val := by
  have h := actualBoundaryPivotQuotientHomeomorph_moment Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B b k
  constructor
  · intro hz
    rw [hz,Complex.normSq_zero] at h
    linarith
  · intro he
    apply Complex.normSq_eq_zero.mp
    linarith

-- Universal entry with no pivot/slice data hypothesis:EVERY point on the
-- same canonical Q lies in one such literal chart of its WHOLE fiber.
theorem every_original_quotient_point_has_actual_pivot_window (b : Q0) :
    ∃B0 : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S (muQ b),
      ∀b' : Q0,muQ b'=muQ b→b'∈actualBoundaryQuotientWindow Gamma normal bounds Z0 R0 h0 P S
        hCompact q hq hPrim hCharts B0 := by
  have hb : muQ b∈P :=
    (congrArg (fun T : Set (D→L[ℝ]ℝ) ↦ muQ b∈T)
      (actualOriginalResidualMoment_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)).mp
        ⟨b,rfl⟩
  let C := actualBoundaryPivots Gamma normal bounds P S hCompact hPrim hCharts (muQ b) hb
  exact ⟨C,actualBoundaryQuotientWindow_contains_fiber Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts C hb⟩
end ActualBoundaryPivotRawAudit

#print axioms CannasHarness.Chapter29ActualBoundaryPivotData.ActualBoundaryPivotData
#print axioms CannasHarness.Chapter29ActualBoundaryPivotData.exists_actual_boundary_pivots
#print axioms CannasHarness.Chapter29ActualBoundaryPivotData.actualBoundaryPivots
#print axioms CannasHarness.Chapter29ActualBoundaryPivotData.ActualBoundaryNonpivot
#print axioms CannasHarness.Chapter29ActualBoundaryPivotData.actualBoundaryNonpivot_strict
#print axioms CannasHarness.Chapter29ActualBoundaryPivotData.actualBoundaryPivot_matrix_value
#print axioms CannasHarness.Chapter29ActualBoundaryPivotData.actualBoundaryPivotKernelHomeomorph
#print axioms CannasHarness.Chapter29ActualBoundaryPivotData.actualBoundaryPivotKernelHomeomorph_value
#print axioms CannasHarness.Chapter29ActualBoundaryPivotData.actualBoundaryPivotKernelHomeomorph_inverse_nonpivot
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualPositiveRadiusPhase
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualPositiveRadiusPhase_mul
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualPositiveRadiusPhase_of_positive
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualPositiveRadiusPhase_continuous
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualBoundaryLevelWindow
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualBoundaryLevelWindow_open
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualBoundaryLevelWindow_rotation
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualBoundaryLevelWindowRotate
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualBoundaryPositiveGauge
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualBoundaryPositiveGauge_continuous
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualBoundaryPositiveGauge_nonpivot
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualBoundaryNormalizedLevelPoint
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualBoundaryNormalizedLevelPoint_nonpivot
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualBoundaryPositiveGauge_mul_on_orbit
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualBoundaryNormalizedLevelPoint_orbit_invariant
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualBoundaryPivotZeroSection_mem_levelWindow
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGauge.actualBoundaryPositiveGauge_on_slice
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse.actualBoundaryNormalizedLevelPoint_continuous
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse.actualBoundaryPivotGaugeRead
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse.actualBoundaryPivotGaugeRead_continuous
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse.actualBoundaryPivotGaugeRead_orbit_invariant
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse.actualBoundaryPivotZeroSection_continuous
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse.actualBoundaryPivotGaugeRead_section
#print axioms CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse.actualBoundaryPivotZeroSection_gaugeRead
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotMoment
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotMoment_normal
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotMoment_eq_of_pivot_norms
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotMoment_contDiff
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotWindow
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotWindow_open
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotWindow_feasible
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotWindow_has_original_value
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotFill
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotFill_pivot
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotFill_nonpivot
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotFill_nonpivot_positive
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotFill_norms
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotZeroSection
#print axioms CannasHarness.Chapter29ActualBoundaryPivotOpenSlice.actualBoundaryPivotZeroSection_injective
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryQuotientWindow
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryQuotientWindow_open
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryQuotientWindow_preimage_mem
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryQuotientProjection_isQuotientMap
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryLevelWindowFromPreimage
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryQuotientRead
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryQuotientRead_projection
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryQuotientRead_continuous
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryQuotientSection
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryQuotientSection_continuous
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryQuotientRead_section
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryQuotientSection_read
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryPivotQuotientHomeomorph
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryQuotientSection_moment
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryPivotQuotientHomeomorph_moment
#print axioms CannasHarness.Chapter29ActualBoundaryPivotQuotientChart.actualBoundaryQuotientWindow_contains_fiber
#print axioms ActualBoundaryPivotRawAudit.pivot_zero_iff_active
#print axioms ActualBoundaryPivotRawAudit.every_original_quotient_point_has_actual_pivot_window
