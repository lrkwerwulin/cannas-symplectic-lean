import CannasHarness.Chapter29ActualBoundaryPivotEquivariant
import CannasHarness.Chapter29ActualBoundaryPivotDiffeomorph
import CannasHarness.Chapter29ActualBoundaryPivotSymplectic
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
open scoped Manifold ContDiff
namespace ActualBoundaryNativeChartRawAudit
open CannasHarness.Smooth
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29BookUnitPeriod
open CannasHarness.Chapter29BookResidualNormalization
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
open CannasHarness.Chapter29ActualBoundaryPivotMarking
open CannasHarness.Chapter29ActualBoundaryPivotEquivariant
open CannasHarness.Chapter29ActualBoundaryPivotSmoothSection
open CannasHarness.Chapter29ActualBoundarySmoothGaugeRead
open CannasHarness.Chapter29ActualBoundaryPivotDiffeomorph
open CannasHarness.Chapter29ActualBoundaryPivotSymplectic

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
local notation "X0" => Fin n→ℂ
local notation "A0" => S.indices→ℂ
local notation "TR" => Fin n→Circle
local notation "HR" => CircleProductModel (Fin n)
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "WC" => actualBoundaryPivotComplexOpens Gamma normal bounds Z0 R0 h0 P S B
local notation "VQ" => actualBoundaryPivotQuotientOpens Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "W" => actualBoundaryPivotWindow Gamma normal bounds Z0 R0 h0 P S B
local notation "M" => actualBoundaryPivotMoment Gamma normal bounds Z0 R0 h0 P S B
local notation "fill" => actualBoundaryPivotFill Gamma normal bounds Z0 R0 h0 P S B
local notation "secZ" => actualBoundaryPivotZeroSection Gamma normal bounds Z0 R0 h0 P S B
local notation "secQ" => actualBoundaryQuotientSection Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "rotate" => actualBoundaryPivotRotate Gamma normal bounds Z0 R0 h0 P S B
local notation "emb" => actualBoundaryPivotPhaseEmbed Gamma normal bounds P S B
local notation "pr" => actualBoundaryPivotTorusProjection Gamma normal bounds P S B
local notation "mark" => actualBoundaryPivotResidualMarking Gamma normal bounds P S hCompact q hq hPrim hCharts B
local notation "act" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "RB" => actualPeriodBasisRealExtension Gamma Z0 R0 h0 B.pivot.basis
local notation "expB" => actualBookResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "FM" => actualBoundaryAmbientGaugeRead Gamma normal bounds P S B
local notation "O" => actualBoundaryAmbientNonzeroWindow Gamma normal bounds P S B
local notation "readQ" => actualBoundaryQuotientRead Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "diffeo" => actualBoundaryPivotQuotientDiffeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "Echart" => actualBoundaryPivotQuotientHomeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "omegaB" => actualBookReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

example (t : TR) : pr (emb t)=t := actualBoundaryPivotTorusProjection_embed Gamma normal bounds P S B t
example : TR≃ₜ*TR := actualBoundaryPivotResidualTopologicalMarking Gamma normal bounds P S hCompact q hq hPrim hCharts B
example :
    letI := standardCircleProductChartedSpace (Fin n)
    ContMDiff 𝓘(ℝ,HR) 𝓘(ℝ,HR) ∞ mark :=
  actualBoundaryPivotResidualMarking_contMDiff Gamma normal bounds P S hCompact q hq hPrim hCharts B
example :
    letI := standardCircleProductChartedSpace (Fin n)
    ContMDiff 𝓘(ℝ,HR) 𝓘(ℝ,HR) ∞ (mark).symm :=
  actualBoundaryPivotResidualMarking_inverse_contMDiff Gamma normal bounds P S hCompact q hq hPrim hCharts B
example (v : D) (t : ℝ) : mark (nativeProductExp (fun k : Fin n↦2*Real.pi*t*(RB).coord k v))=expB v t :=
  actualBoundaryPivotMarking_book_exp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B v t
example (g : TR) (w : W) : (secQ (rotate g w)).val=act (mark g) (secQ w).val :=
  actualBoundaryPivotQuotientSection_equivariant Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B g w
example (w : X0) (t : TR) : M (t•w)=M w :=
  actualBoundaryPivotMoment_phaseInvariant Gamma normal bounds Z0 R0 h0 P S B t w
example : ContDiffOn ℝ ∞ fill W :=
  actualBoundaryPivotFill_contDiffOn Gamma normal bounds Z0 R0 h0 P S B
example : ContDiffOn ℝ ∞ FM O :=
  actualBoundaryAmbientGaugeRead_contDiffOn Gamma normal bounds P S B
example (w : ℂ) (hw : w≠0) : ContDiffAt ℝ ∞ ambientPositivePhase w :=
  ambientPositivePhase_contDiffAt w hw
example :
    letI := (B0).chartedSpace
    ContMDiff 𝓘(ℝ,X0) 𝓘(ℝ,HZ) ∞ (fun w : WC↦secZ w) :=
  actualBoundaryPivotZeroSection_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts B
example :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ContMDiff 𝓘(ℝ,X0) 𝓘(ℝ,HQ) ∞ (fun w : WC↦(show VQ from secQ w)) :=
  actualBoundaryPivotQuotientSection_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
example :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ContMDiff 𝓘(ℝ,HQ) 𝓘(ℝ,X0) ∞ (fun b : VQ↦(show WC from readQ b)) :=
  actualBoundaryQuotientRead_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
example :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    VQ≃ₘ⟮𝓘(ℝ,HQ),𝓘(ℝ,X0)⟯WC := diffeo
example :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    (diffeo).toHomeomorph=Echart :=
  actualBoundaryPivotQuotientDiffeomorph_homeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
example (w : WC) (u : X0) (i : NN) :
    ((mfderiv 𝓘(ℝ,X0) 𝓘(ℝ,A0) (fun y : WC↦fill y.val) w u) i.val).im=0 :=
  actualBoundaryFill_nonpivot_native_derivative_im Gamma normal bounds Z0 R0 h0 P S B w u i
example :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    Form.pullback (E:=X0) (fun w : WC↦pi0 (secZ w)) (omegaB).form=
      (2*Real.pi)⁻¹ • Form.pullback (E:=X0) (fun w : WC↦w.val) (actualPivotStandardTupleForm n) :=
  actualBoundaryPivotBookForm_pullback Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B

-- A true negative (and not merely nonnegative) character calibration.
theorem negative_phase_calibration (t : Circle) :
    signedPhasePolynomial (-2 : ℤ) (t : ℂ)=((t^(-2 : ℤ) : Circle) : ℂ) :=
  signedPhasePolynomial_circle _ t

-- In a genuine smooth chart on the same Q, literal vanishing of an
-- original pivot occurs precisely when the original moment wall is met.
theorem native_chart_wall_calibration (b : VQ) (k : Fin n) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ((diffeo) b).val k=0↔
      actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b.val
        (normal (B.pivot.index k).val).val=bounds (B.pivot.index k).val := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  have h := actualBoundaryPivotQuotientHomeomorph_moment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B b k
  change (Echart b).val k=0↔_
  constructor
  · intro hp
    rw [hp,Complex.normSq_zero] at h
    linarith
  · intro hm
    apply Complex.normSq_eq_zero.mp
    linarith
end ActualBoundaryNativeChartRawAudit

#print axioms CannasHarness.Chapter29ActualBoundaryPivotDiffeomorph.actualBoundaryQuotientRead_contMDiff_ambient
#print axioms CannasHarness.Chapter29ActualBoundaryPivotDiffeomorph.actualBoundaryQuotientRead_contMDiff
#print axioms CannasHarness.Chapter29ActualBoundaryPivotDiffeomorph.actualBoundaryPivotQuotientDiffeomorph
#print axioms CannasHarness.Chapter29ActualBoundaryPivotDiffeomorph.actualBoundaryPivotQuotientDiffeomorph_homeomorph
#print axioms CannasHarness.Chapter29ActualBoundaryPivotEquivariant.actualBoundaryPivotMoment_phaseInvariant
#print axioms CannasHarness.Chapter29ActualBoundaryPivotEquivariant.actualBoundaryPivotRotate
#print axioms CannasHarness.Chapter29ActualBoundaryPivotEquivariant.actualBoundaryPivotFill_equivariant
#print axioms CannasHarness.Chapter29ActualBoundaryPivotEquivariant.actualBoundaryPivotZeroSection_equivariant
#print axioms CannasHarness.Chapter29ActualBoundaryPivotEquivariant.actualBoundaryPivotQuotientSection_equivariant
#print axioms CannasHarness.Chapter29ActualBoundaryPivotEquivariant.actualBoundaryPivotMarking_column
#print axioms CannasHarness.Chapter29ActualBoundaryPivotEquivariant.actualBoundaryPivotMarking_book_exp
#print axioms CannasHarness.Chapter29ActualBoundaryPivotMarking.actualBoundaryPivotPhaseEmbed
#print axioms CannasHarness.Chapter29ActualBoundaryPivotMarking.actualBoundaryPivotPhaseEmbed_pivot
#print axioms CannasHarness.Chapter29ActualBoundaryPivotMarking.actualBoundaryPivotPhaseEmbed_nonpivot
#print axioms CannasHarness.Chapter29ActualBoundaryPivotMarking.actualBoundaryPivotTorusProjection
#print axioms CannasHarness.Chapter29ActualBoundaryPivotMarking.actualBoundaryPivotTorusProjection_embed
#print axioms CannasHarness.Chapter29ActualBoundaryPivotMarking.actualBoundaryPivotTorusProjection_kernel
#print axioms CannasHarness.Chapter29ActualBoundaryPivotMarking.actualBoundaryPivotTorusProjection_same_kernel
#print axioms CannasHarness.Chapter29ActualBoundaryPivotMarking.actualBoundaryPivotResidualMarking
#print axioms CannasHarness.Chapter29ActualBoundaryPivotMarking.actualBoundaryPivotPhaseEmbed_contMDiff
#print axioms CannasHarness.Chapter29ActualBoundaryPivotMarking.actualBoundaryPivotTorusProjection_contMDiff
#print axioms CannasHarness.Chapter29ActualBoundaryPivotMarking.actualBoundaryPivotResidualMarking_contMDiff
#print axioms CannasHarness.Chapter29ActualBoundaryPivotMarking.actualBoundaryPivotResidualMarking_inverse_contMDiff
#print axioms CannasHarness.Chapter29ActualBoundaryPivotMarking.actualBoundaryPivotResidualTopologicalMarking
#print axioms CannasHarness.Chapter29ActualBoundaryPivotSmoothSection.actualBoundaryPivotComplexOpens
#print axioms CannasHarness.Chapter29ActualBoundaryPivotSmoothSection.actualBoundaryPivotQuotientOpens
#print axioms CannasHarness.Chapter29ActualBoundaryPivotSmoothSection.actualBoundaryPivotFill_contDiffOn
#print axioms CannasHarness.Chapter29ActualBoundaryPivotSmoothSection.actualBoundaryPivotFill_contMDiff_open
#print axioms CannasHarness.Chapter29ActualBoundaryPivotSmoothSection.actualBoundaryPivotZeroSection_contMDiff
#print axioms CannasHarness.Chapter29ActualBoundaryPivotSmoothSection.actualBoundaryPivotSectionToQuotient_contMDiff
#print axioms CannasHarness.Chapter29ActualBoundaryPivotSmoothSection.actualBoundaryPivotQuotientSection_contMDiff
#print axioms CannasHarness.Chapter29ActualBoundaryPivotSymplectic.actualPivotStandardTupleForm
#print axioms CannasHarness.Chapter29ActualBoundaryPivotSymplectic.actualPivotStandardTupleForm_eval
#print axioms CannasHarness.Chapter29ActualBoundaryPivotSymplectic.actualBoundaryFill_pivot_native_derivative
#print axioms CannasHarness.Chapter29ActualBoundaryPivotSymplectic.actualBoundaryFill_nonpivot_native_derivative_im
#print axioms CannasHarness.Chapter29ActualBoundaryPivotSymplectic.actualBoundaryFill_native_standard_tensor
#print axioms CannasHarness.Chapter29ActualBoundaryPivotSymplectic.actualBoundaryPivotBookForm_eval
#print axioms CannasHarness.Chapter29ActualBoundaryPivotSymplectic.actualBoundaryPivotBookForm_pullback
#print axioms CannasHarness.Chapter29ActualBoundarySmoothGaugeRead.signedPhasePolynomial
#print axioms CannasHarness.Chapter29ActualBoundarySmoothGaugeRead.signedPhasePolynomial_contDiff
#print axioms CannasHarness.Chapter29ActualBoundarySmoothGaugeRead.signedPhasePolynomial_circle
#print axioms CannasHarness.Chapter29ActualBoundarySmoothGaugeRead.ambientPositivePhase
#print axioms CannasHarness.Chapter29ActualBoundarySmoothGaugeRead.ambientPositivePhase_contDiffAt
#print axioms CannasHarness.Chapter29ActualBoundarySmoothGaugeRead.actualBoundaryAmbientNonzeroWindow
#print axioms CannasHarness.Chapter29ActualBoundarySmoothGaugeRead.actualBoundaryAmbientNonzeroWindow_open
#print axioms CannasHarness.Chapter29ActualBoundarySmoothGaugeRead.actualBoundaryAmbientGaugeRead
#print axioms CannasHarness.Chapter29ActualBoundarySmoothGaugeRead.actualBoundaryAmbientGaugeRead_contDiffOn
#print axioms CannasHarness.Chapter29ActualBoundarySmoothGaugeRead.actualBoundaryPivotGaugeRead_ambient
#print axioms ActualBoundaryNativeChartRawAudit.negative_phase_calibration
#print axioms ActualBoundaryNativeChartRawAudit.native_chart_wall_calibration
