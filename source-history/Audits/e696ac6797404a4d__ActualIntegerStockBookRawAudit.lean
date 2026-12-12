import CannasHarness.Chapter29OriginalIntegerStockBookRealization
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
open scoped Manifold ContDiff
namespace ActualIntegerStockBookRawAudit
open CannasHarness.Chapter29OriginalIntegerStockBookRealization
open CannasHarness.Smooth
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28IntegerEdgesActualNormalGerms
open CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces
open CannasHarness.Chapter28StandardLatticeCovectorTransport
open CannasHarness.Chapter28OriginalIntegerConstructionInput
open CannasHarness.Chapter28OriginalInputSelectedFacets
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29BookResidualNormalization
open CannasHarness.Chapter29OriginalIntegerBookRealization
open CannasHarness.Chapter29IntegralBasisCircleMarking
open CannasHarness.Chapter29BookFixedStockAction
variable {n : ℕ}
  (vertices : Set (RealEdgeVector n)) (hV : vertices.Finite)
  (B : (p : ActualFiniteVVertex vertices)→Basis (Fin n) ℤ (IntegerEdgeVector n))
  (length : ActualFiniteVVertex vertices→Fin n→ℝ) (hLength : ∀p i,0<length p i)
  (hEdges : ∀p : ActualFiniteVVertex vertices,
    HasActualCompleteIntegerEdgeBasis vertices p.val (B p) (length p))
  (hP : (convexHull ℝ vertices).Nonempty)
local notation "Gamma0" => actualStandardPeriodLattice (n:=n)
local notation "NN" => actualOriginalIntegerLatticeNormal vertices B
local notation "cc" => actualOriginalIntegerLatticeBound vertices B
local notation "PP" => actualOriginalIntegerCovectorCarrier vertices
local notation "SS" => actualOriginalInputFacetSelection vertices hV B length hLength hEdges hP
local notation "Z0" => actualStandardLatticeBasis (Pi.basisFun ℤ (Fin n))
local notation "R0" => Pi.basisFun ℝ (Fin n)
local notation "h0" => actualStandardPeriodBasis_compatible (n:=n)
local notation "CAP" => actualOriginalIntegerCovectorCarrier_compact vertices hV
local notation "PR" => actualOriginalInput_selected_primitive vertices hV B length hLength hEdges hP
local notation "HH" => actualOriginalIntegerCovectorCarrier_hCharts vertices hV B length hLength hEdges
local notation "q0" => actualOriginalInputCovectorBasepoint vertices hP
local notation "hq0" => actualOriginalInputCovectorBasepoint_mem vertices hP
local notation "HN0" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma0 NN cc PP SS CAP q0 hq0 PR HH)
local notation "HZ0" => ActualKernelLevelModel Gamma0 NN (SS).indices
local notation "HQ0" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ0-Module.finrank ℝ HN0))
local notation "QQ0" => ActualOriginalZeroOrbitQuotient Gamma0 NN cc Z0 PP SS
local notation "CSN0" => actualOriginalKernelChartedSpace Gamma0 NN Z0 cc PP SS CAP q0 hq0 PR HH
local notation "LV0" => actualOriginalKernelZeroManifold Gamma0 NN cc Z0 R0 h0 PP SS CAP PR HH
local notation "CSQ0" => actualOriginalZeroQuotientChartedSpace Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
local notation "IM0" => actualOriginalZeroQuotientIsManifold Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
local notation "TR0" => Fin n→Circle
local notation "HR0" => CircleProductModel (Fin n)
local notation "omega0" => actualBookReducedSymplecticForm Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
local notation "mu0" => actualOriginalResidualMoment Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
local notation "genS" => fixedBookStockGenerator R0


local notation "psiS" => actualOriginalIntegerStockAction vertices hV B length hLength hEdges hP
local notation "muS" => actualOriginalIntegerStockNativeMoment vertices hV B length hLength hEdges hP
local notation "mom" => actualOriginalIntegerStockMomentCoordinates vertices hV B length hLength hEdges hP
local notation "BZ" => (CannasHarness.Chapter29OriginalKernelPivotData.actualOriginalNormalPivotData Gamma0 NN cc PP SS CAP q0 hq0 PR HH).basis
local notation "RR" => actualResidualRealBasis Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
local notation "rho" => integralBasisCircleMap Gamma0 Z0 BZ
local notation "expB" => CannasHarness.Chapter29BookUnitPeriod.actualBookResidualParameterExp Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH

example (v : RealEdgeVector n) (t : ℝ) (i : Fin n) :
    fixedBookStockExp R0 v t i=Circle.exp (2*Real.pi*t*v i) :=
  actualStandardBookStockExp_value v t i
example (v : RealEdgeVector n) (t : ℝ) : rho (fixedBookStockExp R0 v t)=expB v t :=
  fixedBookStockExp_calibration Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH v t
example :
    letI := standardCircleProductChartedSpace (Fin n)
    ContMDiff 𝓘(ℝ,HR0) 𝓘(ℝ,HR0) ∞ rho :=
  integralBasisCircleMap_contMDiff Gamma0 Z0 BZ
example :
    letI := standardCircleProductChartedSpace (Fin n)
    Function.Bijective genS :=
  fixedBookStockGenerator_bijective Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
example :
    letI := CSN0
    letI := (LV0).chartedSpace
    letI := CSQ0
    letI := standardCircleProductChartedSpace (Fin n)
    Function.Injective (fun t : TR0↦(psiS).action t) :=
  actualBookFixedStockAction_injective Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
example :
    letI := CSN0
    letI := (LV0).chartedSpace
    letI := CSQ0
    letI := IM0
    letI := standardCircleProductChartedSpace (Fin n)
    letI := standardCircleProductLieGroup (Fin n)
    (psiS).IsHamiltonian omega0 :=
  actualBookFixedStockAction_isHamiltonian Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
example :
    letI := CSN0
    letI := (LV0).chartedSpace
    letI := CSQ0
    letI := IM0
    letI := standardCircleProductChartedSpace (Fin n)
    letI := standardCircleProductLieGroup (Fin n)
    IsMomentMap psiS omega0 muS :=
  actualBookFixedStockMoment_isMomentMap Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
example (b : QQ0) (v : RealEdgeVector n) :
    muS b (genS v)=∑i : Fin n,mom b i*v i :=
  actualOriginalIntegerStockMoment_pairing vertices hV B length hLength hEdges hP b v
example : Set.range mom=convexHull ℝ vertices :=
  actualOriginalIntegerStockMomentCoordinates_image vertices hV B length hLength hEdges hP
example :
    letI := CSN0
    letI := (LV0).chartedSpace
    letI := CSQ0
    letI := IM0
    letI := standardCircleProductChartedSpace (Fin n)
    letI := standardCircleProductLieGroup (Fin n)
    CompactSpace QQ0∧PathConnectedSpace QQ0∧T2Space QQ0∧SecondCountableTopology QQ0∧
      Module.finrank ℝ HQ0=2*n∧(psiS).IsHamiltonian omega0∧IsMomentMap psiS omega0 muS∧
      Function.Injective (fun t : TR0↦(psiS).action t)∧Function.Bijective genS∧
      Set.range mom=convexHull ℝ vertices∧
      (∀b : QQ0,∀v : RealEdgeVector n,muS b (genS v)=∑i : Fin n,mom b i*v i) :=
  actual_original_integer_stock_book_realization vertices hV B length hLength hEdges hP

-- The prescribed Euclidean frame detects every literal moment coordinate.
theorem actual_moment_on_stock_basis (b : QQ0) (k : Fin n) :
    muS b (genS (R0 k))=mom b k := by
  rw [actualOriginalIntegerStockMoment_pairing]
  simp [Pi.basisFun_apply,Pi.single_apply]
end ActualIntegerStockBookRawAudit

#print axioms CannasHarness.Chapter29BookFixedStockAction.fixedBookStockExp
#print axioms CannasHarness.Chapter29BookFixedStockAction.fixedBookStockExp_zero
#print axioms CannasHarness.Chapter29BookFixedStockAction.fixedBookStockExp_contMDiff
#print axioms CannasHarness.Chapter29BookFixedStockAction.fixedBookStockExp_calibration
#print axioms CannasHarness.Chapter29BookFixedStockAction.fixedBookStockGenerator
#print axioms CannasHarness.Chapter29BookFixedStockAction.fixedBookStockGenerator_push
#print axioms CannasHarness.Chapter29BookFixedStockAction.fixedBookStockGenerator_bijective
#print axioms CannasHarness.Chapter29BookFixedStockAction.actualBookFixedStockAction
#print axioms CannasHarness.Chapter29BookFixedStockAction.actualBookFixedStockMoment
#print axioms CannasHarness.Chapter29BookFixedStockAction.actualBookFixedStockMoment_calibration
#print axioms CannasHarness.Chapter29BookFixedStockAction.actualBookFixedStockMoment_isMomentMap
#print axioms CannasHarness.Chapter29BookFixedStockAction.actualBookFixedStockAction_isHamiltonian
#print axioms CannasHarness.Chapter29BookFixedStockAction.actualBookFixedStockAction_injective
#print axioms CannasHarness.Chapter29IntegralBasisCircleMarking.integralBasisCircleMap
#print axioms CannasHarness.Chapter29IntegralBasisCircleMarking.basedNativeCircleExp
#print axioms CannasHarness.Chapter29IntegralBasisCircleMarking.integralBasisCircleMap_real_column
#print axioms CannasHarness.Chapter29IntegralBasisCircleMarking.integralBasisCircleMap_exp
#print axioms CannasHarness.Chapter29IntegralBasisCircleMarking.basedNativeCircleExp_surjective
#print axioms CannasHarness.Chapter29IntegralBasisCircleMarking.integralBasisCircleEquiv
#print axioms CannasHarness.Chapter29IntegralBasisCircleMarking.integralBasisCircleMap_contMDiff
#print axioms CannasHarness.Chapter29IntegralBasisCircleMarking.integralBasisCircleTopologicalEquiv
#print axioms CannasHarness.Chapter29IntegralBasisCircleMarking.integralBasisCircleDiffeomorph
#print axioms CannasHarness.Chapter29IntegralBasisCircleMarking.integralBasisCircleLieEquiv
#print axioms CannasHarness.Chapter29IntegralBasisCircleMarking.integralBasisCircleLieEquiv_actual_derivative
#print axioms CannasHarness.Chapter29OriginalIntegerStockBookRealization.actualOriginalIntegerStockAction
#print axioms CannasHarness.Chapter29OriginalIntegerStockBookRealization.actualOriginalIntegerStockNativeMoment
#print axioms CannasHarness.Chapter29OriginalIntegerStockBookRealization.actualOriginalIntegerStockMomentCoordinates
#print axioms CannasHarness.Chapter29OriginalIntegerStockBookRealization.actualOriginalIntegerStockMomentCoordinates_image
#print axioms CannasHarness.Chapter29OriginalIntegerStockBookRealization.actualOriginalIntegerStockMoment_pairing
#print axioms CannasHarness.Chapter29OriginalIntegerStockBookRealization.actualStandardBookStockExp_value
#print axioms CannasHarness.Chapter29OriginalIntegerStockBookRealization.actual_original_integer_stock_book_realization
#print axioms ActualIntegerStockBookRawAudit.actual_moment_on_stock_basis
