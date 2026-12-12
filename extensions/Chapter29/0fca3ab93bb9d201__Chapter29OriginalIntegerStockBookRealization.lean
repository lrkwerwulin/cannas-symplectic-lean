import CannasHarness.Chapter29OriginalIntegerBookRealization
import CannasHarness.Chapter29BookFixedStockAction
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29OriginalIntegerStockBookRealization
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

/-- Same original book quotient, with the action now genuinely on the
fixed stock standard-angle torus rather than a pivot-marked copy. -/
def actualOriginalIntegerStockAction :
    letI := CSN0
    letI := (LV0).chartedSpace
    letI := CSQ0
    letI := standardCircleProductChartedSpace (Fin n)
    SmoothAction HR0 TR0 HQ0 QQ0 :=
  actualBookFixedStockAction Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
local notation "psiS" => actualOriginalIntegerStockAction vertices hV B length hLength hEdges hP

def actualOriginalIntegerStockNativeMoment : QQ0→HR0→L[ℝ]ℝ :=
  actualBookFixedStockMoment Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
local notation "muS" => actualOriginalIntegerStockNativeMoment vertices hV B length hLength hEdges hP

/-- Literal moment COORDINATES in the original R^n ambient space. -/
def actualOriginalIntegerStockMomentCoordinates (b : QQ0) : RealEdgeVector n :=
  (actualStandardCovectorDot).symm (mu0 b)
local notation "mom" => actualOriginalIntegerStockMomentCoordinates vertices hV B length hLength hEdges hP

theorem actualOriginalIntegerStockMomentCoordinates_image :
    Set.range mom=convexHull ℝ vertices := by
  change Set.range ((actualStandardCovectorDot).symm∘mu0)=_
  rw [Set.range_comp,
    actualOriginalResidualMoment_image Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH]
  change (actualStandardCovectorDot).symm '' (actualStandardCovectorDot '' convexHull ℝ vertices)=_
  rw [Set.image_image]
  have h : (fun x : RealEdgeVector n↦(actualStandardCovectorDot).symm (actualStandardCovectorDot x))=id :=
    funext (fun x↦(actualStandardCovectorDot).symm_apply_apply x)
  rw [h,Set.image_id]

theorem actualOriginalIntegerStockMoment_pairing (b : QQ0) (v : RealEdgeVector n) :
    muS b (genS v)=∑i : Fin n,mom b i*v i := by
  rw [show muS b (genS v)=mu0 b v from
    actualBookFixedStockMoment_calibration Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH b v]
  have h : actualStandardCovectorDot (mom b)=mu0 b := (actualStandardCovectorDot).apply_symm_apply (mu0 b)
  exact (congrArg (fun ell : RealEdgeVector n→L[ℝ]ℝ↦ell v) h).symm.trans
    (actualStandardCovectorDot_value (mom b) v)

/-- The fixed input marking is literally the textbook coordinate flow,
not merely some exponent with the same period kernel. -/
theorem actualStandardBookStockExp_value (v : RealEdgeVector n) (t : ℝ) (i : Fin n) :
    fixedBookStockExp R0 v t i=Circle.exp (2*Real.pi*t*v i) := by
  change Circle.exp (2*Real.pi*t*(R0).coord i v)=_
  rw [Basis.coord_apply,Pi.basisFun_repr]

include hV hLength hEdges hP in
/-- The fixed-stock standard lattice realization branch. All geometry is
internally determined by the raw finite-V complete integer-edge input.
The full arbitrary-original comparison/uniqueness is not part of this
output. -/
theorem actual_original_integer_stock_book_realization :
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
      (∀b : QQ0,∀v : RealEdgeVector n,muS b (genS v)=∑i : Fin n,mom b i*v i) := by
  letI := CSN0
  letI := (LV0).chartedSpace
  letI := CSQ0
  letI := IM0
  letI := standardCircleProductChartedSpace (Fin n)
  letI := standardCircleProductLieGroup (Fin n)
  obtain ⟨hC,hPC,hT2,hSC,hDim,_⟩ := actual_original_integer_book_realization vertices hV B length hLength hEdges hP
  exact ⟨hC,hPC,hT2,hSC,hDim,
    actualBookFixedStockAction_isHamiltonian Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH,
    actualBookFixedStockMoment_isMomentMap Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH,
    actualBookFixedStockAction_injective Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH,
    fixedBookStockGenerator_bijective Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH,
    actualOriginalIntegerStockMomentCoordinates_image vertices hV B length hLength hEdges hP,
    actualOriginalIntegerStockMoment_pairing vertices hV B length hLength hEdges hP⟩
end CannasHarness.Chapter29OriginalIntegerStockBookRealization
