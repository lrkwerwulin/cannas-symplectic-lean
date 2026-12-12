import CannasHarness.Chapter28OriginalInputSelectedFacets
import CannasHarness.Chapter29ActualBookPeriodLattice
import CannasHarness.Chapter29BookResidualNormalization
import CannasHarness.Chapter29OriginalResidualEffective
import CannasHarness.Chapter29OriginalReducedDimension
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalIntegerBookRealization
open CannasHarness.Smooth
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28IntegerEdgesActualNormalGerms
open CannasHarness.Chapter28RealEdgeBasisFiniteHalfspaces
open CannasHarness.Chapter28StandardLatticeCovectorTransport
open CannasHarness.Chapter28OriginalIntegerConstructionInput
open CannasHarness.Chapter28OriginalInputSelectedFacets
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter28StrictSelectedFacet
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29BookUnitPeriod
open CannasHarness.Chapter29BookResidualNormalization
open CannasHarness.Chapter29OriginalLevelPathConnected
open CannasHarness.Chapter29OriginalStrictMomentPoint
open CannasHarness.Chapter29OriginalResidualEffective
open CannasHarness.Chapter29OriginalReducedDimension
open CannasHarness.Chapter29ActualBookPeriodLattice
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
local notation "II" => ActualFiniteVNormalIndex vertices n
local notation "Z0" => actualStandardLatticeBasis (Pi.basisFun ℤ (Fin n))
local notation "R0" => Pi.basisFun ℝ (Fin n)
local notation "h0" => actualStandardPeriodBasis_compatible (n:=n)
local notation "CAP" => actualOriginalIntegerCovectorCarrier_compact vertices hV
local notation "PR" => actualOriginalInput_selected_primitive vertices hV B length hLength hEdges hP
local notation "HH" => actualOriginalIntegerCovectorCarrier_hCharts vertices hV B length hLength hEdges

/-- Internally chosen genuine original point;no basepoint of the
native level/quotient or local normal form is input. -/
def actualOriginalInputCovectorBasepoint : RealEdgeVector n→L[ℝ]ℝ :=
  actualStandardCovectorDot (Classical.choose hP)

theorem actualOriginalInputCovectorBasepoint_mem :
    actualOriginalInputCovectorBasepoint vertices hP∈PP :=
  ⟨Classical.choose hP,Classical.choose_spec hP,rfl⟩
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
local notation "psi0" => actualResidualTorusSmoothAction Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
local notation "omega0" => actualBookReducedSymplecticForm Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
local notation "mu0" => actualOriginalResidualMoment Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
local notation "muNative0" => actualBookResidualNativeMoment Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
local notation "gen0" => actualBookResidualNativeGenerator Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
local notation "exp0" => actualBookResidualParameterExp Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH

/-- The actual ORIGINAL orbit quotient and native tangent MODEL
are now completely determined from original integer-edge input. -/
abbrev actualOriginalIntegerRealizationSpace := QQ0
abbrev actualOriginalIntegerRealizationModel := HQ0

include hV hLength hEdges hP in
/-- Genuine selected facets:actual exposed faces,actual codimension1,
and literal full ambient supporting-hyperplane germs. A true strict
feasible point is internally constructed,not assumed. Existing facet
geometry is reused at the newly DERIVED original construction inputs. -/
theorem actual_original_integer_selected_facets :
    Function.Injective (fun i : (SS).indices↦selectedGlobalFacet
      (actualOriginalNormalEvaluation Gamma0 NN) cc PP i.val)∧
    ∀i∈(SS).indices,
      IsExposed ℝ PP (selectedGlobalFacet (actualOriginalNormalEvaluation Gamma0 NN) cc PP i)∧
      Module.finrank ℝ (vectorSpan ℝ (selectedGlobalFacet (actualOriginalNormalEvaluation Gamma0 NN) cc PP i))+1=n∧
      ∃p : RealEdgeVector n→L[ℝ]ℝ,p∈PP∧∃r : ℝ,0<r∧
        selectedGlobalFacet (actualOriginalNormalEvaluation Gamma0 NN) cc PP i∩Metric.ball p r=
          {x : RealEdgeVector n→L[ℝ]ℝ | x (NN i).val=cc i}∩Metric.ball p r := by
  letI := actualFiniteVNormalIndexFintype (n:=n) vertices hV
  obtain ⟨x,hx⟩ := actualOriginalCarrier_interior_nonempty Gamma0 NN cc PP SS CAP q0 hq0 HH
  have hStrict := actual_interior_point_strict_on_selected (actualOriginalNormalEvaluation Gamma0 NN) cc PP SS x hx
  refine ⟨actual_selected_facets_injective (actualOriginalNormalEvaluation Gamma0 NN) cc PP SS x hStrict,?_⟩
  intro i hi
  have hDim : Module.finrank ℝ (RealEdgeVector n→L[ℝ]ℝ)=n := by
    have h := (actualBasisCovectorCoordinates (Pi.basisFun ℝ (Fin n))).toLinearEquiv.finrank_eq
    simpa using h
  refine ⟨actual_selected_facet_exposed (actualOriginalNormalEvaluation Gamma0 NN) cc PP SS i hi,?_,?_⟩
  · simpa only [hDim] using actual_selected_facet_dimension (actualOriginalNormalEvaluation Gamma0 NN) cc PP SS x hStrict i hi
  · obtain ⟨p,hp,hpStrict⟩ := exists_actual_selected_facet_point (actualOriginalNormalEvaluation Gamma0 NN) cc PP SS x hStrict i hi
    obtain ⟨r,hr,hGerm⟩ := actual_selected_facet_hyperplane_germ (actualOriginalNormalEvaluation Gamma0 NN) cc PP SS i p hpStrict
    exact ⟨p,hp.1,r,hr,hGerm⟩

include hV hLength hEdges hP in
/-- Actual standard-lattice EXISTENCE branch,not uniqueness:from ONLY
original finite-V and complete integer edge bases construct the SAME
compact connected Hausdorff second-countable native quotient manifold,
its genuine closed nondegenerate book-scaled form and effective smooth
Hamiltonian torus action. The original D* moment image is EXACTLY the
canonical dot image of original P;native moment calibration and the
unit-period kernel are stated explicitly,not silently rescaled. -/
theorem actual_original_integer_book_realization :
    letI := CSN0
    letI := standardCircleProductChartedSpace (Fin n)
    letI := (LV0).chartedSpace
    letI := CSQ0
    letI := standardCircleProductLieGroup (Fin n)
    letI := IM0
    CompactSpace QQ0∧PathConnectedSpace QQ0∧T2Space QQ0∧SecondCountableTopology QQ0∧
      Module.finrank ℝ HQ0=2*n∧
      (psi0).IsHamiltonian omega0∧IsMomentMap psi0 omega0 muNative0∧
      Function.Injective (fun t : TR0↦(psi0).action t)∧
      Set.range mu0=PP∧Function.Bijective gen0∧
      Function.Surjective (fun v : RealEdgeVector n↦exp0 v 1)∧
      (∀b : QQ0,∀v : RealEdgeVector n,muNative0 b (gen0 v)=mu0 b v)∧
      (∀v : RealEdgeVector n,exp0 v 1=1↔v∈Gamma0) := by
  letI := CSN0
  letI := standardCircleProductChartedSpace (Fin n)
  letI := (LV0).chartedSpace
  letI := CSQ0
  letI := standardCircleProductLieGroup (Fin n)
  letI := IM0
  refine ⟨actualOriginalZeroQuotientCompactSpace Gamma0 NN cc Z0 PP SS CAP,
    actualOriginalQuotient_pathConnectedSpace Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH,
    actualOriginalZeroQuotient_T2 Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH,
    actualOriginalZeroQuotient_secondCountable Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH,
    actualOriginalZeroQuotient_dimension Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH,
    actualBookResidualAction_isHamiltonian Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH,
    actualBookResidualNativeMoment_isMomentMap Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH,
    ?_,actualOriginalResidualMoment_image Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH,
    actualBookResidualNativeGenerator_bijective Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH,
    actualBookResidualParameterExp_time_one_surjective Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH,
    actualBookResidualNativeMoment_calibration Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH,
    actualBookResidualParameterExp_one_iff_original_lattice Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH⟩
  exact actualResidualTorusAction_injective Gamma0 NN cc Z0 PP SS CAP q0 hq0 PR HH
end CannasHarness.Chapter29OriginalIntegerBookRealization
