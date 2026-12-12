import CannasHarness.Chapter29OriginalIntegerBookRealization
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace ActualOriginalIntegerBookRawAudit
open CannasHarness.Chapter29OriginalIntegerBookRealization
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

include hV hLength hEdges hP

example : q0∈PP := actualOriginalInputCovectorBasepoint_mem vertices hP
example : letI := CSN0;letI := (LV0).chartedSpace;ChartedSpace HQ0 QQ0 := CSQ0
example : letI := CSN0;letI := (LV0).chartedSpace;letI := CSQ0;IsManifold 𝓘(ℝ,HQ0) ∞ QQ0 := IM0
example : letI := CSN0;letI := (LV0).chartedSpace;letI := CSQ0;letI := IM0;SymplecticForm HQ0 QQ0 := omega0
example : letI := CSN0;letI := standardCircleProductChartedSpace (Fin n);letI := (LV0).chartedSpace;letI := CSQ0;
    SmoothAction (CircleProductModel (Fin n)) TR0 HQ0 QQ0 := psi0
example (v : RealEdgeVector n) : exp0 v 1=1↔v∈Gamma0 :=
  actualBookResidualParameterExp_one_iff_original_lattice Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH v
example : letI := standardCircleProductChartedSpace (Fin n);
    RealEdgeVector n≃L[ℝ]TangentSpace 𝓘(ℝ,CircleProductModel (Fin n)) (1 : TR0) :=
  actualBookResidualLieEquiv Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
example (v : RealEdgeVector n) : letI := standardCircleProductChartedSpace (Fin n);
    gen0 v=actualBookResidualLieEquiv Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH v :=
  actualBookResidualLieEquiv_generator Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH v
example : letI := standardCircleProductChartedSpace (Fin n);Function.Bijective gen0 :=
  actualBookResidualNativeGenerator_bijective Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH
example (g : TR0) : ∃v : RealEdgeVector n,exp0 v 1=g :=
  actualBookResidualParameterExp_time_one_surjective Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH g

-- Literal high-level ORIGINAL entry:NO H,hCharts,primitive,Omega,
-- action,normal form,quotient atlas or connectedness witness input.
example :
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
      (∀v : RealEdgeVector n,exp0 v 1=1↔v∈Gamma0) := actual_original_integer_book_realization vertices hV B length hLength hEdges hP

-- Genuine global facets with codimension and ambient hyperplane germs,
-- not an assumed strict feasible point or assumed facet-rank input.
example :
    Function.Injective (fun i : (SS).indices↦selectedGlobalFacet
      (actualOriginalNormalEvaluation Gamma0 NN) cc PP i.val)∧
    ∀i∈(SS).indices,
      IsExposed ℝ PP (selectedGlobalFacet (actualOriginalNormalEvaluation Gamma0 NN) cc PP i)∧
      Module.finrank ℝ (vectorSpan ℝ (selectedGlobalFacet (actualOriginalNormalEvaluation Gamma0 NN) cc PP i))+1=n∧
      ∃p : RealEdgeVector n→L[ℝ]ℝ,p∈PP∧∃r : ℝ,0<r∧
        selectedGlobalFacet (actualOriginalNormalEvaluation Gamma0 NN) cc PP i∩Metric.ball p r=
          {x : RealEdgeVector n→L[ℝ]ℝ | x (NN i).val=cc i}∩Metric.ball p r := actual_original_integer_selected_facets vertices hV B length hLength hEdges hP

example (b : QQ0) : letI := CSN0;letI := (LV0).chartedSpace;letI := CSQ0;letI := IM0;
    Module.finrank ℝ (TangentSpace 𝓘(ℝ,HQ0) b)=2*n :=
  actualOriginalZeroQuotient_tangent_dimension Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH b

-- Checked actual STANDARD original lattice unit direction,not just a
-- chosen unspecified integral frame,returns at literal unit time.
theorem actual_standard_lattice_unit_period (i : Fin n) : exp0 (R0 i) 1=1 := by
  apply (actualBookResidualParameterExp_one_iff_original_lattice Gamma0 NN cc Z0 R0 h0 PP SS CAP q0 hq0 PR HH (R0 i)).mpr
  rw [←actualStandardPeriodBasis_compatible i]
  exact (Z0 i).property
end ActualOriginalIntegerBookRawAudit

#print axioms CannasHarness.Chapter29ActualBookPeriodLattice.actual_lattice_mem_iff_real_coordinates_integer
#print axioms CannasHarness.Chapter29ActualBookPeriodLattice.actualBookResidualParameterExp_one_iff_original_lattice
#print axioms CannasHarness.Chapter29ActualBookPeriodLattice.actualBookResidualLieEquiv
#print axioms CannasHarness.Chapter29ActualBookPeriodLattice.actualBookResidualLieEquiv_generator
#print axioms CannasHarness.Chapter29ActualBookPeriodLattice.actualBookResidualNativeGenerator_bijective
#print axioms CannasHarness.Chapter29ActualBookPeriodLattice.actualBookResidualParameterExp_time_one_surjective
#print axioms CannasHarness.Chapter29OriginalIntegerBookRealization.actualOriginalInputCovectorBasepoint
#print axioms CannasHarness.Chapter29OriginalIntegerBookRealization.actualOriginalInputCovectorBasepoint_mem
#print axioms CannasHarness.Chapter29OriginalIntegerBookRealization.actualOriginalIntegerRealizationSpace
#print axioms CannasHarness.Chapter29OriginalIntegerBookRealization.actualOriginalIntegerRealizationModel
#print axioms CannasHarness.Chapter29OriginalIntegerBookRealization.actual_original_integer_selected_facets
#print axioms CannasHarness.Chapter29OriginalIntegerBookRealization.actual_original_integer_book_realization
#print axioms ActualOriginalIntegerBookRawAudit.actual_standard_lattice_unit_period
