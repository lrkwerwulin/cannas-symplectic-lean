import CannasHarness.Chapter29ActualFacetAuthorResidualIsMomentMap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators ContDiff Manifold
namespace RawActualFacetAuthorResidualHamiltonian
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetFullPhaseNormalJet
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetAuthorAmbientSymplectic
open CannasHarness.Chapter29ActualFacetAuthorZeroAtlas
open CannasHarness.Chapter29ActualFacetAuthorQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetAuthorReducedNativeForm
open CannasHarness.Chapter29ActualFacetAuthorResidualTorus
open CannasHarness.Chapter29ActualFacetAuthorResidualMoment
open CannasHarness.Chapter29ActualFacetAuthorFullAffineHamiltonian
open CannasHarness.Chapter29ActualFacetAuthorResidualIsMomentMap

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "EA" => (↥A.indices → ℂ)
local notation "Vg" => (↥A.indices → ℝ)
local notation "EL" => facetZeroModel A
local notation "EM" => (K → ℂ)
local notation "Ia" => 𝓘(ℝ,EA)
local notation "Ivg" => 𝓘(ℝ,Vg)
local notation "Il" => 𝓘(ℝ,EL)
local notation "Iq" => 𝓘(ℝ,EM)
local notation "Ir" => 𝓘(ℝ,ℝ)
local notation "G" => (↥A.indices → Circle)
local notation "T" => (K → Circle)
local notation "Et" => CircleProductModel K
local notation "It" => 𝓘(ℝ,Et)
local notation "W" => facetAuthorLevel A
local notation "QW" => Quotient (facetAuthorOrbitRel A)
local notation "πw" => (Quotient.mk (facetAuthorOrbitRel A) : W → QW)
local notation "jw" => (Subtype.val : W → EA)
local notation "eg" => (actualStockPeriodExp (K := ↥A.indices))
local notation "Jt" => facetStockPeriodLieEquiv K
local notation "TA" => standardCircleProductChartedSpace K
local notation "TM" => standardCircleProductIsManifold K
local notation "WA" => facetAuthorZeroChartedSpace A hP (facetVertex_realIndependent_of_integerReadouts A hInt)
local notation "AQ" => facetAuthorQuotientNativeChartedSpace A hP hInt
local notation "AM" => facetAuthorQuotientNative_isManifold A hP hInt
local notation "RW" => facetAuthorResidualRotation A hP hInt
local notation "μW" => facetAuthorResidualMoment A hP
local notation "ΨW" => facetAuthorResidualSmoothAction A hP hInt
local notation "μNW" => facetAuthorResidualNativeMoment A hP
local notation "WF" => facetAuthorReducedNativeSymplecticForm A hP hInt

theorem raw_authors_residual_actual_stock_monomials (g : G) (w : W) :
    RW (fun k ↦ ∏ i : ↥A.indices, g i ^ A.rows i.val k) (πw w) =
      πw (facetAuthorLevelRotation A g w) :=
  facetAuthorResidualRotation_project A hP hInt g w

theorem raw_authors_residual_same_any_lift (t : T) (g : G) (w : W)
    (h : (fun k ↦ ∏ i : ↥A.indices, g i ^ A.rows i.val k) = t) :
    RW t (πw w) = πw (facetAuthorLevelRotation A g w) :=
  facetAuthorResidualRotation_of_lift A hP hInt t g h w

theorem raw_authors_residual_native_joint_smooth :
    letI := TA
    letI := AQ
    ContMDiff ((It).prod Iq) Iq ∞ (fun p : T × QW ↦ RW p.1 p.2) :=
  facetAuthorResidualRotation_contMDiff A hP hInt

theorem raw_authors_residual_preserves_reduced_omega (t : T) :
    letI := AQ
    letI := AM
    Form.pullback (E := EM) (F := EM) (RW t) (WF).form = (WF).form :=
  facetAuthorResidualRotation_preserves_form A hP hInt t

theorem raw_authors_literal_negative_pi_square (w : W) (i : ↥A.indices) :
    μW (πw w) (realRow (A.rows i.val)) = A.bounds i.val - Real.pi * Complex.normSq (w.val i) :=
  facetAuthorResidualMoment_project_row A hP w i

theorem raw_authors_literal_moment_image : range μW = P :=
  facetAuthorResidualMoment_range A hP

theorem raw_authors_full_literal_ambient_contraction (w v : EA) (a : Vg) :
    Form.eval₂ (facetAuthorAmbientNativeForm A) w
      ((mfderiv Ivg Ia (fun u : Vg ↦ facetRotation A (eg u) w) 0 : Vg →L[ℝ] EA) a) v =
        -((2 * Real.pi) * ∑ i, a i * ((w i).re * (v i).re + (w i).im * (v i).im)) :=
  (facetAuthorFullAmbientHamiltonian A w v a).trans (facetAuthorFullAffineValueJet_eval A w v a)

theorem raw_authors_literal_reduced_component_jet (w : W) (a : Vg) (v : EL) :
    letI := WA
    letI := AQ
    (mfderiv Iq Ir (fun q : QW ↦ μNW q (Jt (facetRealNormalCLM A a))) (πw w) : EM →L[ℝ] ℝ)
      ((mfderiv Il Iq πw w : EL →L[ℝ] EM) v) =
    -((2 * Real.pi) * ∑ i, a i *
      ((w.val i).re * (((mfderiv Il Ia jw w : EL →L[ℝ] EA) v) i).re +
       (w.val i).im * (((mfderiv Il Ia jw w : EL →L[ℝ] EA) v) i).im)) := by
  letI := WA
  letI := AQ
  exact (facetAuthorResidualNativeComponent_project_jet A hP hInt w a v).trans
    (facetAuthorFullAffineValueJet_eval A w.val
      ((mfderiv Il Ia jw w : EL →L[ℝ] EA) v) a)

theorem raw_authors_actual_native_period_dual (q : QW) (u : K → ℝ) :
    μNW q (Jt u) = μW q u :=
  facetAuthorResidualNativeMoment_on_period A hP q u

theorem raw_authors_actual_all_lie_hamiltonian_equation (u : Et) (q : QW) (v : EM) :
    letI := TA
    letI := TM
    letI := AQ
    letI := AM
    (mfderiv Iq Ir (fun p : QW ↦ μNW p u) q : EM →L[ℝ] ℝ) v =
      Form.eval₂ (WF).form q ((ΨW).fundamental u q) v :=
  facetAuthorResidualNativeHamiltonian_equation A hP hInt u q v

theorem raw_authors_actual_moment_map_and_hamiltonian :
    letI := TA
    letI := TM
    letI := AQ
    letI := AM
    IsMomentMap ΨW WF μNW ∧ (ΨW).IsHamiltonian WF :=
  ⟨facetAuthorResidualIsMomentMap A hP hInt,facetAuthorResidualIsHamiltonian A hP hInt⟩

#print axioms raw_authors_residual_actual_stock_monomials
#print axioms raw_authors_residual_same_any_lift
#print axioms raw_authors_residual_native_joint_smooth
#print axioms raw_authors_residual_preserves_reduced_omega
#print axioms raw_authors_literal_negative_pi_square
#print axioms raw_authors_literal_moment_image
#print axioms raw_authors_full_literal_ambient_contraction
#print axioms raw_authors_literal_reduced_component_jet
#print axioms raw_authors_actual_native_period_dual
#print axioms raw_authors_actual_all_lie_hamiltonian_equation
#print axioms raw_authors_actual_moment_map_and_hamiltonian
end RawActualFacetAuthorResidualHamiltonian
