import CannasHarness.Chapter29ActualFacetOriginalResidualSymplectic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff Manifold BigOperators
namespace RawActualFacetOriginalResidualTorusAction
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic
open CannasHarness.Chapter29ActualFacetReducedNativeSmoothClosed
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusSmooth
open CannasHarness.Chapter29ActualFacetOriginalResidualSymplectic

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "Z" => facetLevel A
local notation "Q" => Quotient (facetOrbitRel A)
local notation "G" => (↥A.indices → Circle)
local notation "T" => (K → Circle)
local notation "Ez" => facetZeroModel A
local notation "Ered" => (K → ℂ)
local notation "ZAtlas" => facetZeroNativeChartedSpace A hP (facetVertex_realIndependent_of_integerReadouts A hInt)
local notation "QAtlas" => facetQuotientOriginalChartedSpace A hP hInt
local notation "QM" => facetQuotientOriginal_isManifold A hP hInt
local notation "QA" => facetActualResidualMulAction A hP hInt
local notation "GA" => standardCircleProductChartedSpace ↥A.indices
local notation "TA" => standardCircleProductChartedSpace K
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "Ig" => 𝓘(ℝ,CircleProductModel ↥A.indices)
local notation "It" => 𝓘(ℝ,CircleProductModel K)
local notation "π" => (Quotient.mk (facetOrbitRel A) : Z → Q)
local notation "b" => (fun g : G ↦ fun k : K ↦ ∏ i : ↥A.indices, g i ^ A.rows i.val k)
local notation "ρ" => facetLevelRotation A
local notation "R" => facetActualQuotientStockRotation A
local notation "Ares" => facetActualResidualRotation A hP hInt
local notation "Ω" => facetActualReducedNativeForm A hP hInt
local notation "W" => facetActualReducedNativeSymplecticForm A hP hInt

theorem raw_literal_original_stock_equivariance (g : G) (z : Z) :
    letI := QA
    b g • π z = π (ρ g z) :=
  facetActualResidualRotation_project A hP hInt g z

theorem raw_same_quotient_any_original_lift (g h : G) (e : b g = b h) (q : Q) :
    R g q = R h q :=
  facetActualQuotientStockRotation_eq_of_phaseNormal A e q

theorem raw_literal_residual_identity_and_mul (t u : T) (q : Q) :
    letI := QA
    (1 : T) • q = q ∧ (t * u) • q = t • (u • q) :=
  ⟨facetActualResidualRotation_one A hP hInt q,facetActualResidualRotation_mul A hP hInt t u q⟩

theorem raw_quotient_action_characterized_by_original_map (F : T → Q → Q)
    (h : ∀ (g : G) (z : Z), F (b g) (π z) = π (ρ g z)) :
    F = Ares :=
  facetActualResidualRotation_unique A hP hInt F h

theorem raw_joint_stock_smoothness_on_original_Q :
    letI := GA
    letI := QAtlas
    ContMDiff ((Ig).prod Iq) Iq ∞ (fun p : G × Q ↦ R p.1 p.2) :=
  facetActualQuotientStockRotation_contMDiff A hP hInt

theorem raw_residual_smul_is_jointly_native_smooth :
    letI := TA
    letI := QAtlas
    letI := QA
    ContMDiff ((It).prod Iq) Iq ∞ (fun p : T × Q ↦ p.1 • p.2) :=
  facetActualResidualRotation_contMDiff A hP hInt

theorem raw_original_smooth_action_class :
    letI := TA
    letI := QAtlas
    letI := QA
    ContMDiffSMul It Iq ∞ T Q :=
  facetActualResidualMulAction_contMDiffSMul A hP hInt

theorem raw_original_projection_equivariance_jet (g : G) (z : Z) (u : Ez) :
    letI := ZAtlas
    letI := QAtlas
    mfderiv Iq Iq (Ares (b g)) (π z) (mfderiv Iz Iq π z u) =
      mfderiv Iz Iq π (ρ g z) (mfderiv Iz Iz (ρ g) z u) :=
  facetActualResidualRotation_mfderiv_project A hP hInt g z u

theorem raw_preserves_same_literal_reduced_form (t : T) :
    letI := QAtlas
    Form.pullback (E := Ered) (F := Ered) (Ares t) Ω = Ω :=
  facetActualResidualRotation_preserves_originalForm A hP hInt t

theorem raw_residual_true_symplectic_diffeomorphism (t : T) (q : Q) :
    letI := QAtlas
    letI := QM
    ∃ e : Diffeomorph Iq Iq Q Q ∞,
      e q = Ares t q ∧ e.symm q = Ares t⁻¹ q ∧ IsSymplectomorphism W W e :=
  ⟨facetActualResidualPhaseDiffeomorph A hP hInt t,rfl,rfl,
    facetActualResidualPhaseDiffeomorph_isSymplectomorphism A hP hInt t⟩

#print axioms raw_literal_original_stock_equivariance
#print axioms raw_same_quotient_any_original_lift
#print axioms raw_literal_residual_identity_and_mul
#print axioms raw_quotient_action_characterized_by_original_map
#print axioms raw_joint_stock_smoothness_on_original_Q
#print axioms raw_residual_smul_is_jointly_native_smooth
#print axioms raw_original_smooth_action_class
#print axioms raw_original_projection_equivariance_jet
#print axioms raw_preserves_same_literal_reduced_form
#print axioms raw_residual_true_symplectic_diffeomorphism
end RawActualFacetOriginalResidualTorusAction
