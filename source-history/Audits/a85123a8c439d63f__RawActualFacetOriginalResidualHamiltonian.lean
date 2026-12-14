import CannasHarness.Chapter29ActualFacetOriginalResidualIsMomentMap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff Manifold BigOperators
namespace RawActualFacetOriginalResidualHamiltonian
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetBookCharacteristicLinear
open CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic
open CannasHarness.Chapter29ActualFacetFullPhaseNormalJet
open CannasHarness.Chapter29ActualFacetOriginalResidualGeneratorTransport
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends
open CannasHarness.Chapter29ActualFacetFullAffineHamiltonian
open CannasHarness.Chapter29ActualFacetOriginalResidualHamiltonEquation
open CannasHarness.Chapter29ActualFacetOriginalResidualIsMomentMap

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "Z" => facetLevel A
local notation "T" => (K → Circle)
local notation "Q" => Quotient (facetOrbitRel A)
local notation "Et" => CircleProductModel K
local notation "E" => (K → ℂ)
local notation "Eamb" => (↥A.indices → ℂ)
local notation "Vg" => (↥A.indices → ℝ)
local notation "Vt" => (K → ℝ)
local notation "Iq" => 𝓘(ℝ,E)
local notation "It" => 𝓘(ℝ,Et)
local notation "Qa" => facetQuotientOriginalChartedSpace A hP hInt
local notation "Qm" => facetQuotientOriginal_isManifold A hP hInt
local notation "Ta" => standardCircleProductChartedSpace K
local notation "Tm" => standardCircleProductIsManifold K
local notation "μ" => facetActualResidualMoment A hP
local notation "μN" => facetActualResidualNativeMoment A hP
local notation "W" => facetActualReducedNativeSymplecticForm A hP hInt
local notation "Ψ" => facetActualResidualOriginalSmoothAction A hP hInt
local notation "X" => facetActualResidualNativeGenerator A hP hInt
local notation "Jt" => facetStockPeriodLieEquiv K
local notation "π" => (Quotient.mk (facetOrbitRel A) : Z → Q)

theorem raw_original_full_negative_half_square_jet (z w : Eamb) (a : Vg) :
    fderiv ℝ (fun y : Eamb ↦ ∑ i, a i * (A.bounds i.val - Complex.normSq (y i) / 2)) z w =
      -(∑ i, a i * ((z i).re * (w i).re + (z i).im * (w i).im)) := by
  change fderiv ℝ (fun y : Eamb ↦ facetAffineValue A y a) z w = _
  rw [(facetFullAffineValue_hasFDerivAt A z a).fderiv,facetFullAffineValueJet_eval]

theorem raw_literal_two_pi_cancels_normalized_form (z w : Eamb) (a : Vg) :
    (2 * Real.pi)⁻¹ * (∑ i : ↥A.indices,
      ((((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I * z i).re * (w i).im -
      (((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I * z i).im * (w i).re)) =
      -(∑ i, a i * ((z i).re * (w i).re + (z i).im * (w i).im)) := by
  have h := facetActualFullAmbientBookHamiltonian A z w a
  rwa [facetBookAmbientTensorCLM_eval,facetFullAffineValueJet_eval] at h

theorem raw_unchanged_physical_pairing_in_unit_period_frame (q : Q) (v : Vt) :
    μN q (Jt v) = μ q v :=
  facetActualResidualNativeMoment_on_period A hP q v

theorem raw_all_real_affine_readout_on_original_quotient (z : Z) (a : Vg) :
    μN (π z) (Jt (∑ i : ↥A.indices, a i • realRow (A.rows i.val))) =
      ∑ i, a i * (A.bounds i.val - Complex.normSq (z.val i) / 2) := by
  exact congrFun (facetActualResidualNativeMoment_full_pullback A hP a) z

theorem raw_original_hamiltonian_every_lie_and_tangent (q : Q) :
    letI := Ta
    letI := Qa
    letI := Qm
    ∀ (u : TangentSpace It (1 : T)) (v : TangentSpace Iq q),
      mfderiv Iq 𝓘(ℝ,ℝ) (fun p : Q ↦ μN p u) q v =
        Form.eval₂ (W).form q (X q u) v :=
  fun u v ↦ facetActualResidualNativeHamiltonian_equation A hP hInt u q v

theorem raw_same_stock_native_coadjoint_is_trivial (t : T) :
    letI := Ta
    letI := Tm
    ∀ u : TangentSpace It (1 : T), adjointAtOne (D := Et) t u = u :=
  facetActualStockTorus_adjointAtOne t

theorem raw_cannas_actual_native_IsMomentMap :
    letI := Ta
    letI := Tm
    letI := Qa
    letI := Qm
    IsMomentMap Ψ W μN :=
  facetActualResidualOriginalIsMomentMap A hP hInt

theorem raw_same_original_action_is_hamiltonian :
    letI := Ta
    letI := Tm
    letI := Qa
    letI := Qm
    (Ψ).IsHamiltonian W :=
  facetActualResidualOriginalIsHamiltonian A hP hInt

#print axioms raw_original_full_negative_half_square_jet
#print axioms raw_literal_two_pi_cancels_normalized_form
#print axioms raw_unchanged_physical_pairing_in_unit_period_frame
#print axioms raw_all_real_affine_readout_on_original_quotient
#print axioms raw_original_hamiltonian_every_lie_and_tangent
#print axioms raw_same_stock_native_coadjoint_is_trivial
#print axioms raw_cannas_actual_native_IsMomentMap
#print axioms raw_same_original_action_is_hamiltonian
end RawActualFacetOriginalResidualHamiltonian
