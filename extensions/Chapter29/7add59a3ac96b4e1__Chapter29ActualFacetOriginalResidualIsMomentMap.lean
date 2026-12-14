import CannasHarness.Chapter29ActualFacetOriginalResidualHamiltonEquation
import CannasHarness.Chapter29ActualFacetOriginalResidualMomentInvariant
import CannasHarness.Chapter29ActualFacetOriginalResidualSymplectic
import CannasHarness.CodexAIGCMomentMaps

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalResidualIsMomentMap
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusSmooth
open CannasHarness.Chapter29ActualFacetOriginalResidualSymplectic
open CannasHarness.Chapter29ActualFacetFullPhaseNormalJet
open CannasHarness.Chapter29ActualFacetOriginalResidualGeneratorTransport
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentInvariant
open CannasHarness.Chapter29ActualFacetOriginalResidualHamiltonEquation

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "T" => (K → Circle)
local notation "Q" => facetQuotient A
local notation "Et" => CircleProductModel K
local notation "Ered" => (K → ℂ)
local notation "It" => 𝓘(ℝ,Et)
local notation "Ta" => standardCircleProductChartedSpace K
local notation "Tm" => standardCircleProductIsManifold K
local notation "Qa" => facetQuotientOriginalChartedSpace A hP hInt
local notation "Qm" => facetQuotientOriginal_isManifold A hP hInt
local notation "Ares" => facetActualResidualRotation A hP hInt
local notation "Jt" => facetStockPeriodLieEquiv K
local notation "W" => facetActualReducedNativeSymplecticForm A hP hInt
local notation "μ" => facetActualResidualMoment A hP
local notation "μN" => facetActualResidualNativeMoment A hP
local notation "X" => facetActualResidualNativeGenerator A hP hInt

/-- The very same descended residual action in the canonical Cannas
native SmoothAction type, without changing its quotient or Lie atlas. -/
def facetActualResidualOriginalSmoothAction :
    letI := Ta
    letI := Qa
    SmoothAction Et T Ered Q := by
  letI := Ta
  letI := Qa
  exact ⟨Ares,facetActualResidualRotation_one A hP hInt,
    facetActualResidualRotation_mul A hP hInt,facetActualResidualRotation_contMDiff A hP hInt⟩

local notation "Ψ" => facetActualResidualOriginalSmoothAction A hP hInt

theorem facetActualResidualOriginalSmoothAction_fundamental (u : Et) (q : Q) :
    letI := Ta
    letI := Tm
    letI := Qa
    letI := Qm
    (Ψ).fundamental u q = X q u := rfl

theorem facetActualResidualOriginalSmoothAction_isSymplectic :
    letI := Ta
    letI := Tm
    letI := Qa
    letI := Qm
    (Ψ).IsSymplectic W := by
  letI := Ta
  letI := Tm
  letI := Qa
  letI := Qm
  intro t
  exact facetActualResidualRotation_preserves_originalForm A hP hInt t

/-- Conjugation is literally the identity function on the same stock
residual torus, so its true native adjoint is the identity. -/
theorem facetActualStockTorus_adjointAtOne (t : T) (u : Et) :
    letI := Ta
    letI := Tm
    adjointAtOne (D := Et) t u = u := by
  letI := Ta
  letI := Tm
  have he : (fun g : T ↦ t * g * t⁻¹) = id := by
    funext g
    change t * g * t⁻¹ = g
    rw [mul_comm t g,mul_assoc,mul_inv_cancel,mul_one]
  let D (f : T → T) : Et →L[ℝ] Et := mfderiv It It f 1
  have hd : D (fun h : T ↦ t * h * t⁻¹) = D id := congrArg D he
  have hi : D id = ContinuousLinearMap.id ℝ Et := mfderiv_id
  change D (fun h : T ↦ t * h * t⁻¹) u = u
  exact DFunLike.congr_fun (hd.trans hi) u

/-- Actual Cannas Definition 22.1 interface for this exact original
§29 residual action and the same reduced symplectic form. -/
theorem facetActualResidualOriginalIsMomentMap :
    letI := Ta
    letI := Tm
    letI := Qa
    letI := Qm
    IsMomentMap Ψ W μN := by
  letI := Ta
  letI := Tm
  letI := Qa
  letI := Qm
  refine ⟨facetActualResidualNativeMoment_contMDiff A hP hInt,?_,?_⟩
  · intro u q v
    exact facetActualResidualNativeHamiltonian_equation A hP hInt u q v
  · intro t q u
    rw [facetActualStockTorus_adjointAtOne]
    change μN (Ares t q) u = μN q u
    rw [facetActualResidualNativeMoment_eval,facetActualResidualNativeMoment_eval]
    exact congrArg (fun f : (K → ℝ) →L[ℝ] ℝ ↦ f ((Jt).symm u))
      (facetActualResidualMoment_invariant A hP hInt t q)

theorem facetActualResidualOriginalIsHamiltonian :
    letI := Ta
    letI := Tm
    letI := Qa
    letI := Qm
    (Ψ).IsHamiltonian W := by
  letI := Ta
  letI := Tm
  letI := Qa
  letI := Qm
  exact ⟨facetActualResidualOriginalSmoothAction_isSymplectic A hP hInt,
    μN,facetActualResidualOriginalIsMomentMap A hP hInt⟩

#print axioms facetActualResidualOriginalSmoothAction_fundamental
#print axioms facetActualResidualOriginalSmoothAction_isSymplectic
#print axioms facetActualStockTorus_adjointAtOne
#print axioms facetActualResidualOriginalIsMomentMap
#print axioms facetActualResidualOriginalIsHamiltonian
end CannasHarness.Chapter29ActualFacetOriginalResidualIsMomentMap
