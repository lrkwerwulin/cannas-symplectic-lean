import CannasHarness.Chapter29ActualFacetKernelInactiveTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module Topology
open scoped BigOperators
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetVertexActiveSpan
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetMonomialRightInverse
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus

namespace RawActualFacetVertexIntegralPhaseSplit
variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v : (K → ℝ) →L[ℝ] ℝ)
local notation "J" => facetPhysicalActive A v
local notation "G" => (↥A.indices → Circle)
local notation "H" => (facetPhaseNormal A).ker
local notation "J₀" => facetPhysicalInactive A v
local notation "T₀" => (J₀ → Circle)

theorem vertexAllActive (hv : v ∈ P.extremePoints ℝ) :
    Submodule.span ℝ (range (fun i : J ↦ fun k : K ↦ (A.rows i.val.val k : ℝ))) = ⊤ :=
  facetVertex_active_span_eq_top A v hv

theorem independenceOnlyInteger (h : FacetVertexActiveIntegerReadouts A) :
    ∀ x ∈ P.extremePoints ℝ,
      LinearIndependent ℝ (fun i : facetPhysicalActive A x ↦ fun k : K ↦ (A.rows i.val.val k : ℝ)) :=
  facetVertex_realIndependent_of_integerReadouts A h

variable (hv : v ∈ P.extremePoints ℝ) (h : FacetActiveIntegerReadoutsAt A v)

include hv h in
theorem allVertexColumnsHaveIntegralBasis :
    ∃ basis : Basis J ℤ (K → ℤ), ∀ i : J, basis i = A.rows i.val.val :=
  ⟨facetVertexActualIntegerBasis A v (facetVertexIntegralDual A v hv h),facetVertexActualIntegerBasis_column A v (facetVertexIntegralDual A v hv h)⟩

include hv h in
theorem actualSquareCard : Fintype.card J = Fintype.card K :=
  facetVertex_active_card_of_integerReadouts A v hv h

theorem originalSection (g : K → Circle) (k : K) :
    (∏ i : ↥A.indices,
      facetActiveMonomialSection A v (facetVertexIntegralDual A v hv h) g i ^ A.rows i.val k) = g k :=
  congrFun (facetActiveMonomialSection_rightInverse A v (facetVertexIntegralDual A v hv h) g) k

theorem actualCoordinateGroupSplit (g : G) :
    (facetActualMonomialTorusSplit A v (facetVertexIntegralDual A v hv h) g).2 = facetPhaseNormal A g :=
  facetActualMonomialTorusSplit_snd A v (facetVertexIntegralDual A v hv h) g

theorem exactKernelRestriction (z : H) (i : J₀) :
    facetKernelInactiveTorusEquiv A v (facetVertexIntegralDual A v hv h) z i = z.val i.val :=
  facetKernelInactiveTorusEquiv_apply A v (facetVertexIntegralDual A v hv h) z i

theorem exactKernelExplicitInverse (x : T₀) :
    ((facetKernelInactiveTorusEquiv A v (facetVertexIntegralDual A v hv h)).symm x).val =
      facetExtendInactivePhases A v x /
        facetActiveMonomialSection A v (facetVertexIntegralDual A v hv h) (facetPhaseNormal A (facetExtendInactivePhases A v x)) :=
  facetKernelInactiveTorusEquiv_symm_val A v (facetVertexIntegralDual A v hv h) x

include hv h in
theorem originalKernelPathConnected : PathConnectedSpace H :=
  facetKernel_isPathConnectedSpace A v (facetVertexIntegralDual A v hv h)

#print axioms vertexAllActive
#print axioms independenceOnlyInteger
#print axioms allVertexColumnsHaveIntegralBasis
#print axioms actualSquareCard
#print axioms originalSection
#print axioms actualCoordinateGroupSplit
#print axioms exactKernelRestriction
#print axioms exactKernelExplicitInverse
#print axioms originalKernelPathConnected
end RawActualFacetVertexIntegralPhaseSplit
