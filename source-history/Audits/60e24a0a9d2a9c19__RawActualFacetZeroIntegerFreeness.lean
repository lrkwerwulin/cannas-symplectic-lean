import CannasHarness.Chapter29ActualFacetZeroIntegerFreeAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module
open scoped BigOperators
namespace RawActualFacetZeroIntegerFreeness
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetKernelIntegralCharacters
open CannasHarness.Chapter29ActualFacetZeroIntegerFreeAction

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Kernel" => (facetPhaseNormal A).ker
local notation "Q(" z ")" => facetPhysicalMomentAtZero A z

theorem raw_actual_signed_monomial_readout (g : ↥A.indices → Circle) (d : K → ℤ) :
    (∏ i : ↥A.indices, g i ^ (∑ k : K, d k * A.rows i.val k)) =
      ∏ k : K, (∏ i : ↥A.indices, g i ^ A.rows i.val k) ^ d k :=
  facetPhaseNormal_integer_character A g d

theorem raw_literal_kernel_character_one (g : Kernel) (d : K → ℤ) :
    (∏ i : ↥A.indices, g.val i ^ (∑ k : K, d k * A.rows i.val k)) = 1 :=
  facetPhaseKernel_all_integer_characters A g d

theorem raw_actual_ambient_basis_simultaneous_dual {L : Type} (q : V)
    (B : Basis L ℤ (K → ℤ)) (e : facetPhysicalActive A q ↪ L)
    (he : ∀ i, B (e i) = A.rows i.val.val) (i : facetPhysicalActive A q) :
    ∃ d : K → ℤ, (∑ k : K, d k * A.rows i.val.val k) = 1 ∧
      ∀ j : facetPhysicalActive A q, j ≠ i → (∑ k : K, d k * A.rows j.val.val k) = 0 :=
  facetActiveIntegerReadouts_of_ambient_basis A q B e he i

theorem raw_original_q_from_integer_vertex_readouts (hP : IsCompact P)
    (hV : FacetVertexActiveIntegerReadouts A) (z : facetLevel A) (i : facetPhysicalActive A (Q(z))) :
    ∃ d : K → ℤ, (∑ k : K, d k * A.rows i.val.val k) = 1 ∧
      ∀ j : facetPhysicalActive A (Q(z)), j ≠ i → (∑ k : K, d k * A.rows j.val.val k) = 0 :=
  facetActiveIntegerReadouts_of_vertices A hP hV (Q(z)) (facetPhysicalMomentAtZero_graph A z).1 i

theorem raw_literal_nonactive_phase_one (z : facetLevel A) (g : Kernel)
    (hFix : facetLevelRotation A g.val z = z)
    (i : ↥A.indices) (hi : Q(z) (realRow (A.rows i.val)) ≠ A.bounds i.val) :
    g.val i = 1 :=
  facetKernelRotation_fixed_trivial_off_actual_active A z g hFix i hi

theorem raw_literal_same_level_fixed_phase (hP : IsCompact P)
    (hV : ∀ v ∈ P.extremePoints ℝ, ∀ i : facetPhysicalActive A v,
      ∃ d : K → ℤ, (∑ k : K, d k * A.rows i.val.val k) = 1 ∧
        ∀ j : facetPhysicalActive A v, j ≠ i → (∑ k : K, d k * A.rows j.val.val k) = 0)
    (z : facetLevel A) (g : Kernel) (hFix : facetLevelRotation A g.val z = z) :
    g = 1 :=
  facetKernelRotation_fixed_eq_one A hP hV z g hFix

theorem raw_actual_kernel_stabilizer (hP : IsCompact P)
    (hV : FacetVertexActiveIntegerReadouts A) (z : facetLevel A) :
    letI := facetKernelAction A
    MulAction.stabilizer Kernel z = ⊥ :=
  facetKernelLevel_stabilizer_eq_bot A hP hV z

theorem raw_actual_algebraic_freeness (hP : IsCompact P) (hV : FacetVertexActiveIntegerReadouts A) :
    letI := facetKernelAction A
    IsCancelSMul Kernel (facetLevel A) :=
  facetKernelLevel_isCancelSMul A hP hV

theorem raw_two_literal_phases_same_point (hP : IsCompact P) (hV : FacetVertexActiveIntegerReadouts A)
    (z : facetLevel A) (g g' : Kernel)
    (h : facetLevelRotation A g.val z = facetLevelRotation A g'.val z) : g = g' := by
  letI := facetKernelAction A
  letI := facetKernelLevel_isCancelSMul A hP hV
  exact IsCancelSMul.right_cancel g g' z h

theorem raw_vertex_basis_input_point_action_free {L : Type} (hP : IsCompact P)
    (hV : ∀ v ∈ P.extremePoints ℝ, ∃ B : Basis L ℤ (K → ℤ),
      ∃ e : facetPhysicalActive A v ↪ L, ∀ i, B (e i) = A.rows i.val.val)
    (z : facetLevel A) (g : Kernel) :
    letI := facetKernelAction A
    g • z = z → g = 1 := by
  letI := facetKernelAction A
  have hv : FacetVertexActiveIntegerReadouts A := by
    intro v h
    obtain ⟨B,e,he⟩ := hV v h
    exact facetActiveIntegerReadouts_of_ambient_basis A v B e he
  exact facetKernelLevel_smul_eq_self_imp_eq_one A hP hv z g

#print axioms raw_actual_signed_monomial_readout
#print axioms raw_literal_kernel_character_one
#print axioms raw_actual_ambient_basis_simultaneous_dual
#print axioms raw_original_q_from_integer_vertex_readouts
#print axioms raw_literal_nonactive_phase_one
#print axioms raw_literal_same_level_fixed_phase
#print axioms raw_actual_kernel_stabilizer
#print axioms raw_actual_algebraic_freeness
#print axioms raw_two_literal_phases_same_point
#print axioms raw_vertex_basis_input_point_action_free
end RawActualFacetZeroIntegerFreeness
