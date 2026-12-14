import CannasHarness.Chapter29ActualFacetCompactOrbitQuotient

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped BigOperators
namespace RawActualFacetCompactZeroKernel
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetZeroCompact
open CannasHarness.Chapter29ActualFacetCompactPhaseKernel
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local notation "E" => (↥A.indices → ℂ)
local notation "G" => (↥A.indices → Circle)
local notation "Z" => facetLevel A
local notation "Kernel" => (facetPhaseNormal A).ker
local notation "Q" => Quotient (facetOrbitRel A)

theorem raw_original_zero_set_closed :
    IsClosed {x : E | facetAffineKernelLevel A x} :=
  facetActualZeroSet_isClosed A

theorem raw_original_zero_set_compact (hP : IsCompact P) :
    IsCompact {x : E | facetAffineKernelLevel A x} ∧ CompactSpace Z :=
  ⟨facetActualZeroSet_isCompact A hP,facetLevel_compactSpace A hP⟩

theorem raw_literal_signed_phase_equations :
    Continuous (fun g : G ↦ (fun k : K ↦ ∏ i : ↥A.indices, g i ^ A.rows i.val k)) :=
  facetActualPhaseNormal_continuous A

theorem raw_literal_original_kernel_compact :
    IsClosed ((facetPhaseNormal A).ker : Set G) ∧ CompactSpace Kernel :=
  ⟨facetActualPhaseKernel_isClosed A,facetActualPhaseKernel_compactSpace A⟩

theorem raw_original_literal_kernel_jointly_continuous :
    letI := facetKernelAction A
    Continuous (fun p : Kernel × Z ↦ p.1 • p.2) :=
  facetActualKernelRotation_joint_continuous A

theorem raw_actual_pair_orbit_map_proper (hP : IsCompact P) :
    letI := facetKernelAction A
    IsProperMap (fun p : Kernel × Z ↦ (p.1 • p.2,p.2)) :=
  facetActualKernelOrbitPair_isProperMap A hP

theorem raw_true_orbit_relation_closed (hP : IsCompact P) :
    IsClosed {p : Z × Z | (facetOrbitRel A).r p.1 p.2} :=
  facetActualOrbitRel_isClosed A hP

theorem raw_original_quotient_projection_open :
    IsOpenQuotientMap (Quotient.mk (facetOrbitRel A)) :=
  facetActualOrbitProject_isOpenQuotientMap A

theorem raw_exact_original_phase_orbit_fiber (x y : Z) :
    Quotient.mk (facetOrbitRel A) x = Quotient.mk (facetOrbitRel A) y ↔
      ∃ g : G, facetPhaseNormal A g = 1 ∧ facetLevelRotation A g y = x :=
  (facetActualOrbitProject_fiber_iff A x y).trans (facetOrbitRel_iff A x y)

theorem raw_original_topological_quotient_compact_hausdorff (hP : IsCompact P) :
    CompactSpace Q ∧ T2Space Q :=
  ⟨facetActualOrbitQuotient_compactSpace A hP,facetActualOrbitQuotient_t2Space A hP⟩

#print axioms raw_original_zero_set_closed
#print axioms raw_original_zero_set_compact
#print axioms raw_literal_signed_phase_equations
#print axioms raw_literal_original_kernel_compact
#print axioms raw_original_literal_kernel_jointly_continuous
#print axioms raw_actual_pair_orbit_map_proper
#print axioms raw_true_orbit_relation_closed
#print axioms raw_original_quotient_projection_open
#print axioms raw_exact_original_phase_orbit_fiber
#print axioms raw_original_topological_quotient_compact_hausdorff
end RawActualFacetCompactZeroKernel
