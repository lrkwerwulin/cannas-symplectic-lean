import CannasHarness.Chapter28OriginalOneOrbitFromSynchronizedCones

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Set Function Topology
namespace RawChapter28OriginalOrbitMultiSheetCones
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28OriginalOrbitFiniteConeLocalization
open CannasHarness.Chapter28OriginalMultiSheetRadialSupport
open CannasHarness.Chapter28OriginalOrbitConeSynchrony
open CannasHarness.Chapter28OriginalOneOrbitFromSynchronizedCones

section ActualOriginal
variable {G M E : Type*} [Group G] [MulAction G M] [TopologicalSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (μ : M → E) (hInv : ∀ g : G, ∀ x : M, μ (g • x) = μ x)
local notation "Q" => MulAction.orbitRel.Quotient G M
local notation "f" => originalOrbitMomentReadout μ hInv
local notation "R" => originalMomentToActualRange μ hInv

omit [TopologicalSpace M] [CompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem raw_exact_original_moment_in_literal_range (x : M) :
    (R (Quotient.mk'' x)).val = μ x := rfl

theorem raw_finite_sheet_cones_on_actual_original_orbit_fibre (hμ : Continuous μ)
    (a : E) (ha : a ∈ range μ) (hP : Convex ℝ (range μ))
    (w : (x : OriginalOrbitExactCenter f a) → OriginalOrbitCenteredConeChart f x.val) :
    ∃ t : Finset (OriginalOrbitExactCenter f a),
      (∀ x : OriginalOrbitExactCenter f a, x ∈ t) ∧
      ∀ d : E, d ∈ originalMomentPositiveRadial (range μ) a ↔ ∃ i : t, d ∈ (w i.val).cone :=
  exists_originalMomentFiniteRadialSheets μ hInv a hμ ha hP w

theorem raw_original_global_support_requires_all_sheets (hμ : Continuous μ)
    (a : E) (ha : a ∈ range μ) (hP : Convex ℝ (range μ))
    (w : (x : OriginalOrbitExactCenter f a) → OriginalOrbitCenteredConeChart f x.val) (ℓ : E →L[ℝ] ℝ) :
    (∀ x : M, ℓ (μ x-a) ≤ 0) ↔ ∀ x : OriginalOrbitExactCenter f a, ∀ d ∈ (w x).cone, ℓ d ≤ 0 :=
  originalMomentGlobalSupport_iff_allActualOrbitSheetCones μ hInv a hμ ha hP w ℓ

theorem raw_original_local_homeomorphism_equivalent_to_cone_synchrony (hμ : Continuous μ)
    (w : (x : Q) → OriginalOrbitCenteredConeChart f x) :
    IsLocalHomeomorph R ↔ ∀ x y : Q, f x = f y → (w x).cone = (w y).cone :=
  originalMomentToActualRange_isLocalHomeomorph_iff μ hInv hμ w

theorem raw_attained_original_fibre_preconnected_from_actual_anchor
    [PreconnectedSpace M] [TopologicalSpace G] [PreconnectedSpace G] [T2Space (MulAction.orbitRel.Quotient G M)]
    (hμ : Continuous μ) (w : (x : Q) → OriginalOrbitCenteredConeChart f x)
    (hSync : ∀ x y : Q, f x = f y → (w x).cone = (w y).cone)
    (hOrbit : ∀ p : M, Continuous (fun g : G => g • p))
    (a : E) (ha : a ∈ range μ)
    (hAnchor : ∀ x y : M, μ x = a → μ y = a → x ∈ MulAction.orbit G y)
    (v : E) (hv : v ∈ range μ) : IsPreconnected (μ ⁻¹' ({v} : Set E)) :=
  originalActualMomentFiber_preconnected_of_sync_and_oneOrbit μ hInv hOrbit hμ w hSync a ha hAnchor v hv
end ActualOriginal

/-- Polar sanity test only: two opposite rays can fill the true
radial cone of a convex range. Nonpositivity on one ray is not a
substitute for checking both. This is not a Hamiltonian example. -/
theorem raw_opposite_rays_one_polar_is_not_global :
    (∀ d ∈ Iic (0:ℝ), d ≤ 0) ∧
      (∀ d : ℝ, d ∈ originalMomentPositiveRadial (univ : Set ℝ) 0 ↔ d ∈ Iic 0 ∨ d ∈ Ici 0) ∧
      ¬ (∀ d ∈ originalMomentPositiveRadial (univ : Set ℝ) 0, d ≤ 0) := by
  refine ⟨fun _ h => h,?_,?_⟩
  · intro d
    exact ⟨fun _ => le_total d 0,fun _ => ⟨1,zero_lt_one,mem_univ _⟩⟩
  · intro h
    have he := h 1 ⟨1,zero_lt_one,mem_univ _⟩
    norm_num at he

#print axioms raw_exact_original_moment_in_literal_range
#print axioms raw_finite_sheet_cones_on_actual_original_orbit_fibre
#print axioms raw_original_global_support_requires_all_sheets
#print axioms raw_original_local_homeomorphism_equivalent_to_cone_synchrony
#print axioms raw_attained_original_fibre_preconnected_from_actual_anchor
#print axioms raw_opposite_rays_one_polar_is_not_global
end RawChapter28OriginalOrbitMultiSheetCones
