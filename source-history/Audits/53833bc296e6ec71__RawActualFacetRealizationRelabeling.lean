import CannasHarness.Chapter29ActualFacetPrimitiveIntegerReadout

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set
namespace RawActualFacetRealizationRelabeling
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetRealizationRelabeling
open CannasHarness.Chapter29ActualFacetPrimitiveIntegerReadout

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (B : ActualPrimitiveFacetPresentation K J P)

theorem raw_actual_selected_rows (hx : (interior P).Nonempty)
    (s : Finset J) (rows : J → K → ℤ) (bounds : J → ℝ)
    (hP : P = finiteHalfspacePolytope (realRow ∘ rows) bounds s)
    (hw : ∀ i ∈ s, ∃ y : (K → ℝ) →L[ℝ] ℝ,
      bounds i < y (realRow (rows i)) ∧ ∀ j ∈ s, j ≠ i → y (realRow (rows j)) ≤ bounds j)
    (hp : ∀ i ∈ s, ∀ (m : ℤ) (v : K → ℤ), rows i = m • v → IsUnit m) :
    Nonempty (FacetRealizationRelabeling A (facetPresentationOfSelectedIntegerRows s rows bounds hP hw hp)) :=
  exists_facetRealizationRelabeling_of_literal_selected_rows A hx s rows bounds hP hw hp

variable (e : ↥A.indices ≃ ↥B.indices)
  (he : ∀ i, actualPrimitiveFacetNormalBound A i = actualPrimitiveFacetNormalBound B (e i))

include he in
theorem raw_literal_affine_sign_half (z : ↥A.indices → ℂ) :
    (∀ a : ↥A.indices → ℝ,
      (∑ i, a i • realRow (A.rows i.val)) = 0 →
      (∑ i, a i * (A.bounds i.val - Complex.normSq (z i) / 2)) = 0) ↔
    (∀ b : ↥B.indices → ℝ,
      (∑ j, b j • realRow (B.rows j.val)) = 0 →
      (∑ j, b j * (B.bounds j.val - Complex.normSq (z (e.symm j)) / 2)) = 0) :=
  facetAffineKernelLevel_reindex A B e he z

include he in
theorem raw_same_stock_phase_coordinate (g : ↥A.indices → Circle) (k : K) :
    (∏ j : ↥B.indices, g (e.symm j) ^ (B.rows j.val k)) =
      ∏ i : ↥A.indices, g i ^ (A.rows i.val k) :=
  congrFun (facetPhaseNormal_reindex A B e he g) k

theorem raw_actual_quotient_points (z : facetLevel A) (g : ↥A.indices → Circle)
    (q : (K → ℝ) →L[ℝ] ℝ) :
    facetQuotientHomeomorph A B e he
      (Quotient.mk (facetOrbitRel A) (facetLevelRotation A g z)) =
    Quotient.mk (facetOrbitRel B)
      (facetLevelRotation B (facetReindex A B e g) (facetLevelHomeomorph A B e he z)) ∧
    (facetFeasibleCovectorGraph A z.val q ↔
    facetFeasibleCovectorGraph B (facetLevelHomeomorph A B e he z).val q) := by
  constructor
  · rw [facetQuotientHomeomorph_mk,facetLevelHomeomorph_rotation]
  · exact facetFeasibleCovectorGraph_reindex A B e he z.val q

theorem raw_book_standard_tensor_on_actual_D
    (z u v : ↥A.indices → ℂ) :
    let L := fderiv ℝ (facetReindex (X:=ℂ) A B e) z
    (2 * Real.pi)⁻¹ * facetAmbientStandardTensor B (L u) (L v) =
      (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A u v := by
  dsimp
  rw [(facetReindexComplex_hasFDerivAt A B e z).fderiv]
  exact facetAmbientBookTensor_reindex A B e u v

theorem raw_signed_row_nontrivial_bezout :
    HasUnitReadout (fun i : Bool ↦ if i then (3 : ℤ) else -2) := by
  refine ⟨fun _ ↦ 1,?_⟩
  simp

theorem raw_even_row_not_primitive :
    ¬HasUnitReadout (fun i : Bool ↦ if i then (4 : ℤ) else -2) := by
  intro h
  have h2 := (facetIntegerPrimitive_iff_unitReadout _).mpr h 2
    (fun i : Bool ↦ if i then (2 : ℤ) else -1) (by funext i; cases i <;> decide)
  obtain ⟨k,hk⟩ := isUnit_iff_dvd_one.mp h2
  omega

#print axioms raw_actual_selected_rows
#print axioms raw_literal_affine_sign_half
#print axioms raw_same_stock_phase_coordinate
#print axioms raw_actual_quotient_points
#print axioms raw_book_standard_tensor_on_actual_D
#print axioms raw_signed_row_nontrivial_bezout
#print axioms raw_even_row_not_primitive
end RawActualFacetRealizationRelabeling
