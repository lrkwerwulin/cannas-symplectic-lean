import CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
import Mathlib.Topology.Order.LeftRightNhds

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Filter Function
open scoped Topology
namespace CannasHarness.Chapter29ActualFacetRealizationRelabeling
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (B : ActualPrimitiveFacetPresentation K J P)

theorem facetLevelRotation_mul (g h : ↥A.indices → Circle) (z : facetLevel A) :
    facetLevelRotation A (g * h) z = facetLevelRotation A g (facetLevelRotation A h z) := by
  apply Subtype.ext
  funext i
  change ((g i * h i : Circle) : ℂ) * z.val i = (g i : ℂ) * ((h i : ℂ) * z.val i)
  rw [Circle.coe_mul,mul_assoc]

/-- The full phase product acts on the quotient by the actual integer kernel. -/
def facetQuotientRotation (g : ↥A.indices → Circle) : facetQuotient A → facetQuotient A :=
  Quotient.map' (facetLevelRotation A g) (by
    intro x y h
    obtain ⟨h0,hh,hxy⟩ := (facetOrbitRel_iff A x y).mp h
    apply (facetOrbitRel_iff A _ _).mpr
    refine ⟨h0,hh,?_⟩
    rw [← facetLevelRotation_mul, mul_comm h0 g,facetLevelRotation_mul,hxy])

theorem facetQuotientRotation_mk (g : ↥A.indices → Circle) (z : facetLevel A) :
    facetQuotientRotation A g (Quotient.mk (facetOrbitRel A) z) =
      Quotient.mk (facetOrbitRel A) (facetLevelRotation A g z) := rfl

/-- The normal homomorphism identifies exactly the phase labels needed
for well-definedness on the quotient. This implication does not assume
surjectivity of the normal homomorphism or a chosen pivot section. -/
theorem facetQuotientRotation_eq_of_same_stock_phase (g h : ↥A.indices → Circle)
    (hg : facetPhaseNormal A g = facetPhaseNormal A h) :
    facetQuotientRotation A g = facetQuotientRotation A h := by
  funext z
  induction z using Quotient.inductionOn with
  | _ z =>
    rw [facetQuotientRotation_mk,facetQuotientRotation_mk]
    apply Quotient.sound
    apply (facetOrbitRel_iff A _ _).mpr
    refine ⟨g * h⁻¹,?_ ,?_⟩
    · rw [map_mul,map_inv,hg,mul_inv_cancel]
    · rw [← facetLevelRotation_mul,mul_assoc,inv_mul_cancel,mul_one]

variable (e : ↥A.indices ≃ ↥B.indices)
  (he : ∀ i, actualPrimitiveFacetNormalBound A i = actualPrimitiveFacetNormalBound B (e i))

theorem facetQuotientHomeomorph_stock_equivariance (g : ↥A.indices → Circle) (z : facetQuotient A) :
    facetQuotientHomeomorph A B e he (facetQuotientRotation A g z) =
      facetQuotientRotation B (facetReindex A B e g) (facetQuotientHomeomorph A B e he z) := by
  induction z using Quotient.inductionOn with
  | _ z =>
    rw [facetQuotientRotation_mk,facetQuotientHomeomorph_mk,
      facetQuotientHomeomorph_mk,facetQuotientRotation_mk,facetLevelHomeomorph_rotation]

/-- The physical covector graph descends to the actual orbit quotient.
No arbitrary choice of a covector for individual phase representatives is used. -/
def facetQuotientCovectorGraph (z : facetQuotient A) (q : (K → ℝ) →L[ℝ] ℝ) : Prop :=
  Quotient.lift (fun x : facetLevel A ↦ facetFeasibleCovectorGraph A x.val q) (by
    intro x y h
    obtain ⟨g,_hg,hxy⟩ := (facetOrbitRel_iff A x y).mp h
    rw [← hxy]
    apply propext
    change (q ∈ P ∧ ∀ i : ↥A.indices, Complex.normSq (facetRotation A g y.val i) = _) ↔
      (q ∈ P ∧ ∀ i : ↥A.indices, Complex.normSq (y.val i) = _)
    simp only [facetRotation_normSq]) z

theorem facetQuotientCovectorGraph_mk (z : facetLevel A) (q : (K → ℝ) →L[ℝ] ℝ) :
    facetQuotientCovectorGraph A (Quotient.mk (facetOrbitRel A) z) q ↔
      facetFeasibleCovectorGraph A z.val q := Iff.rfl

theorem facetQuotientHomeomorph_covector (z : facetQuotient A) (q : (K → ℝ) →L[ℝ] ℝ) :
    facetQuotientCovectorGraph A z q ↔
      facetQuotientCovectorGraph B (facetQuotientHomeomorph A B e he z) q := by
  induction z using Quotient.inductionOn with
  | _ z =>
    rw [facetQuotientHomeomorph_mk,facetQuotientCovectorGraph_mk,facetQuotientCovectorGraph_mk]
    exact facetFeasibleCovectorGraph_reindex A B e he z.val q

/-- An ambient interior point of the true P is strict on every
primitive original support. A nonzero real column admits a direction
of positive covector evaluation, so equality contradicts openness. -/
theorem facetStrict_of_true_interior (x : (K → ℝ) →L[ℝ] ℝ) (hx : x ∈ interior P) :
    ∀ i ∈ A.indices, x (realRow (A.rows i)) < A.bounds i := by
  intro i hi
  let b := realRow (A.rows i)
  have hb : b ≠ 0 := actualPrimitiveFacet_normal_ne_zero A i hi
  have hX : x ∈ finiteHalfspacePolytope (realRow ∘ A.rows) A.bounds A.indices :=
    A.carrier ▸ interior_subset hx
  have hxi : x b ≤ A.bounds i := hX i hi
  by_contra! hn
  have heq := le_antisymm hxi hn
  have hd : ∃ ℓ : (K → ℝ) →ₗ[ℝ] ℝ, ℓ b ≠ 0 := by
    by_contra! h
    exact hb ((Module.forall_dual_apply_eq_zero_iff ℝ b).mp h)
  obtain ⟨ℓ,hℓ⟩ := hd
  let d := (ℓ b) • ℓ.toContinuousLinearMap
  have hD : 0 < d b := by
    change 0 < ℓ b * ℓ b
    exact mul_self_pos.mpr hℓ
  have hC : Continuous (fun t : ℝ ↦ x + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hN : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ P := by
    apply hC.continuousAt.preimage_mem_nhds
    simpa only [zero_smul,add_zero] using mem_interior_iff_mem_nhds.mp hx
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,htP,ht⟩ := ((hN.filter_mono nhdsWithin_le_nhds).and hPos).exists
  have hIn : x + t • d ∈ finiteHalfspacePolytope (realRow ∘ A.rows) A.bounds A.indices :=
    A.carrier ▸ htP
  have hr : x b + t * d b ≤ A.bounds i := hIn i hi
  linarith [mul_pos ht hD]

/-- Complete concrete global relabeling data of the raw Chapter 29
realization, before installing any quotient manifold atlas. -/
structure FacetRealizationRelabeling where
  indexing : ↥A.indices ≃ ↥B.indices
  label_match : ∀ i, actualPrimitiveFacetNormalBound A i = actualPrimitiveFacetNormalBound B (indexing i)
  quotientMap : facetQuotient A ≃ₜ facetQuotient B
  actual_quotient_map : quotientMap = facetQuotientHomeomorph A B indexing label_match
  actual_stock_phase : ∀ g : ↥A.indices → Circle,
    facetPhaseNormal B (facetReindex A B indexing g) = facetPhaseNormal A g
  actual_stock_action : ∀ g z,
    quotientMap (facetQuotientRotation A g z) =
      facetQuotientRotation B (facetReindex A B indexing g) (quotientMap z)
  actual_physical_covector : ∀ z q,
    facetQuotientCovectorGraph A z q ↔ facetQuotientCovectorGraph B (quotientMap z) q
  actual_standard_tensor : ∀ u v : ↥A.indices → ℂ,
    facetAmbientStandardTensor B (facetReindexComplex A B indexing u) (facetReindexComplex A B indexing v) =
      facetAmbientStandardTensor A u v

/-- Two actual irredundant primitive presentations of the same P
from a true ambient interior point give the same affine-kernel
construction up to a literal coordinate permutation. -/
theorem exists_facetRealizationRelabeling (hx : (interior P).Nonempty) :
    Nonempty (FacetRealizationRelabeling A B) := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨e,he⟩ := actualPrimitiveFacetPresentations_exact_reindex A B x (facetStrict_of_true_interior A x hx)
  exact ⟨⟨e,he,facetQuotientHomeomorph A B e he,rfl,facetPhaseNormal_reindex A B e he,
    facetQuotientHomeomorph_stock_equivariance A B e he,
    facetQuotientHomeomorph_covector A B e he,facetAmbientStandardTensor_reindex A B e⟩⟩

#print axioms facetQuotientRotation_eq_of_same_stock_phase
#print axioms facetQuotientHomeomorph_stock_equivariance
#print axioms facetQuotientHomeomorph_covector
#print axioms facetStrict_of_true_interior
#print axioms exists_facetRealizationRelabeling
end CannasHarness.Chapter29ActualFacetRealizationRelabeling
