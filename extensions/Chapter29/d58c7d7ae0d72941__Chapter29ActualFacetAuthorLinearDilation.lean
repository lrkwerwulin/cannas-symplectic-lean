import CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
import CannasHarness.Chapter29ActualFacetPhaseQuotientTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport

/-- The positive real scalar taking the author's literal coordinate w
to the normalized coordinate z, with the period-one circles unchanged. -/
def facetAuthorDilationScale : ℝ := Real.sqrt (2 * Real.pi)

theorem facetAuthorDilationScale_pos : 0 < facetAuthorDilationScale :=
  Real.sqrt_pos.2 (by positivity)

theorem facetAuthorDilationScale_sq : facetAuthorDilationScale ^ 2 = 2 * Real.pi :=
  Real.sq_sqrt (by positivity)

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "E" => (↥A.indices → ℂ)
local notation "G" => (↥A.indices → Circle)
local notation "c" => facetAuthorDilationScale

/-- The actual linear equivalence in the same facet-labelled ambient
product, not a rescaling of the moment image or a new phase group. -/
def facetAuthorDilation : E ≃L[ℝ] E :=
  (Units.mk0 c (ne_of_gt facetAuthorDilationScale_pos)) • ContinuousLinearEquiv.refl ℝ E

local notation "D" => facetAuthorDilation A

theorem facetAuthorDilation_apply (w : E) (i : ↥A.indices) :
    D w i = c • w i := rfl

theorem facetAuthorDilation_inv_apply (z : E) (i : ↥A.indices) :
    (D).symm z i = c⁻¹ • z i := rfl

theorem facetAuthorDilation_hasFDerivAt (w : E) :
    HasFDerivAt (D : E → E) (D).toContinuousLinearMap w :=
  (D).toContinuousLinearMap.hasFDerivAt

theorem facetAuthorDilation_inv_hasFDerivAt (z : E) :
    HasFDerivAt ((D).symm : E → E) (D).symm.toContinuousLinearMap z :=
  (D).symm.toContinuousLinearMap.hasFDerivAt

theorem facetAuthorDilation_normSq (w : E) (i : ↥A.indices) :
    Complex.normSq (D w i) = (2 * Real.pi) * Complex.normSq (w i) := by
  rw [facetAuthorDilation_apply,Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal,
    ← pow_two,facetAuthorDilationScale_sq]

/-- The diagonal phase is the very same element of the original stock
product of circles, at every ambient point. -/
theorem facetAuthorDilation_rotation (g : G) (w : E) :
    D (facetRotation A g w) = facetRotation A g (D w) := by
  funext i
  simp only [facetRotation,facetAuthorDilation_apply,Complex.real_smul]
  exact mul_left_comm _ _ _

/-- On the full real ambient tangent space, D*[(2π)⁻¹ ω_std] = ω_std.
The positive area orientation is kept in each literal slot. -/
theorem facetAuthorDilation_area_pullback (u v : E) :
    (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A (D u) (D v) =
      facetAmbientStandardTensor A u v := by
  have h : facetAmbientStandardTensor A (D u) (D v) =
      (2 * Real.pi) * facetAmbientStandardTensor A u v := by
    unfold facetAmbientStandardTensor
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [facetAuthorDilation_apply,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    calc
      _ = c ^ 2 * ((u i).re * (v i).im - (u i).im * (v i).re) := by ring
      _ = _ := by rw [facetAuthorDilationScale_sq]
  rw [h,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

/-- Literal author's affine torus moment in the w coordinates:
λ_i − π|w_i|², with no unannounced scale on λ or the physical covector. -/
def facetAuthorMomentCoordinate (w : E) (i : ↥A.indices) : ℝ :=
  A.bounds i.val - Real.pi * Complex.normSq (w i)

theorem facetAuthorMomentCoordinate_eq_normalized (w : E) (i : ↥A.indices) :
    facetAuthorMomentCoordinate A w i = A.bounds i.val - Complex.normSq (D w i) / 2 := by
  rw [facetAuthorMomentCoordinate,facetAuthorDilation_normSq]
  ring

def facetAuthorAffineValue (w : E) (a : ↥A.indices → ℝ) : ℝ :=
  ∑ i, a i * facetAuthorMomentCoordinate A w i

theorem facetAuthorAffineValue_eq_normalized (w : E) (a : ↥A.indices → ℝ) :
    facetAuthorAffineValue A w a = facetAffineValue A (D w) a := by
  unfold facetAuthorAffineValue facetAffineValue
  simp only [facetAuthorMomentCoordinate_eq_normalized]

/-- Literal physical moment equations at all original facets, on the same P. -/
def facetAuthorFeasibleCovectorGraph (w : E) (q : (K → ℝ) →L[ℝ] ℝ) : Prop :=
  q ∈ P ∧ ∀ i : ↥A.indices, q (realRow (A.rows i.val)) = facetAuthorMomentCoordinate A w i

theorem facetAuthorFeasibleCovectorGraph_iff_normalized (w : E) (q : (K → ℝ) →L[ℝ] ℝ) :
    facetAuthorFeasibleCovectorGraph A w q ↔ facetFeasibleCovectorGraph A (D w) q := by
  unfold facetAuthorFeasibleCovectorGraph facetFeasibleCovectorGraph
  apply and_congr_right'
  constructor
  · intro h i
    have hi := h i
    rw [facetAuthorMomentCoordinate_eq_normalized] at hi
    linarith only [hi]
  · intro h i
    rw [facetAuthorMomentCoordinate_eq_normalized]
    linarith only [h i]

#print axioms facetAuthorDilationScale_pos
#print axioms facetAuthorDilationScale_sq
#print axioms facetAuthorDilation_apply
#print axioms facetAuthorDilation_inv_apply
#print axioms facetAuthorDilation_hasFDerivAt
#print axioms facetAuthorDilation_inv_hasFDerivAt
#print axioms facetAuthorDilation_normSq
#print axioms facetAuthorDilation_rotation
#print axioms facetAuthorDilation_area_pullback
#print axioms facetAuthorMomentCoordinate_eq_normalized
#print axioms facetAuthorAffineValue_eq_normalized
#print axioms facetAuthorFeasibleCovectorGraph_iff_normalized
end CannasHarness.Chapter29ActualFacetAuthorLinearDilation
