import CannasHarness.Chapter29ActualFacetPositiveStrictInterior
import CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
import Mathlib.Algebra.Group.Action.Faithful

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section

open Set Function
namespace CannasHarness.Chapter29ActualFacetOriginalResidualEffective
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetMonomialRightInverse
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
open CannasHarness.Chapter29ActualFacetPositiveStrictInterior

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "G" => (↥A.indices → Circle)
local notation "T" => (K → Circle)
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "π" => facetActualOrbitProject A
local notation "b" => facetPhaseNormal A
local notation "ρ" => facetLevelRotation A
local notation "Ares" => facetActualResidualRotation A hP hInt
local notation "Act" => facetActualResidualMulAction A hP hInt
local notation "μ" => facetActualResidualMoment A hP

/-- At an original point with every coordinate nonzero, quotient
isotropy means a genuine ambient lift equals one original kernel
phase. This uses equality of the actual complex coordinates. -/
theorem facetActualResidualRotation_at_nonzero_eq_self_iff (z : Z)
    (hz : ∀ i : ↥A.indices, z.val i ≠ 0) (t : T) :
    Ares t (π z) = π z ↔ t = 1 := by
  constructor
  · intro h
    let m := facetQuotientActualMarkAt A hP hInt (π z)
    let g : G := facetActiveMonomialSection A m.vertex m.dual t
    have hg : b g = t := facetActiveMonomialSection_rightInverse A m.vertex m.dual t
    have he : π (ρ g z) = π z := (facetActualResidualRotation_project A hP hInt g z).symm.trans
      ((congrArg (fun s : T ↦ Ares s (π z)) hg).trans h)
    obtain ⟨k,hk,hrot⟩ := (facetOrbitRel_iff A (ρ g z) z).mp
      ((facetActualOrbitProject_fiber_iff A (ρ g z) z).mp he)
    have hG : g = k := by
      funext i
      apply Subtype.ext
      have hi := congrArg (fun x : Z ↦ x.val i) hrot
      change (k i : ℂ) * z.val i = (g i : ℂ) * z.val i at hi
      exact mul_right_cancel₀ (hz i) hi.symm
    exact hg.symm.trans ((congrArg (b : G → T) hG).trans hk)
  · rintro rfl
    exact facetActualResidualRotation_one A hP hInt (π z)

/-- A genuine quotient point over the strict physical interior has
trivial stabilizer. This does not assert freeness at boundary points. -/
theorem facetActualResidualRotation_exists_free_interior_point (hNe : P.Nonempty) :
    ∃ q : Q, μ q ∈ interior P ∧ ∀ t : T, Ares t q = q ↔ t = 1 := by
  obtain ⟨p,hp,z,hz,hpos⟩ := facetActualInteriorPositiveLevelPoint_exists A hP hInt hNe
  have hn (i : ↥A.indices) : z.val i ≠ 0 := by
    intro hi
    have h := (hpos i).1
    rw [hi,Complex.zero_re] at h
    exact (lt_irrefl (0 : ℝ)) h
  exact ⟨π z,hz.symm ▸ hp,facetActualResidualRotation_at_nonzero_eq_self_iff A hP hInt z hn⟩

/-- Effective in the usual sense of having no nonidentity element
that fixes every point of the actual original quotient. -/
theorem facetActualResidualRotation_effective (hNe : P.Nonempty) :
    ∀ t : T, (∀ q : Q, Ares t q = q) → t = 1 := by
  obtain ⟨q,_,hq⟩ := facetActualResidualRotation_exists_free_interior_point A hP hInt hNe
  intro t ht
  exact (hq t).mp (ht q)

theorem facetActualResidualMulAction_faithful (hNe : P.Nonempty) :
    letI := Act
    FaithfulSMul T Q := by
  letI := Act
  exact faithfulSMul_iff.mpr (facetActualResidualRotation_effective A hP hInt hNe)

#print axioms facetActualResidualRotation_at_nonzero_eq_self_iff
#print axioms facetActualResidualRotation_exists_free_interior_point
#print axioms facetActualResidualRotation_effective
#print axioms facetActualResidualMulAction_faithful
end CannasHarness.Chapter29ActualFacetOriginalResidualEffective
