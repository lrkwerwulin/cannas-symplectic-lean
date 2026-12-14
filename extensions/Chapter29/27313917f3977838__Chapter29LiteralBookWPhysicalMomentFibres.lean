import CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1750000
noncomputable section

open Set Function Topology Complex
namespace CannasHarness.Chapter29LiteralBookWPhysicalMomentFibres
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction

variable {K I : Type}
variable (normal : I → K → ℤ) (bound : I → ℝ) (rows : Finset I)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "T" => (K → BookAddCircle)
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "R" => bookWPhysicalLevelRotation normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "Rᑫ" => bookWPhysicalAmbientQuotientRotation normal bound rows

/-- Equal absolute squares give an actual coordinate phase rotation
on all retained facets, even when some coordinates vanish. -/
theorem bookWPhysicalLevel_same_radii_rotation (w z : Z)
    (h : ∀ i : D, Complex.normSq (z.val i) = Complex.normSq (w.val i)) :
    ∃ a : S, R a w = z := by
  have hphase : ∀ i : D, ∃ a : BookAddCircle,
      (literalBookAddCircleGeometricHomeo a).val * w.val i = z.val i := by
    intro i
    by_cases hw : w.val i = 0
    · have hz : z.val i = 0 := Complex.normSq_eq_zero.mp (by simpa [hw] using h i)
      exact ⟨0,by simp only [hw,hz,mul_zero]⟩
    · have hsq := h i
      rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hsq
      have hn : ‖z.val i‖ = ‖w.val i‖ := by
        simpa only [abs_of_nonneg (norm_nonneg _)] using
          (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
      let u : BookUnitPhase := bookPhasePoint (z.val i / w.val i) (by
        rw [norm_div,hn,div_self (norm_ne_zero_iff.mpr hw)])
      refine ⟨literalBookAddCircleGeometricHomeo.symm u,?_⟩
      rw [literalBookAddCircleGeometricHomeo.apply_symm_apply]
      exact div_mul_cancel₀ _ hw
  choose a ha using hphase
  exact ⟨a,Subtype.ext (funext ha)⟩

variable [Fintype K]
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "res" => bookWPhysicalResidualRotation normal bound rows

/-- At the actual moment value of each physical quotient point, the
whole fibre is the orbit. No connectedness assumption is invoked:
this is deduced from the literal signed modulus readouts. -/
theorem bookWPhysicalMoment_fiber_ambient_orbit (hβ : Surjective β) (x : Q) :
    (μ hβ) ⁻¹' ({μ hβ x} : Set ((K → ℝ) →L[ℝ] ℝ)) =
      range (fun a : S => Rᑫ a x) := by
  obtain ⟨w,rfl⟩ := bookWPhysicalProject_surjective normal bound rows x
  ext y
  constructor
  · intro hy
    obtain ⟨z,rfl⟩ := bookWPhysicalProject_surjective normal bound rows y
    have he : μ hβ (πw z) = μ hβ (πw w) := hy
    have hnorm (i : D) : Complex.normSq (z.val i) = Complex.normSq (w.val i) := by
      have hh := congrArg (fun q : (K → ℝ) →L[ℝ] ℝ => q (bookWPhysicalNormalRow normal rows i)) he
      change μ hβ (πw z) (bookWPhysicalNormalRow normal rows i) =
        μ hβ (πw w) (bookWPhysicalNormalRow normal rows i) at hh
      rw [bookWPhysicalQuotientMoment_project_row,bookWPhysicalQuotientMoment_project_row] at hh
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith only [hh]
    obtain ⟨a,ha⟩ := bookWPhysicalLevel_same_radii_rotation normal bound rows w z hnorm
    refine ⟨a,?_⟩
    change Rᑫ a (πw w) = πw z
    rw [bookWPhysicalAmbientQuotientRotation_project,ha]
  · rintro ⟨a,rfl⟩
    change μ hβ (Rᑫ a (πw w)) = μ hβ (πw w)
    rw [bookWPhysicalAmbientQuotientRotation_project,bookWPhysicalQuotientMoment_project,
      bookWPhysicalQuotientMoment_project,bookWPhysicalMomentAt_rotation]

theorem bookWPhysicalMoment_fiber_residual_orbit (hβ : Surjective β) (x : Q) :
    (μ hβ) ⁻¹' ({μ hβ x} : Set ((K → ℝ) →L[ℝ] ℝ)) =
      range (fun t : T => res hβ t x) := by
  rw [bookWPhysicalMoment_fiber_ambient_orbit]
  ext y
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨b a,?_⟩
    change res hβ (b a) x = y
    rw [bookWPhysicalResidualRotation_of_lift normal bound rows hβ (b a) a rfl]
    exact ha
  · rintro ⟨t,ht⟩
    exact ⟨bookWPhysicalPhaseLift normal rows hβ t,ht⟩

/-- Actual attained fibres of this explicit author level are path
connected, by a continuous physical phase parameterization. This is
not a connectedness claim for an arbitrary original toric manifold. -/
theorem bookWPhysicalMoment_fiber_isPathConnected (hβ : Surjective β) (x : Q) :
    IsPathConnected ((μ hβ) ⁻¹' ({μ hβ x} : Set ((K → ℝ) →L[ℝ] ℝ))) := by
  obtain ⟨w,rfl⟩ := bookWPhysicalProject_surjective normal bound rows x
  rw [bookWPhysicalMoment_fiber_ambient_orbit]
  refine ⟨πw w,⟨0,bookWPhysicalAmbientQuotientRotation_zero normal bound rows _⟩,?_⟩
  rintro _ ⟨a,rfl⟩
  obtain ⟨v,rfl⟩ := literalBookStockPeriod_surjective D a
  let c : ℝ → S := fun t => literalBookStockPeriod D (fun i => t * v i)
  have hc : Continuous c := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.mul continuous_const)
  have h0 : c 0 = 0 := by
    funext i
    change (((0 : ℝ) * v i : ℝ) : BookAddCircle) = 0
    rw [zero_mul]
    rfl
  have h1 : c 1 = literalBookStockPeriod D v := by
    funext i
    change (((1 : ℝ) * v i : ℝ) : BookAddCircle) = (v i : BookAddCircle)
    rw [one_mul]
  have hp : Continuous (fun t : ℝ => πw (R (c t) w)) :=
    (bookWPhysicalProject_continuous normal bound rows).comp
      ((bookWPhysicalLevelRotation_continuous normal bound rows w).comp hc)
  refine JoinedIn.ofLine (f := fun t : ℝ => πw (R (c t) w)) hp.continuousOn ?_ ?_ ?_
  · rw [h0,bookWPhysicalLevelRotation_zero]
  · rw [h1]
    exact (bookWPhysicalAmbientQuotientRotation_project normal bound rows _ w).symm
  · rintro _ ⟨t,_,rfl⟩
    exact ⟨c t,bookWPhysicalAmbientQuotientRotation_project normal bound rows (c t) w⟩

#print axioms bookWPhysicalLevel_same_radii_rotation
#print axioms bookWPhysicalMoment_fiber_ambient_orbit
#print axioms bookWPhysicalMoment_fiber_residual_orbit
#print axioms bookWPhysicalMoment_fiber_isPathConnected
end CannasHarness.Chapter29LiteralBookWPhysicalMomentFibres
