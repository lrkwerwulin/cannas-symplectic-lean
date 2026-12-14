import CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
import CannasHarness.Chapter29LiteralBookWPhysicalActiveExtension
import CannasHarness.Chapter29LiteralBookGeometricStabilizerQuotient

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1950000
noncomputable section

open Set Function Topology
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookGeometricActiveStabilizer
open CannasHarness.Chapter29LiteralBookGeometricClockMonomial
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookGeometricStabilizerQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalActiveExtension

variable {K I : Type}
variable (normal : I → K → ℤ) (bound : I → ℝ) (rows : Finset I)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "T" => (K → BookAddCircle)
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "βr" => bookWPhysicalNormalRow normal rows
local notation "R" => bookWPhysicalLevelRotation normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows

/-- On actual geometric unit phases the full normal hom is
literally the book's signed monomial, including negative exponents. -/
theorem bookWPhysicalPhaseNormal_geometric (u : D → BookUnitPhase) (k : K) :
    (bookGeometricUnitProductHomeo K (b ((bookGeometricUnitProductHomeo D).symm u)) k).val =
      ∏ j : D, (u j).val ^ (normal j.val k) := by
  obtain ⟨v,hv⟩ := bookGeometricPhaseFamily_real_lifts u
  have he : bookGeometricUnitProductHomeo D (literalBookStockPeriod D v) = u :=
    (bookGeometricUnitProductHomeo_real v).trans (funext hv)
  rw [← he,(bookGeometricUnitProductHomeo D).symm_apply_apply,
    bookWPhysicalPhaseNormal_period,bookGeometricUnitProductHomeo_real]
  change P (β v k) = ∏ j : D, (bookGeometricUnitProductHomeo D (literalBookStockPeriod D v) j).val ^
    (normal j.val k)
  rw [bookGeometricUnitProductHomeo_real,bookWPhysicalRealNormal_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,bookWPhysicalNormalRow]
  exact bookGeometricClock_monomial v (fun j : D => normal j.val k)

variable [Fintype K]
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "res" => bookWPhysicalResidualRotation normal bound rows
local notation "pₐ" => bookWPhysicalActiveExtension normal bound rows
local notation "A" => literalBookMarkActiveLabel normal bound rows

theorem bookWPhysicalActiveExtension_fixes (hβ : Surjective β) (w : Z) (a : A (μ hβ (πw w)) → BookAddCircle) :
    R (pₐ (μ hβ (πw w)) a) w = w := by
  apply (bookWPhysicalLevelRotation_fix_iff normal bound rows _ w).mpr
  intro i hi
  apply bookWPhysicalActiveExtension_inactive
  intro h
  exact hi ((bookWPhysicalQuotientMoment_project_active normal bound rows hβ w i).mp h)

theorem bookWPhysicalLevelFix_factors_active (hβ : Surjective β) (w : Z) (c : S) (h : R c w = w) :
    ∃ a : A (μ hβ (πw w)) → BookAddCircle, pₐ (μ hβ (πw w)) a = c := by
  apply bookWPhysicalActiveExtension_exists_of_support
  intro i hi
  apply (bookWPhysicalLevelRotation_fix_iff normal bound rows c w).mp h i
  intro hz
  exact hi ((bookWPhysicalQuotientMoment_project_active normal bound rows hβ w i).mpr hz)

/-- The entire original residual stabilizer, not only its identity
component or an infinitesimal stabilizer. -/
def bookWPhysicalResidualStabilizer (hβ : Surjective β) (x : Q) : AddSubgroup T :=
  letI := bookWPhysicalResidualAddAction normal bound rows hβ
  AddAction.stabilizer T x

local notation "H" => bookWPhysicalResidualStabilizer normal bound rows

omit [Fintype K] in
theorem bookWPhysicalResidualStabilizer_mem (hβ : Surjective β) (x : Q) (t : T) :
    t ∈ H hβ x ↔ res hβ t x = x := Iff.rfl

/-- Exact active phase subgroup in the genuine literal-w residual
action. The proof lifts a fixing phase, removes only a genuine
kernel phase, then cancels the unchanged nonzero coordinates. -/
theorem bookWPhysicalResidualStabilizer_eq_active (hβ : Surjective β) (x : Q) :
    H hβ x = literalBookActivePhaseSubgroup normal bound rows (μ hβ x) := by
  obtain ⟨w,rfl⟩ := bookWPhysicalProject_surjective normal bound rows x
  ext t
  rw [bookWPhysicalResidualStabilizer_mem]
  change res hβ t (πw w) = πw w ↔
    ∃ a : A (μ hβ (πw w)) → BookAddCircle, literalBookActiveAddPhase normal bound rows (μ hβ (πw w)) a = t
  constructor
  · intro h
    let a := bookWPhysicalPhaseLift normal rows hβ t
    have ha : b a = t := bookWPhysicalPhaseLift_projection normal rows hβ t
    rw [← ha,bookWPhysicalResidualRotation_project] at h
    obtain ⟨n,hn,hr⟩ := (bookWPhysicalProject_eq_iff normal bound rows _ _).mp h
    have hFix : R (a-n) w = w := by
      calc
        R (a-n) w = R ((-n)+a) w := by rw [sub_eq_add_neg,add_comm a (-n)]
        _ = R (-n) (R a w) := bookWPhysicalLevelRotation_add normal bound rows (-n) a w
        _ = R (-n) (R n w) := congrArg (R (-n)) hr.symm
        _ = R ((-n)+n) w := (bookWPhysicalLevelRotation_add normal bound rows (-n) n w).symm
        _ = w := by rw [neg_add_cancel,bookWPhysicalLevelRotation_zero]
    obtain ⟨u,hu⟩ := bookWPhysicalLevelFix_factors_active normal bound rows hβ w (a-n) hFix
    refine ⟨u,?_⟩
    rw [← bookWPhysicalActiveExtension_normal,hu,map_sub,ha,hn,sub_zero]
  · rintro ⟨a,ha⟩
    have he : b (pₐ (μ hβ (πw w)) a) = t :=
      (bookWPhysicalActiveExtension_normal normal bound rows (μ hβ (πw w)) a).trans ha
    rw [← he,bookWPhysicalResidualRotation_project,
      bookWPhysicalActiveExtension_fixes normal bound rows hβ]

/-- The actual same stabilizer in physical complex phases is exactly
the signed active monomial image previously constructed without a mark. -/
theorem bookWPhysicalResidualGeometricFix_iff (hβ : Surjective β) (x : Q) (g : K → BookUnitPhase) :
    res hβ ((bookGeometricUnitProductHomeo K).symm g) x = x ↔
      g ∈ range (literalBookGeometricStabilizerMap normal bound rows (μ hβ x)) := by
  rw [← bookWPhysicalResidualStabilizer_mem,
    bookWPhysicalResidualStabilizer_eq_active]
  exact (QuotientAddGroup.eq_zero_iff
    (N := literalBookActivePhaseSubgroup normal bound rows (μ hβ x))
    ((bookGeometricUnitProductHomeo K).symm g)).symm.trans
      (literalBookGeometricFaceProjection_zero_iff normal bound rows (μ hβ x) g)

theorem bookWPhysicalResidualGeometricFix_monomial (hβ : Surjective β) (x : Q) (g : K → BookUnitPhase) :
    letI : Fintype (A (μ hβ x)) := Fintype.ofFinite (A (μ hβ x))
    res hβ ((bookGeometricUnitProductHomeo K).symm g) x = x ↔
      ∃ a : A (μ hβ x) → BookUnitPhase, ∀ k : K, (g k).val =
        ∏ j : A (μ hβ x), (a j).val ^ (normal j.val.val k) := by
  letI : Fintype (A (μ hβ x)) := Fintype.ofFinite (A (μ hβ x))
  rw [bookWPhysicalResidualGeometricFix_iff]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,literalBookGeometricStabilizerMap_monomial normal bound rows (μ hβ x) a⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    funext k
    apply Subtype.ext
    exact (literalBookGeometricStabilizerMap_monomial normal bound rows (μ hβ x) a k).trans (ha k).symm

#print axioms bookWPhysicalPhaseNormal_geometric
#print axioms bookWPhysicalActiveExtension_fixes
#print axioms bookWPhysicalLevelFix_factors_active
#print axioms bookWPhysicalResidualStabilizer_mem
#print axioms bookWPhysicalResidualStabilizer_eq_active
#print axioms bookWPhysicalResidualGeometricFix_iff
#print axioms bookWPhysicalResidualGeometricFix_monomial
end CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
