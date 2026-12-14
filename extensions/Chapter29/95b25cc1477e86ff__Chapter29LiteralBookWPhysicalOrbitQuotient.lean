import CannasHarness.Chapter29LiteralBookWPhysicalCovector
import Mathlib.GroupTheory.GroupAction.Defs

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector

variable {K I : Type} (normal : I → K → ℤ) (bound : I → ℝ) (rows : Finset I)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "N" => (b).ker
local notation "R" => bookWPhysicalLevelRotation normal bound rows

/-- Actual diagonal action of the genuine signed normal kernel, not a
chosen model subgroup. -/
@[implicit_reducible]
def bookWPhysicalKernelAction : AddAction N Z where
  vadd a w := R a.val w
  zero_vadd w := bookWPhysicalLevelRotation_zero normal bound rows w
  add_vadd a c w := bookWPhysicalLevelRotation_add normal bound rows a.val c.val w

def bookWPhysicalOrbitRel : Setoid Z :=
  letI := bookWPhysicalKernelAction normal bound rows
  AddAction.orbitRel N Z

local notation "s" => bookWPhysicalOrbitRel normal bound rows

abbrev BookWPhysicalOrbitQuotient : Type := Quotient s

local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows

def bookWPhysicalProject (w : Z) : Q := Quotient.mk s w

local notation "πw" => bookWPhysicalProject normal bound rows

theorem bookWPhysicalOrbitRel_iff (x y : Z) :
    s x y ↔ ∃ a : S, b a = 0 ∧ R a y = x := by
  change (∃ a : N, R a.val y = x) ↔ _
  exact ⟨fun ⟨a,h⟩ => ⟨a.val,a.property,h⟩,fun ⟨a,h,k⟩ => ⟨⟨a,h⟩,k⟩⟩

theorem bookWPhysicalProject_eq_iff (x y : Z) :
    πw x = πw y ↔ ∃ a : S, b a = 0 ∧ R a y = x :=
  (@Quotient.eq _ s x y).trans (bookWPhysicalOrbitRel_iff normal bound rows x y)

theorem bookWPhysicalProject_surjective : Surjective πw := Quotient.exists_rep

theorem bookWPhysicalProject_continuous : Continuous πw := continuous_quotient_mk'

theorem bookWPhysicalLevelRotation_continuous (w : Z) :
    Continuous (fun a : S => R a w) := by
  apply Continuous.subtype_mk
  change Continuous (fun a : S => bookWPhysicalRotation rows a w.val)
  apply continuous_pi
  intro j
  exact (continuous_subtype_val.comp
    (literalBookAddCircleGeometricHomeo.continuous.comp (continuous_apply j))).mul continuous_const

variable [Fintype K]
variable (hβ : Surjective (bookWPhysicalRealNormal normal rows))
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)

/-- The actual covector descends along the literal kernel orbits. -/
def bookWPhysicalQuotientMoment : Q → V :=
  Quotient.lift (bookWPhysicalMomentAt normal bound rows hβ) (by
    intro x y h
    obtain ⟨a,_ha,hxy⟩ := (bookWPhysicalOrbitRel_iff normal bound rows x y).mp h
    rw [← hxy,bookWPhysicalMomentAt_rotation])

local notation "μ" => bookWPhysicalQuotientMoment normal bound rows hβ

theorem bookWPhysicalQuotientMoment_project (w : Z) :
    μ (πw w) = bookWPhysicalMomentAt normal bound rows hβ w := rfl

theorem bookWPhysicalQuotientMoment_project_row (w : Z) (i : D) :
    μ (πw w) (bookWPhysicalNormalRow normal rows i) =
      bound i.val - Real.pi * Complex.normSq (w.val i) :=
  bookWPhysicalMomentAt_row normal bound rows hβ w i

theorem bookWPhysicalQuotientMoment_project_active (w : Z) (i : D) :
    μ (πw w) (bookWPhysicalNormalRow normal rows i) = bound i.val ↔ w.val i = 0 :=
  bookWPhysicalMomentAt_active_iff normal bound rows hβ w i

theorem bookWPhysicalQuotientMoment_mem (w : Q) :
    μ w ∈ bookWPhysicalHalfspace normal bound rows := by
  obtain ⟨x,rfl⟩ := bookWPhysicalProject_surjective normal bound rows w
  exact bookWPhysicalMomentAt_mem normal bound rows hβ x

#print axioms bookWPhysicalOrbitRel_iff
#print axioms bookWPhysicalProject_eq_iff
#print axioms bookWPhysicalProject_surjective
#print axioms bookWPhysicalProject_continuous
#print axioms bookWPhysicalLevelRotation_continuous
#print axioms bookWPhysicalQuotientMoment_project
#print axioms bookWPhysicalQuotientMoment_project_row
#print axioms bookWPhysicalQuotientMoment_project_active
#print axioms bookWPhysicalQuotientMoment_mem
end CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
