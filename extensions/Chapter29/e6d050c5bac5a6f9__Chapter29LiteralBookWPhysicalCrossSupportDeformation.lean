import CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportLevel
import CannasHarness.Chapter29LiteralBookWPhysicalFibreOrbitMap
import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2600000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportDeformation
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
open CannasHarness.Chapter29LiteralBookWPhysicalFibreOrbitMap
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportLevel

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "T" => (K → BookAddCircle)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "R" => bookWPhysicalLevelRotation normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "τ" => BookWCrossSupportClock
local notation "res" => bookWPhysicalResidualRotation normal bound rows
local notation "m" => bookWPhysicalCrossMoment normal bound rows
local notation "U" => bookWPhysicalCrossWindow normal bound rows
local notation "Z₀" => BookWPhysicalCrossWindowLevel normal bound rows
local notation "π₀" => bookWPhysicalCrossProject normal bound rows
local notation "L" => bookWPhysicalCrossLevel normal bound rows
local notation "R₀" => bookWPhysicalCrossWindowRotation normal bound rows
local notation "Y" => BookWPhysicalMomentFibre normal bound rows

theorem bookWPhysicalCrossLevel_same_class (hβ : Surjective β) (q₀ : P) (t : τ)
    (w y : Z₀ hβ q₀) (he : π₀ hβ q₀ w = π₀ hβ q₀ y) :
    π₀ hβ q₀ (L hβ q₀ t w) = π₀ hβ q₀ (L hβ q₀ t y) := by
  have h : πw w.val = πw y.val := congrArg (fun u : U hβ q₀ => u.val) he
  obtain ⟨a,ha,hw⟩ := (bookWPhysicalProject_eq_iff normal bound rows w.val y.val).mp h
  have he' : R₀ hβ q₀ a y = w := Subtype.ext hw
  have hw' := bookWPhysicalCrossLevel_equivariant normal bound rows hβ q₀ t a y
  rw [he'] at hw'
  apply Subtype.ext
  exact (bookWPhysicalProject_eq_iff normal bound rows (L hβ q₀ t w).val (L hβ q₀ t y).val).mpr
    ⟨a,ha,(congrArg (fun z : Z₀ hβ q₀ => z.val) hw').symm⟩

def bookWPhysicalCrossRepresentative (hβ : Surjective β) (q₀ : P) (x : U hβ q₀) :
    Z₀ hβ q₀ :=
  Classical.choose ((bookWPhysicalCrossProject_isOpenQuotientMap normal bound rows hβ q₀).surjective x)

local notation "s" => bookWPhysicalCrossRepresentative normal bound rows

theorem bookWPhysicalCrossRepresentative_project (hβ : Surjective β) (q₀ : P) (x : U hβ q₀) :
    π₀ hβ q₀ (s hβ q₀ x) = x :=
  Classical.choose_spec ((bookWPhysicalCrossProject_isOpenQuotientMap normal bound rows hβ q₀).surjective x)

/-- Deformation of the same literal quotient, with independence of
the chosen original representative checked on the entire window. -/
def bookWPhysicalCrossDeformation (hβ : Surjective β) (q₀ : P) (t : τ) (x : U hβ q₀) : U hβ q₀ :=
  π₀ hβ q₀ (L hβ q₀ t (s hβ q₀ x))

local notation "Fq" => bookWPhysicalCrossDeformation normal bound rows

theorem bookWPhysicalCrossDeformation_project (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀) :
    Fq hβ q₀ t (π₀ hβ q₀ w) = π₀ hβ q₀ (L hβ q₀ t w) :=
  bookWPhysicalCrossLevel_same_class normal bound rows hβ q₀ t _ w
    (bookWPhysicalCrossRepresentative_project normal bound rows hβ q₀ (π₀ hβ q₀ w))

theorem bookWPhysicalCrossDeformation_continuous (hβ : Surjective β) (q₀ : P) :
    Continuous (fun z : τ × U hβ q₀ => Fq hβ q₀ z.1 z.2) := by
  have hid : IsOpenQuotientMap (@id τ) := ⟨surjective_id, continuous_id, IsOpenMap.id⟩
  have hp := hid.prodMap (bookWPhysicalCrossProject_isOpenQuotientMap normal bound rows hβ q₀)
  apply hp.isQuotientMap.continuous_iff.mpr
  have he : (fun z : τ × Z₀ hβ q₀ => Fq hβ q₀ z.1 (π₀ hβ q₀ z.2)) =
      (fun z : τ × Z₀ hβ q₀ => π₀ hβ q₀ (L hβ q₀ z.1 z.2)) :=
    funext (fun z => bookWPhysicalCrossDeformation_project normal bound rows hβ q₀ z.1 z.2)
  change Continuous (fun z : τ × Z₀ hβ q₀ => Fq hβ q₀ z.1 (π₀ hβ q₀ z.2))
  rw [he]
  exact (bookWPhysicalCrossProject_isOpenQuotientMap normal bound rows hβ q₀).continuous.comp
    (bookWPhysicalCrossLevel_continuous normal bound rows hβ q₀)

theorem bookWPhysicalCrossDeformation_moment (hβ : Surjective β) (q₀ : P) (t : τ) (x : U hβ q₀) :
    μ hβ (Fq hβ q₀ t x).val = m q₀ t (μ hβ x.val) := by
  obtain ⟨w,rfl⟩ := (bookWPhysicalCrossProject_isOpenQuotientMap normal bound rows hβ q₀).surjective x
  rw [bookWPhysicalCrossDeformation_project]
  exact bookWPhysicalCrossLevel_moment normal bound rows hβ q₀ t w

theorem bookWPhysicalCrossDeformation_one (hβ : Surjective β) (q₀ : P) (x : U hβ q₀) :
    Fq hβ q₀ bookWCrossSupportClockOne x = x := by
  obtain ⟨w,rfl⟩ := (bookWPhysicalCrossProject_isOpenQuotientMap normal bound rows hβ q₀).surjective x
  rw [bookWPhysicalCrossDeformation_project,bookWPhysicalCrossLevel_one]

theorem bookWPhysicalCrossDeformation_fixed (hβ : Surjective β) (q₀ : P) (t : τ) (x : U hβ q₀)
    (hx : μ hβ x.val = q₀.val) : Fq hβ q₀ t x = x := by
  obtain ⟨w,rfl⟩ := (bookWPhysicalCrossProject_isOpenQuotientMap normal bound rows hβ q₀).surjective x
  rw [bookWPhysicalCrossDeformation_project,bookWPhysicalCrossLevel_fixed normal bound rows hβ q₀ t w hx]

theorem bookWPhysicalCrossDeformation_zero_moment (hβ : Surjective β) (q₀ : P) (x : U hβ q₀) :
    μ hβ (Fq hβ q₀ bookWCrossSupportClockZero x).val = q₀.val := by
  rw [bookWPhysicalCrossDeformation_moment,bookWPhysicalCrossMoment_zero]

theorem bookWPhysicalCrossDeformation_active_positive_time_iff (hβ : Surjective β) (q₀ : P) (t : τ)
    (ht : 0 < t.val) (x : U hβ q₀) (i : D) :
    μ hβ (Fq hβ q₀ t x).val (n i) = bound i.val ↔ μ hβ x.val (n i) = bound i.val := by
  obtain ⟨w,rfl⟩ := (bookWPhysicalCrossProject_isOpenQuotientMap normal bound rows hβ q₀).surjective x
  rw [bookWPhysicalCrossDeformation_project]
  exact bookWPhysicalCrossLevel_active_positive_time_iff normal bound rows hβ q₀ t ht w i

/-- The same original residual rotation restricted to the window. -/
def bookWPhysicalCrossResidual (hβ : Surjective β) (q₀ : P) (a : T) (x : U hβ q₀) : U hβ q₀ :=
  ⟨res hβ a x.val, show bookWPhysicalStableAt normal bound rows q₀ (μ hβ (res hβ a x.val)) from by
    rw [bookWPhysicalResidual_moment]
    exact x.property⟩

local notation "Rᑫ" => bookWPhysicalCrossResidual normal bound rows

theorem bookWPhysicalCrossResidual_project (hβ : Surjective β) (q₀ : P) (a : S) (w : Z₀ hβ q₀) :
    Rᑫ hβ q₀ (b a) (π₀ hβ q₀ w) = π₀ hβ q₀ (R₀ hβ q₀ a w) := by
  apply Subtype.ext
  exact bookWPhysicalResidualRotation_project normal bound rows hβ a w.val

theorem bookWPhysicalCrossDeformation_equivariant (hβ : Surjective β) (q₀ : P) (t : τ)
    (a : T) (x : U hβ q₀) :
    Fq hβ q₀ t (Rᑫ hβ q₀ a x) = Rᑫ hβ q₀ a (Fq hβ q₀ t x) := by
  obtain ⟨w,rfl⟩ := (bookWPhysicalCrossProject_isOpenQuotientMap normal bound rows hβ q₀).surjective x
  obtain ⟨u,rfl⟩ := bookWPhysicalPhaseNormal_surjective normal rows hβ a
  rw [bookWPhysicalCrossResidual_project,bookWPhysicalCrossDeformation_project,
    bookWPhysicalCrossLevel_equivariant,
    bookWPhysicalCrossDeformation_project,bookWPhysicalCrossResidual_project]

/-- The endpoint lands in the same actual central moment fibre. -/
def bookWPhysicalCrossRetract (hβ : Surjective β) (q₀ : P) (x : U hβ q₀) : Y hβ q₀.val :=
  ⟨(Fq hβ q₀ bookWCrossSupportClockZero x).val,
    bookWPhysicalCrossDeformation_zero_moment normal bound rows hβ q₀ x⟩

def bookWPhysicalCrossIncludeCentre (hβ : Surjective β) (q₀ : P) (x : Y hβ q₀.val) : U hβ q₀ :=
  ⟨x.val,bookWPhysicalCrossWindow_contains_central_fibre normal bound rows hβ q₀ x.val x.property⟩

theorem bookWPhysicalCrossRetract_continuous (hβ : Surjective β) (q₀ : P) :
    Continuous (bookWPhysicalCrossRetract normal bound rows hβ q₀) := by
  have h := (bookWPhysicalCrossDeformation_continuous normal bound rows hβ q₀).comp
    (continuous_const.prodMk continuous_id : Continuous (fun x : U hβ q₀ => (bookWCrossSupportClockZero,x)))
  exact (continuous_subtype_val.comp h).subtype_mk _

theorem bookWPhysicalCrossRetract_centre (hβ : Surjective β) (q₀ : P) (x : Y hβ q₀.val) :
    bookWPhysicalCrossRetract normal bound rows hβ q₀
      (bookWPhysicalCrossIncludeCentre normal bound rows hβ q₀ x) = x := by
  apply Subtype.ext
  exact congrArg (fun y : U hβ q₀ => y.val) (bookWPhysicalCrossDeformation_fixed normal bound rows hβ q₀
    bookWCrossSupportClockZero (bookWPhysicalCrossIncludeCentre normal bound rows hβ q₀ x) x.property)

theorem bookWPhysicalCrossDeformation_zero_is_retract (hβ : Surjective β) (q₀ : P) (x : U hβ q₀) :
    Fq hβ q₀ bookWCrossSupportClockZero x =
      bookWPhysicalCrossIncludeCentre normal bound rows hβ q₀ (bookWPhysicalCrossRetract normal bound rows hβ q₀ x) :=
  rfl

#print axioms bookWPhysicalCrossLevel_same_class
#print axioms bookWPhysicalCrossRepresentative_project
#print axioms bookWPhysicalCrossDeformation_project
#print axioms bookWPhysicalCrossDeformation_continuous
#print axioms bookWPhysicalCrossDeformation_moment
#print axioms bookWPhysicalCrossDeformation_one
#print axioms bookWPhysicalCrossDeformation_fixed
#print axioms bookWPhysicalCrossDeformation_zero_moment
#print axioms bookWPhysicalCrossDeformation_active_positive_time_iff
#print axioms bookWPhysicalCrossResidual_project
#print axioms bookWPhysicalCrossDeformation_equivariant
#print axioms bookWPhysicalCrossRetract_continuous
#print axioms bookWPhysicalCrossRetract_centre
#print axioms bookWPhysicalCrossDeformation_zero_is_retract
end CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportDeformation
