import CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1750000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient

variable {K I : Type} (normal : I → K → ℤ) (bound : I → ℝ) (rows : Finset I)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "T" => (K → BookAddCircle)
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "R" => bookWPhysicalLevelRotation normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows

/-- The full ambient rotations descend through the actual original
kernel because physical coordinate multiplication commutes. -/
def bookWPhysicalAmbientQuotientRotation (a : S) : Q → Q :=
  Quotient.lift (fun w : Z => πw (R a w)) (by
    intro x y hxy
    obtain ⟨n,hn,h⟩ := (bookWPhysicalOrbitRel_iff normal bound rows x y).mp hxy
    apply (bookWPhysicalProject_eq_iff normal bound rows _ _).mpr
    refine ⟨n,hn,?_⟩
    calc
      R n (R a y) = R (n+a) y := (bookWPhysicalLevelRotation_add normal bound rows n a y).symm
      _ = R (a+n) y := by rw [add_comm n a]
      _ = R a (R n y) := bookWPhysicalLevelRotation_add normal bound rows a n y
      _ = R a x := congrArg (R a) h)

local notation "Rᑫ" => bookWPhysicalAmbientQuotientRotation normal bound rows

theorem bookWPhysicalAmbientQuotientRotation_project (a : S) (w : Z) :
    Rᑫ a (πw w) = πw (R a w) := rfl

theorem bookWPhysicalAmbientQuotientRotation_zero (x : Q) : Rᑫ 0 x = x := by
  obtain ⟨w,rfl⟩ := bookWPhysicalProject_surjective normal bound rows x
  rw [bookWPhysicalAmbientQuotientRotation_project,bookWPhysicalLevelRotation_zero]

theorem bookWPhysicalAmbientQuotientRotation_add (a c : S) (x : Q) :
    Rᑫ (a+c) x = Rᑫ a (Rᑫ c x) := by
  obtain ⟨w,rfl⟩ := bookWPhysicalProject_surjective normal bound rows x
  simp only [bookWPhysicalAmbientQuotientRotation_project,bookWPhysicalLevelRotation_add]

theorem bookWPhysicalAmbientQuotientRotation_same_phase (a c : S) (h : b a = b c) :
    Rᑫ a = Rᑫ c := by
  funext x
  obtain ⟨w,rfl⟩ := bookWPhysicalProject_surjective normal bound rows x
  simp only [bookWPhysicalAmbientQuotientRotation_project]
  apply (bookWPhysicalProject_eq_iff normal bound rows _ _).mpr
  refine ⟨a-c,by rw [map_sub,h,sub_self],?_⟩
  rw [← bookWPhysicalLevelRotation_add,sub_add_cancel]

def bookWPhysicalPhaseLift (hβ : Surjective β) (t : T) : S :=
  Classical.choose (bookWPhysicalPhaseNormal_surjective normal rows hβ t)

theorem bookWPhysicalPhaseLift_projection (hβ : Surjective β) (t : T) :
    b (bookWPhysicalPhaseLift normal rows hβ t) = t :=
  Classical.choose_spec (bookWPhysicalPhaseNormal_surjective normal rows hβ t)

local notation "L" => bookWPhysicalPhaseLift normal rows

/-- True residual action, using any full normal lift. The next
comparison proves its value does not depend on this choice. -/
def bookWPhysicalResidualRotation (hβ : Surjective β) (t : T) : Q → Q :=
  Rᑫ (L hβ t)

local notation "res" => bookWPhysicalResidualRotation normal bound rows

theorem bookWPhysicalResidualRotation_of_lift (hβ : Surjective β) (t : T) (a : S) (ha : b a = t) :
    res hβ t = Rᑫ a :=
  bookWPhysicalAmbientQuotientRotation_same_phase normal bound rows _ a
    ((bookWPhysicalPhaseLift_projection normal rows hβ t).trans ha.symm)

theorem bookWPhysicalResidualRotation_project (hβ : Surjective β) (a : S) (w : Z) :
    res hβ (b a) (πw w) = πw (R a w) := by
  rw [bookWPhysicalResidualRotation_of_lift normal bound rows hβ (b a) a rfl,
    bookWPhysicalAmbientQuotientRotation_project]

theorem bookWPhysicalResidualRotation_zero (hβ : Surjective β) (q : Q) :
    res hβ 0 q = q := by
  rw [bookWPhysicalResidualRotation_of_lift normal bound rows hβ 0 0
    (map_zero b),bookWPhysicalAmbientQuotientRotation_zero]

theorem bookWPhysicalResidualRotation_add (hβ : Surjective β) (t s : T) (q : Q) :
    res hβ (t+s) q = res hβ t (res hβ s q) := by
  rw [bookWPhysicalResidualRotation_of_lift normal bound rows hβ (t+s)
    (L hβ t + L hβ s) (by simp only [map_add,bookWPhysicalPhaseLift_projection])]
  exact bookWPhysicalAmbientQuotientRotation_add normal bound rows _ _ q

@[implicit_reducible]
def bookWPhysicalResidualAddAction (hβ : Surjective β) : AddAction T Q where
  vadd := res hβ
  zero_vadd := bookWPhysicalResidualRotation_zero normal bound rows hβ
  add_vadd := bookWPhysicalResidualRotation_add normal bound rows hβ

#print axioms bookWPhysicalAmbientQuotientRotation_project
#print axioms bookWPhysicalAmbientQuotientRotation_same_phase
#print axioms bookWPhysicalPhaseLift_projection
#print axioms bookWPhysicalResidualRotation_of_lift
#print axioms bookWPhysicalResidualRotation_project
#print axioms bookWPhysicalResidualRotation_zero
#print axioms bookWPhysicalResidualRotation_add
#print axioms bookWPhysicalResidualAddAction
end CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
