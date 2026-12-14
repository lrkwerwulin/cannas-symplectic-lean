import CannasHarness.Chapter29LiteralBookWPhysicalNormal
import CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1550000
noncomputable section

open Set Function Topology Complex
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookWPhysicalNormal

variable {K I : Type} (normal : I → K → ℤ) (bound : I → ℝ) (rows : Finset I)
local notation "D" => ↥rows
local notation "C" => (D → ℂ)
local notation "S" => (D → BookAddCircle)
local notation "L" => (D → ℝ)
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "b" => bookWPhysicalPhaseNormal normal rows

/-- Literal author-coordinate signed moment before restriction:
the coefficient is π in w, not 1/2 in normalized z. -/
def bookWPhysicalAffineCoordinate (w : C) (j : D) : ℝ :=
  bound j.val - Real.pi * Complex.normSq (w j)

def bookWPhysicalAffineValue (w : C) : L →ₗ[ℝ] ℝ :=
  ∑ j : D, bookWPhysicalAffineCoordinate bound rows w j • LinearMap.proj j

local notation "QwVal" => bookWPhysicalAffineValue bound rows

theorem bookWPhysicalAffineValue_apply (w : C) (u : L) :
    QwVal w u = ∑ j : D, u j * bookWPhysicalAffineCoordinate bound rows w j := by
  classical
  simp [bookWPhysicalAffineValue,mul_comm]

theorem bookWPhysicalAffineValue_single (w : C) (j : D) [DecidableEq D] :
    QwVal w (Pi.single j (1 : ℝ)) = bookWPhysicalAffineCoordinate bound rows w j := by
  rw [bookWPhysicalAffineValue_apply,Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,zero_mul]
  · simp

/-- The actual affine zero equation, evaluated on the kernel of the
same full real signed normal map. No manifold atlas is posited. -/
def bookWPhysicalAffineKernelLevel (w : C) : Prop :=
  ∀ u : L, β u = 0 → QwVal w u = 0

abbrev BookWPhysicalLevel :=
  {w : C // bookWPhysicalAffineKernelLevel normal bound rows w}

local notation "Z" => BookWPhysicalLevel normal bound rows

def bookWPhysicalRotation (a : S) (w : C) : C :=
  fun j => (literalBookAddCircleGeometricHomeo (a j)).val * w j

theorem bookWPhysicalRotation_normSq (a : S) (w : C) (j : D) :
    Complex.normSq (bookWPhysicalRotation rows a w j) = Complex.normSq (w j) := by
  rw [bookWPhysicalRotation,Complex.normSq_mul,bookPhase_normSq,one_mul]

theorem bookWPhysicalAffineCoordinate_rotation (a : S) (w : C) (j : D) :
    bookWPhysicalAffineCoordinate bound rows (bookWPhysicalRotation rows a w) j =
      bookWPhysicalAffineCoordinate bound rows w j := by
  unfold bookWPhysicalAffineCoordinate
  rw [bookWPhysicalRotation_normSq]

theorem bookWPhysicalAffineValue_rotation (a : S) (w : C) (u : L) :
    QwVal (bookWPhysicalRotation rows a w) u = QwVal w u := by
  simp only [bookWPhysicalAffineValue_apply,bookWPhysicalAffineCoordinate_rotation]

def bookWPhysicalLevelRotation (a : S) (w : Z) : Z :=
  ⟨bookWPhysicalRotation rows a w.val,fun u hu =>
    (bookWPhysicalAffineValue_rotation bound rows a w.val u).trans (w.property u hu)⟩

local notation "R" => bookWPhysicalLevelRotation normal bound rows

theorem bookWPhysicalLevelRotation_eq (a : S) (w : Z) (j : D) :
    (R a w).val j = (literalBookAddCircleGeometricHomeo (a j)).val * w.val j := rfl

theorem bookWPhysicalLevelRotation_zero (w : Z) : R 0 w = w := by
  apply Subtype.ext
  funext j
  change (literalBookAddCircleGeometricHomeo ((0 : ℝ) : BookAddCircle)).val * w.val j = w.val j
  rw [literalBookAddCircleGeometricHomeo_real]
  change bookSpherePoleCharacter false 0 * w.val j = w.val j
  rw [bookSpherePoleCharacter_zero,one_mul]

theorem bookWPhysicalLevelRotation_add (a c : S) (w : Z) :
    R (a+c) w = R a (R c w) := by
  apply Subtype.ext
  funext j
  simp only [bookWPhysicalLevelRotation_eq,Pi.add_apply,
    literalBookAddCircleGeometricHomeo_add_val,mul_assoc]

#print axioms bookWPhysicalAffineValue_apply
#print axioms bookWPhysicalAffineValue_single
#print axioms bookWPhysicalRotation_normSq
#print axioms bookWPhysicalAffineCoordinate_rotation
#print axioms bookWPhysicalAffineValue_rotation
#print axioms bookWPhysicalLevelRotation_eq
#print axioms bookWPhysicalLevelRotation_zero
#print axioms bookWPhysicalLevelRotation_add
end CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
