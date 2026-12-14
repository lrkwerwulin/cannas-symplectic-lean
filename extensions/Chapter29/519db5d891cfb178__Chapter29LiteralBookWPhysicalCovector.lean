import CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section

open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero

variable {K I : Type} [Fintype K] (normal : I → K → ℤ) (bound : I → ℝ) (rows : Finset I)
local notation "D" => ↥rows
local notation "E" => (K → ℝ)
local notation "V" => (E →L[ℝ] ℝ)
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "R" => bookWPhysicalNormalRow normal rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "W" => bookWPhysicalAffineValue bound rows

/-- The literal finite signed facet inequalities in the author's
original covector coordinates. -/
def bookWPhysicalHalfspace : Set V :=
  {q | ∀ i : D, q (R i) ≤ bound i.val}

local notation "P" => bookWPhysicalHalfspace normal bound rows

/-- Compactness and actual nonemptiness force the full real normal
map to be onto, without assuming vertex marks. A proper span
would give an entire unbounded line of feasible covectors. -/
theorem bookWPhysicalRealNormal_surjective_of_compact
    (hP : IsCompact P) (hNe : (P).Nonempty) : Surjective β := by
  classical
  by_contra hn
  obtain ⟨x,hx⟩ := not_forall.mp hn
  have hx' : x ∉ LinearMap.range β := hx
  obtain ⟨ℓ,hℓ,hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx' inferInstance
  let f : V := ℓ.toContinuousLinearMap
  have hrow (j : D) : f (R j) = 0 := by
    have h : R j ∈ LinearMap.range β :=
      ⟨Pi.single j (1 : ℝ),bookWPhysicalRealNormal_single normal rows j⟩
    have h' : ℓ (R j) ∈ (LinearMap.range β).map ℓ := Submodule.mem_map_of_mem h
    rw [hker] at h'
    exact (Submodule.mem_bot ℝ).mp h'
  obtain ⟨q₀,hq₀⟩ := hNe
  obtain ⟨c,hc⟩ : BddAbove ((fun q : V => q x) '' P) :=
    (hP.image ((ContinuousLinearMap.apply ℝ ℝ x).continuous)).bddAbove
  let t := (c + 1 - q₀ x) / ℓ x
  have hmem : q₀ + t • f ∈ P := by
    intro i
    change q₀ (R i) + t * f (R i) ≤ bound i.val
    rw [hrow,mul_zero,add_zero]
    exact hq₀ i
  have he : (q₀ + t • f) x = c+1 := by
    change q₀ x + t * ℓ x = c+1
    dsimp [t]
    rw [div_mul_cancel₀ _ hℓ]
    ring
  have hle : (q₀ + t • f) x ≤ c := hc ⟨q₀ + t • f,hmem,rfl⟩
  linarith

def bookWPhysicalNormalRightInverse (hβ : Surjective β) : E →ₗ[ℝ] (D → ℝ) :=
  Classical.choose ((β).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hβ))

local notation "s" => bookWPhysicalNormalRightInverse normal rows

theorem bookWPhysicalNormalRightInverse_apply (hβ : Surjective β) (x : E) :
    β (s hβ x) = x :=
  LinearMap.ext_iff.1
    (Classical.choose_spec ((β).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hβ))) x

/-- The physical covector determined by a genuine point of the author
zero level, not an externally supplied coordinate readout. -/
def bookWPhysicalMomentAt (hβ : Surjective β) (w : Z) : V :=
  ((W w.val).comp (s hβ)).toContinuousLinearMap

local notation "μ" => bookWPhysicalMomentAt normal bound rows

theorem bookWPhysicalMomentAt_normal (hβ : Surjective β) (w : Z) (a : D → ℝ) :
    μ hβ w (β a) = W w.val a := by
  have hker : β (s hβ (β a) - a) = 0 := by
    rw [map_sub, bookWPhysicalNormalRightInverse_apply,sub_self]
  have h := w.property _ hker
  rw [map_sub,sub_eq_zero] at h
  exact h

theorem bookWPhysicalMomentAt_row (hβ : Surjective β) (w : Z) (i : D) :
    μ hβ w (R i) = bookWPhysicalAffineCoordinate bound rows w.val i := by
  classical
  have h := bookWPhysicalMomentAt_normal normal bound rows hβ w (Pi.single i (1 : ℝ))
  rwa [bookWPhysicalRealNormal_single,bookWPhysicalAffineValue_single] at h

theorem bookWPhysicalMomentAt_mem (hβ : Surjective β) (w : Z) : μ hβ w ∈ P := by
  intro i
  rw [bookWPhysicalMomentAt_row,bookWPhysicalAffineCoordinate]
  exact sub_le_self _ (mul_nonneg Real.pi_pos.le (Complex.normSq_nonneg _))

/-- The actual signed row readout determines the exact covector:
different real-linear Sections of β cannot change it. -/
theorem bookWPhysicalMomentAt_eq_of_row (hβ : Surjective β) (w : Z) (q : V)
    (hq : ∀ i : D, q (R i) = bookWPhysicalAffineCoordinate bound rows w.val i) :
    q = μ hβ w := by
  ext x
  obtain ⟨a,rfl⟩ := hβ x
  rw [bookWPhysicalMomentAt_normal,bookWPhysicalRealNormal_apply,bookWPhysicalAffineValue_apply]
  simp only [map_sum,map_smul,smul_eq_mul,hq]

/-- A zero author coordinate is literally an active original row of
the covector determined by that same w. -/
theorem bookWPhysicalMomentAt_active_iff (hβ : Surjective β) (w : Z) (i : D) :
    μ hβ w (R i) = bound i.val ↔ w.val i = 0 := by
  rw [bookWPhysicalMomentAt_row,bookWPhysicalAffineCoordinate,sub_eq_self,
    mul_eq_zero,or_iff_right Real.pi_ne_zero,Complex.normSq_eq_zero]

theorem bookWPhysicalMomentAt_rotation (hβ : Surjective β) (a : D → BookAddCircle) (w : Z) :
    μ hβ (bookWPhysicalLevelRotation normal bound rows a w) = μ hβ w := by
  symm
  apply bookWPhysicalMomentAt_eq_of_row
  intro i
  rw [bookWPhysicalMomentAt_row]
  exact (bookWPhysicalAffineCoordinate_rotation bound rows a w.val i).symm

#print axioms bookWPhysicalRealNormal_surjective_of_compact
#print axioms bookWPhysicalNormalRightInverse_apply
#print axioms bookWPhysicalMomentAt_normal
#print axioms bookWPhysicalMomentAt_row
#print axioms bookWPhysicalMomentAt_mem
#print axioms bookWPhysicalMomentAt_eq_of_row
#print axioms bookWPhysicalMomentAt_active_iff
#print axioms bookWPhysicalMomentAt_rotation
end CannasHarness.Chapter29LiteralBookWPhysicalCovector
