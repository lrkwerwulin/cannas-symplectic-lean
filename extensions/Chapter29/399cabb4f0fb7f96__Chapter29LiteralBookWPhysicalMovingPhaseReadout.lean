import CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section

open Set Function Topology Complex
namespace CannasHarness.Chapter29LiteralBookWPhysicalMovingPhaseReadout
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "R" => bookWPhysicalLevelRotation normal bound rows
local notation "Pₐ" => BookWPhysicalActiveRegion normal bound rows
local notation "Zₐ" => BookWPhysicalActiveRepresentatives normal bound rows
local notation "πₐ" => bookWPhysicalActiveProject normal bound rows
local notation "pₐ" => bookWPhysicalActiveStratumMoment normal bound rows
local notation "σ" => bookWPhysicalPositiveLevel normal bound rows

theorem bookWPhysicalInactiveRadius_ne (hβ : Surjective β) (A : Set D)
    (w : Zₐ hβ A) (i : D) (hi : i ∉ A) : (‖w.val.val i‖ : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  apply norm_ne_zero_iff.mpr
  exact fun h => hi ((bookWPhysicalActiveRepresentative_zero_iff normal bound rows hβ A w i).mp h)

theorem bookWPhysicalMovingPhase_unit (hβ : Surjective β) (A : Set D)
    (w : Zₐ hβ A) (i : D) (hi : i ∉ A) :
    ‖w.val.val i / (‖w.val.val i‖ : ℂ)‖ = 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (Complex.ofReal_ne_zero.mp
    (bookWPhysicalInactiveRadius_ne normal bound rows hβ A w i hi))

/-- Continuous phase readout while all actual moment coordinates
vary in this whole support stratum. The denominator is the
current positive physical radius, not a fixed fibre radius. -/
def bookWPhysicalMovingPhase (hβ : Surjective β) (A : Set D) (w : Zₐ hβ A) : S := by
  classical
  exact fun i => if hi : i ∉ A then literalBookAddCircleGeometricHomeo.symm
    (bookPhasePoint (w.val.val i / (‖w.val.val i‖ : ℂ))
      (bookWPhysicalMovingPhase_unit normal bound rows hβ A w i hi))
    else 0

local notation "pθ" => bookWPhysicalMovingPhase normal bound rows

theorem bookWPhysicalMovingPhase_active (hβ : Surjective β) (A : Set D)
    (w : Zₐ hβ A) (i : D) (hi : i ∈ A) : pθ hβ A w i = 0 := by
  classical
  exact dif_neg (fun h => h hi)

theorem bookWPhysicalMovingPhase_inactive (hβ : Surjective β) (A : Set D)
    (w : Zₐ hβ A) (i : D) (hi : i ∉ A) :
    (literalBookAddCircleGeometricHomeo (pθ hβ A w i)).val = w.val.val i / (‖w.val.val i‖ : ℂ) := by
  classical
  rw [bookWPhysicalMovingPhase,dif_pos hi,literalBookAddCircleGeometricHomeo.apply_symm_apply]
  rfl

theorem bookWPhysicalMovingPhase_continuous (hβ : Surjective β) (A : Set D) :
    Continuous (pθ hβ A) := by
  classical
  apply continuous_pi
  intro i
  by_cases hi : i ∉ A
  · let g (w : Zₐ hβ A) : BookUnitPhase :=
      bookPhasePoint (w.val.val i / (‖w.val.val i‖ : ℂ))
        (bookWPhysicalMovingPhase_unit normal bound rows hβ A w i hi)
    have hu : Continuous (fun w : Zₐ hβ A => w.val.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hg : Continuous g := by
      apply Continuous.subtype_mk
      exact hu.div (Complex.continuous_ofReal.comp hu.norm)
        (fun w => bookWPhysicalInactiveRadius_ne normal bound rows hβ A w i hi)
    have he : (fun w => pθ hβ A w i) = fun w => literalBookAddCircleGeometricHomeo.symm (g w) := by
      funext w
      unfold bookWPhysicalMovingPhase
      exact dif_pos hi
    rw [he]
    exact literalBookAddCircleGeometricHomeo.symm.continuous.comp hg
  · have hh : (fun w => pθ hβ A w i) = fun _ => 0 := by
      funext w
      exact dif_neg hi
    rw [hh]
    exact continuous_const

/-- Rotate the *moving* positive-real section at the original
moment label, and recover the very same original representative. -/
theorem bookWPhysicalMovingPhase_rotation (hβ : Surjective β) (A : Set D) (w : Zₐ hβ A) :
    R (pθ hβ A w) (σ (pₐ hβ A (πₐ hβ A w)).val) = w.val := by
  apply Subtype.ext
  funext i
  have hσ : (σ (pₐ hβ A (πₐ hβ A w)).val).val i = (‖w.val.val i‖ : ℂ) :=
    bookWPhysicalPositiveLevel_at_moment normal bound rows hβ w.val i
  rw [bookWPhysicalLevelRotation_eq,hσ]
  by_cases hi : i ∈ A
  · have hz := (bookWPhysicalActiveRepresentative_zero_iff normal bound rows hβ A w i).mpr hi
    rw [hz,norm_zero,Complex.ofReal_zero,mul_zero]
  · rw [bookWPhysicalMovingPhase_inactive normal bound rows hβ A w i hi,
      div_mul_cancel₀ _ (bookWPhysicalInactiveRadius_ne normal bound rows hβ A w i hi)]

#print axioms bookWPhysicalInactiveRadius_ne
#print axioms bookWPhysicalMovingPhase_unit
#print axioms bookWPhysicalMovingPhase_active
#print axioms bookWPhysicalMovingPhase_inactive
#print axioms bookWPhysicalMovingPhase_continuous
#print axioms bookWPhysicalMovingPhase_rotation
end CannasHarness.Chapter29LiteralBookWPhysicalMovingPhaseReadout
