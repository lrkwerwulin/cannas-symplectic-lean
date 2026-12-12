import CannasHarness.Chapter13PolarRootAlgebra

/-! # The actual Riesz operator of a varying bilinear metric or two-form -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Smooth.Ch13PairingOperator
open Ch13PolarOperatorRoot
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private def continuousPairing (b : LinearMap.BilinForm ℝ F) : F →L[ℝ] StrongDual ℝ F :=
  (((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).toLinearMap).comp b).toContinuousLinearMap

/-- The actual Riesz representative of the bilinear form, with first
input represented on the left side of the inner product. -/
def operatorOfBilinear (b : LinearMap.BilinForm ℝ F) : Op F :=
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearMap.comp (continuousPairing b)

theorem operatorOfBilinear_pair (b : LinearMap.BilinForm ℝ F) (u v : F) :
    inner ℝ (operatorOfBilinear b u) v = b u v := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := v) (y := continuousPairing b u)

theorem operatorOfBilinear_positive (b : LinearMap.BilinForm ℝ F)
    (hS : ∀ u v, b u v = b v u) (hP : ∀ u, u ≠ 0 → 0 < b u u) :
    SymmetricPositive (operatorOfBilinear b) := by
  constructor
  · intro u v
    calc
      inner ℝ (operatorOfBilinear b u) v = b u v := operatorOfBilinear_pair b u v
      _ = b v u := hS u v
      _ = inner ℝ u (operatorOfBilinear b v) :=
        (operatorOfBilinear_pair b v u).symm.trans (real_inner_comm _ _)
  · intro u hu
    rw [operatorOfBilinear_pair]
    exact hP u hu

theorem operatorOfBilinear_injective (b : LinearMap.BilinForm ℝ F)
    (hN : ∀ u, (∀ v, b u v = 0) → u = 0) :
    Function.Injective (operatorOfBilinear b) := by
  apply (operatorOfBilinear b).ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  change operatorOfBilinear b u = 0 at hu
  apply hN
  intro v
  rw [← operatorOfBilinear_pair,hu,inner_zero_left]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Smoothness of the actual operator follows from the genuine scalar
pairing coefficients, with no operator-smoothness premise. -/
theorem operatorOfBilinear_contDiffOn {s : Set X} {b : X → LinearMap.BilinForm ℝ F}
    (h : ∀ u v, ContDiffOn ℝ ∞ (fun x => b x u v) s) :
    ContDiffOn ℝ ∞ (fun x => operatorOfBilinear (b x)) s := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hb : ContDiffOn ℝ ∞ (fun x => continuousPairing (b x)) s := by
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v
    exact h u v
  exact (contDiffOn_const (c := (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearMap)).clm_comp hb

end CannasHarness.Smooth.Ch13PairingOperator
