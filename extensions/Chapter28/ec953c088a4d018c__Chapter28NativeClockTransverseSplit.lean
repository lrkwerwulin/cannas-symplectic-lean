import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2150000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function
namespace CannasHarness.Chapter28NativeClockTransverseSplit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A genuine normalized continuous clock functional, obtained from
the nonzero original velocity in the finite-dimensional model. -/
theorem exists_nativeClockTransverseFunctional (Y : E) (hY : Y ≠ 0) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ Y = 1 := by
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one ℝ hY
  exact ⟨ℓ.toContinuousLinearMap,hℓ⟩

/-- The actual transverse coordinate split includes the genuine
velocity as its positive-time unit and the literal transverse kernel. -/
def nativeClockTransverseSplit (Y : E) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ Y = 1) :
    (ℝ × ℓ.ker) ≃L[ℝ] E := by
  let A := (ContinuousLinearMap.toSpanSingleton ℝ Y).coprod ℓ.ker.subtypeL
  have hA (x : ℝ × ℓ.ker) : ℓ (A x) = x.1 := by
    change ℓ (x.1 • Y + (x.2:E)) = x.1
    rw [map_add,map_smul,hℓ,(show ℓ (x.2:E) = 0 from x.2.property),smul_eq_mul,mul_one,add_zero]
  have hInj : Injective A := by
    intro x y he
    have h1 : x.1 = y.1 := (hA x).symm.trans ((congrArg ℓ he).trans (hA y))
    apply Prod.ext h1
    apply Subtype.ext
    change x.1 • Y + (x.2:E) = y.1 • Y + (y.2:E) at he
    rw [h1] at he
    exact add_left_cancel he
  have hSurj : Surjective A := by
    intro v
    have hK : v - ℓ v • Y ∈ ℓ.ker := by
      change ℓ (v - ℓ v • Y) = 0
      rw [map_sub,map_smul,hℓ,smul_eq_mul,mul_one,sub_self]
    refine ⟨(ℓ v,⟨v - ℓ v • Y,hK⟩),?_⟩
    change ℓ v • Y + (v - ℓ v • Y) = v
    abel
  exact (LinearEquiv.ofBijective A.toLinearMap ⟨hInj,hSurj⟩).toContinuousLinearEquiv

theorem nativeClockTransverseSplit_apply (Y : E) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ Y = 1)
    (x : ℝ × ℓ.ker) :
    nativeClockTransverseSplit Y ℓ hℓ x = x.1 • Y + (x.2:E) := rfl

#print axioms exists_nativeClockTransverseFunctional
#print axioms nativeClockTransverseSplit_apply
end CannasHarness.Chapter28NativeClockTransverseSplit
