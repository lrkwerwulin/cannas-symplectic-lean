import CannasHarness.CodexAIGCUnnumbered15ProjectiveCharts
import Mathlib.Analysis.Complex.Circle

/-! §27.3 p.180 b003: the actual projective circle action and its two
affine-coordinate formulas, before the global smoothness argument. -/

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Smooth.Ch27CP1Moment

open Ch15ProjectiveCharts
local notation "X" => Ch15Chart 1

private def diag (g : Circle) : Homogeneous 1 →ₗ[ℂ] Homogeneous 1 :=
  { toFun := fun v i => if i = 0 then v i else (g : ℂ) * v i
    map_add' := by intro a b; funext i; fin_cases i <;> simp [mul_add]
    map_smul' := by intro c a; funext i; fin_cases i <;> simp [mul_left_comm] }

private theorem diag_injective (g : Circle) : Function.Injective (diag g) := by
  intro a b h
  funext i
  fin_cases i
  · exact congrFun h (0 : Fin 2)
  · have hh : (g : ℂ) * a 1 = (g : ℂ) * b 1 := congrFun h (1 : Fin 2)
    exact mul_left_cancel₀ (Circle.coe_ne_zero g) hh

/-- The literal diagonal action on the actual projective quotient. -/
def diagonalRotation (g : Circle) : CP 1 → CP 1 := Projectivization.map (diag g) (diag_injective g)

theorem diagonalRotation_one (p : CP 1) : diagonalRotation 1 p = p := by
  rw [← Projectivization.mk_rep p]
  unfold diagonalRotation
  rw [Projectivization.map_mk]
  congr 1
  funext i
  fin_cases i
  · rfl
  · change (↑(1 : Circle) : ℂ) * p.rep 1 = p.rep 1
    simp

theorem diagonalRotation_mul (g h : Circle) (p : CP 1) :
    diagonalRotation (g*h) p = diagonalRotation g (diagonalRotation h p) := by
  rw [← Projectivization.mk_rep p]
  unfold diagonalRotation
  simp only [Projectivization.map_mk]
  congr 1
  funext i
  fin_cases i
  · rfl
  · change (↑(g*h) : ℂ) * p.rep 1 = (g : ℂ) * ((h : ℂ) * p.rep 1)
    rw [Circle.coe_mul, mul_assoc]

/-- On the first chart, the actual action multiplies the affine coordinate by g. -/
theorem diagonalRotation_fromAffine_zero (g : Circle) (z : X) :
    diagonalRotation g (fromAffine (0 : Fin 2) z) = fromAffine (0 : Fin 2) ((g : ℂ) • z) := by
  unfold fromAffine diagonalRotation
  rw [Projectivization.map_mk]
  congr 1
  funext i
  fin_cases i
  · change homogeneousRepresentative (0 : Fin 2) z 0 =
      homogeneousRepresentative (0 : Fin 2) ((g : ℂ) • z) 0
    simp
  · have f (w : X) : homogeneousRepresentative (0 : Fin 2) w 1 = w 0 :=
      homogeneousRepresentative_succAbove (0 : Fin 2) w (0 : Fin 1)
    change (g : ℂ) * homogeneousRepresentative (0 : Fin 2) z 1 =
      homogeneousRepresentative (0 : Fin 2) ((g : ℂ) • z) 1
    rw [f,f]
    rfl

/-- On the opposite chart, the exact multiplier is g inverse. -/
theorem diagonalRotation_fromAffine_one (g : Circle) (z : X) :
    diagonalRotation g (fromAffine (1 : Fin 2) z) = fromAffine (1 : Fin 2) ((↑g⁻¹ : ℂ) • z) := by
  unfold fromAffine diagonalRotation
  rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨(g : ℂ), ?_⟩
  funext i
  fin_cases i
  · have f (w : X) : homogeneousRepresentative (1 : Fin 2) w 0 = w 0 :=
      homogeneousRepresentative_succAbove (1 : Fin 2) w (0 : Fin 1)
    change (g : ℂ) * homogeneousRepresentative (1 : Fin 2) ((↑g⁻¹ : ℂ) • z) 0 =
      homogeneousRepresentative (1 : Fin 2) z 0
    rw [f,f]
    change (g : ℂ) * ((↑g⁻¹ : ℂ) * z 0) = z 0
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  · change (g : ℂ) * homogeneousRepresentative (1 : Fin 2) ((↑g⁻¹ : ℂ) • z) 1 =
      (g : ℂ) * homogeneousRepresentative (1 : Fin 2) z 1
    simp

end CannasHarness.Smooth.Ch27CP1Moment

#print axioms CannasHarness.Smooth.Ch27CP1Moment.diagonalRotation_one
#print axioms CannasHarness.Smooth.Ch27CP1Moment.diagonalRotation_mul
#print axioms CannasHarness.Smooth.Ch27CP1Moment.diagonalRotation_fromAffine_zero
#print axioms CannasHarness.Smooth.Ch27CP1Moment.diagonalRotation_fromAffine_one
