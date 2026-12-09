import CannasHarness.CodexAIGCChapter27NormalDiagonalParity
import Mathlib.LinearAlgebra.QuadraticForm.Basic

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27NondegenerateDiagonal

open scoped BigOperators

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The nondegenerate symmetric normal Hessian supplies its own true
diagonal coordinates. Reuse Mathlib's bilinear orthogonal basis and
compute the half-Hessian weights from that basis. -/
theorem exists_diagonal_of_separating_symmetric
    (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ e : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ),
    ∃ w : Fin (Module.finrank ℝ E) → ℝ,
      (∀ i, w i ≠ 0) ∧ ∀ x, (2⁻¹ : ℝ) * B x x = ∑ i, w i * (e x i)^2 := by
  classical
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  have hread (i : Fin (Module.finrank ℝ E)) (x : E) :
      B (b i) x = b.repr x i * B (b i) (b i) := by
    calc
      B (b i) x = ∑ j, b.repr x j * B (b i) (b j) := by
        have hx := congrArg (B (b i)) (b.sum_repr x).symm
        simpa only [map_sum, map_smul, smul_eq_mul] using hx
      _ = b.repr x i * B (b i) (b i) := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          rw [show B (b i) (b j) = 0 from hb hji.symm, mul_zero]
        · simp
  refine ⟨b.equivFun, fun i ↦ (2⁻¹ : ℝ) * B (b i) (b i), ?_, ?_⟩
  · intro i hz
    have hd : B (b i) (b i) = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    have hzero : b i = 0 := hn _ (fun y ↦ by rw [hread,hd,mul_zero])
    exact b.ne_zero i hzero
  · intro x
    calc
      (2⁻¹ : ℝ) * B x x = (2⁻¹ : ℝ) * ∑ i, b.repr x i * B (b i) x := by
        congr 1
        have hx := congrArg (fun y : E ↦ B y x) (b.sum_repr x).symm
        simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] using hx
      _ = ∑ i, ((2⁻¹ : ℝ) * B (b i) (b i)) * (b.equivFun x i)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hread, b.equivFun_apply]
        ring

end CannasHarness.Smooth.Ch27NondegenerateDiagonal
