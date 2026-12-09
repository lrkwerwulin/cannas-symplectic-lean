import CannasHarness.CodexAIGCChapter27SignedSpectralParity
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

namespace CannasHarness.Chapter27GramHessianParity

open Chapter27SignedSpectralParity
open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

local notation "Bilin" => V →ₗ[ℝ] Module.Dual ℝ V

@[implicit_reducible]
private def gramCore (A : Bilin) (hs : ∀ x y, A x y = A y x)
    (hp : ∀ x, x ≠ 0 → 0 < A x x) : InnerProductSpace.Core ℝ V where
  inner x y := A x y
  conj_inner_symm x y := by simpa using hs y x
  re_inner_nonneg x := by
    change 0 ≤ A x x
    by_cases hx : x = 0
    · simp [hx]
    · exact (hp x hx).le
  add_left x y z := by simp
  smul_left x y r := by simp [smul_eq_mul]
  definite x hx := by
    by_contra hn
    exact (hp x hn).ne' hx

def gramSpectralSpan (T : V →ₗ[ℝ] V) (p : ℝ → Prop) : Submodule ℝ V :=
  Submodule.span ℝ {x | ∃ r, p r ∧ T x = r • x}

/-- Build the Hessian operator relative to a positive invariant Gram form,
without choosing a basis or changing the original model topology. Its actual
positive and negative spectral dimensions are even. -/
theorem exists_gram_hessian_even_spectral
    (A B : Bilin) (J : V →ₗ[ℝ] V)
    (hAs : ∀ x y, A x y = A y x) (hAp : ∀ x, x ≠ 0 → 0 < A x x)
    (hBs : ∀ x y, B x y = B y x) (hBn : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hJ : Function.Injective J)
    (hSkew : ∀ x y, A (J x) y = -A x (J y))
    (hInv : ∀ x y, B (J x) y = -B x (J y)) :
    ∃ T : V →ₗ[ℝ] V, Function.Injective T ∧
      (∀ x y, A (T x) y = B x y) ∧ (∀ x y, A (T x) y = A x (T y)) ∧
      (∀ x, T (J x) = J (T x)) ∧
      Even (Module.finrank ℝ (gramSpectralSpan T (fun r ↦ r < 0))) ∧
      Even (Module.finrank ℝ (gramSpectralSpan T (fun r ↦ 0 < r))) := by
  have hAi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    exact (hAp x hn).ne' (DFunLike.congr_fun hx x)
  let G := A.linearEquivOfInjective hAi Subspace.dual_finrank_eq.symm
  let T : V →ₗ[ℝ] V := G.symm.toLinearMap.comp B
  have hP (x y) : A (T x) y = B x y :=
    DFunLike.congr_fun (G.apply_symm_apply (B x)) y
  have hT : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply hBn x
    intro y
    rw [← hP, hx, map_zero]
    rfl
  have hSelf (x y) : A (T x) y = A x (T y) := by
    rw [hP, hAs x, hP, hBs]
  let c := gramCore A hAs hAp
  letI : NormedAddCommGroup V := c.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  have hc : ∀ x, T (J x) = J (T x) :=
    commutes_of_form_invariant J T (fun x y ↦ B x y) (fun x y ↦ (hP x y).symm) hSkew hInv
  exact ⟨T,hT,hP,hSelf,hc,even_spectralSpan J T hJ hSkew hc _,even_spectralSpan J T hJ hSkew hc _⟩

end CannasHarness.Chapter27GramHessianParity
