import CannasHarness.CodexAIGCChapter27SpectralSpanSupport
import Mathlib.LinearAlgebra.QuadraticForm.Signature

noncomputable section

namespace CannasHarness.Chapter27NativeInertiaFromSpectral

open scoped InnerProductSpace BigOperators
open Chapter27GramHessianParity Chapter27SpectralSpanSupport Chapter27EigenbasisDiagonal

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

local notation "Bilin" => V →ₗ[ℝ] Module.Dual ℝ V

/-- The inner product presentation of this finite-dimensional algebraic
Gram form is used locally, not installed on the ambient geometry. -/
@[implicit_reducible]
def gramInnerCore (A : Bilin) (hs : ∀ x y, A x y = A y x)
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

/-- Intrinsic Mathlib signature (maximal dimensions of definite subspaces)
agrees with the real Gram operator's genuine positive and negative spans. -/
theorem intrinsic_inertia_eq_spectral (A B : Bilin) (T : V →ₗ[ℝ] V)
    (hAs : ∀ x y, A x y = A y x) (hAp : ∀ x, x ≠ 0 → 0 < A x x)
    (hPair : ∀ x y, A (T x) y = B x y) (hS : ∀ x y, A (T x) y = A x (T y)) :
    let Q : QuadraticForm ℝ V := LinearMap.BilinMap.toQuadraticMap B
    sigPos Q = Module.finrank ℝ (gramSpectralSpan T (fun r ↦ 0 < r)) ∧
    sigNeg Q = Module.finrank ℝ (gramSpectralSpan T (fun r ↦ r < 0)) := by
  let Q : QuadraticForm ℝ V := LinearMap.BilinMap.toQuadraticMap B
  let c := gramInnerCore A hAs hAp
  letI : NormedAddCommGroup V := c.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  have hT : T.IsSymmetric := hS
  let b := hT.eigenvectorBasis rfl
  let w := hT.eigenvalues rfl
  let e := b.toBasis.equivFun
  have hEq : QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ w) := by
    refine ⟨{ toLinearEquiv := e, map_app' := ?_ }⟩
    intro x
    rw [QuadraticMap.weightedSumSquares_apply]
    simp only [e,
      smul_eq_mul, ← pow_two]
    change (∑ i, w i * (b.repr x i)^2) = B x x
    rw [← hPair x x]
    exact (eigenbasis_hessian_diagonal T hT x).symm
  change sigPos Q = Module.finrank ℝ (gramSpectralSpan T (fun r ↦ 0 < r)) ∧
      sigNeg Q = Module.finrank ℝ (gramSpectralSpan T (fun r ↦ r < 0))
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hEq,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares hEq,
    spectral_span_finrank T hT (fun r ↦ 0 < r),
    spectral_span_finrank T hT (fun r ↦ r < 0)]
  exact ⟨rfl,rfl⟩

end CannasHarness.Chapter27NativeInertiaFromSpectral
