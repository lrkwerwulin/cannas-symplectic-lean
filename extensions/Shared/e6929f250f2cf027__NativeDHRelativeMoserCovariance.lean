import NativeRelativeFormNaturality
import CannasHarness.NativeMoserInverse

/-! Coordinate covariance of the *solved* relative Moser field under
a nonlinear base change times the identity on the moment coordinate.
This is the chart-overlap step for Cannas da Silva Lemma 30.6,
p.193 / PDF leaf 201, b005. No global smooth flow is inferred. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
noncomputable section
open Set MeasureTheory ContinuousLinearMap NativeRelativeFormHomotopy
open CannasHarness.NativeMoserInverse (dualInverse dualInverse_identities)
namespace NativeDHRelativeMoserCovariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Actual inverse-duality vector, with the negative sign of Moser. -/
def solvedVector (e : E ≃L[ℝ] Dual E) (Ω : BilinearForm E) (α : Dual E) : E :=
  dualInverse e Ω (-α)

theorem solvedVector_equation (e : E ≃L[ℝ] Dual E) (Ω : BilinearForm E) (α : Dual E)
    (hΩ : Function.Bijective Ω) : Ω (solvedVector e Ω α) = -α :=
  (dualInverse_identities e Ω hΩ).2 _

/-- The reference isomorphism used to invert the pencil does not
influence the actual solved vector. -/
theorem solvedVector_independent_reference
    (e e' : E ≃L[ℝ] Dual E) (Ω : BilinearForm E) (α : Dual E)
    (hΩ : Function.Bijective Ω) : solvedVector e Ω α = solvedVector e' Ω α :=
  hΩ.1 ((solvedVector_equation e Ω α hΩ).trans (solvedVector_equation e' Ω α hΩ).symm)

omit [CompleteSpace E] in
theorem solvedVector_zero (e : E ≃L[ℝ] Dual E) (Ω : BilinearForm E) :
    solvedVector e Ω (0 : Dual E) = 0 := by simp [solvedVector]

/-- Exact linear tangent transport from actual two-form and one-form
pullbacks, by uniqueness of the inverse-duality solution. -/
theorem solvedVector_covariant
    (e : E ≃L[ℝ] Dual E) (e' : F ≃L[ℝ] Dual F) (L : E →L[ℝ] F)
    (hL : Function.Surjective L)
    (Ω : BilinearForm E) (Ω' : BilinearForm F) (α : Dual E) (α' : Dual F)
    (hΩ : Function.Bijective Ω) (hΩ' : Function.Bijective Ω')
    (hTensor : ∀ a b, Ω' (L a) (L b) = Ω a b)
    (hOne : ∀ a, α' (L a) = α a) :
    L (solvedVector e Ω α) = solvedVector e' Ω' α' := by
  apply hΩ'.1
  rw [solvedVector_equation e' Ω' α' hΩ']
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨a,rfl⟩ := hL f
  rw [hTensor,solvedVector_equation e Ω α hΩ]
  simp only [neg_apply,hOne]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The actual normal-translation chart block is onto if the base
chart derivative is onto, without a transport premise in the product. -/
theorem collarBlock_surjective (D : E →L[ℝ] F) (hD : Function.Surjective D) :
    Function.Surjective (collarBlock D) := by
  rintro ⟨y,t⟩
  obtain ⟨x,rfl⟩ := hD y
  exact ⟨(x,t),rfl⟩

/-- Pointwise gluing already tracks the actual integral primitive, not
an independently supplied covector. On every product-chart overlap, the
derivative of the base change transports the actual solved Moser vector. -/
theorem actual_relativeVector_collar_covariance
    (e : (E × ℝ) ≃L[ℝ] Dual (E × ℝ)) (e' : (F × ℝ) ≃L[ℝ] Dual (F × ℝ))
    (B : E × ℝ → BilinearForm (E × ℝ)) (C : F × ℝ → BilinearForm (F × ℝ))
    (Ω : BilinearForm (E × ℝ)) (Ω' : BilinearForm (F × ℝ))
    (f : E → F) (D : E →L[ℝ] F) (x : E) (r : ℝ) (hD : Function.Surjective D)
    (hΩ : Function.Bijective Ω) (hΩ' : Function.Bijective Ω')
    (hB : IntervalIntegrable (integrand B collarZero (x,r)) volume 0 1)
    (hC : IntervalIntegrable (integrand C collarZero (f x,r)) volume 0 1)
    (hPull : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b : E × ℝ,
      B (x,t*r) a b = C (f x,t*r) (collarBlock D a) (collarBlock D b))
    (hTensor : ∀ a b, Ω' (collarBlock D a) (collarBlock D b) = Ω a b) :
    collarBlock D (solvedVector e Ω (oneForm B collarZero (x,r))) =
      solvedVector e' Ω' (oneForm C collarZero (f x,r)) := by
  apply solvedVector_covariant e e' (collarBlock D) (collarBlock_surjective D hD)
    Ω Ω' _ _ hΩ hΩ' hTensor
  intro a
  exact (oneForm_collar_naturality B C f D x r a hB hC hPull).symm

end NativeDHRelativeMoserCovariance
