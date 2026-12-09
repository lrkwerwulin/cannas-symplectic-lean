import CannasHarness.CodexAIGCChapter27SkewInvariantParity

noncomputable section

namespace CannasHarness.Chapter27SignedSpectralParity

open scoped InnerProductSpace
open Chapter27SkewInvariantParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The span of actual eigenvectors with real eigenvalue in a specified set.
The zero vector makes no difference to this span. -/
def spectralSpan (T : E →ₗ[ℝ] E) (p : ℝ → Prop) : Submodule ℝ E :=
  Submodule.span ℝ {x | ∃ r, p r ∧ T x = r • x}

/-- Infinitesimal invariance of a bilinear form under a skew generator
implies that the operator representing the form in the metric commutes
with the generator. -/
theorem commutes_of_form_invariant
    (J T : E →ₗ[ℝ] E) (B : E → E → ℝ)
    (hB : ∀ x y, B x y = ⟪T x, y⟫_ℝ)
    (hJ : ∀ x y, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)
    (hInv : ∀ x y, B (J x) y = - B x (J y)) :
    ∀ x, T (J x) = J (T x) := by
  intro x
  have hPair (y : E) : ⟪T (J x), y⟫_ℝ = ⟪J (T x), y⟫_ℝ := by
    rw [← hB, hInv, hB, hJ]
  let w := T (J x) - J (T x)
  have hw : ⟪w, w⟫_ℝ = 0 := by
    change ⟪T (J x) - J (T x), w⟫_ℝ = 0
    rw [inner_sub_left, hPair, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hw)

theorem spectralSpan_invariant (J T : E →ₗ[ℝ] E)
    (hc : ∀ x, T (J x) = J (T x)) (p : ℝ → Prop) :
    ∀ ⦃x : E⦄, x ∈ spectralSpan T p → J x ∈ spectralSpan T p := by
  have h : spectralSpan T p ≤ (spectralSpan T p).comap J := by
    apply Submodule.span_le.mpr
    rintro x ⟨r,hr,he⟩
    change J x ∈ spectralSpan T p
    apply Submodule.subset_span
    exact ⟨r,hr,by rw [hc, he, map_smul]⟩
  exact fun _ hx ↦ h hx

/-- Both signed spectral dimensions are even (in fact this holds for any
selection of eigenvalues), when the commuting skew generator is injective. -/
theorem even_spectralSpan [FiniteDimensional ℝ E] (J T : E →ₗ[ℝ] E)
    (hj : Function.Injective J) (hskew : ∀ u v, ⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ)
    (hc : ∀ x, T (J x) = J (T x)) (p : ℝ → Prop) :
    Even (Module.finrank ℝ (spectralSpan T p)) :=
  even_finrank_invariant J hj hskew _ (spectralSpan_invariant J T hc p)

end CannasHarness.Chapter27SignedSpectralParity
