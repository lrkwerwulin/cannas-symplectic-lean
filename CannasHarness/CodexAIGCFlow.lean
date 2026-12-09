import CannasHarness.CodexAIGCContact
import CannasHarness.CodexAIGCNeighborhoods
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Flow derivatives and relative statements

Cannas da Silva, Lectures 6, 8, 21 and 23. The time-dependent Lie
derivative uses the flow starting at the evaluation time, as in the
author's errata for the website edition.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

variable {k : ℕ}

/-- The derivative in time with the base point and tangent arguments fixed. -/
def formTimeDerivative (α : ℝ → Form E M k) (t : ℝ) : Form E M k :=
  fun p ↦ deriv (fun s ↦ (α s p : E [⋀^Fin k]→L[ℝ] ℝ)) t

/-- Definition 6.3: for the flow of the specified vector field. -/
def lieDerivativeByFlow (ρ : Isotopy E M) (α : Form E M k) : Form E M k :=
  formTimeDerivative (fun t ↦ Form.pullback (E := E) (ρ.atTime t) α) 0

/-- For a time-dependent field, differentiate the transport from t to s at s = t. -/
def lieDerivativeAtTime (ρ : Isotopy E M) (t : ℝ) (α : Form E M k) : Form E M k :=
  formTimeDerivative
    (fun s ↦ Form.pullback (E := E) (fun p : M ↦ ρ.atTime s ((ρ.atTime t).symm p)) α) t

/-- Proposition 6.4, the derivative of a time-dependent pulled-back form. -/
def derivativeOfTimeDependentPullbackStatement (ρ : Isotopy E M)
    (α : ℝ → Form E M k) : Prop :=
  Form.IsSmoothFamily α univ →
  ∀ t : ℝ,
    formTimeDerivative (fun s ↦ Form.pullback (E := E) (ρ.atTime s) (α s)) t =
    Form.pullback (E := E) (ρ.atTime t) (lieDerivativeAtTime ρ t (α t) + formTimeDerivative α t)

/-- A smooth contraction inside U to the embedded submanifold, fixed on it. -/
def SmoothlyRetractsTo (S : ClosedSubmanifold F N E M) (U : Set M) : Prop :=
  IsOpen U ∧ range S.inclusion ⊆ U ∧
  ∃ (r : M → N) (H : M × ℝ → M),
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ r U ∧
    ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ H (U ×ˢ timeInterval) ∧
    (∀ p ∈ U, H (p, 0) = S.inclusion (r p) ∧ H (p, 1) = p) ∧
    (∀ p ∈ U, ∀ t ∈ timeInterval, H (p, t) ∈ U) ∧
    ∀ q : N, ∀ t ∈ timeInterval, H (S.inclusion q, t) = S.inclusion q

/-- Proposition 6.8, with the tubular contraction made explicit.
The form of degree k + 1 has a primitive of degree k, as in the errata. -/
def relativePoincareStatement (S : ClosedSubmanifold F N E M) (U : Set M)
    (w : Form E M (k + 1)) : Prop :=
  SmoothlyRetractsTo S U → Form.IsSmoothOn w U →
  (∀ p ∈ U, Form.exteriorDerivative w p = 0) →
  (Form.pullback (E := F) S.inclusion w : Form F N (k + 1)) = 0 →
  ∃ α : Form E M k, Form.IsSmoothOn α U ∧
    (∀ p ∈ U, Form.exteriorDerivative α p = w p) ∧
    ∀ p : N, α (S.inclusion p) = 0

/-- Smoothness of a family of ambient linear maps parametrized by the embedded submanifold. -/
def SmoothAlongSubmanifold (S : ClosedSubmanifold F N E M)
    (L : (p : N) → TangentSpace 𝓘(ℝ, E) (S.inclusion p) ≃L[ℝ]
      TangentSpace 𝓘(ℝ, E) (S.inclusion p)) : Prop :=
  ∀ x : M,
    let e := chartAt E x
    let coordinates : N → E →L[ℝ] E := fun p ↦
      let q := S.inclusion p
      let de : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q
      let dinv : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e q)
      let Lp : E →L[ℝ] E := (L p).toContinuousLinearMap
      de.comp (Lp.comp dinv)
    ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E →L[ℝ] E) ∞ coordinates (S.inclusion ⁻¹' e.source)

/-- Theorem 8.5. An open partial diffeomorphism gives the neighborhood
embedding, with the given derivative on the submanifold. -/
def whitneyExtensionStatement (S : ClosedSubmanifold F N E M)
    (L : (p : N) → TangentSpace 𝓘(ℝ, E) (S.inclusion p) ≃L[ℝ]
      TangentSpace 𝓘(ℝ, E) (S.inclusion p)) : Prop :=
  Module.finrank ℝ F < Module.finrank ℝ E →
  SmoothAlongSubmanifold S L →
  (∀ (p : N) (v : TangentSpace 𝓘(ℝ, F) p),
    let di := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.inclusion p
    L p (di v) = di v) →
  ∃ e : OpenPartialHomeomorph M M,
    range S.inclusion ⊆ e.source ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target ∧
    ∀ p : N, e (S.inclusion p) = S.inclusion p ∧
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (S.inclusion p) : E →L[ℝ] E) =
        (L p).toContinuousLinearMap

/-- Corollary 21.1, expressed as the composition law of the flow. -/
def flowGroupLawStatement (ρ : Isotopy E M) (X : SmoothVectorField E M) : Prop :=
  IsFlowOf ρ X → ∀ (s t : ℝ) (p : M), ρ.atTime (s + t) p = ρ.atTime s (ρ.atTime t p)

section FreeLocus

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]

/-- The points at which the stabilizer is trivial. -/
def SmoothAction.freeLocus (ψ : SmoothAction D G E M) : Set M :=
  {p | ψ.stabilizer p = ⊥}

/-- Corollary 23.6, with the neighborhood chosen invariant. -/
def freeInvariantNeighborhoodStatement [CompactSpace G] (ψ : SmoothAction D G E M) : Prop :=
  ∀ p ∈ ψ.freeLocus,
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ ψ.freeLocus ∧
      ∀ (g : G) (q : M), q ∈ U → ψ.action g q ∈ U

/-- Corollary 23.7. -/
def freeLocusOpenStatement [CompactSpace G] (ψ : SmoothAction D G E M) : Prop :=
  IsOpen ψ.freeLocus

end FreeLocus
end CannasHarness.Smooth
