import CannasHarness.CodexAIGCAlmostComplex

/-!
# Holomorphic functions and Kähler forms

Cannas da Silva, Lectures 14–16. A function differential here is
real-linear with values in ℂ. The ∂ and ∂̄ projections are the
complex-linear and complex-antilinear parts. On real potentials we
use the equivalent real formula (1/4) d dᶜρ for (i/2) ∂∂̄ρ.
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

/-- Definition 14.2: a real differentiable function has complex-linear derivative. -/
def IsJHolomorphicAt (J : AlmostComplexStructure E M) (f : M → ℂ) (p : M) : Prop :=
  MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f p ∧
    let df : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f p
    ∀ v : E, df (J.endomorphism p v) = Complex.I * df v

def IsJHolomorphic (J : AlmostComplexStructure E M) (f : M → ℂ) : Prop :=
  ∀ p, IsJHolomorphicAt J f p

/-- Definition 14.3. -/
def IsJAntiholomorphicAt (J : AlmostComplexStructure E M) (f : M → ℂ) (p : M) : Prop :=
  MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f p ∧
    let df : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f p
    ∀ v : E, df (J.endomorphism p v) = -Complex.I * df v

/-- Definition 14.4, the complex-linear part of df. -/
def del (J : AlmostComplexStructure E M) (f : M → ℂ) (p : M)
    (v : TangentSpace 𝓘(ℝ, E) p) : ℂ :=
  let df : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f p
  (df v - Complex.I * df (J.endomorphism p v)) / 2

/-- Definition 14.4, the complex-antilinear part of df. -/
def delBar (J : AlmostComplexStructure E M) (f : M → ℂ) (p : M)
    (v : TangentSpace 𝓘(ℝ, E) p) : ℂ :=
  let df : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f p
  (df v + Complex.I * df (J.endomorphism p v)) / 2

/-- Definition 15.1, using mathlib manifolds over ℂ. The transition maps
are complex smooth, hence holomorphic in finite dimension. -/
abbrev IsComplexManifold (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) X] :=
  IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ∞ X

/-- Local complex coordinates compatible with the given real tangent complex structure.
The derivative intertwines J with multiplication by i on the model. -/
def AlmostComplexStructure.IsIntegrable (J : AlmostComplexStructure E M) : Prop :=
  ∀ p : M, ∃ (n : ℕ) (e : OpenPartialHomeomorph M (EuclideanSpace ℂ (Fin n))),
    let C := EuclideanSpace ℂ (Fin n)
    p ∈ e.source ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, C) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, E) ∞ e.symm e.target ∧
    ∀ q ∈ e.source, ∀ v : TangentSpace 𝓘(ℝ, E) q,
      let de : E →L[ℝ] C := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, C) e q
      de (J.endomorphism q v) = Complex.I • de v

/-- Definition 16.1. An integrable complex structure compatible with the specified form. -/
structure IsKahler (J : AlmostComplexStructure E M) (w : SymplecticForm E M) : Prop where
  integrable : J.IsIntegrable
  compatible : J.IsCompatible w

/-- Theorem 16.2 (Banyaga). The two Kähler forms use a common complex structure. -/
def banyagaStatement [CompactSpace M] (J : AlmostComplexStructure E M)
    (w₀ w₁ : SymplecticForm E M) : Prop :=
  IsKahler J w₀ → IsKahler J w₁ → Form.Cohomologous (k := 1) w₀.form w₁.form →
    Symplectomorphic w₀ w₁

/-- The real one-form dᶜρ defined as −dρ ∘ J. -/
def dComplex (J : AlmostComplexStructure E M) (ρ : M → ℝ) : Form E M 1 :=
  fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
    (-(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ p).comp (J.endomorphism p))

/-- The real (1,1)-form associated with a potential. -/
def potentialForm (J : AlmostComplexStructure E M) (ρ : M → ℝ) : Form E M 2 :=
  (1 / 4 : ℝ) • Form.exteriorDerivative (dComplex J ρ)

/-- Definition 16.3, using positivity of the equivalent real Levi form. -/
def IsStrictlyPlurisubharmonic (J : AlmostComplexStructure E M) (ρ : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ ∧
    ∀ (p : M) (v : TangentSpace 𝓘(ℝ, E) p), v ≠ 0 →
      0 < Form.eval₂ (potentialForm J ρ) p v (J.endomorphism p v)

/-- Proposition 16.4. -/
def strictlyPlurisubharmonicKahlerStatement (J : AlmostComplexStructure E M) (ρ : M → ℝ) : Prop :=
  J.IsIntegrable → IsStrictlyPlurisubharmonic J ρ →
    ∃ w : SymplecticForm E M, w.form = potentialForm J ρ ∧ IsKahler J w

/-- A real (1,1)-form is invariant when J is applied to both arguments. -/
def IsRealElevenForm (J : AlmostComplexStructure E M) (w : Form E M 2) : Prop :=
  ∀ (p : M) (u v : TangentSpace 𝓘(ℝ, E) p),
    Form.eval₂ w p (J.endomorphism p u) (J.endomorphism p v) = Form.eval₂ w p u v

/-- Theorem 16.5. The potential is smooth on the chosen open neighborhood. -/
def localKahlerPotentialStatement (J : AlmostComplexStructure E M) (w : Form E M 2) : Prop :=
  J.IsIntegrable → Form.IsSmooth w → Form.IsClosed w → IsRealElevenForm J w →
    ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ ρ : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ U ∧
        ∀ q ∈ U, w q = potentialForm J ρ q

/-- A complex submanifold inclusion with its induced almost complex structure. -/
def IsComplexInclusion (J : AlmostComplexStructure E M) (K : AlmostComplexStructure F N)
    (S : ClosedSubmanifold F N E M) : Prop :=
  K.IsIntegrable ∧ ∀ (p : N) (v : TangentSpace 𝓘(ℝ, F) p),
    let di := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.inclusion p
    di (K.endomorphism p v) = J.endomorphism (S.inclusion p) (di v)

/-- Proposition 16.6. -/
def strictlyPlurisubharmonicRestrictionStatement (J : AlmostComplexStructure E M)
    (K : AlmostComplexStructure F N) (S : ClosedSubmanifold F N E M) (ρ : M → ℝ) : Prop :=
  J.IsIntegrable → IsComplexInclusion J K S → IsStrictlyPlurisubharmonic J ρ →
    IsStrictlyPlurisubharmonic K (ρ ∘ S.inclusion)

/-- Definition 16.8, the induced form on a Kähler submanifold. -/
def inducedKahlerForm (w : SymplecticForm E M) (S : ClosedSubmanifold F N E M) : Form F N 2 :=
  Form.pullback S.inclusion w.form

/-- Corollary 16.7. -/
def complexSubmanifoldKahlerStatement (J : AlmostComplexStructure E M)
    (K : AlmostComplexStructure F N) (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M) :
    Prop :=
  IsKahler J w → IsComplexInclusion J K S →
    ∃ η : SymplecticForm F N, IsKahler K η ∧ η.form = inducedKahlerForm w S

end CannasHarness.Smooth
