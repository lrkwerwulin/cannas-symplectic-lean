import CannasHarness.CodexAIGCSelectedStatements

/-!
# Almost complex and compatible structures

Cannas da Silva, Lectures 12–13. Smoothness is expressed via the
coordinate matrices of an endomorphism of the tangent bundle.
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

/-- A field of continuous endomorphisms of tangent spaces. -/
abbrev TangentEndomorphism (E M : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (p : M) → TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p

/-- Coordinate expression of an endomorphism field by conjugation. -/
def TangentEndomorphism.inChart (J : TangentEndomorphism E M) (p : M) (y : E) :
    E →L[ℝ] E :=
  let e := chartAt E p
  let f := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y)
  let g := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y
  f.comp ((J (e.symm y)).comp g)

/-- Definition 12.4. -/
structure AlmostComplexStructure (E M : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] where
  endomorphism : TangentEndomorphism E M
  square_neg : ∀ (p : M) (v : TangentSpace 𝓘(ℝ, E) p),
    endomorphism p (endomorphism p v) = -v
  smooth : ∀ p : M, ContDiffOn ℝ ∞ (TangentEndomorphism.inChart endomorphism p) (chartAt E p).target

/-- Definition 12.5, via the induced Riemannian metric. -/
def AlmostComplexStructure.IsCompatible (J : AlmostComplexStructure E M)
    (w : SymplecticForm E M) : Prop :=
  ∃ g : SmoothRiemannianMetric E M,
    ∀ (p : M) (u v : TangentSpace 𝓘(ℝ, E) p),
      (g.metric p).bilinear u v = Form.eval₂ w.form p u (J.endomorphism p v)

/-- The specified triple in §12.3, not just the existence of some compatible metric. -/
def IsCompatibleTriple (w : SymplecticForm E M) (g : SmoothRiemannianMetric E M)
    (J : AlmostComplexStructure E M) : Prop :=
  ∀ (p : M) (u v : TangentSpace 𝓘(ℝ, E) p),
    (g.metric p).bilinear u v = Form.eval₂ w.form p u (J.endomorphism p v)

/-- Compatibility is exactly the existence of a metric in a compatible triple. -/
theorem almostComplex_isCompatible_iff_exists_compatibleTriple
    (w : SymplecticForm E M) (J : AlmostComplexStructure E M) :
    J.IsCompatible w ↔ ∃ g : SmoothRiemannianMetric E M, IsCompatibleTriple w g J := Iff.rfl

/-- Proposition 12.6. The polar decomposition determines the unique compatible
structure selected by the input metric. `J` is orthogonal for that input
metric and `P` is the positive self-adjoint factor. -/
def polarCompatibleStructureStatement (w : SymplecticForm E M) (g : SmoothRiemannianMetric E M) :
    Prop :=
  ∃! J : AlmostComplexStructure E M, J.IsCompatible w ∧
    (∀ (p : M) (u v : TangentSpace 𝓘(ℝ, E) p),
      (g.metric p).bilinear (J.endomorphism p u) (J.endomorphism p v) =
        (g.metric p).bilinear u v) ∧
    ∀ p : M, ∃ P : TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p,
      (∀ u v, (g.metric p).bilinear (P u) v = (g.metric p).bilinear u (P v)) ∧
      (∀ u, u ≠ 0 → 0 < (g.metric p).bilinear (P u) u) ∧
      ∀ u v, (g.metric p).bilinear (J.endomorphism p (P u)) v = Form.eval₂ w.form p u v

/-- Corollary 12.7. -/
def compatibleAlmostComplexExistsStatement [T2Space M] [SecondCountableTopology M]
    (w : SymplecticForm E M) : Prop :=
  ∃ J : AlmostComplexStructure E M, J.IsCompatible w

/-- Proposition 12.8. -/
def compatibleAlmostComplexPathStatement (w : SymplecticForm E M)
    (J₀ J₁ : AlmostComplexStructure E M) : Prop :=
  J₀.IsCompatible w → J₁.IsCompatible w →
    ∃ J : ℝ → AlmostComplexStructure E M,
      J 0 = J₀ ∧ J 1 = J₁ ∧ (∀ t ∈ timeInterval, (J t).IsCompatible w) ∧
      ∀ p : M, ContDiffOn ℝ ∞
        (fun ty : ℝ × E ↦ TangentEndomorphism.inChart (J ty.1).endomorphism p ty.2)
        (timeInterval ×ˢ (chartAt E p).target)

/-- The compatible complex structures on one tangent space with the
subspace topology of the continuous real-linear endomorphisms. -/
def CompatibleFiber (w : SymplecticForm E M) (p : M) : Set (E →L[ℝ] E) :=
  {J | (∀ u : E, J (J u) = -u) ∧
    (∀ u v : E, Form.eval₂ w.form p u (J v) = Form.eval₂ w.form p v (J u)) ∧
    ∀ u : E, u ≠ 0 → 0 < Form.eval₂ w.form p u (J u)}

/-- Proposition 13.1, including that the contraction fixes its endpoint. -/
def compatibleFiberContractionStatement (w : SymplecticForm E M) (p : M) : Prop :=
  ∃ J₀ : ↥(CompatibleFiber w p),
    ∃ H : ↥timeInterval × ↥(CompatibleFiber w p) → ↥(CompatibleFiber w p),
      Continuous H ∧
      (∀ J, H (⟨0, by simp [timeInterval]⟩, J) = J) ∧
      (∀ J, H (⟨1, by simp [timeInterval]⟩, J) = J₀) ∧
      ∀ t, H (t, J₀) = J₀

/-- Proposition 13.2. -/
def sameComplexDeformationStatement (J : AlmostComplexStructure E M)
    (w₀ w₁ : SymplecticForm E M) : Prop :=
  J.IsCompatible w₀ → J.IsCompatible w₁ → DeformationEquivalent w₀ w₁

/-- Definition 13.3: the image of the tangent inclusion is invariant under J. -/
def IsAlmostComplexSubmanifold (J : AlmostComplexStructure E M)
    (S : ClosedSubmanifold F N E M) : Prop :=
  ∀ p : N,
    let image := LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.inclusion p).toLinearMap
    ∀ v ∈ image, J.endomorphism (S.inclusion p) v ∈ image

/-- Proposition 13.4. -/
def almostComplexSubmanifoldIsSymplecticStatement (J : AlmostComplexStructure E M)
    (w : SymplecticForm E M) (S : ClosedSubmanifold F N E M) : Prop :=
  J.IsCompatible w → IsAlmostComplexSubmanifold J S →
    Form.IsSymplectic (Form.pullback (E := F) S.inclusion w.form : Form F N 2)

end CannasHarness.Smooth
