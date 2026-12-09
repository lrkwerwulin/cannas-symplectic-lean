import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Order.LocalExtr

/-!
# Legendre transform

Cannas da Silva, §20.1–20.2. The positive-definite Hessian is the
book's definition of strict convexity. For Proposition 20.2(d) we
use the coercivity condition retained by the author's website errata.
-/

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace CannasHarness.Legendre

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The real Hessian evaluated twice on a tangent vector in the vector-space model. -/
def hessianQuadratic (F : V → ℝ) (p u : V) : ℝ :=
  fderiv ℝ (fderiv ℝ F) p u u

/-- Definition 20.1. -/
def HessianPositive (F : V → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ ∀ p u : V, u ≠ 0 → 0 < hessianQuadratic F p u

/-- Proposition 20.2, with (d) written as divergence to +∞ outside compact sets. -/
def coercivityEquivalencesStatement (F : V → ℝ) : Prop :=
  HessianPositive F →
    let a : Prop := ∃ p : V, fderiv ℝ F p = 0
    let b : Prop := ∃ p : V, IsLocalMin F p
    let c : Prop := ∃ p : V, fderiv ℝ F p = 0 ∧ IsMinOn F univ p ∧
      ∀ q : V, fderiv ℝ F q = 0 → q = p
    let d : Prop := Tendsto F (cocompact V) atTop
    (a ↔ b) ∧ (a ↔ c) ∧ (a ↔ d)

/-- Definition 20.3, using condition (d) from Proposition 20.2. -/
def IsStable (F : V → ℝ) : Prop :=
  HessianPositive F ∧ Tendsto F (cocompact V) atTop

/-- Definition 20.4. -/
def stabilitySet (F : V → ℝ) : Set (V →L[ℝ] ℝ) :=
  {ℓ | IsStable (fun p : V ↦ F p - ℓ p)}

/-- Proposition 20.5. -/
def stabilitySetOpenConvexStatement (F : V → ℝ) : Prop :=
  HessianPositive F → IsOpen (stabilitySet F) ∧ Convex ℝ (stabilitySet F)

/-- Definition 20.6. -/
def transform (F : V → ℝ) : V → V →L[ℝ] ℝ :=
  fderiv ℝ F

/-- Proposition 20.7. The domain is all of V and the image is the specified open subset. -/
def transformDiffeomorphismStatement (F : V → ℝ) : Prop :=
  HessianPositive F →
    ∃ e : OpenPartialHomeomorph V (V →L[ℝ] ℝ),
      e.source = univ ∧ e.target = stabilitySet F ∧
      (∀ p : V, e p = transform F p) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target

/-- Definition 20.8 in the equivalent form `sup_p (ℓ(p) - F(p))`,
used on the stability set. -/
def dualFunction (F : V → ℝ) (ℓ : V →L[ℝ] ℝ) : ℝ :=
  sSup (range (fun p : V ↦ ℓ p - F p))

/-- Theorem 20.9, expressed at every point of the range of `L_F`.
The double dual vector associated to `p` is evaluation at `p`. -/
def inverseIsDualTransformStatement (F : V → ℝ) : Prop :=
  HessianPositive F → ∀ p : V,
    transform F p ∈ stabilitySet F ∧
    fderivWithin ℝ (dualFunction F) (stabilitySet F) (transform F p) =
      ContinuousLinearMap.apply ℝ ℝ p

end CannasHarness.Legendre
