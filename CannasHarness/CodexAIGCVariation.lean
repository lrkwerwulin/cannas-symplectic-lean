import CannasHarness.CodexAIGCCotangent
import CannasHarness.CodexAIGCSelectedStatements
import CannasHarness.CodexAIGCLegendre
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Riemannian length, generating functions, and variational principles

Cannas da Silva, §§4.3, 5.1, 19.2–19.5.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold BigOperators
open Set

namespace CannasHarness.Smooth

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Piecewise smooth on [0,1], allowing one-sided derivatives at the partition points. -/
def IsPiecewiseSmoothPath (γ : ℝ → M) : Prop :=
  ∃ (n : ℕ) (t : Fin (n + 1) → ℝ),
    StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
    ∀ i : Fin n, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ (Icc (t i.castSucc) (t i.succ))

/-- The speed along a curve, using the metric at the curve point. -/
def riemannianLength (g : SmoothRiemannianMetric E M) (γ : ℝ → M) : ℝ :=
  ∫ t in (0:ℝ)..1,
    let v := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t (1 : ℝ)
    Real.sqrt ((g.metric (γ t)).bilinear v v)

/-- Definition 4.3, the infimum of arc lengths of piecewise smooth paths. -/
def riemannianDistance (g : SmoothRiemannianMetric E M) (x y : M) : ℝ :=
  sInf {r | ∃ γ : ℝ → M,
    γ 0 = x ∧ γ 1 = y ∧ IsPiecewiseSmoothPath (E := E) γ ∧ r = riemannianLength g γ}

local instance generatingProductCharts : ChartedSpace (E × E) (M × M) := by
  change ChartedSpace (ModelProd E E) (M × M)
  infer_instance

/-- The first partial differential of a generating function. -/
def partialX (f : M × M → ℝ) (x y : M) : CotangentFiber E M x :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun t : M ↦ f (t, y)) x

/-- The second partial differential of a generating function. -/
def partialY (f : M × M → ℝ) (x y : M) : CotangentFiber E M y :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun t : M ↦ f (x, t)) y

/-- The twisted graph of df is the graph of the specified map of the cotangent bundle. -/
def GeneratesCotangentMap (f : M × M → ℝ) (φ : CotangentBundle E M → CotangentBundle E M) :
    Prop :=
  ContMDiff 𝓘(ℝ, E × E) 𝓘(ℝ, ℝ) ∞ f ∧
  ∀ p q : CotangentBundle E M,
    φ p = q ↔ p.snd = partialX f p.proj q.proj ∧ q.snd = -partialY f p.proj q.proj

/-- Proposition 5.1. The correspondence uses projection to the base. -/
def fixedCriticalPointStatement (f : M × M → ℝ)
    (φ : CotangentBundle E M → CotangentBundle E M) : Prop :=
  GeneratesCotangentMap f φ →
    ∃ e : {p : CotangentBundle E M // φ p = p} ≃
        {x : M // mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun t : M ↦ f (t, t)) x = 0},
      ∀ p, (e p).1 = p.1.proj

/-- Nondegeneracy of a critical point via the Hessian in a chart. -/
def IsNondegenerateCriticalPoint (f : M → ℝ) (p : M) : Prop :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p = 0 ∧
  let e := chartAt E p
  let fc := f ∘ e.symm
  Function.Bijective (fderiv ℝ (fderiv ℝ fc) (e p))

/-- Proposition 5.2, including the nondegeneracy and uniqueness assumptions
that precede the heading on the previous PDF page. -/
def secondIterateGeneratingStatement (f : M × M → ℝ)
    (φ : CotangentBundle E M → CotangentBundle E M) : Prop :=
  GeneratesCotangentMap f φ →
  ∀ z₀ : M × M → M,
    (∀ x y : M, IsNondegenerateCriticalPoint (E := E) (fun z : M ↦ f (x, z) + f (z, y)) (z₀ (x, y)) ∧
      ∀ z : M, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun r : M ↦ f (x, r) + f (r, y)) z = 0 →
        z = z₀ (x, y)) →
    let f₂ := fun xy : M × M ↦ f (xy.1, z₀ xy) + f (z₀ xy, xy.2)
    (∀ (x : M) (ξ : CotangentFiber E M x), ∃! y : M, partialX f₂ x y = ξ) →
    GeneratesCotangentMap f₂ (φ ∘ φ)

end CannasHarness.Smooth

namespace CannasHarness.Variation

/-- Configuration of n particles in three-dimensional Euclidean space. -/
abbrev Configuration (n : ℕ) := Fin n → EuclideanSpace ℝ (Fin 3)

/-- The kinetic energy minus the potential energy. -/
def particleLagrangian {n : ℕ} (masses : Fin n → ℝ) (V : Configuration n → ℝ)
    (xv : Configuration n × Configuration n) : ℝ :=
  (∑ i : Fin n, (masses i / 2) * ‖xv.2 i‖ ^ 2) - V xv.1

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The general action integral over a parametrized path. -/
def action (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ) : ℝ :=
  ∫ t in a..b, F (γ t, derivWithin γ (Icc a b) t)

/-- Definition 19.1. -/
def particleAction {n : ℕ} (masses : Fin n → ℝ) (V : Configuration n → ℝ)
    (γ : ℝ → Configuration n) (a b : ℝ) : ℝ :=
  action (particleLagrangian masses V) γ a b

/-- The smooth endpoint-constrained paths in a coordinate region. -/
def IsAdmissible (U : Set A) (γ : ℝ → A) (a b : ℝ) (p q : A) : Prop :=
  ContDiffOn ℝ ∞ γ (Icc a b) ∧ MapsTo γ (Icc a b) U ∧ γ a = p ∧ γ b = q

/-- Minimization over all paths with the prescribed endpoints. -/
def IsMinimizing (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ) : Prop :=
  IsAdmissible U γ a b (γ a) (γ b) ∧
    ∀ η : ℝ → A, IsAdmissible U η a b (γ a) (γ b) → action F γ a b ≤ action F η a b

/-- Lemma 19.2 in a coordinate region (the condition does not depend on the chosen coordinates). -/
def restrictionMinimizesStatement (U : Set A) (F : A × A → ℝ)
    (γ : ℝ → A) (a b : ℝ) : Prop :=
  IsOpen U → ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)) → IsMinimizing U F γ a b →
    ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → IsMinimizing U F γ c d

/-- The Euler–Lagrange equation in the current coordinates, tested in every direction. -/
def EulerLagrangeOn (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ) : Prop :=
  let v := fun t ↦ derivWithin γ (Icc a b) t
  ∀ t ∈ Ioo a b, ∀ u : A,
    fderiv ℝ (fun x : A ↦ F (x, v t)) (γ t) u =
      derivWithin (fun s ↦ fderiv ℝ (fun z : A ↦ F (γ s, z)) (v s) u) (Icc a b) t

/-- A local minimum in the C¹ topology with fixed endpoints. -/
def IsLocallyMinimizing (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ → A,
    IsAdmissible U η a b (γ a) (γ b) →
    (∀ t ∈ Icc a b, ‖η t - γ t‖ < ε ∧
      ‖derivWithin η (Icc a b) t - derivWithin γ (Icc a b) t‖ < ε) →
    action F γ a b ≤ action F η a b

/-- Theorem 19.3, with the velocity-convexity condition from the preceding paragraph. -/
def shortEulerLagrangeMinimizesStatement [FiniteDimensional ℝ A]
    (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ) : Prop :=
  IsOpen U → ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)) →
  (∀ x ∈ U, Legendre.HessianPositive (fun v : A ↦ F (x, v))) →
  IsAdmissible U γ a b (γ a) (γ b) → EulerLagrangeOn F γ a b →
    ∃ ε : ℝ, 0 < ε ∧ ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → d - c < ε →
      IsLocallyMinimizing U F γ c d

end CannasHarness.Variation
