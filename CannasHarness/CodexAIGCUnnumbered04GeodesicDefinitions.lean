import CannasHarness.CodexAIGCVariation

/-! Definition 4.3, printed p.25 / PDF p.33 b004:
the remaining two definitions after the existing Riemannian distance. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A smooth endpoint-constrained curve whose length attains the
Riemannian distance.  This predicate itself does not normalize its speed. -/
def IsMinimizingRiemannianGeodesic (g : SmoothRiemannianMetric E M)
    (x y : M) (γ : ℝ → M) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
    ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ (Icc 0 1) ∧
    riemannianLength g γ = riemannianDistance g x y

/-- Speed of the given curve on its defining interval, using the exact
same Riemannian metric and derivative convention as its arc length. -/
def riemannianPathSpeed (g : SmoothRiemannianMetric E M) (γ : ℝ → M) (t : ℝ) : ℝ :=
  let v := mfderivWithin 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ (Icc 0 1) t (1 : ℝ)
  Real.sqrt ((g.metric (γ t)).bilinear v v)

/-- To speak about uniqueness of a geodesic, use the constant-speed
representative on [0,1], and ignore all values outside that interval. -/
def IsConstantSpeedRiemannianGeodesic (g : SmoothRiemannianMetric E M)
    (x y : M) (γ : ℝ → M) : Prop :=
  IsMinimizingRiemannianGeodesic g x y γ ∧
    ∀ t ∈ Ioo (0:ℝ) 1, riemannianPathSpeed g γ t = riemannianLength g γ

/-- The book's geodesic convexity: every pair is joined by a unique
minimizing geodesic, in constant-speed representatives on [0,1]. -/
def IsGeodesicallyConvex (g : SmoothRiemannianMetric E M) : Prop :=
  ∀ x y : M, ∃ γ : ℝ → M,
    IsConstantSpeedRiemannianGeodesic g x y γ ∧
      ∀ δ : ℝ → M, IsConstantSpeedRiemannianGeodesic g x y δ →
        EqOn δ γ (Icc 0 1)

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.IsMinimizingRiemannianGeodesic
#print axioms CannasHarness.Smooth.IsGeodesicallyConvex
#print axioms CannasHarness.Smooth.riemannianPathSpeed
#print axioms CannasHarness.Smooth.IsConstantSpeedRiemannianGeodesic
