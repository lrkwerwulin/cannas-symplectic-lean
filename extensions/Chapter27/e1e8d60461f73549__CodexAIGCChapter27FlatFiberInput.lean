import CannasHarness.CodexAIGCChapter27ManifoldCriticalModel
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
open Filter Set Topology
open scoped ContDiff

namespace CannasHarness.Smooth.Ch27FlatFiberInput

open Ch27SignedChartTransfer

abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace M]

/-- Actual flattening data for the coordinate height. -/
def FlatHeightSide (g : X → ℝ) (x : X) {t v : ℕ}
    (k : OpenPartialHomeomorph X (Coord t × Coord v)) (u : Coord t) : Prop :=
    ContDiffAt ℝ 3 g x ∧ DifferentiableAt ℝ k x ∧ ContDiffAt ℝ 3 k.symm (u, 0) ∧
    (∀ᶠ z in 𝓝 u, fderiv ℝ g (k.symm (z, 0)) = 0) ∧
    Module.finrank ℝ (LinearMap.ker (fderiv ℝ (fderiv ℝ g) x).toLinearMap) =
        Module.finrank ℝ (Coord t)

/-- Signed data on the same Hessian kernel complement, not an arbitrary model. -/
def SignedHessianSide (g : X → ℝ) (x : X) {a b : ℕ} (W : Submodule ℝ X)
    (S : W ≃L[ℝ] (Coord a × Coord b)) : Prop :=
    IsCompl W (LinearMap.ker (fderiv ℝ (fderiv ℝ g) x).toLinearMap) ∧
    (∀ w : W, (2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ g) x w w = signedHeight (S w)) ∧
    (Subsingleton (Coord a) ∨ 1 < Module.rank ℝ (Coord a)) ∧
    (Subsingleton (Coord b) ∨ 1 < Module.rank ℝ (Coord b))

/-- Actual coordinate data at one critical point. All four dimensions may
vary with the point; the Hessian and signed ranks are those of this chart. -/
def CriticalCoordinateData (h : M → ℝ) (x : M) : Prop :=
  ∃ (t v a b : ℕ) (c : OpenPartialHomeomorph M X)
    (k : OpenPartialHomeomorph X (Coord t × Coord v)) (u : Coord t)
    (W : Submodule ℝ X) (S : W ≃L[ℝ] (Coord a × Coord b)),
    x ∈ c.source ∧ c x ∈ k.source ∧ k (c x) = (u, 0) ∧
    FlatHeightSide (h ∘ c.symm) (c x) k u ∧ SignedHessianSide (h ∘ c.symm) (c x) W S

end CannasHarness.Smooth.Ch27FlatFiberInput
