import CannasHarness.CodexAIGCChapter24WeightedCircleRegularValue
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Cannas da Silva (January 2006), §24.5, printed p.150, physical PDF p.158:b005.
The actual weighted level is an ellipsoid, exhibited by ambient smooth
diagonal rescaling to a coordinate Euclidean sphere. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch24WeightedCircle

/-- Diagonal real rescaling ((z_1,z_2) mapsto (sqrt{k}z_1,z_2)). -/
def ellipsoidRescaling (k : ℕ) (hk : 2 ≤ k) :
    (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  let hpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let u : ℝˣ := Units.mk0 (Real.sqrt (k : ℝ)) (Real.sqrt_pos.2 hpos).ne'
  (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ) u).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℂ)

/-- Sum of the squares of the four real coordinates, not the square of
the max norm used by the product's normed-space instance. -/
def euclideanRadiusSq (z : ℂ × ℂ) : ℝ := Complex.normSq z.1 + Complex.normSq z.2

abbrev euclideanSphereLevel (ξ : ℝ) := {z : ℂ × ℂ // euclideanRadiusSq z = -2 * ξ}

theorem ellipsoidRescaling_radiusSq (k : ℕ) (hk : 2 ≤ k) (z : ℂ × ℂ) :
    euclideanRadiusSq (ellipsoidRescaling k hk z) = -2 * moment k z := by
  change Complex.normSq ((Real.sqrt (k : ℝ)) • z.1) + Complex.normSq z.2 = _
  rw [Complex.real_smul, map_mul, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg k)]
  unfold moment
  ring

/-- The ambient real diffeomorphism carrying the actual moment level
to the sphere of squared radius (-2\xi). -/
def ellipsoidAmbientDiffeomorph (k : ℕ) (hk : 2 ≤ k) :
    (ℂ × ℂ) ≃ₘ[ℝ] (ℂ × ℂ) :=
  (ellipsoidRescaling k hk).toDiffeomorph

theorem ellipsoidAmbientDiffeomorph_level_iff (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (z : ℂ × ℂ) :
    moment k z = ξ ↔ euclideanRadiusSq (ellipsoidAmbientDiffeomorph k hk z) = -2 * ξ := by
  change moment k z = ξ ↔ euclideanRadiusSq (ellipsoidRescaling k hk z) = -2 * ξ
  rw [ellipsoidRescaling_radiusSq]
  exact ⟨fun h => by rw [h], fun h => by linarith⟩

/-- The restriction of that ambient diffeomorphism to the actual subspaces. -/
def ellipsoidLevelHomeomorph (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) :
    {z : ℂ × ℂ // moment k z = ξ} ≃ₜ euclideanSphereLevel ξ :=
  (ellipsoidRescaling k hk).toHomeomorph.subtype
    (ellipsoidAmbientDiffeomorph_level_iff k hk ξ)

#print axioms ellipsoidRescaling_radiusSq
#print axioms ellipsoidAmbientDiffeomorph_level_iff
#print axioms ellipsoidLevelHomeomorph
end CannasHarness.Smooth.Ch24WeightedCircle
