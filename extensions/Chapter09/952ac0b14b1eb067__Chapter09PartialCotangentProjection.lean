import CannasHarness.Chapter09WeinsteinCotangentEndpoint
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09PartialCotangentProjection
open Ch09CanonicalZeroSection Ch09CotangentTubePullback
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "C" => CotangentBundle F N
local instance : IsManifold IC ∞ C := Ch02Cotangent.cotangent_manifold

/-- The actual ambient projection through the true inverse Weinstein chart.
It is used only on r.target; no smooth extension outside is asserted. -/
def projection (r : PartialDiffeomorph IC IE C M ∞) : M → N :=
  fun x => (r.symm x).proj

/-- The actual cotangent-valued lift of a given native map. -/
def cotangentLift (r : PartialDiffeomorph IC IE C M ∞) (i : N → M) : N → C := r.symm ∘ i

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem projection_smoothOn (r : PartialDiffeomorph IC IE C M ∞) :
    ContMDiffOn IE IF ∞ (projection r) r.target :=
  Ch09CanonicalZeroSection.projection_smooth.comp_contMDiffOn r.symm.contMDiffOn

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Actual total tangent map continuity on the genuine open target. The
within-derivative is first justified and then identified with native D. -/
theorem projection_tangent_continuousOn (r : PartialDiffeomorph IC IE C M ∞) :
    ContinuousOn (tangentMap IE IF (projection r))
      {v : TangentBundle IE M | v.proj ∈ r.target} := by
  have h := (projection_smoothOn r).continuousOn_tangentMapWithin
    (by simp) r.open_target.uniqueMDiffOn
  apply h.congr
  intro v hv
  exact (tangentMapWithin_eq_tangentMap (r.open_target.uniqueMDiffOn v.proj hv)
    (((projection_smoothOn r).contMDiffAt (r.open_target.mem_nhds hv)).mdifferentiableAt (by simp))).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem cotangentLift_smooth (r : PartialDiffeomorph IC IE C M ∞)
    (i : N → M) (hi : ContMDiff IF IE ∞ i) (hImage : ∀ p, i p ∈ r.target) :
    ContMDiff IF IC ∞ (cotangentLift r i) :=
  r.symm.contMDiffOn.comp_contMDiff hi hImage

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem projected_map_smooth (r : PartialDiffeomorph IC IE C M ∞)
    (i : N → M) (hi : ContMDiff IF IE ∞ i) (hImage : ∀ p, i p ∈ r.target) :
    ContMDiff IF IF ∞ (projection r ∘ i) :=
  (projection_smoothOn r).comp_contMDiff hi hImage

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M]
  in
theorem cotangentLift_mem (r : PartialDiffeomorph IC IE C M ∞)
    (i : N → M) (hImage : ∀ p, i p ∈ r.target) (p : N) :
    cotangentLift r i p ∈ r.source := r.toPartialEquiv.map_target (hImage p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M]
  in
theorem lift_original (r : PartialDiffeomorph IC IE C M ∞) (i : N → M)
    (hz : ∀ p, zero p ∈ r.source) (hFix : ∀ p, r (zero p) = i p) :
    cotangentLift r i = zero := by
  funext p
  change r.symm (i p) = zero p
  rw [← hFix p]
  exact r.toPartialEquiv.left_inv (hz p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M]
  in
theorem projection_original (r : PartialDiffeomorph IC IE C M ∞) (i : N → M)
    (hz : ∀ p, zero p ∈ r.source) (hFix : ∀ p, r (zero p) = i p) :
    projection r ∘ i = id := by
  funext p
  exact congrArg (fun q : C => q.proj) (congrFun (lift_original r i hz hFix) p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem projected_tangent (r : PartialDiffeomorph IC IE C M ∞)
    (i : N → M) (hi : ContMDiff IF IE ∞ i) (hImage : ∀ p, i p ∈ r.target)
    (v : TangentBundle IF N) :
    tangentMap IF IF (projection r ∘ i) v =
      tangentMap IE IF (projection r) (tangentMap IF IE i v) :=
  tangentMap_comp_at v
    (((projection_smoothOn r).contMDiffAt (r.open_target.mem_nhds (hImage v.proj))).mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem original_projected_tangent (r : PartialDiffeomorph IC IE C M ∞)
    (i : N → M) (hi : ContMDiff IF IE ∞ i)
    (hz : ∀ p, zero p ∈ r.source) (hFix : ∀ p, r (zero p) = i p)
    (v : TangentBundle IF N) :
    tangentMap IE IF (projection r) (tangentMap IF IE i v) = v := by
  have him (p : N) : i p ∈ r.target := by
    rw [← hFix p]
    exact r.toPartialEquiv.map_source (hz p)
  rw [← projected_tangent r i hi him v, projection_original r i hz hFix, tangentMap_id]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- True canonical pullback identity for an arbitrary smooth map with image
in the actual symplectic Weinstein chart, derived by native composition. -/
theorem cotangentLift_pullback (r : PartialDiffeomorph IC IE C M ∞)
    (w : Form E M 2)
    (hPB : ∀ q ∈ r.source, Form.pullback (E := CotangentModel F) r w q =
      canonicalCotangentForm (E := F) (M := N) q)
    (i : N → M) (hi : ContMDiff IF IE ∞ i) (hImage : ∀ p, i p ∈ r.target) :
    Form.pullback (E := F) (cotangentLift r i) canonicalCotangentForm =
      Form.pullback (E := F) i w := by
  funext p
  have hL := cotangentLift_smooth r i hi hImage
  have hq := cotangentLift_mem r i hImage p
  have hc := native_pullback_comp (cotangentLift r i) r w p
    (hL.mdifferentiableAt (by simp)) (r.mdifferentiableAt (by simp) hq)
  have heq : (r : C → M) ∘ cotangentLift r i = i := by
    funext q
    exact r.toPartialEquiv.right_inv (hImage q)
  rw [heq] at hc
  rw [← hc]
  change (canonicalCotangentForm (cotangentLift r i p)).compContinuousLinearMap _ =
    (Form.pullback (E := CotangentModel F) r w (cotangentLift r i p)).compContinuousLinearMap _
  rw [hPB _ hq]

#print axioms projection_smoothOn
#print axioms projection_tangent_continuousOn
#print axioms cotangentLift_smooth
#print axioms projected_map_smooth
#print axioms lift_original
#print axioms projection_original
#print axioms projected_tangent
#print axioms original_projected_tangent
#print axioms cotangentLift_pullback
end CannasHarness.Smooth.Ch09PartialCotangentProjection
