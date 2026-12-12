import CannasHarness.Chapter09FiniteCoordinateInverse
import CannasHarness.Chapter09NativeTangentEntourageEstimate
import CannasHarness.CodexAIGCWeinstein
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Uniformity Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeC1IdentityDiffeomorphism
open Ch09FiniteNativeChartBalls Ch09FiniteCoordinateInverse Ch09CompactNativeTangentTests
open Ch09NativeTangentEntourageEstimate
variable {E N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [UniformSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
  [CompactSpace N] [T2Space N]
local notation "IE" => 𝓘(ℝ,E)
local notation "TN" => TangentBundle IE N

/-- A true ORIGINAL-style C1 neighborhood of identity consists of native
smooth DIFFEOMORPHISMS. The finite chart-ball cover, compact tangent unit
set, true tangent entourage, chart-domain estimates, actual derivative
bounds, local/global injectivity, componentwise surjectivity and native
smooth inverse are ALL CONSTRUCTED/PROVED. No inverse, graph, coordinate
bound, local-diffeomorphism or connectedness witness is given.

This supplies the geometric bottleneck of9.7 but NOT its cohomology/extrema
intersection conclusion. It works also for empty/zero-dimensional bases. -/
theorem actual_c1_identity_diffeomorphism
    (ut : UniformSpace TN) (hut : ut.toTopologicalSpace = (inferInstance : TopologicalSpace TN)) :
    ∃ A ∈ 𝓤 N, ∃ K : Set TN, IsCompact K ∧ ∃ W ∈ ut.uniformity,
      ∀ f : N → N, ContMDiff IE IE ∞ f →
        C1Near (E := E) (F := E) A K W f id →
        ∃ φ : N ≃ₘ⟮IE,IE⟯ N, (φ : N → N) = f := by
  classical
  obtain ⟨D,hDC,A,hA,hAI⟩ := finite_coordinate_inverse (E := E) (N := N)
  choose W hW hWC using fun d : ↥D => tangent_entourage_coordinate_estimate d.val ut hut
  let K : Set TN := ⋃ d : ↥D, testSet d.val
  have hK : IsCompact K := isCompact_iUnion fun d : ↥D => testSet_compact d.val
  have hWI : (⋂ d : ↥D, W d) ∈ ut.uniformity := Filter.iInter_mem.mpr hW
  refine ⟨A,hA,K,hK,⋂ d : ↥D, W d,hWI,?_⟩
  intro f hf hNear
  have hEst : ∀ d : ↥D,
      (∀ x ∈ coordinateDomain d.val,
        f ((chartAt E d.val.center).symm x) ∈ (chartAt E d.val.center).source) ∧
      ∀ x ∈ coordinateDomain d.val,
        ‖fderiv ℝ (coordinateMap d.val f) x - ContinuousLinearMap.id ℝ E‖ ≤ (1/2 : ℝ) := by
    intro d
    apply hWC d f hf
    intro q hq
    have h := hNear.2 q (mem_iUnion.mpr ⟨d,hq⟩)
    rw [tangentMap_id] at h
    exact mem_iInter.mp h d
  exact hAI f hf (fun d hd => (hEst ⟨d,hd⟩).1) (fun d hd => (hEst ⟨d,hd⟩).2) hNear.1

#print axioms actual_c1_identity_diffeomorphism
end CannasHarness.Smooth.Ch09NativeC1IdentityDiffeomorphism
