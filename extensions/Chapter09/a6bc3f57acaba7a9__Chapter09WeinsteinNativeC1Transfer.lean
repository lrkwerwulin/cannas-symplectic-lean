import CannasHarness.Chapter09PartialCotangentProjection
import CannasHarness.Chapter09CompactEntourageControl
import CannasHarness.CodexAIGCWeinstein
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09WeinsteinNativeC1Transfer
open Ch09CanonicalZeroSection Ch09PartialCotangentProjection Ch09CompactEntourageControl
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "C" => CotangentBundle F N
local notation "TM" => TangentBundle IE M
local notation "TN" => TangentBundle IF N
local instance : IsManifold IC ∞ C := Ch02Cotangent.cotangent_manifold

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Actual native C1 transfer under the genuine inverse cotangent chart.
For every desired native base/tangent entourage and compact tangent test K,
an ambient C1 neighborhood with the SAME K is constructed. All maps lie
inside the true chart. This does NOT assert projected-map invertibility. -/
theorem c1_projection_control (S : ClosedSubmanifold F N E M)
    (r : PartialDiffeomorph IC IE C M ∞)
    (hz : ∀ p : N, zero p ∈ r.source) (hFix : ∀ p : N, r (zero p) = S.inclusion p)
    (u : UniformSpace M) (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace M))
    (ut : UniformSpace TM) (hut : ut.toTopologicalSpace = (inferInstance : TopologicalSpace TM))
    (v : UniformSpace N) (hv : v.toTopologicalSpace = (inferInstance : TopologicalSpace N))
    (vt : UniformSpace TN) (hvt : vt.toTopologicalSpace = (inferInstance : TopologicalSpace TN))
    (K : Set TN) (hK : IsCompact K)
    (B : Set (N × N)) (hB : B ∈ v.uniformity)
    (D : Set (TN × TN)) (hD : D ∈ vt.uniformity) :
    ∃ A ∈ u.uniformity, ∃ W ∈ ut.uniformity,
      ∀ T : ClosedSubmanifold F N E M,
        C1Near A K W T.inclusion S.inclusion →
        (∀ p, T.inclusion p ∈ r.target) ∧
        ContMDiff IF IC ∞ (Ch09PartialCotangentProjection.cotangentLift r T.inclusion) ∧
        ContMDiff IF IF ∞ (projection r ∘ T.inclusion) ∧
        C1Near (E := F) (F := F) B K D (projection r ∘ T.inclusion) id := by
  have hS := S.closedEmbedding.1.1
  have hST : Continuous (tangentMap IF IE S.inclusion) := hS.continuous_tangentMap (by simp)
  have hImage (p : N) : S.inclusion p ∈ r.target := by
    rw [← hFix p]
    exact r.toPartialEquiv.map_source (hz p)
  obtain ⟨A,hA,hAC⟩ := compact_map_entourage_compatible u hu v hv
    (projection r) r.target r.open_target (projection_smoothOn r).continuousOn
    (range S.inclusion) (isCompact_range hS.continuous)
    (by rintro _ ⟨p,rfl⟩; exact hImage p) B hB
  let O : Set TM := {q | q.proj ∈ r.target}
  have hO : IsOpen O := r.open_target.preimage (FiberBundle.continuous_proj E (TangentSpace IE) : Continuous (fun q : TM => q.proj))
  have hKO : tangentMap IF IE S.inclusion '' K ⊆ O := by
    rintro _ ⟨q,_,rfl⟩
    exact hImage q.proj
  obtain ⟨W,hW,hWC⟩ := compact_map_entourage_compatible ut hut vt hvt
    (tangentMap IE IF (projection r)) O hO (projection_tangent_continuousOn r)
    (tangentMap IF IE S.inclusion '' K) (hK.image hST) hKO D hD
  refine ⟨A,hA,W,hW,?_⟩
  intro T hNear
  have hT (p : N) : T.inclusion p ∈ r.target :=
    (hAC (S.inclusion p) (mem_range_self p) (T.inclusion p) (hNear.1 p)).1
  refine ⟨hT,cotangentLift_smooth r T.inclusion T.closedEmbedding.1.1 hT,
    projected_map_smooth r T.inclusion T.closedEmbedding.1.1 hT,?_,?_⟩
  · intro p
    change (projection r (T.inclusion p), p) ∈ B
    have hp : projection r (S.inclusion p) = p := congrFun (projection_original r S.inclusion hz hFix) p
    simpa only [hp] using (hAC (S.inclusion p) (mem_range_self p) (T.inclusion p) (hNear.1 p)).2
  · intro q hq
    have ht := (hWC (tangentMap IF IE S.inclusion q) (mem_image_of_mem _ hq)
      (tangentMap IF IE T.inclusion q) (hNear.2 q hq)).2
    rw [original_projected_tangent r S.inclusion hS hz hFix q] at ht
    change (tangentMap IF IF (projection r ∘ T.inclusion) q, tangentMap IF IF id q) ∈ D
    rw [projected_tangent r T.inclusion T.closedEmbedding.1.1 hT q, tangentMap_id]
    exact ht

/-- A genuine symplectic Weinstein chart is constructed from the ORIGINAL
compact Lagrangian, not given as a witness. Every sufficiently C1-nearby
original Lagrangian has a genuine native smooth cotangent lift, zero
canonical pullback, and native projection arbitrarily C1-close to id.
The still-unproved next step is actual projection DIFFEOMORPHISM; neither
it nor the full intersection theorem is claimed here. -/
theorem actual_weinstein_c1_projection [T2Space M] [SigmaCompactSpace M] [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S)
    (u : UniformSpace M) (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace M))
    (ut : UniformSpace TM) (hut : ut.toTopologicalSpace = (inferInstance : TopologicalSpace TM))
    (v : UniformSpace N) (hv : v.toTopologicalSpace = (inferInstance : TopologicalSpace N))
    (vt : UniformSpace TN) (hvt : vt.toTopologicalSpace = (inferInstance : TopologicalSpace TN))
    (K : Set TN) (hK : IsCompact K)
    (B : Set (N × N)) (hB : B ∈ v.uniformity)
    (D : Set (TN × TN)) (hD : D ∈ vt.uniformity) :
    ∃ r : PartialDiffeomorph IC IE C M ∞,
      (∀ p : N, zero p ∈ r.source ∧ S.inclusion p ∈ r.target ∧ r (zero p) = S.inclusion p) ∧
      (∀ q ∈ r.source, Form.pullback (E := CotangentModel F) r w.form q =
        canonicalCotangentForm (E := F) (M := N) q) ∧
      ∃ A ∈ u.uniformity, ∃ W ∈ ut.uniformity,
        ∀ T : ClosedSubmanifold F N E M, IsLagrangianSubmanifold w T →
          C1Near A K W T.inclusion S.inclusion →
          (∀ p, T.inclusion p ∈ r.target) ∧
          (∀ p, Ch09PartialCotangentProjection.cotangentLift r T.inclusion p ∈ r.source) ∧
          ContMDiff IF IC ∞ (Ch09PartialCotangentProjection.cotangentLift r T.inclusion) ∧
          Form.pullback (E := F) (Ch09PartialCotangentProjection.cotangentLift r T.inclusion)
            (canonicalCotangentForm (E := F) (M := N)) = 0 ∧
          ContMDiff IF IF ∞ (projection r ∘ T.inclusion) ∧
          C1Near (E := F) (F := F) B K D (projection r ∘ T.inclusion) id := by
  obtain ⟨r,hr,hPB⟩ := Ch09WeinsteinCotangentEndpoint.exists_weinstein_cotangent_partial S w hLag
  have hz := fun p => (hr p).1
  have hFix := fun p => (hr p).2.2
  obtain ⟨A,hA,W,hW,hControl⟩ := c1_projection_control S r hz hFix u hu ut hut v hv vt hvt K hK B hB D hD
  refine ⟨r,hr,hPB,A,hA,W,hW,?_⟩
  intro T hTL hNear
  obtain ⟨hT,hL,hP,hC1⟩ := hControl T hNear
  refine ⟨hT,cotangentLift_mem r T.inclusion hT,hL,?_,hP,hC1⟩
  rw [cotangentLift_pullback r w.form hPB T.inclusion T.closedEmbedding.1.1 hT]
  exact hTL.1

#print axioms c1_projection_control
#print axioms actual_weinstein_c1_projection
end CannasHarness.Smooth.Ch09WeinsteinNativeC1Transfer
