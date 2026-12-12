import CannasHarness.Chapter09WeinsteinNativeC1Transfer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.WeinsteinC1RawAudit
open Ch09CanonicalZeroSection Ch09PartialCotangentProjection Ch09CompactEntourageControl Ch09WeinsteinNativeC1Transfer
theorem raw_compact_range_entourage_compatible {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (u : UniformSpace X) (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace X))
    (i : Y → X) (hi : Continuous i) (O : Set X) (hO : IsOpen O)
    (hImage : range i ⊆ O) :
    ∃ A ∈ u.uniformity, ∀ f : Y → X, (∀ p, (f p, i p) ∈ A) → ∀ p, f p ∈ O :=
  compact_range_entourage_compatible u hu i hi O hO hImage

theorem raw_compact_map_entourage_compatible {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z]
    (u : UniformSpace X) (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace X))
    (v : UniformSpace Z) (hv : v.toTopologicalSpace = (inferInstance : TopologicalSpace Z))
    (f : X → Z) (O : Set X) (hO : IsOpen O) (hf : ContinuousOn f O)
    (K : Set X) (hK : IsCompact K) (hKO : K ⊆ O)
    (B : Set (Z × Z)) (hB : B ∈ v.uniformity) :
    ∃ A ∈ u.uniformity, ∀ x ∈ K, ∀ y, (y, x) ∈ A → y ∈ O ∧ (f y, f x) ∈ B :=
  compact_map_entourage_compatible u hu v hv f O hO hf K hK hKO B hB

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

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompactSpace N] in
theorem raw_real_open_tangent (r : PartialDiffeomorph IC IE C M ∞) :
    ContinuousOn (tangentMap IE IF (projection r)) {v : TM | v.proj ∈ r.target} :=
  projection_tangent_continuousOn r

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace N] in
theorem raw_true_projected_tangent (r : PartialDiffeomorph IC IE C M ∞)
    (i : N → M) (hi : ContMDiff IF IE ∞ i) (hImage : ∀ p, i p ∈ r.target)
    (v : TN) : tangentMap IF IF (projection r ∘ i) v =
      tangentMap IE IF (projection r) (tangentMap IF IE i v) := projected_tangent r i hi hImage v

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace N] in
theorem raw_actual_original_identity (r : PartialDiffeomorph IC IE C M ∞)
    (i : N → M) (hi : ContMDiff IF IE ∞ i)
    (hz : ∀ p, zero p ∈ r.source) (hFix : ∀ p, r (zero p) = i p)
    (v : TN) : tangentMap IE IF (projection r) (tangentMap IF IE i v) = v :=
  original_projected_tangent r i hi hz hFix v

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace N] in
theorem raw_no_inverse_form_assumed (r : PartialDiffeomorph IC IE C M ∞)
    (w : Form E M 2)
    (hPB : ∀ q ∈ r.source, Form.pullback (E := CotangentModel F) r w q =
      canonicalCotangentForm (E := F) (M := N) q)
    (i : N → M) (hi : ContMDiff IF IE ∞ i) (hImage : ∀ p, i p ∈ r.target) :
    Form.pullback (E := F) (Ch09PartialCotangentProjection.cotangentLift r i)
      canonicalCotangentForm = Form.pullback (E := F) i w := cotangentLift_pullback r w hPB i hi hImage

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem raw_c1_projection_control (S : ClosedSubmanifold F N E M)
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
        C1Near (E := F) (F := F) B K D (projection r ∘ T.inclusion) id :=
  c1_projection_control S r hz hFix u hu ut hut v hv vt hvt K hK B hB D hD

theorem raw_actual_weinstein_c1_projection [T2Space M] [SigmaCompactSpace M] [Nonempty N]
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
          C1Near (E := F) (F := F) B K D (projection r ∘ T.inclusion) id :=
  actual_weinstein_c1_projection S w hLag u hu ut hut v hv vt hvt K hK B hB D hD

#print axioms raw_compact_range_entourage_compatible
#print axioms raw_compact_map_entourage_compatible
#print axioms raw_real_open_tangent
#print axioms raw_true_projected_tangent
#print axioms raw_actual_original_identity
#print axioms raw_no_inverse_form_assumed
#print axioms raw_c1_projection_control
#print axioms raw_actual_weinstein_c1_projection
end CannasHarness.Smooth.WeinsteinC1RawAudit
