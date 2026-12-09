import CannasHarness.Ch22NativeCoadjointAction
import CannasHarness.Ch22KKSOrbitLocalSections

/-! Cannas Homework 17, printed 139/PDF147:b002–003. Instantiate the
native compact orbit construction on the actual smooth coadjoint action
of the original real Lie group, not an abstract assumed smooth atlas.
Smooth sections, smooth embedding and actual tangent rank are delivered
on the very same native subset. Restricted to compact groups. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch22CompactCoadjointGeometry
open Ch22NativeCoadjointAction Ch22KKSOrbitLocalSections
  Ch23CompactOrbitLocalPatch Ch23CompactOrbitAtlas Ch23CompactOrbitHomogeneous
  Ch23CompactOrbitQuotientRank Ch23CompactOrbitCoset

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- The actual compact coadjoint orbit, embedded in the literal
continuous dual. The evaluation G→orbit is a native smooth submersion
with local right sections through all its original lifts. -/
theorem compact_coadjoint_orbit_geometry (ξ : D →L[ℝ] ℝ) :
    letI : MulAction G (D →L[ℝ] ℝ) := coadjointAction
    let R := WrittenOrbitRange (D := D) (E := D →L[ℝ] ℝ) (G := G) ξ
    ∃ A : ChartedSpace R (MulAction.orbit G ξ),
    letI : ChartedSpace R (MulAction.orbit G ξ) := A
    IsManifold 𝓘(ℝ,R) ∞ (MulAction.orbit G ξ) ∧
    IsCompact (MulAction.orbit G ξ) ∧ IsClosed (MulAction.orbit G ξ) ∧
    IsEmbedding (Subtype.val : MulAction.orbit G ξ → (D →L[ℝ] ℝ)) ∧
    ContMDiff 𝓘(ℝ,R) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ (Subtype.val : MulAction.orbit G ξ → (D →L[ℝ] ℝ)) ∧
    (∀ x : MulAction.orbit G ξ, Injective
      (mfderiv 𝓘(ℝ,R) 𝓘(ℝ,D →L[ℝ] ℝ) (Subtype.val : MulAction.orbit G ξ → (D →L[ℝ] ℝ)) x)) ∧
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ (orbitEval (G := G) ξ) ∧
    (∀ g : G, Surjective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) (orbitEval (G := G) ξ) g)) ∧
    (∀ g : G, ∃ W : Set (MulAction.orbit G ξ), IsOpen W ∧ orbitEval (G := G) ξ g ∈ W ∧
      ∃ s : MulAction.orbit G ξ → G, s (orbitEval (G := G) ξ g) = g ∧
        ContMDiffOn 𝓘(ℝ,R) 𝓘(ℝ,D) ∞ s W ∧ EqOn (orbitEval (G := G) ξ ∘ s) id W) := by
  letI : MulAction G (D →L[ℝ] ℝ) := coadjointAction
  let R := WrittenOrbitRange (D := D) (E := D →L[ℝ] ℝ) (G := G) ξ
  have hAct : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,D →L[ℝ] ℝ)) 𝓘(ℝ,D →L[ℝ] ℝ) ∞
      (fun q : G × (D →L[ℝ] ℝ) => q.1 • q.2) := coadjoint_contMDiff
  let P := Classical.choice (exists_native_orbit_graph hAct ξ)
  let v := chartFamily hAct ξ P
  let A := orbit_atlas v
  letI : ChartedSpace R (MulAction.orbit G ξ) := A
  letI : ContinuousSMul G (D →L[ℝ] ℝ) := ⟨hAct.continuous⟩
  exact ⟨A,orbit_atlas_manifold v,orbit_compact (G := G) ξ,orbit_closed (G := G) ξ,
    IsEmbedding.subtypeVal,orbit_inclusion_smooth v,orbit_inclusion_derivative_injective v,
    orbitEval_smooth hAct v,orbitEval_derivative_surjective hAct ξ v,
    actual_orbit_evaluation_has_local_section hAct ξ v⟩

end CannasHarness.Smooth.Ch22CompactCoadjointGeometry
