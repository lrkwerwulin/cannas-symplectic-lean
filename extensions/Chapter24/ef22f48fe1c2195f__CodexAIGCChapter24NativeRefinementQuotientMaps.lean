import CannasHarness.CodexAIGCChapter24NativeRefinementEmbedding
import CannasHarness.CodexAIGCChapter24NativeOverlapQuotient

/-! The two refinement arrows are genuine maps on the original disk
orbit quotients. The embeddings commute with the maps into the
literal moment-level quotient, rather than replacing that topology. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Topology
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
  {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p₀ p₁ : M}
  {P₀ : E →L[ℝ] (orbitLinear ψ p₀).range} {P₁ : E →L[ℝ] (orbitLinear ψ p₁).range}
  {K₀ K₁ : Type*} [NormedAddCommGroup K₀] [NormedSpace ℝ K₀]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
  {S₀ : NativeSmoothOverlapDisk ψ μ p₀ P₀ K₀} {S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁}

/-- The literal map from the refined disk into the target disk. -/
abbrev NativeDiskRefinementEmbedding.modelMap
    (e : NativeDiskRefinementEmbedding S₀ S₁) (u : S₀.disk) : S₁.disk :=
  ⟨e.map u.val,e.target_in (e.map.map_source (e.source_eq.symm ▸ u.property))⟩

theorem NativeDiskRefinementEmbedding.modelMap_equivariant
    (e : NativeDiskRefinementEmbedding S₀ S₁) (h : ψ.stabilizer p₀) (u : S₀.disk) :
    letI := S₀.modelAction
    letI := S₁.modelAction
    e.modelMap (h • u) = e.includeGroup h • e.modelMap u := by
  exact Subtype.ext (e.equivariant h u.val u.property)

/-- Send the actual refined model orbit to the actual target model
orbit using the proven equivariant open embedding. -/
def NativeDiskRefinementEmbedding.quotientMap
    (e : NativeDiskRefinementEmbedding S₀ S₁) :
    letI := S₀.modelAction
    letI := S₁.modelAction
    Quotient (MulAction.orbitRel (ψ.stabilizer p₀) S₀.disk) →
      Quotient (MulAction.orbitRel (ψ.stabilizer p₁) S₁.disk) := by
  letI := S₀.modelAction
  letI := S₁.modelAction
  apply Quotient.map e.modelMap
  intro u v huv
  obtain ⟨h,he⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp huv)
  apply MulAction.orbitRel_apply.mpr
  apply MulAction.mem_orbit_iff.mpr
  exact ⟨e.includeGroup h,(e.modelMap_equivariant h v).symm.trans (congrArg e.modelMap he)⟩

theorem NativeDiskRefinementEmbedding.quotientMap_mk
    (e : NativeDiskRefinementEmbedding S₀ S₁) (u : S₀.disk) :
    letI := S₀.modelAction
    letI := S₁.modelAction
    e.quotientMap (Quotient.mk (MulAction.orbitRel (ψ.stabilizer p₀) S₀.disk) u) =
      Quotient.mk (MulAction.orbitRel (ψ.stabilizer p₁) S₁.disk) (e.modelMap u) := rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  {η : SymplecticForm E M}

local notation "F" => (D →L[ℝ] ℝ)

/-- Transport by the refinement leaves the original orbit class
unchanged, for the original exact value of the moment map. -/
theorem NativeDiskRefinementEmbedding.modelMap_same_class
    (e : NativeDiskRefinementEmbedding S₀ S₁) (hμ : IsMomentMap ψ η μ)
    (ξ : F) (h₀ : μ p₀ = ξ) (h₁ : μ p₁ = ξ) (u : S₀.disk) :
    let X := NativeMomentLevel μ ξ
    letI := commMomentLevelAction ψ η μ hμ ξ
    let π := Quotient.mk (MulAction.orbitRel G X)
    π (S₀.toLevel h₀ u) = π (S₁.toLevel h₁ (e.modelMap u)) := by
  dsimp only
  letI := commMomentLevelAction ψ η μ hμ ξ
  obtain ⟨g,hg⟩ := e.orbit_preserving u.val u.property
  symm
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  apply MulAction.mem_orbit_iff.mpr
  exact ⟨g,Subtype.ext hg⟩

/-- Given either actual projection-commuting chart on the two disk
quotients, the induced refinement map commutes exactly over the
original quotient. In particular its stabilized quotient map is an
open embedding as well, not just a set map. -/
theorem NativeDiskRefinementEmbedding.quotientMap_openEmbedding_and_commutes
    (e : NativeDiskRefinementEmbedding S₀ S₁) (hμ : IsMomentMap ψ η μ)
    (ξ : F) (h₀ : μ p₀ = ξ) (h₁ : μ p₁ = ξ) :
    let X := NativeMomentLevel μ ξ
    letI := commMomentLevelAction ψ η μ hμ ξ
    let Y := Quotient (MulAction.orbitRel G X)
    let π := Quotient.mk (MulAction.orbitRel G X)
    letI := S₀.modelAction
    letI := S₁.modelAction
    let Q₀ := Quotient (MulAction.orbitRel (ψ.stabilizer p₀) S₀.disk)
    let Q₁ := Quotient (MulAction.orbitRel (ψ.stabilizer p₁) S₁.disk)
    let π₀ := Quotient.mk (MulAction.orbitRel (ψ.stabilizer p₀) S₀.disk)
    let π₁ := Quotient.mk (MulAction.orbitRel (ψ.stabilizer p₁) S₁.disk)
    ∀ (U₀ U₁ : Set Y), IsOpen U₀ → IsOpen U₁ →
      ∀ (c₀ : Q₀ ≃ₜ U₀) (c₁ : Q₁ ≃ₜ U₁),
        (∀ u : S₀.disk, (c₀ (π₀ u)).val = π (S₀.toLevel h₀ u)) →
        (∀ v : S₁.disk, (c₁ (π₁ v)).val = π (S₁.toLevel h₁ v)) →
        U₀ ⊆ U₁ ∧ IsOpenEmbedding e.quotientMap ∧
          ∀ q : Q₀, (c₁ (e.quotientMap q)).val = (c₀ q).val := by
  dsimp only
  intro U₀ U₁ hU₀ hU₁ c₀ c₁ hc₀ hc₁
  letI := S₀.modelAction
  letI := S₁.modelAction
  let Q₀ := Quotient (MulAction.orbitRel (ψ.stabilizer p₀) S₀.disk)
  have hq (q : Q₀) : (c₁ (e.quotientMap q)).val = (c₀ q).val := by
    induction q using Quotient.inductionOn with
    | _ u =>
      rw [e.quotientMap_mk,hc₁,hc₀]
      exact (e.modelMap_same_class hμ ξ h₀ h₁ u).symm
  let f₀ := Subtype.val ∘ c₀
  let f₁ := Subtype.val ∘ c₁
  have hEq : f₁ ∘ e.quotientMap = f₀ := funext hq
  have hf₀ : IsOpenEmbedding f₀ := hU₀.isOpenEmbedding_subtypeVal.comp c₀.isOpenEmbedding
  have hf₁ : IsOpenEmbedding f₁ := hU₁.isOpenEmbedding_subtypeVal.comp c₁.isOpenEmbedding
  refine ⟨?_,IsOpenEmbedding.of_comp e.quotientMap hf₁ (hEq.symm ▸ hf₀),hq⟩
  intro y hy
  obtain ⟨q,hE⟩ := c₀.surjective ⟨y,hy⟩
  have h₀q : (c₀ q).val = y := congrArg Subtype.val hE
  rw [← h₀q,← hq q]
  exact (c₁ (e.quotientMap q)).property

end CannasHarness.Smooth.Ch24FiniteSlice
