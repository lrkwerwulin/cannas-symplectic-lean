import CannasHarness.CodexAIGCUnnumbered24SecondMomentSmooth
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! Local sections of the exact textbook principal-bundle witness and
smoothness of the exact descended second moment. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped ContDiff Manifold
open Set Function

namespace CannasHarness.Smooth

section LocalSections
variable {D G E P F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ,E) ∞ P]
  [TopologicalSpace B] [ChartedSpace F B]
  {ψ : SmoothAction D G E P} {p : P → B}

/-- In the actual principal bundle, choose the identity of G in a smooth
local trivialization to produce a local smooth right inverse. -/
theorem IsPrincipalBundle.exists_localSmoothSection (h : IsPrincipalBundle (F := F) ψ p) (b : B) :
    ∃ (U : Set B) (s : B → P),
      IsOpen U ∧ b ∈ U ∧ ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U ∧
        (∀ y ∈ U, p (s y) = y) := by
  obtain ⟨U,hU,hb,e,hsrc,htgt,-,hinv,hproj,-⟩ := h.locally_trivial b
  let s : B → P := fun y => e.symm (y, 1)
  have hinto : ∀ y ∈ U, (y, (1 : G)) ∈ e.target := by
    intro y hy
    rw [htgt]
    exact ⟨hy,trivial⟩
  have hmap : MapsTo (fun y : B => (y,(1 : G))) U e.target := hinto
  have hsm : ContMDiff 𝓘(ℝ,F) (𝓘(ℝ,F).prod 𝓘(ℝ,D)) ∞
      (fun y : B => (y,(1 : G))) := contMDiff_id.prodMk contMDiff_const
  refine ⟨U,s,hU,hb,hinv.comp hsm.contMDiffOn hmap,?_⟩
  intro y hy
  have he := hinto y hy
  exact (hproj (s y) (e.map_target he)).symm.trans (congrArg Prod.fst (e.right_inv he))

end LocalSections

section Actual
variable {D₁ G₁ D₂ G₂ E M : Type*}
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace D₁ G₁] [LieGroup 𝓘(ℝ, D₁) ∞ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace D₂ G₂] [LieGroup 𝓘(ℝ, D₂) ∞ G₂]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ψ₁ : SmoothAction D₁ G₁ E M} {ψ₂ : SmoothAction D₂ G₂ E M}
  {w : SymplecticForm E M} {μ₁ : M → D₁ →L[ℝ] ℝ} {μ₂ : M → D₂ →L[ℝ] ℝ}
  (h₁ : IsMomentMap ψ₁ w μ₁)

local notation "Z" => ProductReductionFirstLevel μ₁
local notation "Q" => ProductReductionFirstQuotient h₁
local notation "π" => productReductionFirstProjection h₁

variable {F₀ F₁ : Type*}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]

/-- The exact descended second moment is smooth when the first-stage
geometry supplies the actual principal bundle and the smooth inclusion. -/
theorem productReductionSecondMoment_smooth_of_principalBundle
    (cZ : ChartedSpace F₀ Z) (cQ : ChartedSpace F₁ Q)
    (h₂ : IsMomentMap ψ₂ w μ₂)
    (hInv₂ : ∀ (a : G₁) (x : M), μ₂ (ψ₁.action a x) = μ₂ x) :
    letI : ChartedSpace F₀ Z := cZ
    letI : ChartedSpace F₁ Q := cQ
    IsManifold 𝓘(ℝ,F₀) ∞ Z →
    (∃ ψZ : SmoothAction D₁ G₁ F₀ Z, IsPrincipalBundle (F := F₁) ψZ π) →
    ContMDiff 𝓘(ℝ,F₀) 𝓘(ℝ,E) ∞ (Subtype.val : Z → M) →
    ContMDiff 𝓘(ℝ,F₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ∞ (productReductionSecondMoment h₁ hInv₂) := by
  letI : ChartedSpace F₀ Z := cZ
  letI : ChartedSpace F₁ Q := cQ
  intro hZ hpb hι
  letI := hZ
  obtain ⟨ψZ,hpb⟩ := hpb
  exact productReductionSecondMoment_smooth_of_localSections h₁ cZ cQ h₂ hInv₂ hι
    hpb.exists_localSmoothSection

end Actual
end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.IsPrincipalBundle.exists_localSmoothSection
#print axioms CannasHarness.Smooth.productReductionSecondMoment_smooth_of_principalBundle
