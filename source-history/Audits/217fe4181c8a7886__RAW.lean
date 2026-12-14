import CannasHarness.Chapter04ActualNativeTwistedGraphSmoothRestrictions

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace CannasAudit.Ch04OriginalActualGraphReverse
open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch04ActualCotangentProduct

universe u
variable {E F D X Y N : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℝ,D) ∞ N]

local notation "TX" => NativeCot (E := E) (M := X)
local notation "TY" => NativeCot (E := F) (M := Y)
local notation "IX" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,CDual E)
local notation "IY" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,CDual F)
local notation "I" => ModelWithCorners.prod IX IY
local notation "ID" => 𝓘(ℝ,D)
local notation "P" => (TX × TY)

theorem raw_actual_both_restricted_smooth_inverses_are_literal_graph_insertions
    (i : N → P) (hi : IsEmbedding i) (hs : ContMDiff ID I ∞ i)
    (hj : ∀ x, Injective (mfderiv ID I i x)) (φ : Diffeomorph IX IY TX TY ∞)
    (hGraph : Set.range (fun x : TX => (x,φ x)) =
      (nativeCotangentProductTwist : Diffeomorph I I P P ∞) '' Set.range i) :
    letI : ChartedSpace D (NativeTwistedImage i) := nativeTwistedImageChart (D := D) hi
    ∃ p₁ : Diffeomorph ID IX (NativeTwistedImage i) TX ∞,
      ∃ p₂ : Diffeomorph ID IY (NativeTwistedImage i) TY ∞,
        (∀ z, p₁ z = z.val.1) ∧ (∀ z, p₂ z = z.val.2) ∧
          (∀ p, (p₁.symm p).val = (p,φ p)) ∧
          (∀ q, (p₂.symm q).val = (φ.symm q,q)) := by
  letI : ChartedSpace D (NativeTwistedImage i) := nativeTwistedImageChart (D := D) hi
  obtain ⟨p₁,p₂,h₁,h₂,hφ⟩ := nativeTwistedImage_actual_graph_smooth_projections i hi hs hj φ hGraph
  refine ⟨p₁,p₂,h₁,h₂,?_,?_⟩
  · intro x
    exact Prod.ext ((h₁ (p₁.symm x)).symm.trans (p₁.apply_symm_apply x))
      ((h₂ (p₁.symm x)).symm.trans (hφ x))
  · intro y
    let z := p₂.symm y
    have he : φ (p₁ z) = y := (hφ (p₁ z)).symm.trans
      ((congrArg (fun w : NativeTwistedImage i => p₂ w) (p₁.symm_apply_apply z)).trans
        (p₂.apply_symm_apply y))
    have hz : p₁ z = φ.symm y := φ.injective (he.trans (φ.apply_symm_apply y).symm)
    exact Prod.ext ((h₁ z).symm.trans hz) ((h₂ z).symm.trans (p₂.apply_symm_apply y))

#print axioms raw_actual_both_restricted_smooth_inverses_are_literal_graph_insertions
end CannasAudit.Ch04OriginalActualGraphReverse
