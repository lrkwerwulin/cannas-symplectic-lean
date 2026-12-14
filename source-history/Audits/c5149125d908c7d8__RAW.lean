import CannasHarness.Chapter04ActualNativeTwistedGraphConstruction

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold

namespace CannasAudit.Ch04ActualNativeTwistedGraph
open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch04ActualCotangentProduct
open CannasHarness.Smooth.Ch04NativeProjectedGraph

universe u

variable {E F D X Y N : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  [TopologicalSpace N] [ChartedSpace D N]
local notation "TX" => NativeCot (E := E) (M := X)
local notation "TY" => NativeCot (E := F) (M := Y)
local notation "IX" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,CDual E)
local notation "IY" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,CDual F)
local notation "I" => ModelWithCorners.prod IX IY
local notation "ID" => 𝓘(ℝ,D)
local notation "P" => (TX × TY)

theorem raw_original_graph_is_literal_twisted_image (i : N → P)
    (hi : IsEmbedding i) (hs : ContMDiff ID I ∞ i)
    (hY : nativeMarkedLagrangian (D := D) cotOriginalProductSum i) :
    letI : ChartedSpace D (NativeTwistedImage i) := nativeTwistedImageChart (D := D) hi
    ∀ (p₁ : Diffeomorph ID IX (NativeTwistedImage i) TX ∞)
      (p₂ : Diffeomorph ID IY (NativeTwistedImage i) TY ∞),
      (∀ z, p₁ z = z.val.1) → (∀ z, p₂ z = z.val.2) →
      ∀ (x : TX) (y : TY),
        (x,y) ∈ Set.image (nativeCotangentProductTwist (E := E) (F := F) (X := X) (Y := Y))
          (Set.range i) ↔ p₂ (p₁.symm x) = y := by
  letI : ChartedSpace D (NativeTwistedImage i) := nativeTwistedImageChart (D := D) hi
  intro p₁ p₂ h₁ h₂ x y
  have h := (nativeTwistedImage_original_projected_graph_recipe i hi hs hY p₁ p₂ h₁ h₂).1
  rw [← h]
  constructor
  · rintro ⟨z,hz⟩
    have he : z = x := congrArg Prod.fst hz
    exact he ▸ congrArg Prod.snd hz
  · intro he
    exact ⟨x,Prod.ext rfl he⟩

theorem raw_original_φ_canonical_two_form_from_real_chart_jets (i : N → P)
    (hi : IsEmbedding i) (hs : ContMDiff ID I ∞ i)
    (hY : nativeMarkedLagrangian (D := D) cotOriginalProductSum i) :
    letI : ChartedSpace D (NativeTwistedImage i) := nativeTwistedImageChart (D := D) hi
    ∀ (p₁ : Diffeomorph ID IX (NativeTwistedImage i) TX ∞)
      (p₂ : Diffeomorph ID IY (NativeTwistedImage i) TY ∞),
      (∀ z, p₁ z = z.val.1) → (∀ z, p₂ z = z.val.2) →
      let φ : Diffeomorph IX IY TX TY ∞ := p₁.symm.trans p₂
      ∀ (p : TX) (a : X) (b : Y),
      p.proj ∈ (chartAt E a).source → (φ p).proj ∈ (chartAt F b).source →
      ∀ u v : TangentSpace IX p,
        canonicalPhase
          (mfderiv IY 𝓘(ℝ,CPhase F) (cotExtChart b) (φ p) (mfderiv IX IY φ p u))
          (mfderiv IY 𝓘(ℝ,CPhase F) (cotExtChart b) (φ p) (mfderiv IX IY φ p v)) =
        canonicalPhase
          (mfderiv IX 𝓘(ℝ,CPhase E) (cotExtChart a) p u)
          (mfderiv IX 𝓘(ℝ,CPhase E) (cotExtChart a) p v) :=
  (fun p₁ p₂ h₁ h₂ => (nativeTwistedImage_original_projected_graph_recipe i hi hs hY p₁ p₂ h₁ h₂).2)

#print axioms raw_original_graph_is_literal_twisted_image
#print axioms raw_original_φ_canonical_two_form_from_real_chart_jets
end CannasAudit.Ch04ActualNativeTwistedGraph
