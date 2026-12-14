import CannasHarness.Chapter04ActualNativeCotangentProductDiffeomorph

/-! Independent same-carrier and inverse checks: one actual native
bundle over the product, the actual two factor total spaces, and
the two literal restrictions of the supplied covector. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle
open scoped ContDiff Manifold Topology

namespace Audit.Ch04ActualCotangentProduct
open CannasHarness.Smooth.Ch04ActualCotangentProduct
open scoped CannasHarness.Smooth.Ch04ActualCotangentProduct
open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]

local notation "TX" => NativeCot (E := E) (M := X)
local notation "TY" => NativeCot (E := F) (M := Y)
local notation "TXY" => NativeCot (E := E×F) (M := X×Y)
local notation "IX" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,CDual E)
local notation "IY" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,CDual F)
local notation "IXY" => ModelWithCorners.prod 𝓘(ℝ,E×F) 𝓘(ℝ,CDual (E×F))
local notation "ID" => ModelWithCorners.prod IX IY

theorem raw_same_cotangent_diffeomorphism_and_restrictions :
    ∃ G : TXY ≃ₘ⟮IXY,ID⟯ (TX × TY),
      (∀ z : TXY, ((G z).1.proj,(G z).2.proj) = z.proj) ∧
      (∀ (z : TXY) (u : E), (G z).1.snd u = z.snd (u,(0:F))) ∧
      (∀ (z : TXY) (v : F), (G z).2.snd v = z.snd ((0:E),v)) ∧
      (∀ (p : TX) (q : TY) (u : E) (v : F),
        (G.symm (p,q)).snd (u,v) = p.snd u + q.snd v) := by
  refine ⟨nativeCotangentProductDiffeomorph,fun z => nativeCotangentProductDiffeomorph_base z,?_,?_,?_⟩
  · intro z u
    exact dualSplit_left (E := E) (F := F) z.snd u
  · intro z v
    exact dualSplit_right (E := E) (F := F) z.snd v
  · intro p q u v
    exact dualJoin_eval (E := E) (F := F) (p.snd,q.snd) (u,v)

theorem raw_same_product_chart (a : X) (b : Y) (z : TXY)
    (hX : z.proj.1 ∈ (chartAt E a).source) (hY : z.proj.2 ∈ (chartAt F b).source) :
    let G : TXY ≃ₘ⟮IXY,ID⟯ (TX × TY) := nativeCotangentProductDiffeomorph
    (cotExtChart (E := E) a (G z).1,cotExtChart (E := F) b (G z).2) =
      splitPhaseCLM (cotExtChart (E := E×F) (a,b) z) := cotProductSplit_in_chart a b z ⟨hX,hY⟩

#print axioms raw_same_cotangent_diffeomorphism_and_restrictions
#print axioms raw_same_product_chart
end Audit.Ch04ActualCotangentProduct
