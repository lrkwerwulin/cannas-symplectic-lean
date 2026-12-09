import CannasHarness.CodexAIGCUnnumbered25GaugeAction
import CannasHarness.CodexAIGCUnnumbered24BundleSections
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

import Mathlib.Geometry.Manifold.Instances.Sphere
/-! Cannas da Silva §25.5 PDF168:b001–b002. The actual circle gauge
group is the smooth mapping group, proved for abelian structure groups. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Topology
open Set

namespace CannasHarness.Smooth.Ch25GaugeAction

variable {D G E P F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ,E) ∞ P]
  [TopologicalSpace B] [ChartedSpace F B]
  {ψ : SmoothAction D G E P} {π : P → B}

local notation "Maps" => C^∞⟮𝓘(ℝ,F), B; 𝓘(ℝ,D), G⟯

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ P] in
private theorem gaugeProjection_action (h : IsPrincipalBundle (F := F) ψ π)
    (g : G) (p : P) : π (ψ.action g p) = π p := by
  have hp : ψ.action g p ∈ ψ.orbit p := ⟨g,rfl⟩
  rwa [← h.fibers p] at hp

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ P] in
private theorem gaugeActor_injective (h : IsPrincipalBundle (F := F) ψ π)
    (p : P) : Function.Injective (fun g ↦ ψ.action g p) := by
  intro g k hg
  change ψ.action g p = ψ.action k p at hg
  have hfix : ψ.action (k⁻¹ * g) p = p := by
    rw [ψ.mul, hg, ← ψ.mul, inv_mul_cancel, ψ.one]
  have hmem : k⁻¹ * g ∈ ψ.stabilizer p := hfix
  rw [h.free p, Subgroup.mem_bot] at hmem
  simpa [mul_assoc] using congrArg (fun x : G ↦ k * x) hmem

/-- The literal gauge diffeomorphism specified in PDF168:b002. -/
def gaugeFromSmoothMap (h : IsPrincipalBundle (F := F) ψ π) (a : Maps) :
    GaugeTransformations ψ π := by
  let f (r : Maps) (x : P) := ψ.action (r (π x)) x
  have hs (r : Maps) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (f r) :=
    ψ.smooth.comp ((r.contMDiff.comp h.projection_smooth).prodMk contMDiff_id)
  have hi : Function.LeftInverse (f a⁻¹) (f a) := by
    intro p
    change ψ.action ((a (π (ψ.action (a (π p)) p)))⁻¹) (ψ.action (a (π p)) p) = p
    rw [gaugeProjection_action h, ← ψ.mul, inv_mul_cancel, ψ.one]
  have hj : Function.RightInverse (f a⁻¹) (f a) := by
    intro p
    change ψ.action (a (π (ψ.action ((a (π p))⁻¹) p))) (ψ.action ((a (π p))⁻¹) p) = p
    rw [gaugeProjection_action h, ← ψ.mul, mul_inv_cancel, ψ.one]
  refine ⟨⟨⟨f a, f a⁻¹, hi, hj⟩, hs a, hs a⁻¹⟩, ?_, ?_⟩
  · intro g p
    change ψ.action (a (π (ψ.action g p))) (ψ.action g p) =
      ψ.action g (ψ.action (a (π p)) p)
    rw [gaugeProjection_action h, ← ψ.mul, ← ψ.mul, mul_comm (a (π p)) g]
  · intro p
    exact gaugeProjection_action h _ _

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ P] in
@[simp] theorem gaugeFromSmoothMap_apply (h : IsPrincipalBundle (F := F) ψ π)
    (a : Maps) (p : P) : (gaugeFromSmoothMap h a).1 p = ψ.action (a (π p)) p := rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ P] in
private theorem gaugeActor_exists (h : IsPrincipalBundle (F := F) ψ π)
    (f : GaugeTransformations ψ π) (p : P) : ∃ g : G, ψ.action g p = f.1 p := by
  have hp : f.1 p ∈ ψ.orbit p := by
    rw [← h.fibers p]
    exact f.2.2 p
  exact hp

private theorem gaugeProjection_surj (h : IsPrincipalBundle (F := F) ψ π) :
    Function.Surjective π := by
  intro y
  obtain ⟨U,s,_,hy,_,hs⟩ := h.exists_localSmoothSection y
  exact ⟨s y, hs y hy⟩

private def smoothGaugeActorAux (h : IsPrincipalBundle (F := F) ψ π)
    (f : GaugeTransformations ψ π) (y : B) : G :=
  (gaugeActor_exists h f (gaugeProjection_surj h y).choose).choose

/-- The pointwise actor does not depend on the lift, since the
given diffeomorphism commutes with the abelian group action. -/
private theorem smoothGaugeActorAux_spec (h : IsPrincipalBundle (F := F) ψ π)
    (f : GaugeTransformations ψ π) (p : P) :
    ψ.action (smoothGaugeActorAux h f (π p)) p = f.1 p := by
  let q := (gaugeProjection_surj h (π p)).choose
  let a := smoothGaugeActorAux h f (π p)
  have hq : π q = π p := (gaugeProjection_surj h (π p)).choose_spec
  have ha : ψ.action a q = f.1 q := (gaugeActor_exists h f q).choose_spec
  have hm : p ∈ ψ.orbit q := by
    rw [← h.fibers q]
    exact hq.symm
  obtain ⟨g,hg⟩ : ∃ g : G, ψ.action g q = p := hm
  change ψ.action a p = f.1 p
  calc
    _ = ψ.action a (ψ.action g q) := congrArg (ψ.action a) hg.symm
    _ = ψ.action g (ψ.action a q) := by rw [← ψ.mul, ← ψ.mul, mul_comm a g]
    _ = f.1 (ψ.action g q) := by rw [ha, f.2.1]
    _ = f.1 p := congrArg f.1 hg

private theorem smoothGaugeActorAux_smooth (h : IsPrincipalBundle (F := F) ψ π)
    (f : GaugeTransformations ψ π) :
    ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,D) ∞ (smoothGaugeActorAux h f) := by
  intro y
  obtain ⟨U,hU,hy,e,hsrc,htgt,he,hei,hpr,hAct⟩ := h.locally_trivial y
  let s : B → P := fun z ↦ e.symm (z,1)
  have ht (z : B) (hz : z ∈ U) : (z, (1 : G)) ∈ e.target := by
    rw [htgt]
    exact ⟨hz,trivial⟩
  have hs : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U :=
    hei.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn ht
  have hsSrc (z : B) (hz : z ∈ U) : s z ∈ e.source := e.map_target (ht z hz)
  have hsz (z : B) (hz : z ∈ U) : π (s z) = z := by
    exact (hpr (s z) (hsSrc z hz)).symm.trans (congrArg Prod.fst (e.right_inv (ht z hz)))
  have hfSrc (z : B) (hz : z ∈ U) : f.1 (s z) ∈ e.source := by
    rw [hsrc]
    change π (f.1 (s z)) ∈ U
    rw [f.2.2, hsz z hz]
    exact hz
  have hSm : ContMDiffOn 𝓘(ℝ,F) (𝓘(ℝ,F).prod 𝓘(ℝ,D)) ∞
      (e ∘ f.1 ∘ s) U := he.comp (f.1.contMDiff.comp_contMDiffOn hs) hfSrc
  have hSm₂ : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,D) ∞ (fun z : B ↦ (e (f.1 (s z))).2) U :=
    contMDiff_snd.comp_contMDiffOn hSm
  have heq (z : B) (hz : z ∈ U) : smoothGaugeActorAux h f z = (e (f.1 (s z))).2 := by
    have hA := smoothGaugeActorAux_spec h f (s z)
    rw [hsz z hz] at hA
    rw [← hA, hAct (s z) (hsSrc z hz)]
    have hOne : (e (s z)).2 = 1 := congrArg Prod.snd (e.right_inv (ht z hz))
    rw [hOne, mul_one]
  exact (hSm₂.congr heq).contMDiffAt (hU.mem_nhds hy)

/-- The available bundle data realize the gauge group as the actual smooth
mapping group, not merely an abstract set of fiberwise identifications. -/
def gaugeMappingGroupEquiv (h : IsPrincipalBundle (F := F) ψ π) :
    Maps ≃* GaugeTransformations ψ π where
  toFun := gaugeFromSmoothMap h
  invFun f := ⟨smoothGaugeActorAux h f, smoothGaugeActorAux_smooth h f⟩
  left_inv a := by
    ext y
    obtain ⟨p,rfl⟩ := gaugeProjection_surj h y
    apply gaugeActor_injective h p
    exact smoothGaugeActorAux_spec h (gaugeFromSmoothMap h a) p
  right_inv f := by
    apply Subtype.ext
    ext p
    exact smoothGaugeActorAux_spec h f p
  map_mul' a b := by
    apply Subtype.ext
    ext p
    change ψ.action (a (π p) * b (π p)) p =
      ψ.action (a (π (ψ.action (b (π p)) p))) (ψ.action (b (π p)) p)
    rw [gaugeProjection_action h, ψ.mul]

/-- The statement of §25.5 for the literal Mathlib circle Lie group. -/
def circleGaugeMappingGroupEquiv
    {ψ₀ : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle E P}
    (h : IsPrincipalBundle (F := F) ψ₀ π) :
    C^∞⟮𝓘(ℝ,F), B; 𝓡 1, Circle⟯ ≃* GaugeTransformations ψ₀ π :=
  gaugeMappingGroupEquiv h

/-- Source formula for the actual circle group isomorphism. -/
@[simp] theorem circleGaugeMappingGroupEquiv_apply
    {ψ₀ : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle E P}
    (h : IsPrincipalBundle (F := F) ψ₀ π)
    (a : C^∞⟮𝓘(ℝ,F), B; 𝓡 1, Circle⟯) (p : P) :
    ((circleGaugeMappingGroupEquiv h) a).1 p = ψ₀.action (a (π p)) p := rfl

#print axioms gaugeFromSmoothMap
#print axioms gaugeFromSmoothMap_apply
#print axioms gaugeMappingGroupEquiv
#print axioms circleGaugeMappingGroupEquiv
#print axioms circleGaugeMappingGroupEquiv_apply

end CannasHarness.Smooth.Ch25GaugeAction
