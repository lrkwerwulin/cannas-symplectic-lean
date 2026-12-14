import CannasHarness.Chapter23ActualStabilizerGraphFiber
import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Analysis.Normed.Module.Convex

/-! Freeness forces injectivity of the actual identity-tangent orbit
differential, through the already established native stabilizer chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFreeOrbit

open Ch23ActualOrbit Ch22HW17.ConstantRank

variable {D G E M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
  (ψ : SmoothAction D G E M) (p : M)
  (H : LocalRankGraph (orbitCoord ψ p) (orbitCoordDomain ψ p) (chartAt D (1 : G) 1))

local notation "a" => chartAt D (1 : G)
local notation "x₀" => a 1
local notation "K" => kernelAt (orbitCoord ψ p) x₀
local notation "r₀" => Prod.fst (H.targetLinear (orbitCoord ψ p x₀))
local notation "v₀" => Prod.fst (H.sourceLinear.symm x₀)

/-- Left inverse at every point of the ACTUAL vertical stabilizer box. -/
theorem actualStabilizerVertical_read (v : K) (hv : v ∈ H.U) :
    (H.chart (H.sourceLinear.symm (a (verticalStabilizerParam ψ p H v)))).1 = v := by
  have hp : (v,r₀) ∈ H.U ×ˢ H.V := ⟨hv,H.baseHorz⟩
  have ht : H.sourceLinear (H.chart.symm (v,r₀)) ∈ (a).target := (H.originalDomain hp).1
  change (H.chart (H.sourceLinear.symm
    (a ((a).symm (H.sourceLinear (H.chart.symm (v,r₀))))))).1 = v
  rw [(a).right_inv ht,H.sourceLinear.symm_apply_apply,H.chart.right_inv (H.targetContains hp)]

include H in
/-- In a real normed vector space an open chart domain cannot be a
singleton unless the WHOLE vertical model is trivial. -/
theorem actualStabilizerVertical_subsingleton
    (hf : ∀ g : G, ψ.action g p = p → g = 1) : Subsingleton K := by
  let read : G → K := fun g ↦ (H.chart (H.sourceLinear.symm (a g))).1
  have hv₀ : v₀ ∈ H.U := H.baseVert
  have hV (v : K) (hv : v ∈ H.U) : v = v₀ := by
    have h := hf _ (verticalStabilizerParam_fixes ψ p H v hv)
    have h₀ := verticalStabilizerParam_base ψ p H
    exact (actualStabilizerVertical_read ψ p H v hv).symm.trans
      ((congrArg read (h.trans h₀.symm)).trans (actualStabilizerVertical_read ψ p H v₀ hv₀))
  have hU : H.U = {v₀} := by
    ext v
    constructor
    · exact fun h ↦ Set.mem_singleton_iff.mpr (hV v h)
    · intro hv
      rw [Set.mem_singleton_iff.mp hv]
      exact hv₀
  have hc : IsClopen H.U := ⟨hU.symm ▸ isClosed_singleton, H.openU⟩
  have hp : H.U = univ := hc.eq_univ ⟨v₀,hv₀⟩
  have hall (v : K) : v ∈ H.U := by rw [hp]; trivial
  exact ⟨fun u v ↦ (hV u (hall u)).trans (hV v (hall v)).symm⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The generator map comes from the ACTUAL orbit derivative at 1.
Neither an injective generator nor a separately postulated Lie
algebra of the stabilizer is used as a hypothesis. -/
theorem actualFreeOrbitGenerator_injective
    (hf : ∀ g : G, ψ.action g p = p → g = 1) :
    Injective (fun X : D ↦ ψ.fundamental X p) := by
  obtain ⟨S⟩ := actual_orbit_chart_graph ψ p
  letI := actualStabilizerVertical_subsingleton ψ p S hf
  obtain ⟨L,_,hK⟩ := orbitCoord_kernel_at_unit ψ p
  let A : D →L[ℝ] E := orbitDerivative ψ p 1
  change Injective A
  suffices he : A.toLinearMap.ker = ⊥ from LinearMap.ker_eq_bot.mp he
  apply le_antisymm ?_ bot_le
  intro v hv
  rw [Submodule.mem_bot]
  have hk : L.symm v ∈ K := by
    rw [hK]
    change A (L (L.symm v)) = 0
    rw [L.apply_symm_apply]
    exact hv
  let z : K := ⟨L.symm v,hk⟩
  have hz : L.symm v = 0 := congrArg Subtype.val (Subsingleton.elim z 0)
  exact L.symm.injective (hz.trans (L.symm.map_zero).symm)

#print axioms actualStabilizerVertical_read
#print axioms actualStabilizerVertical_subsingleton
#print axioms actualFreeOrbitGenerator_injective
end CannasHarness.Smooth.Ch24ActualFreeOrbit
