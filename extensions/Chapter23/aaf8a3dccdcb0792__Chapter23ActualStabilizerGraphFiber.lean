import CannasHarness.Chapter23ActualNonfreeOrbitGraph

/-! Exact fibre of the true local orbit map: the vertical factor of its
constant-rank coordinates parametrizes the actual stabilizer intersected
with one open group chart, not just a set of curves in that fibre. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
noncomputable section
open Set Function Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch23ActualOrbit
open Ch22HW17.ConstantRank
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
variable (ψ : SmoothAction D G E M) (p : M)
local notation "a" => chartAt D (1:G)
local notation "b" => chartAt E p
local notation "x₀" => a 1
local notation "R" => rangeAt (orbitCoord ψ p) x₀
local notation "K" => kernelAt (orbitCoord ψ p) x₀
local notation "Data" => LocalRankGraph (orbitCoord ψ p) (orbitCoordDomain ψ p) x₀
variable (H : LocalRankGraph (orbitCoord ψ p) (orbitCoordDomain ψ p) (chartAt D (1:G) 1))
local notation "r₀" => Prod.fst (H.targetLinear (orbitCoord ψ p x₀))
local notation "v₀" => Prod.fst (H.sourceLinear.symm x₀)

private theorem groupParam_base : groupParam ψ p H (v₀,r₀) = 1 := by
  have hc : H.chart (H.sourceLinear.symm x₀) = (v₀,r₀) := by
    rw [H.chartFormula,H.sourceLinear.apply_symm_apply]
  rw [← hc,groupParam,H.chart.left_inv H.baseInSource,H.sourceLinear.apply_symm_apply]
  exact (a).left_inv (mem_chart_source D _)

private theorem graph_base :
    graphCoords ψ p H r₀ = b p := by
  have h := (groupParam_orbit ψ p H (v₀,r₀) ⟨H.baseVert,H.baseHorz⟩).2
  rw [groupParam_base ψ p H,ψ.one] at h
  exact h.symm

def verticalStabilizerParam (v : K) : G := groupParam ψ p H (v,r₀)

theorem verticalStabilizerParam_base :
    verticalStabilizerParam ψ p H v₀ = 1 := groupParam_base ψ p H

theorem verticalStabilizerParam_fixes (v : K) (hv : v ∈ H.U) :
    ψ.action (verticalStabilizerParam ψ p H v) p = p := by
  have he := groupParam_orbit ψ p H (v,r₀) ⟨hv,H.baseHorz⟩
  exact (b).injOn he.1 (mem_chart_source E p) (he.2.trans (graph_base ψ p H))

theorem actual_local_stabilizer_exact :
    orbitGraphWindow ψ p H ∩ (ψ.stabilizer p : Set G) =
      verticalStabilizerParam ψ p H '' H.U := by
  ext g
  constructor
  · rintro ⟨hg,hstab⟩
    let v := H.sourceLinear.symm (a g)
    let w := H.chart v
    have hw : w ∈ H.U ×ˢ H.V := hg.2.2
    have he : groupParam ψ p H w = g := by
      change (a).symm (H.sourceLinear (H.chart.symm (H.chart v))) = g
      rw [H.chart.left_inv hg.2.1,H.sourceLinear.apply_symm_apply,(a).left_inv hg.1]
    have hG := (groupParam_orbit ψ p H w hw).2
    have hfix : ψ.action g p = p := hstab
    rw [he,hfix,← graph_base ψ p H] at hG
    have hr : w.2 = r₀ :=
      (graphCoords_readout ψ p H w.2).symm.trans
        ((congrArg (fun y => (H.targetLinear y).1) hG).symm.trans
          (graphCoords_readout ψ p H r₀))
    refine ⟨w.1,hw.1,?_⟩
    change groupParam ψ p H (w.1,r₀) = g
    simpa only [← hr] using he
  · rintro ⟨v,hv,rfl⟩
    exact ⟨groupParam_mem ψ p H (v,r₀) ⟨hv,H.baseHorz⟩,
      verticalStabilizerParam_fixes ψ p H v hv⟩

theorem verticalStabilizerParam_smooth [IsManifold 𝓘(ℝ,D) ∞ G] :
    ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,D) ∞ (verticalStabilizerParam ψ p H) H.U := by
  let s : K → K × R := fun k => (k,r₀)
  have hs : ContDiff ℝ ∞ s := contDiff_id.prodMk contDiff_const
  have hprod : MapsTo s H.U (H.U ×ˢ H.V) := fun v hv => ⟨hv,H.baseHorz⟩
  have hn : ContDiffOn ℝ ∞ ((H.sourceLinear : K × R → D) ∘ H.chart.symm ∘ s) H.U :=
    H.sourceLinear.toContinuousLinearMap.contDiff.comp_contDiffOn
      (H.inverseSmooth.comp hs.contDiffOn hprod)
  have ha : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ (a).symm (a).target := contMDiffOn_chart_symm
  exact ha.comp hn.contMDiffOn (fun v hv => (H.originalDomain (hprod hv)).1)

#print axioms verticalStabilizerParam_base
#print axioms verticalStabilizerParam_fixes
#print axioms actual_local_stabilizer_exact
#print axioms verticalStabilizerParam_smooth
end CannasHarness.Smooth.Ch23ActualOrbit
