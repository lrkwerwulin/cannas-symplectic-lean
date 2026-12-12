import CannasHarness.Chapter28ActualClosedStabilizerHaarGermData
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualClosedStabilizerIdentityGerm
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualSourceActionCoordinateWindow
open CannasHarness.Chapter28ActualClosedStabilizerParameterWindow
open CannasHarness.Chapter28ActualClosedStabilizerHaarGermData

variable {N E M:Type} [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

/-- A fixed element with true ambient identity jet fixes an
actual open original neighborhood. The proof constructs the
closed-stabilizer normalized Haar average and uses its actual
inverse theorem. This local result does not require a supplied
linearization, any smooth subgroup atlas, or a finite-order
assumption. -/
theorem actualClosedStockIdentityJet_eventuallyEq (ψ:SmoothAction Dɢ G E M)
    (p:M) (h:ψ.stabilizer p)
    (hJet:(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E) :
    ψ.action h.val=ᶠ[𝓝 p] id := by
  obtain ⟨U,hU,h0,hA,hD,hIntegrable⟩ := exists_actualClosedStockAveragedCoordinate_regular ψ p
  let A := actualClosedStockAveragedCoordinate ψ p
  let Id := ContinuousLinearEquiv.refl ℝ E
  have hC : ContDiffAt ℝ ∞ A (0:E) := hA.contDiffAt (hU.mem_nhds h0)
  have hId : HasFDerivAt A Id.toContinuousLinearMap (0:E) := hD
  let e := hC.toOpenPartialHomeomorph A hId (by simp)
  have hE : (0:E)∈e.source := hC.mem_toOpenPartialHomeomorph_source hId (by simp)
  let c := actualSourceCenteredChart (E:=E) p
  let f := ψ.action h.val
  have hp : f p=p := h.property
  have hc0 : c p=0 := sub_self _
  have hcs : p∈(chartAt E p).source := mem_chart_source E p
  have hcs' : f p∈(chartAt E p).source := hp.symm ▸ hcs
  have hc : ContinuousAt c p :=
    (actualSourceCenteredChart_contMDiffOn p).continuousOn.continuousAt ((chartAt E p).open_source.mem_nhds hcs)
  have hf : ContinuousAt f p :=
    (ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).continuous.continuousAt
  have hcf : ContinuousAt (c ∘ f) p := (show ContinuousAt c (f p) from hp.symm ▸ hc).comp hf
  have hSource : ∀ᶠ x in 𝓝 p, x∈(chartAt E p).source := (chartAt E p).open_source.mem_nhds hcs
  have hTarget : ∀ᶠ x in 𝓝 p, f x∈(chartAt E p).source :=
    hf.eventually ((chartAt E p).open_source.mem_nhds hcs')
  have hUe : c p∈U∩e.source := hc0.symm ▸ ⟨h0,hE⟩
  have hE' : c (f p)∈U∩e.source := hp.symm ▸ hUe
  have hcx : ∀ᶠ x in 𝓝 p, c x∈U∩e.source := hc.eventually ((hU.inter e.open_source).mem_nhds hUe)
  have hfx : ∀ᶠ x in 𝓝 p, c (f x)∈U∩e.source := hcf.eventually ((hU.inter e.open_source).mem_nhds hE')
  filter_upwards [hSource,hTarget,hcx,hfx] with x hx hy hxE hyE
  have he := actualClosedStockAveragedCoordinate_equivariant ψ p h x hx hy (hIntegrable (c x) hxE.1)
  change A (c (f x))=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) (A (c x)) at he
  rw [hJet] at he
  have he' : e (c (f x))=e (c x) := he
  have hcEq := e.injOn hyE.2 hxE.2 he'
  exact (actualSourceCenteredInverse_chart p hy).symm.trans
    ((congrArg (actualSourceCenteredInverse p) hcEq).trans (actualSourceCenteredInverse_chart p hx))

#print axioms actualClosedStockIdentityJet_eventuallyEq
end CannasHarness.Chapter28ActualClosedStabilizerIdentityGerm
