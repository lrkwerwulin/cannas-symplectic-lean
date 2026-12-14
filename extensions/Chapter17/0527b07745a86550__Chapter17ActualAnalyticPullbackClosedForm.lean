import CannasHarness.Chapter17ActualAnalyticPullbackChartJet
import CannasHarness.Chapter17ActualHopfRealSignedTwoNaturality

/-! Applying the already verified two-model signed exterior chain rule
to the genuine source and ambient atlas. The old Hessian calculation
is linked exactly, not repeated. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Ch17ActualAnalyticPullback

open CannasHarness.Ch17ActualKahlerProduct
open CannasHarness.Ch17ActualHopf

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [TopologicalSpace M] [ChartedSpace E M]

local notation "FR" => 𝓘(ℝ,F)
local notation "ER" => 𝓘(ℝ,E)

variable [IsManifold 𝓘(ℝ,F) ∞ N] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem nativeImmersionPullback_chart_smooth_closed_at {i : N → M} (hi : ContMDiff FR ER ∞ i)
    (A : NativePairing E M) (hAs : NativeChartSmooth A) (hAc : NativeChartClosed A)
    (hAk : ∀ p u v, A p u v = -A p v u)
    (a : N) (z : F) (hz : z ∈ (chartAt F a).target) :
    ContDiffAt ℝ ∞ (nativeChartPairing (nativeImmersionPullback i A) a) z ∧
    ∀ u v w, chartCyclicExterior (nativeChartPairing (nativeImmersionPullback i A) a) z u v w = 0 := by
  let c := chartAt F a
  let b := i (c.symm z)
  let d := chartAt E b
  let T := analyticMapReadout (E:=E) (F:=F) i a b
  let B := nativeChartPairing A b
  have hb : i (c.symm z) ∈ d.source := mem_chart_source E b
  have hTgt : T z ∈ d.target := d.map_source hb
  have hT : ContDiffAt ℝ ∞ T z := realChartMap_contDiffAt hi a b z hz hb
  have hB : ContDiffAt ℝ ∞ B (T z) :=
    (hAs b (T z) hTgt).contDiffAt (d.open_target.mem_nhds hTgt)
  have hBk (u v : E) : B (T z) u v = -B (T z) v u := by
    let D : E →L[ℝ] E := mfderiv ER ER d.symm (T z)
    change A (d.symm (T z)) (D u) (D v) = -A (d.symm (T z)) (D v) (D u)
    exact hAk (d.symm (T z)) (D u) (D v)
  have hBc : HopfRealSignedTwoClosedAt B (T z) := hAc b (T z) hTgt
  have hc : ContinuousAt (c.symm : F → N) z :=
    (c.continuousOn_symm z hz).continuousAt (c.open_target.mem_nhds hz)
  have hiC : ContinuousAt (i ∘ c.symm) z := (hi (c.symm z)).continuousAt.comp hc
  have hnb : (i ∘ c.symm) ⁻¹' d.source ∈ 𝓝 z :=
    hiC.preimage_mem_nhds (d.open_source.mem_nhds hb)
  have heq : nativeChartPairing (nativeImmersionPullback i A) a =ᶠ[𝓝 z] hopfRealPlainPullTwo B T := by
    filter_upwards [c.open_target.mem_nhds hz,hnb] with y hy hby
    exact nativeImmersion_chart_pairing_exact hi A a b y hy hby
  have hs := hopfRealPlainPullTwo_contDiffAt B T z hT hB
  have ht2 : ContDiffAt ℝ 2 T z := hT.of_le (ENat.LEInfty.out (m:=2))
  have hb1 : DifferentiableAt ℝ B (T z) := hB.differentiableAt (by simp)
  have hC := hopfReal_signed_two_closed_pullback_at B T z ht2 hb1 hBk hBc
  refine ⟨hs.congr_of_eventuallyEq heq,?_⟩
  intro u v w
  rw [chartCyclicExterior, heq.fderiv_eq]
  exact hC u v w

theorem nativeImmersionPullback_smooth_closed {i : N → M} (hi : ContMDiff FR ER ∞ i)
    (A : NativePairing E M) (hAs : NativeChartSmooth A) (hAc : NativeChartClosed A)
    (hAk : ∀ p u v, A p u v = -A p v u) :
    NativeChartSmooth (nativeImmersionPullback (E:=E) (F:=F) i A) ∧
    NativeChartClosed (nativeImmersionPullback (E:=E) (F:=F) i A) := by
  constructor
  · intro a z hz
    exact (nativeImmersionPullback_chart_smooth_closed_at hi A hAs hAc hAk a z hz).1.contDiffWithinAt
  · intro a z hz
    exact (nativeImmersionPullback_chart_smooth_closed_at hi A hAs hAc hAk a z hz).2

#print axioms nativeImmersionPullback_chart_smooth_closed_at
#print axioms nativeImmersionPullback_smooth_closed

end CannasHarness.Ch17ActualAnalyticPullback
