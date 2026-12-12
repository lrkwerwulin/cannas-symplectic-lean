import CannasHarness.Chapter06NativeTimeField
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ActualTimeFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR
local notation "IT" => ModelWithCorners.prod IR IE
omit [IsManifold IE ∞ M] in
def nativeTimeFieldCoords (V : ActualTimeField E M) (p : M) (z : ℝ×E) : E :=
  let e := chartAt E p
  mfderiv IE IE e (e.symm z.2) (V z.1 (e.symm z.2))
omit [IsManifold IE ∞ M] in
def SmoothTimeFieldInCharts (V : ActualTimeField E M) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞ (nativeTimeFieldCoords V p) (univ×ˢ(chartAt E p).target)
private theorem nativeTimeField_trivialize (V : ActualTimeField E M) (p : M)
    (q : M×ℝ) (hq : q.1∈(chartAt E p).source) :
    ((trivializationAt E (TangentSpace IE) p)
      (⟨q.1,V q.2 q.1⟩ : TangentBundle IE M)).2=
      mfderiv IE IE (chartAt E p) q.1 (V q.2 q.1) := by
  let e := trivializationAt E (TangentSpace IE) p
  have hb : q.1∈e.baseSet := hq
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hb,
    TangentBundle.continuousLinearMapAt_trivializationAt hq]
  rfl
theorem smoothTimeField_iff_native_charts (V : ActualTimeField E M) :
    SmoothTimeField V ↔ SmoothTimeFieldInCharts V := by
  let G : M×ℝ→TangentBundle IE M := fun q => ⟨q.1,V q.2 q.1⟩
  constructor
  · intro h p z hz
    let c := chartAt E p
    let e := trivializationAt E (TangentSpace IE) p
    let k : ℝ×E→M×ℝ := fun w => (c.symm w.2,w.1)
    have hzS : (k z).1∈c.source := c.map_target hz.2
    have hG : ContMDiffAt IP (IE).tangent ∞ G (k z) := h (k z)
    have hC := ((e.contMDiffAt_iff (show G (k z)∈e.source from hzS)).mp hG).2
    have hInv : ContMDiffAt IE IE ∞ c.symm z.2 :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz.2)
    have hJ : ContMDiffAt IT IP ∞ k z :=
      (hInv.comp z contMDiffAt_snd).prodMk contMDiffAt_fst
    have hEq : nativeTimeFieldCoords V p =ᶠ[𝓝 z] (fun w => (e (G (k w))).2) := by
      filter_upwards [(isOpen_univ.prod c.open_target).mem_nhds hz] with w hw
      exact (nativeTimeField_trivialize V p (k w) (c.map_target hw.2)).symm
    have hF := (hC.comp z hJ).congr_of_eventuallyEq hEq
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hF
    exact hF.contDiffAt.contDiffWithinAt
  · intro h q
    let c := chartAt E q.1
    let e := trivializationAt E (TangentSpace IE) q.1
    let j : M×ℝ→ℝ×E := fun w => (w.2,c w.1)
    have hq : q.1∈c.source := mem_chart_source _ _
    have hj : j q∈univ×ˢc.target := ⟨mem_univ _,c.map_source hq⟩
    have hK : ContMDiffAt IT IE ∞ (nativeTimeFieldCoords V q.1) (j q) := by
      rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact ((h q.1 (j q) hj).contDiffAt ((isOpen_univ.prod c.open_target).mem_nhds hj)).contMDiffAt
    have hC : ContMDiffAt IE IE ∞ c q.1 :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hq)
    have hJ : ContMDiffAt IP IT ∞ j q := contMDiffAt_snd.prodMk (hC.comp q contMDiffAt_fst)
    have he : (fun w => (e (G w)).2) =ᶠ[𝓝 q] (nativeTimeFieldCoords V q.1 ∘ j) := by
      filter_upwards [(c.open_source.prod isOpen_univ).mem_nhds
        (show q∈c.source×ˢuniv from ⟨hq,mem_univ _⟩)] with w hw
      rw [Function.comp_apply,nativeTimeFieldCoords,
        show (chartAt E q.1).symm (j w).2=w.1 from c.left_inv hw.1]
      exact nativeTimeField_trivialize V q.1 w hw.1
    exact (e.contMDiffAt_iff (show G q∈e.source from hq)).mpr
      ⟨contMDiffAt_fst,(hK.comp q hJ).congr_of_eventuallyEq he⟩
#print axioms smoothTimeField_iff_native_charts
end CannasHarness.Smooth.Ch06ActualTimeFlow
