import CannasHarness.Chapter28NativeScalarRegularLevelFixedCharts

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2450000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeScalarRegularLevelManifold
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarHeightLevelOverlap
open CannasHarness.Chapter28NativeScalarRegularLevelModels
open CannasHarness.Chapter28NativeScalarRegularLevelFixedCharts

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold (modelWithCornersSelf ℝ E) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
def nativeScalarHeightFixedLevelTransition (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p) (q r : (nativeScalarHeightLevel h p)) : OpenPartialHomeomorph ((NativeScalarHeightKernel (E:=E) h) p) ((NativeScalarHeightKernel (E:=E) h) p) :=
  ((nativeScalarHeightFixedLevelChart (E:=E) h p hH hR) q).symm.trans ((nativeScalarHeightFixedLevelChart (E:=E) h p hH hR) r)

/-- The same fixed model transitions occur by conjugating the genuine
two-center transition on its exact physical domain. -/
theorem nativeScalarHeightFixedLevelTransition_readout (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p) (q r : (nativeScalarHeightLevel h p)) (v : (NativeScalarHeightKernel (E:=E) h) p)
    (hv : v ∈ ((nativeScalarHeightFixedLevelTransition (E:=E) h p hH hR) q r).source) :
    let he : h (q:N) = h (r:N) := q.property.trans r.property.symm
    let τ := nativeScalarHeightLevelTransition ((nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR) q) ((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR) q) ((nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR) r) ((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR) r) he
    let w := ((nativeScalarHeightLevelKernelEquiv (E:=E) h p hR) q).symm v
    w ∈ τ.source ∧ (nativeScalarHeightFixedLevelTransition (E:=E) h p hH hR) q r v = (nativeScalarHeightLevelKernelEquiv (E:=E) h p hR) r (τ w) := by
  let he : h (q:N) = h (r:N) := q.property.trans r.property.symm
  let τ := nativeScalarHeightLevelTransition ((nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR) q) ((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR) q) ((nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR) r) ((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR) r) he
  let w := ((nativeScalarHeightLevelKernelEquiv (E:=E) h p hR) q).symm v
  let x := ((nativeScalarHeightFixedLevelChart (E:=E) h p hH hR) q).symm v
  have hv' : v ∈ ((nativeScalarHeightFixedLevelChart (E:=E) h p hH hR) q).target := hv.1
  have hw : w ∈ ((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR) q).chart.target := by
    rw [nativeScalarHeightFixedLevelChart_target] at hv'
    exact hv'
  have hx : x ∈ ((nativeScalarHeightFixedLevelChart (E:=E) h p hH hR) r).source := hv.2
  have hxe : (x:N) = (((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR) q).chart.symm w : N) :=
    nativeScalarHeightFixedLevelChart_inverse_point (E:=E) (N:=N) h p hH hR q v
  have hx' : (x:N) ∈ ((nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR) r).chart.source := by
    rw [nativeScalarHeightFixedLevelChart_source] at hx
    exact hx
  refine ⟨?_,?_⟩
  · change w ∈ τ.source
    rw [nativeScalarHeightLevelTransition_source]
    refine ⟨hw,?_⟩
    change (((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR) q).chart.symm w : N) ∈
      (nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR r).chart.source
    rwa [←hxe]
  · change (nativeScalarHeightFixedLevelChart (E:=E) h p hH hR) r x = (nativeScalarHeightLevelKernelEquiv (E:=E) h p hR) r (τ w)
    rw [nativeScalarHeightFixedLevelChart_forward, nativeScalarHeightLevelTransition_apply, hxe]

theorem nativeScalarHeightFixedLevelTransition_contDiffOn (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p) (q r : (nativeScalarHeightLevel h p)) :
    ContDiffOn ℝ ∞ ((nativeScalarHeightFixedLevelTransition (E:=E) h p hH hR) q r) ((nativeScalarHeightFixedLevelTransition (E:=E) h p hH hR) q r).source := by
  let he : h (q:N) = h (r:N) := q.property.trans r.property.symm
  let τ := nativeScalarHeightLevelTransition ((nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR) q) ((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR) q) ((nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR) r) ((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR) r) he
  have hτ : ContDiffOn ℝ ∞ τ τ.source :=
    (nativeScalarHeightLevelTransition_smooth ((nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR) q) ((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR) q) ((nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR) r) ((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR) r) he).1.contDiffOn
  have hD : MapsTo ((nativeScalarHeightLevelKernelEquiv (E:=E) h p hR) q).symm ((nativeScalarHeightFixedLevelTransition (E:=E) h p hH hR) q r).source τ.source := fun v hv =>
    (nativeScalarHeightFixedLevelTransition_readout (E:=E) (N:=N) h p hH hR q r v hv).1
  exact (((nativeScalarHeightLevelKernelEquiv (E:=E) h p hR) r).contDiff.comp_contDiffOn (hτ.comp ((nativeScalarHeightLevelKernelEquiv (E:=E) h p hR) q).symm.contDiff.contDiffOn hD)).congr
    (fun v hv => (nativeScalarHeightFixedLevelTransition_readout (E:=E) (N:=N) h p hH hR q r v hv).2)

/-- The actual inherited scalar level is a smooth manifold on the
fixed original kernel; compatibility is that of the constructed charts. -/
theorem nativeScalarHeightFixedLevel_isManifold (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p) :
    letI := nativeScalarHeightFixedLevelChartedSpace (E:=E) (N:=N) h p hH hR
    IsManifold 𝓘(ℝ,NativeScalarHeightKernel (E:=E) h p) ∞ (nativeScalarHeightLevel h p) := by
  letI := nativeScalarHeightFixedLevelChartedSpace (E:=E) (N:=N) h p hH hR
  apply isManifold_of_contDiffOn
  intro a b ha hb
  change a ∈ Set.range (nativeScalarHeightFixedLevelChart (E:=E) h p hH hR) at ha
  change b ∈ Set.range (nativeScalarHeightFixedLevelChart (E:=E) h p hH hR) at hb
  obtain ⟨q,rfl⟩ := ha
  obtain ⟨r,rfl⟩ := hb
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_def, id_eq,
    Set.preimage_id, Set.range_id, Set.inter_univ, nativeScalarHeightFixedLevelTransition] using
    nativeScalarHeightFixedLevelTransition_contDiffOn (E:=E) (N:=N) h p hH hR q r

/-- The actual subtype map into the same original ambient manifold is
native smooth in these charts, by the literal inverse parameter. -/
theorem nativeScalarHeightFixedLevel_inclusion_contMDiff (h : N → ℝ) (p : N)
    (hH : ContMDiff IE IR ∞ h) (hR : NativeScalarHeightRegularOnLevel (E:=E) h p) :
    letI := nativeScalarHeightFixedLevelChartedSpace (E:=E) (N:=N) h p hH hR
    ContMDiff 𝓘(ℝ,NativeScalarHeightKernel (E:=E) h p) IE ∞ (Subtype.val : (nativeScalarHeightLevel h p) → N) := by
  letI := nativeScalarHeightFixedLevelChartedSpace (E:=E) (N:=N) h p hH hR
  letI := nativeScalarHeightFixedLevel_isManifold (E:=E) (N:=N) h p hH hR
  intro q
  let c := (nativeScalarHeightFixedLevelChart (E:=E) h p hH hR) q
  have hq : q ∈ c.source := (nativeScalarHeightFixedLevelChart_center (E:=E) (N:=N) h p hH hR q).1
  have hc : ContMDiffAt 𝓘(ℝ,NativeScalarHeightKernel (E:=E) h p) 𝓘(ℝ,NativeScalarHeightKernel (E:=E) h p) ∞ c q :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I:=𝓘(ℝ,NativeScalarHeightKernel (E:=E) h p)) q) hq
  have hL : ContMDiff 𝓘(ℝ,NativeScalarHeightKernel (E:=E) h p) 𝓘(ℝ,(NativeScalarHeightKernel (E:=E) h) (q:N)) ∞ ((nativeScalarHeightLevelKernelEquiv (E:=E) h p hR) q).symm := ((nativeScalarHeightLevelKernelEquiv (E:=E) h p hR) q).symm.contDiff.contMDiff
  have hB := nativeScalarHeightLevelSlice_parameter_contMDiffOn ((nativeScalarHeightFixedLevelAmbientChart (E:=E) h p hH hR) q) ((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR) q)
  have hT : MapsTo ((nativeScalarHeightLevelKernelEquiv (E:=E) h p hR) q).symm c.target ((nativeScalarHeightFixedLevelSlice (E:=E) h p hH hR) q).chart.target := by
    intro v hv
    change v ∈ ((nativeScalarHeightFixedLevelChart (E:=E) h p hH hR) q).target at hv
    rw [nativeScalarHeightFixedLevelChart_target] at hv
    exact hv
  let f := fun v : (NativeScalarHeightKernel (E:=E) h) p => (c.symm v : N)
  have hf : ContMDiffOn 𝓘(ℝ,NativeScalarHeightKernel (E:=E) h p) IE ∞ f c.target :=
    (hB.comp hL.contMDiffOn hT).congr (fun v _ =>
      nativeScalarHeightFixedLevelChart_inverse_point (E:=E) (N:=N) h p hH hR q v)
  apply ((hf.contMDiffAt (c.open_target.mem_nhds (c.map_source hq))).comp q hc).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hq] with x hx
  exact (congrArg Subtype.val (c.left_inv hx)).symm

#print axioms nativeScalarHeightFixedLevelTransition_readout
#print axioms nativeScalarHeightFixedLevelTransition_contDiffOn
#print axioms nativeScalarHeightFixedLevel_isManifold
#print axioms nativeScalarHeightFixedLevel_inclusion_contMDiff
end CannasHarness.Chapter28NativeScalarRegularLevelManifold
