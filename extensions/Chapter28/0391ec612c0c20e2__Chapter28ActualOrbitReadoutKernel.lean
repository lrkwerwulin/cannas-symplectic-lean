import CannasHarness.Chapter28ActualOrbitLocalFactorization

/-! Native first jets of the genuine original orbit readout. No native
Lie atlas on the stabilizer is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,D)
variable {ψ : SmoothAction D G E M} {p : M}
  (F : ActualOrbitLocalFactorization ψ p)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The readout is genuinely smooth at the original unit. -/
theorem actualReadout_smoothAt :
    ContMDiffAt ID 𝓘(ℝ,F.parameter) ∞ F.readout (1 : G) :=
  (F.readout_smooth 1 F.domain_one).contMDiffAt (F.domain_open.mem_nhds F.domain_one)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual local orbit section is smooth at its actual center. -/
theorem actualSection_smoothAt :
    ContMDiffAt 𝓘(ℝ,F.parameter) ID ∞ F.sectionMap F.center :=
  (F.section_smooth F.center F.parameters_center).contMDiffAt
    (F.parameters_open.mem_nhds F.parameters_center)

/-- This is the literal native differential of the unchanged orbit map. -/
def nativeOrbitKernel : Submodule ℝ D :=
  (mfderiv ID IE (fun g : G ↦ ψ.action g p) 1).ker

/-- The actual projected readout has exactly the original orbit kernel,
not a supplied abstract infinitesimal stabilizer. -/
theorem actualReadout_kernel :
    (mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1).ker = nativeOrbitKernel (ψ := ψ) (p := p) := by
  let o : G → M := fun g ↦ ψ.action g p
  have ho : ContMDiff ID IE ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hRead : F.readout =ᶠ[𝓝 (1 : G)]
      (fun g ↦ F.targetReadout ((chartAt E p) (o g))) := by
    filter_upwards [F.domain_open.mem_nhds F.domain_one] with g hg
    exact F.readout_formula g hg
  have hChart : MDifferentiableAt IE IE (chartAt E p) (o 1) := by
    change MDifferentiableAt IE IE (chartAt E p) (ψ.action 1 p)
    rw [ψ.one]
    exact (mdifferentiable_chart p).mdifferentiableAt (mem_chart_source E p)
  have hOrbit : MDifferentiableAt ID IE o 1 := ho.mdifferentiableAt (by simp)
  have hChartComp := mfderiv_comp (1 : G) hChart hOrbit
  have hReadComp := mfderiv_comp (1 : G)
    ((F.targetReadout.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
    (hChart.comp 1 hOrbit)
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at hReadComp
  change (mfderiv ID 𝓘(ℝ,F.parameter) (F.targetReadout ∘ (chartAt E p) ∘ o) 1 : D →L[ℝ] F.parameter) =
    F.targetReadout.comp (mfderiv ID IE ((chartAt E p) ∘ o) 1) at hReadComp
  have hRf : mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1 =
      (F.targetReadout.comp (mfderiv IE IE (chartAt E p) (o 1))).comp
        (mfderiv ID IE o 1) := by
    have he : (mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1 : D →L[ℝ] F.parameter) =
        (mfderiv ID 𝓘(ℝ,F.parameter) (F.targetReadout ∘ (chartAt E p) ∘ o) 1 : D →L[ℝ] F.parameter) :=
      Filter.EventuallyEq.mfderiv_eq hRead
    change (mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1 : D →L[ℝ] F.parameter) = _
    rw [he,hReadComp,hChartComp]
    rfl
  have hFact : o =ᶠ[𝓝 (1 : G)] (fun g ↦ o (F.sectionMap (F.readout g))) := by
    filter_upwards [F.domain_open.mem_nhds F.domain_one] with g hg
    exact F.orbit_factor g hg
  have hs : MDifferentiableAt 𝓘(ℝ,F.parameter) ID F.sectionMap (F.readout 1) := by
    rw [F.readout_one]
    exact (actualSection_smoothAt F).mdifferentiableAt (by simp)
  have hs0 : F.sectionMap (F.readout 1) = 1 := by rw [F.readout_one,F.section_center]
  have hCompS := mfderiv_comp (F.readout 1) (hs0.symm ▸ hOrbit) hs
  have hFactComp := mfderiv_comp (1 : G) ((hs0.symm ▸ hOrbit).comp (F.readout 1) hs)
    ((actualReadout_smoothAt F).mdifferentiableAt (by simp))
  change (mfderiv ID IE ((o ∘ F.sectionMap) ∘ F.readout) 1 : D →L[ℝ] E) =
    (mfderiv 𝓘(ℝ,F.parameter) IE (o ∘ F.sectionMap) (F.readout 1)).comp
      (mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1) at hFactComp
  have hFactJet : (mfderiv ID IE o 1 : D →L[ℝ] E) =
      (mfderiv ID IE ((o ∘ F.sectionMap) ∘ F.readout) 1 : D →L[ℝ] E) :=
    Filter.EventuallyEq.mfderiv_eq hFact
  ext b
  constructor
  · intro hb
    change (mfderiv ID IE o 1 : D →L[ℝ] E) b = 0
    rw [hFactJet,hFactComp]
    change mfderiv 𝓘(ℝ,F.parameter) IE (o ∘ F.sectionMap) (F.readout 1)
      (mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1 b) = 0
    rw [hCompS]
    change mfderiv ID IE o (F.sectionMap (F.readout 1))
      (mfderiv 𝓘(ℝ,F.parameter) ID F.sectionMap (F.readout 1)
        (mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1 b)) = 0
    rw [show mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1 b = 0 from hb,map_zero,map_zero]
  · intro hb
    change mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1 b = 0
    rw [hRf]
    change F.targetReadout (mfderiv IE IE (chartAt E p) (o 1) (mfderiv ID IE o 1 b)) = 0
    rw [show mfderiv ID IE o 1 b = 0 from hb,map_zero,map_zero]

end CannasHarness.Chapter28ActualOrbitReadoutKernel
