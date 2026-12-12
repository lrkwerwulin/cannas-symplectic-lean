import CannasHarness.Chapter11HoferNativeCayleyJacobian
import CannasHarness.Chapter11HoferNativeAffineBubbleCutoffTransport

/-! The literal one-form cutoff density and energy transform under
the true conformal chart and arbitrary longitudinal translations. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 560000
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

def nativeCayleyProjection (u : P→M) (r ρ : ℝ) (q : ℂ) : P→M :=
  u∘nativeCayleyDiskChart r ρ q

def nativeCayleyHeight (a : P→ℝ) (r ρ : ℝ) (q : ℂ) (shift : ℝ) : P→ℝ :=
  fun z=>a (nativeCayleyDiskChart r ρ q z)-shift

theorem native_cayley_chart_smoothOn_left {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (q : ℂ) :
    ContDiffOn ℝ ∞ (nativeCayleyDiskChart r ρ q) {z : P|z.1<0} :=
  (native_cayley_cartesian_chart_smooth r ρ q).mono (fun z hz=>
    native_cayley_denominator_ne_zero (native_cayley_scale_pos hr hρ).le (show z.1<0 from hz).le)

theorem native_cayley_cutoff_density_transport
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) {q : ℂ} (hq : ‖q‖=1) (hD : nativeHoferRoundDisk r⊆U)
    (shift : ℝ) (c : AdmissibleHoferCutoff) (z : P) (hz : z.1<0) :
    actualHoferDensity α (nativeCayleyProjection u r ρ q) (nativeCayleyHeight a r ρ q shift) c.toFun z =
      nativeCayleyChartJacobian r ρ q z*
        actualHoferDensity α u a (nativeShiftedHoferCutoff c shift).toFun (nativeCayleyDiskChart r ρ q z) := by
  let T := nativeCayleyDiskChart r ρ q
  let V : Set P := {z : P|z.1<0}
  let L := nativeCayleyProdMultiplier (nativeCayleyWorldDeriv r ρ q (Complex.equivRealProdCLM.symm z))
  let u' := nativeCayleyProjection u r ρ q
  let a' := nativeCayleyHeight a r ρ q shift
  let c' := nativeShiftedHoferCutoff c shift
  have hV : IsOpen V := isOpen_lt continuous_fst continuous_const
  have hTU : MapsTo T V U := (native_cayley_cartesian_bijective_open hr hρ q hq).mapsTo.mono_right hD
  have hTS := native_cayley_chart_smoothOn_left hr hρ q
  have hu' : ContMDiffOn IP IE ∞ u' V := hu.comp hTS.contMDiffOn hTU
  have ha' : ContDiffOn ℝ ∞ a' V := (ha.comp hTS hTU).sub contDiffOn_const
  have hTZ : T z∈U := hTU hz
  have hT : HasFDerivAt T L z := native_cayley_left_hasFDerivAt hr hρ q z hz.le
  have haD := ((ha _ hTZ).contDiffAt (hU.mem_nhds hTZ)).differentiableAt (by simp)
  have ha'D := ((ha' z hz).contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
  have hUD := ((hu _ hTZ).contMDiffAt (hU.mem_nhds hTZ)).mdifferentiableAt (by simp)
  have hdu : (show P→L[ℝ]E from mfderiv IP IE u' z)=
      (show P→L[ℝ]E from mfderiv IP IE u (T z)).comp L :=
    (hUD.hasMFDerivAt.comp z hT.hasMFDerivAt).mfderiv
  have hda : fderiv ℝ a' z=(fderiv ℝ a (T z)).comp L :=
    ((haD.hasFDerivAt.comp z hT).sub_const shift).fderiv
  have hUS : mfderiv IP IE u' z domainS=mfderiv IP IE u (T z) (L domainS) :=
    congrArg (fun F : P→L[ℝ]E=>F domainS) hdu
  have hUT : mfderiv IP IE u' z domainT=mfderiv IP IE u (T z) (L domainT) :=
    congrArg (fun F : P→L[ℝ]E=>F domainT) hdu
  have hcv : c'.toFun (a (T z))=c.toFun (a' z) := rfl
  have hcd : deriv c'.toFun (a (T z))=deriv c.toFun (a' z) :=
    native_cutoff_height_shift_derivative c shift (a (T z))
  have hPair : actualHoferDensity α u' a' c.toFun z =
    Form.eval₂ (Form.exteriorDerivative (actualCutoffPullback α u a c'.toFun))
      (T z) (L domainS) (L domainT) := by
    unfold actualHoferDensity
    rw [actual_cutoff_pullback_exterior_pair α hα u' hV hu' a' c.toFun z hz ha'D
      (c.smooth.differentiable (by simp) (a' z)) domainS domainT,
      actual_cutoff_pullback_exterior_pair α hα u hU hu a c'.toFun (T z) hTZ haD
      (c'.smooth.differentiable (by simp) (a (T z))) (L domainS) (L domainT)]
    rw [hUS,hUT,hda,hcv,hcd]
    rfl
  change actualHoferDensity α u' a' c.toFun z=
    nativeCayleyChartJacobian r ρ q z*actualHoferDensity α u a c'.toFun (T z)
  rw [hPair]
  have h := native_plane_alternating_ordered_columns_det
    (Form.exteriorDerivative (actualCutoffPullback α u a c'.toFun) (T z)) L
  rw [show L.det=nativeCayleyChartJacobian r ρ q z from native_cayley_prod_multiplier_det _] at h
  exact h

theorem native_cayley_cutoff_lintegral_image
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) {q : ℂ} (hq : ‖q‖=1) (hD : nativeHoferRoundDisk r⊆U)
    (shift : ℝ) (c : AdmissibleHoferCutoff)
    {S : Set P} (hS : MeasurableSet S) (hL : S⊆{z : P|z.1<0}) :
    (∫⁻ z in S,ENNReal.ofReal (actualHoferDensity α (nativeCayleyProjection u r ρ q)
      (nativeCayleyHeight a r ρ q shift) c.toFun z) ∂volume)=
    ∫⁻ w in nativeCayleyDiskChart r ρ q '' S,
      ENNReal.ofReal (actualHoferDensity α u a (nativeShiftedHoferCutoff c shift).toFun w) ∂volume := by
  let T := nativeCayleyDiskChart r ρ q
  let g (w : P) := ENNReal.ofReal (actualHoferDensity α u a (nativeShiftedHoferCutoff c shift).toFun w)
  calc
    _=∫⁻ z in S,ENNReal.ofReal (nativeCayleyChartJacobian r ρ q z)*g (T z) ∂volume := by
      apply setLIntegral_congr_fun hS
      intro z hz
      have hz' : z.1<0 := hL hz
      exact (congrArg ENNReal.ofReal
        (native_cayley_cutoff_density_transport α hα u a hU hu ha hr hρ hq hD shift c z hz')).trans
        (ENNReal.ofReal_mul (native_cayley_chart_actual_jacobian hr hρ hq z hz'.le).2.le)
    _=_ := native_cayley_chart_lintegral_image hr hρ hq hS hL g

/-- Exact preservation of the actual supremum, even before imposing CR
or checking finiteness, under the full chart and every measurable restriction. -/
theorem actual_native_cayley_hofer_energy_eq_image
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) {q : ℂ} (hq : ‖q‖=1)
    (hD : nativeHoferRoundDisk r⊆U) (shift : ℝ)
    {S : Set P} (hS : MeasurableSet S) (hL : S⊆{z : P|z.1<0}) :
    actualOpenDomainHoferEnergy α (nativeCayleyProjection u r ρ q) (nativeCayleyHeight a r ρ q shift) S =
      actualOpenDomainHoferEnergy α u a (nativeCayleyDiskChart r ρ q '' S) := by
  let T := nativeCayleyDiskChart r ρ q
  let K (c : AdmissibleHoferCutoff) : ℝ≥0∞ :=
    ∫⁻ z in S,ENNReal.ofReal (actualHoferDensity α (nativeCayleyProjection u r ρ q)
      (nativeCayleyHeight a r ρ q shift) c.toFun z) ∂volume
  let W (c : AdmissibleHoferCutoff) : ℝ≥0∞ :=
    ∫⁻ w in T '' S,ENNReal.ofReal (actualHoferDensity α u a c.toFun w) ∂volume
  have hK (c : AdmissibleHoferCutoff) : K c=W (nativeShiftedHoferCutoff c shift) :=
    native_cayley_cutoff_lintegral_image α hα u a hU hu ha hr hρ hq hD shift c hS hL
  change (⨆ c,K c)=(⨆ c,W c)
  apply le_antisymm
  · exact iSup_le (fun c=>(hK c).le.trans (le_iSup W (nativeShiftedHoferCutoff c shift)))
  · apply iSup_le
    intro c
    obtain ⟨c₀,hc₀⟩ := native_shifted_hofer_cutoff_surjective shift c
    exact ((hK c₀).trans (congrArg W hc₀)).ge.trans (le_iSup K c₀)

theorem actual_native_cayley_hofer_energy_eq_disk
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) {q : ℂ} (hq : ‖q‖=1)
    (hD : nativeHoferRoundDisk r⊆U) (shift : ℝ) :
    actualOpenDomainHoferEnergy α (nativeCayleyProjection u r ρ q) (nativeCayleyHeight a r ρ q shift)
      {z : P|z.1<0} = actualOpenDomainHoferEnergy α u a (nativeHoferRoundDisk r) := by
  rw [actual_native_cayley_hofer_energy_eq_image α hα u a hU hu ha hr hρ hq hD shift
    (isOpen_lt continuous_fst continuous_const).measurableSet Subset.rfl,
    (native_cayley_cartesian_bijective_open hr hρ q hq).image_eq]

#print axioms native_cayley_cutoff_density_transport
#print axioms native_cayley_cutoff_lintegral_image
#print axioms actual_native_cayley_hofer_energy_eq_image
#print axioms actual_native_cayley_hofer_energy_eq_disk
end CannasHarness.Smooth.Ch11HoferNativeBubble
