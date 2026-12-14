import CannasHarness.Chapter17ActualHopfSmoothNativePrimitive

/-! Reverse the chart criterion for the actual native Hom cotangent
bundle of the Hopf product: no separately chosen smooth lifts of a
native smooth covector are required. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

theorem hopfActual_clock_relative_chart_jet
    (a r s : ℝ) (hr : r^2=1) (hs : s^2=1) (z : HopfClockPlane)
    (hz : hopfClockSheet s hs z ∈ (hopfRealProductChart a r hr).source) :
    let U := hopfClockChartReadout a r hr ∘ hopfClockSheet s hs
    (hopfClockTangent r hr (U z)).comp (fderiv ℝ U z) = hopfClockTangent s hs z := by
  let S := hopfClockSheet s hs
  let R := hopfClockChartReadout a r hr
  let U := R ∘ S
  let e := hopfRealProductChart a r hr
  have hR : MDifferentiableAt Iₚ I₀ R (S z) :=
    (hopfClockChartReadout_contMDiffAt a r hr hz).mdifferentiableAt (by simp)
  have hS : MDifferentiableAt I₀ Iₚ S z :=
    (hopfClockSheet_contMDiff s hs).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp z hR hS
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ U z = (hopfClockReadoutTangent a r hr (S z)).comp (hopfClockTangent s hs z) at h
  have he : U z ∈ e.target := e.map_source hz
  have hq : hopfClockSheet r hr (U z) = S z := e.left_inv hz
  have hinv := hopfClockReadout_right_inverse_deriv a r hr he
  have hread := congrArg (hopfClockReadoutTangent a r hr) hq
  rw [hread] at hinv
  change (hopfClockTangent r hr (U z)).comp (fderiv ℝ U z) = hopfClockTangent s hs z
  rw [h, ← ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.id_comp]

theorem hopfActual_clock_pullbacks_smooth_of_native_covector (A : HopfNativeCotangentField)
    (hA : ContMDiff Iₚ hopfNativeCotangentModel ∞ (hopfNativeCotangentSection A))
    (s : ℝ) (hs : s^2=1) :
    ContDiff ℝ ∞ (hopfClockNativeCovectorPullback A s hs) := by
  apply contDiff_iff_contDiffAt.2
  intro z
  let S := hopfClockSheet s hs
  let p := S z
  obtain ⟨a,r,hr,hc⟩ := hopfActual_preferred_chart_is_clock p
  let e := hopfRealProductChart a r hr
  let R := hopfClockChartReadout a r hr
  let U := R ∘ S
  have hp : p ∈ e.source := by
    change p ∈ (hopfRealProductChart a r hr).source
    rw [← hc]
    exact mem_chart_source _ p
  let B (y : HopfRealProduct) : HopfClockCovector :=
    ContinuousLinearMap.inCoordinates HopfClockPlane HopfNativeTangent ℝ
      (Bundle.Trivial HopfRealProduct ℝ) p y p y (A y)
  have hB : ContMDiffAt Iₚ (𝓘(ℝ,HopfClockCovector)) ∞ B p :=
    ((contMDiffAt_hom_bundle (F₁ := HopfClockPlane) (E₁ := HopfNativeTangent)
      (F₂ := ℝ) (E₂ := Bundle.Trivial HopfRealProduct ℝ) (IB := Iₚ) (IM := Iₚ) (n := ∞)
      (hopfNativeCotangentSection A)).1 (hA p)).2
  have hS := (hopfClockSheet_contMDiff s hs).contMDiffAt (x := z)
  have hU : ContDiffAt ℝ ∞ U z :=
    ((hopfClockChartReadout_contMDiffAt a r hr hp).comp z hS).contDiffAt
  have hBS : ContDiffAt ℝ ∞ (B ∘ S) z := (hB.comp z hS).contDiffAt
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ U) z := hU.fderiv_right (by simp)
  have hlocal : ContDiffAt ℝ ∞ (fun v => (B (S v)).comp (fderiv ℝ U v)) z :=
    hBS.clm_comp hD
  apply hlocal.congr_of_eventuallyEq
  have hN : ∀ᶠ y in 𝓝 z, S y ∈ e.source :=
    hS.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp)
  filter_upwards [hN] with y hy
  have hcoord : B (S y) = hopfClockNativeCovectorPullback A r hr (U y) :=
    hopfActual_native_hom_coordinate_formula A a r hr p (S y) hc hy
  have hpoint : hopfClockSheet r hr (U y) = S y := e.left_inv hy
  have hj := hopfActual_clock_relative_chart_jet a r s hr hs y hy
  change (hopfClockTangent r hr (U y)).comp (fderiv ℝ U y) = hopfClockTangent s hs y at hj
  let readA (q : HopfRealProduct) : HopfClockCovector := A q
  have ha := congrArg readA hpoint
  change (readA (S y)).comp (hopfClockTangent s hs y) = (B (S y)).comp (fderiv ℝ U y)
  rw [hcoord]
  change (readA (S y)).comp (hopfClockTangent s hs y) =
    ((readA (hopfClockSheet r hr (U y))).comp (hopfClockTangent r hr (U y))).comp (fderiv ℝ U y)
  rw [ha, ContinuousLinearMap.comp_assoc, hj]

#print axioms hopfActual_clock_relative_chart_jet
#print axioms hopfActual_clock_pullbacks_smooth_of_native_covector

end CannasHarness.Ch17ActualHopf
