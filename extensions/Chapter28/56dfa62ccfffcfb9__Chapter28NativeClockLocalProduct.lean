import CannasHarness.Chapter28NativeClockActualTransverseJet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeClockLocalProduct
open CannasHarness.Chapter28NativeClockTransverseSplit
open CannasHarness.Chapter28NativeClockActualTransverseJet

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold (modelWithCornersSelf ℝ E) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- A real clock product chart with a literal transverse slice in the
old native chart. The whole product source is an actual open box. -/
structure NativeClockLocalProduct (Γ : ℝ × N → N) (r : N) (Y : E) where
  functional : E →L[ℝ] ℝ
  normalized : functional Y = 1
  radius : ℝ
  radius_pos : 0 < radius
  chart : OpenPartialHomeomorph (ℝ × functional.ker) N
  source_eq : chart.source = Metric.ball (0:ℝ) radius ×ˢ Metric.ball (0:functional.ker) radius
  slice_in_chart : Metric.ball (0:functional.ker) radius ⊆ nativeClockTransverseSliceDomain r functional
  center : chart 0 = r
  readout : ∀ x ∈ chart.source, chart x = nativeClockTransverseProduct Γ r functional x
  forward_smooth : ContMDiffOn 𝓘(ℝ,ℝ × functional.ker) IE ∞ chart chart.source
  inverse_smooth : ContMDiffOn IE 𝓘(ℝ,ℝ × functional.ker) ∞ chart.symm chart.target
  center_jet : HasMFDerivAt 𝓘(ℝ,ℝ × functional.ker) IE chart 0
    (nativeClockTransverseSplit Y functional normalized).toContinuousLinearMap

/-- Construct rather than assume the clock product chart: use the
actual jet in the original native chart, the existing inverse function
theorem, then a true product shrink with invertible derivatives. -/
theorem exists_nativeClockLocalProduct
    (Γ : ℝ × N → N) (hΓ : ContMDiff (ModelWithCorners.prod IR IE) IE ∞ Γ)
    (hZero : ∀ x : N, Γ (0,x) = x)
    (r : N) (Y : E) (hYN : Y ≠ 0)
    (hY : HasMFDerivAt IR IE (fun t : ℝ ↦ Γ (t,r)) 0 (ContinuousLinearMap.toSpanSingleton ℝ Y))
    (bound : ℝ) (hbound : 0<bound) :
    ∃ A : NativeClockLocalProduct Γ r Y, A.radius < bound := by
  obtain ⟨ℓ,hℓ⟩ := exists_nativeClockTransverseFunctional Y hYN
  let W := ℓ.ker
  let X := ℝ × W
  let IX := 𝓘(ℝ,X)
  letI : CompleteSpace X := FiniteDimensional.complete ℝ X
  let c := chartAt E r
  let U₁ := (Prod.snd : X → W) ⁻¹' nativeClockTransverseSliceDomain r ℓ
  let Φ := nativeClockTransverseProduct Γ r ℓ
  let L := nativeClockTransverseSplit Y ℓ hℓ
  obtain ⟨hU₁,h0,hΦ0,hΦ,hDΦ⟩ := nativeClockTransverseProduct_geometry Γ hΓ hZero r Y ℓ hℓ hY
  have hO0 : IsOpen U₁ := hU₁
  have hΦ0' : Φ (0:X) = r := hΦ0
  have hC0 : Φ 0 ∈ c.source := by
    rw [hΦ0']
    exact mem_chart_source E r
  have hΦAt : ContMDiffAt IX IE ∞ Φ (0:X) := hΦ.contMDiffAt (hO0.mem_nhds h0)
  have hN : U₁ ∩ Φ ⁻¹' c.source ∈ 𝓝 (0:X) :=
    inter_mem (hO0.mem_nhds h0) (hΦAt.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hC0))
  obtain ⟨U,hUU,hU,h0U⟩ := mem_nhds_iff.mp hN
  let g : X → E := c ∘ Φ
  have hc : ContMDiffOn IE IE ∞ c c.source := contMDiffOn_chart (I:=IE) (n:=∞)
  have hg : ContDiffOn ℝ ∞ g U :=
    (hc.comp (hΦ.mono (fun _ hx => (hUU hx).1)) (fun _ hx => (hUU hx).2)).contDiffOn
  have hc' : HasMFDerivAt IE IE c r (ContinuousLinearMap.id ℝ E) :=
    ((mdifferentiableAt_extChartAt (I:=IE) (x:=r) (mem_chart_source E r)).hasMFDerivAt).congr_mfderiv
      (mfderiv_extChartAt_self (I:=IE))
  have hdc : HasMFDerivAt IE IE c (Φ 0) (ContinuousLinearMap.id ℝ E) := hΦ0'.symm ▸ hc'
  have hDg : HasFDerivAt g L.toContinuousLinearMap (0:X) :=
    ((hdc.comp (0:X) hDΦ).congr_mfderiv (ContinuousLinearMap.id_comp _)).hasFDerivAt
  have hg0 := hg.contDiffAt (hU.mem_nhds h0U)
  let a₀ := hg0.toOpenPartialHomeomorph g hDg (by simp)
  have ha₀ : (0:X) ∈ a₀.source := hg0.mem_toOpenPartialHomeomorph_source hDg (by simp)
  let Good : Set (X →L[ℝ] E) := {D | ∃ J : X ≃L[ℝ] E, J.toContinuousLinearMap = D}
  have hGood : Good ∈ 𝓝 L.toContinuousLinearMap := L.nhds
  have hdg : ContinuousAt (fderiv ℝ g) (0:X) :=
    ((hg.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds h0U))
  have hG0 : fderiv ℝ g ⁻¹' Good ∈ 𝓝 (0:X) := by
    apply hdg.preimage_mem_nhds
    rwa [hDg.fderiv]
  let V := U ∩ (a₀.source ∩ fderiv ℝ g ⁻¹' Good)
  have hV : V ∈ 𝓝 (0:X) := inter_mem (hU.mem_nhds h0U) (inter_mem (a₀.open_source.mem_nhds ha₀) hG0)
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp hV
  let ε := min δ bound / 2
  have hε : 0 < ε := half_pos (lt_min hδ hbound)
  have hεδ : ε < δ := (half_lt_self (lt_min hδ hbound)).trans_le (min_le_left _ _)
  have hεB : ε < bound := (half_lt_self (lt_min hδ hbound)).trans_le (min_le_right _ _)
  let Box := Metric.ball (0:ℝ) ε ×ˢ Metric.ball (0:W) ε
  have hBoxOpen : IsOpen Box := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hBox0 : (0:X) ∈ Box := ⟨Metric.mem_ball_self hε,Metric.mem_ball_self hε⟩
  have hBox : Box ⊆ V := by
    change Metric.ball (0:ℝ) ε ×ˢ Metric.ball (0:W) ε ⊆ V
    rw [ball_prod_same]
    exact (Metric.ball_subset_ball (le_of_lt hεδ)).trans hδV
  let a := a₀.restrOpen Box hBoxOpen
  have hAS : a.source = Box := by
    change (a₀.restrOpen Box hBoxOpen).source = Box
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr (fun _ hx => (hBox hx).2.1)
  have haV : a.source ⊆ V := hAS.symm ▸ hBox
  have ha : ContDiffOn ℝ ∞ a a.source := hg.mono (fun _ hx => (haV hx).1)
  have haInv : ContDiffOn ℝ ∞ a.symm a.target := by
    intro y hy
    have hAy := a.map_target hy
    have hyy := haV hAy
    obtain ⟨J,hJ⟩ := hyy.2.2
    have hAt : ContDiffAt ℝ ∞ a (a.symm y) := ha.contDiffAt (a.open_source.mem_nhds hAy)
    have hDer : HasFDerivAt a J.toContinuousLinearMap (a.symm y) := by
      rw [hJ]
      exact ((hg.contDiffAt (hU.mem_nhds hyy.1)).differentiableAt (by simp)).hasFDerivAt
    exact (a.contDiffAt_symm hy hDer hAt).contDiffWithinAt
  let b := a.trans c.symm
  have hbS : b.source = Box := by
    change (a.trans c.symm).source = Box
    rw [OpenPartialHomeomorph.trans_source,hAS]
    ext x
    constructor
    · exact fun hx => hx.1
    · intro hx
      refine ⟨hx,?_⟩
      exact c.map_source (hUU ((hBox hx).1)).2
  have hbR (x : X) (hx : x ∈ b.source) : b x = Φ x := by
    have h : x ∈ Box := hbS ▸ hx
    exact c.left_inv (hUU (hBox h).1).2
  have hb0 : (0:X) ∈ b.source := hbS.symm ▸ hBox0
  have hbF : ContMDiffOn IX IE ∞ b b.source :=
    (hΦ.mono (fun x hx => (hUU (hBox (show x∈Box from hbS ▸ hx)).1).1)).congr hbR
  have hT (y : N) (hy : y ∈ b.target) : y ∈ c.source ∧ c y ∈ a.target := by
    change y ∈ (a.trans c.symm).target at hy
    rw [OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm] at hy
    exact hy
  have hbI : ContMDiffOn IE IX ∞ b.symm b.target :=
    haInv.contMDiffOn.comp (hc.mono fun y hy => (hT y hy).1) (fun y hy => (hT y hy).2)
  have hbD : HasMFDerivAt IX IE b (0:X) L.toContinuousLinearMap := by
    have hEq : (b : X → N) =ᶠ[𝓝 (0:X)] Φ := by
      filter_upwards [b.open_source.mem_nhds hb0] with x hx
      exact hbR x hx
    exact hDΦ.congr_of_eventuallyEq hEq
  refine ⟨⟨ℓ,hℓ,ε,hε,b,hbS,?_,(hbR 0 hb0).trans hΦ0,hbR,hbF,hbI,hbD⟩,hεB⟩
  intro w hw
  have hx : ((0:ℝ),w) ∈ Box := ⟨Metric.mem_ball_self hε,hw⟩
  exact (hUU (hBox hx).1).1

#print axioms exists_nativeClockLocalProduct
end CannasHarness.Chapter28NativeClockLocalProduct
