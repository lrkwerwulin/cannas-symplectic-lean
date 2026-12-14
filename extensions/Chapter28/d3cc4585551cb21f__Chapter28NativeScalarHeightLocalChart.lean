import CannasHarness.Chapter30ActualSmoothOpenSubmersionChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeScalarHeightLocalChart

open CannasHarness.Smooth.Ch30BookCircle (actual_submersion_Cinfty_open_product_projection)

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def nativeScalarHeightJet (h : N → ℝ) (p : N) : E →L[ℝ] ℝ := mfderiv IE IR h p

abbrev NativeScalarHeightKernel (h : N → ℝ) (p : N) : Submodule ℝ E :=
  (nativeScalarHeightJet (E:=E) h p).ker

/-- Genuine native scalar-submersion chart on the original N, using
the actual derivative kernel and the actual translated height. -/
structure NativeScalarHeightLocalChart (h : N → ℝ) (p : N) where
  chart : OpenPartialHomeomorph N (ℝ × NativeScalarHeightKernel (E:=E) h p)
  center_mem : p ∈ chart.source
  center_zero : chart p = (0,0)
  forward_smooth : ContMDiffOn IE 𝓘(ℝ,ℝ × NativeScalarHeightKernel (E:=E) h p) ∞ chart chart.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ,ℝ × NativeScalarHeightKernel (E:=E) h p) IE ∞ chart.symm chart.target
  height_coordinate : ∀ q ∈ chart.source, h q = h p + (chart q).1

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ N]

/-- The height's Fréchet derivative in its own actual base chart
is precisely the original native derivative, not a merely
isomorphic kernel with no identified derivative. -/
theorem nativeScalarHeight_coordinates_hasFDerivAt (h : N → ℝ) (hH : ContMDiff IE IR ∞ h) (p : N) :
    HasFDerivAt (h ∘ (chartAt E p).symm) (nativeScalarHeightJet (E:=E) h p) (chartAt E p p) := by
  let c := chartAt E p
  let x := c p
  let L := nativeScalarHeightJet (E:=E) h p
  have hp : p ∈ c.source := mem_chart_source E p
  have hx : x ∈ c.target := c.map_source hp
  have hI : ContMDiffAt IE IE ∞ c.symm x :=
    (contMDiffOn_chart_symm (I:=IE) (n:=∞)).contMDiffAt (c.open_target.mem_nhds hx)
  have hR : range (IE : E → E) = univ := by simp
  have hd := mfderivWithin_range_extChartAt_symm (I:=IE) (x:=p)
  rw [hR,mfderivWithin_univ] at hd
  have hD : HasMFDerivAt IE IE c.symm x (ContinuousLinearMap.id ℝ E) :=
    (hI.mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv hd
  have hL : HasMFDerivAt IE IR h (c.symm x) L := by
    rw [c.left_inv hp]
    exact (hH.mdifferentiableAt (by simp)).hasMFDerivAt
  apply ((hL.comp x hD).hasFDerivAt).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  rfl

variable [CompleteSpace E]

/-- Apply the exact existing open C∞ submersion supplier only in
the true domain of the original native inverse chart, then lift
back to N. The whole open source and inverse target are genuine. -/
theorem exists_nativeScalarHeightLocalChart (h : N → ℝ) (hH : ContMDiff IE IR ∞ h) (p : N)
    (hSurj : Function.Surjective (nativeScalarHeightJet (E:=E) h p)) :
    Nonempty (NativeScalarHeightLocalChart (E:=E) h p) := by
  let c := chartAt E p
  let x := c p
  let g := h ∘ (c.symm : E → N)
  let L := nativeScalarHeightJet (E:=E) h p
  have hp : p ∈ c.source := mem_chart_source E p
  have hx : x ∈ c.target := c.map_source hp
  have hci : ContMDiffOn IE IE ∞ c.symm c.target := contMDiffOn_chart_symm
  have hc : ContMDiffOn IE IE ∞ c c.source := contMDiffOn_chart
  have hg : ContDiffOn ℝ ∞ g c.target := (hH.comp_contMDiffOn hci).contDiffOn
  have hJ : fderiv ℝ g x = L := (nativeScalarHeight_coordinates_hasFDerivAt h hH p).fderiv
  have hG : Surjective (fderiv ℝ g x) := hJ.symm ▸ hSurj
  have hA : ∃ a : OpenPartialHomeomorph E (ℝ × L.ker),
      x ∈ a.source ∧ a x = (0,0) ∧ a.source ⊆ c.target ∧
      ContDiffOn ℝ ∞ a a.source ∧ ContDiffOn ℝ ∞ a.symm a.target ∧
      ∀ y ∈ a.source, g y = g x + (a y).1 := by
    rw [←hJ]
    exact actual_submersion_Cinfty_open_product_projection g c.target c.open_target x hx hg hG
  obtain ⟨a,haX,ha0,haU,ha,haI,haM⟩ := hA
  let d := c.trans a
  have hdP : p ∈ d.source := ⟨hp,haX⟩
  have hd0 : d p = (0,0) := ha0
  have hdT : d.target = a.target := by
    change (c.trans a).target = a.target
    rw [OpenPartialHomeomorph.trans_target]
    exact inter_eq_left.mpr (fun y hy ↦ haU (a.map_target hy))
  have hd : ContMDiffOn IE 𝓘(ℝ,ℝ × L.ker) ∞ d d.source :=
    ha.contMDiffOn.comp (hc.mono (fun _ hy ↦ hy.1)) (fun _ hy ↦ hy.2)
  have hdI : ContMDiffOn 𝓘(ℝ,ℝ × L.ker) IE ∞ d.symm d.target := by
    rw [hdT]
    exact hci.comp haI.contMDiffOn (fun y hy ↦ haU (a.map_target hy))
  refine ⟨⟨d,hdP,hd0,hd,hdI,?_⟩⟩
  intro q hq
  have hM := haM (c q) hq.2
  change h (c.symm (c q)) = h (c.symm (c p)) + (d q).1 at hM
  simpa only [c.left_inv hq.1,c.left_inv hp] using hM

#print axioms nativeScalarHeight_coordinates_hasFDerivAt
#print axioms exists_nativeScalarHeightLocalChart
end CannasHarness.Chapter28NativeScalarHeightLocalChart
