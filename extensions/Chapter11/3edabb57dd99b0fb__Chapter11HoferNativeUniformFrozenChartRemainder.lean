import CannasHarness.Chapter11HoferNativeFrozenNormalTargetChartFormula
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue

/-! A common radius controls the actual derivative remainder on the
whole compact regular block, and keeps its entire chart image in
the chosen genuine ambient coordinate target. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 560000
noncomputable section
open Set Function Metric Manifold
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "Z" => P×P

/-- Uniformly continuous actual first derivative on a genuine compact
padding inside an open patch. The base compact set is not shrunk. -/
theorem native_hofer_compact_derivative_translation_margin
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : P→F) {U K : Set P} (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hH : ContDiffOn ℝ ∞ H U) {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ ∀ p∈K,∀ s : P,‖s‖<δ→
      p+s∈U ∧ ‖fderiv ℝ H (p+s)-fderiv ℝ H p‖≤ε := by
  obtain ⟨ρ,hρ,hpad⟩ := hK.exists_cthickening_subset_open hU hKU
  let Kpad := cthickening ρ K
  have hKpad : IsCompact Kpad := hK.cthickening
  have hD := (hH.continuousOn_fderiv_of_isOpen hU (by simp)).mono hpad
  obtain ⟨d,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hKpad.uniformContinuousOn_of_continuous hD) ε hε
  refine ⟨min ρ d,lt_min hρ hd,fun p hp s hs=>?_⟩
  have hdp : dist (p+s) p=‖s‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  have hppad : p∈Kpad := self_subset_cthickening K hp
  have hpS : p+s∈Kpad := thickening_subset_cthickening ρ K
    (mem_thickening_iff.mpr ⟨p,hp,by rw [hdp]; exact hs.trans_le (min_le_left ρ d)⟩)
  have he := hu (p+s) hpS p hppad (by rw [hdp]; exact hs.trans_le (min_le_right ρ d))
  exact ⟨hpad hpS,by simpa only [dist_eq_norm] using he.le⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "F" => ℝ×E

def nativeHoferActualTargetRegion (anchor : M) : Set F :=
  univ×ˢ (extChartAt IE anchor).target

omit [IsManifold IE ∞ M] in
theorem native_hofer_actual_target_region_isOpen (anchor : M) :
    IsOpen (nativeHoferActualTargetRegion (E:=E) anchor) := by
  have hT : IsOpen (extChartAt IE anchor).target := by
    rw [extChartAt_target]
    simpa [modelWithCornersSelf_coe] using (chartAt E anchor).open_target
  exact isOpen_univ.prod hT

variable [FiniteDimensional ℝ E]

theorem actual_native_hofer_uniform_frozen_normal_chart_data
    (he : Module.finrank ℝ E=3) (α : Form E M 1) (hα : α.IsSmooth)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ q w,Form.eval₁ α q w=0→Form.eval₁ α q (J q w)=0)
    (hJ₂ : ∀ q w,Form.eval₁ α q w=0→J q (J q w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) {U K : Set P}
    (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hMaps : MapsTo ι U (extChartAt IE anchor).source)
    (hInj : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (hJc : ContinuousOn (fun p=>nativeHoferChartedCylindricalJ α R J anchor (ι p)) K)
    (hK : IsCompact K) (hReg : K⊆nativeCharacteristicRegularPatch α ι U) :
    let A := nativeHoferChartAdaptedMatrix α R J anchor ι height
    let Φ := nativeHoferFrozenNormalChart α R J anchor ι height
    ∃ (r b ε : ℝ),0<r ∧ 0<b ∧ 0<ε ∧ ∀ p∈K,
      (∀ v : Z,b*‖v‖≤‖A p v‖) ∧
      (∃ e : Z≃L[ℝ]F,e.toContinuousLinearMap=A p ∧ ‖e.symm.toContinuousLinearMap‖≤b⁻¹) ∧
      ∀ z∈ball (0:Z) r,
        p+z.1∈U ∧ ε≤nativeCharacteristicColumnMax α ι (p+z.1) ∧
        ContDiffAt ℝ ∞ (Φ p) z ∧ ‖fderiv ℝ (Φ p) z-A p‖≤b/2 ∧
        Φ p z∈nativeHoferActualTargetRegion (E:=E) anchor := by
  let A := nativeHoferChartAdaptedMatrix α R J anchor ι height
  let Φ := nativeHoferFrozenNormalChart α R J anchor ι height
  let H := nativeHoferChartedHeightDisk (E:=E) anchor ι height
  let T := nativeHoferActualTargetRegion (E:=E) anchor
  have hKU : K⊆U := fun _ hp=>(hReg hp).1
  have hH : ContDiffOn ℝ ∞ H U := native_hofer_charted_height_disk_contDiffOn anchor ι height hι hMaps
  have hAc : ContinuousOn A K :=
    actual_native_hofer_chart_adapted_continuousOn α R J anchor ι height hU hι hMaps hKU hJc
  obtain ⟨b,hb,hA⟩ := actual_native_hofer_compact_regular_chart_inverse_bound he α R hR J hJ hJ₂
    anchor ι height hU hι hMaps hInj hJc hK hReg
  obtain ⟨ε,hε,V,hV,hKV,hVU,hMargin⟩ := actual_native_compact_characteristic_column_margin α hα
    ι hU hι hK hReg
  obtain ⟨δ,hδ,hD⟩ := native_hofer_compact_derivative_translation_margin H hV hK hKV (hH.mono hVU)
    (half_pos hb)
  have hMT : H '' K⊆T := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨mem_univ _,(extChartAt IE anchor).map_source (hMaps (hKU hp))⟩
  obtain ⟨ρ,hρ,hT⟩ := (hK.image_of_continuousOn (hH.continuousOn.mono hKU)).exists_thickening_subset_open
    (native_hofer_actual_target_region_isOpen anchor) hMT
  obtain ⟨m,hm⟩ := (hK.image_of_continuousOn hAc.norm).bddAbove
  let C := max 0 m+b/2
  have hC : 0<C := add_pos_of_nonneg_of_pos (le_max_left _ _) (half_pos hb)
  let r := min δ (ρ/C)
  have hr : 0<r := lt_min hδ (div_pos hρ hC)
  refine ⟨r,b,ε,hr,hb,hε,fun p hp=>⟨(hA p hp).1,(hA p hp).2,?_⟩⟩
  have hIntermediate (z : Z) (hz : z∈ball (0:Z) r) :
      p+z.1∈V ∧ ContDiffAt ℝ ∞ (Φ p) z ∧ ‖fderiv ℝ (Φ p) z-A p‖≤b/2 := by
    have hzN : ‖z‖<r := mem_ball_zero_iff.mp hz
    have h1 : ‖z.1‖<δ := (norm_fst_le z).trans_lt (hzN.trans_le (min_le_left _ _))
    obtain ⟨hVz,hDv⟩ := hD p hp z.1 h1
    have hDt := (hH (p+z.1) (hVU hVz)).contDiffAt (hU.mem_nhds (hVU hVz))
    exact ⟨hVz,native_hofer_frozen_normal_chart_contDiffAt α R J anchor ι height p z hDt,
      (native_hofer_frozen_normal_chart_derivative_remainder α R J anchor ι height p z
        (hDt.differentiableAt (by simp))).trans hDv⟩
  have hAp : ‖A p‖≤max 0 m := (hm (show ‖A p‖∈(fun x=>‖A x‖) '' K from ⟨p,hp,rfl⟩)).trans
    (le_max_right _ _)
  have hDb (z : Z) (hz : z∈ball (0:Z) r) : ‖fderiv ℝ (Φ p) z‖≤C := by
    calc
      _=‖fderiv ℝ (Φ p) z-A p+A p‖ := by rw [sub_add_cancel]
      _≤‖fderiv ℝ (Φ p) z-A p‖+‖A p‖ := norm_add_le _ _
      _≤C := by
        rw [add_comm]
        exact add_le_add hAp (hIntermediate z hz).2.2
  have h0 : Φ p 0=H p := by
    change nativeHoferFrozenNormalChart α R J anchor ι height p ((0:P),0)=
      nativeHoferChartedHeightDisk (E:=E) anchor ι height p
    rw [native_hofer_frozen_normal_chart_slice,add_zero]
  intro z hz
  obtain ⟨hVz,hSm,hD0⟩ := hIntermediate z hz
  refine ⟨hVU hVz,hMargin _ hVz,hSm,hD0,?_⟩
  have hDiff := (convex_ball (0:Z) r).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw=>(hIntermediate w hw).2.1.differentiableAt (by simp)) hDb (mem_ball_self hr) hz
  have hzN : ‖z‖<r := mem_ball_zero_iff.mp hz
  have hzρ : C*‖z‖<ρ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp (hzN.trans_le (min_le_right _ _))
  have hdist : dist (Φ p z) (H p)<ρ := by
    rw [dist_eq_norm,←h0]
    simp only [sub_zero] at hDiff
    exact hDiff.trans_lt hzρ
  exact hT (mem_thickening_iff.mpr ⟨H p,⟨p,hp,rfl⟩,hdist⟩)

#print axioms native_hofer_compact_derivative_translation_margin
#print axioms native_hofer_actual_target_region_isOpen
#print axioms actual_native_hofer_uniform_frozen_normal_chart_data
end CannasHarness.Smooth.Ch11HoferNativeBoundary
