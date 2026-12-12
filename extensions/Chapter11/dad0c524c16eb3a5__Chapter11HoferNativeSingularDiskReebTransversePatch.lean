import CannasHarness.Chapter11HoferNativeChartedReebTransversePatch

/-! A genuine immersed characteristic singularity of the original
disk has an actual open source patch on which the original Reeb
field stays transverse. The quantitative separation is in the
single ordinary extended target chart centered at the actual point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function Manifold Metric
open scoped ContDiff Topology Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_native_hofer_original_singular_disk_reeb_transverse_open_ball
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (ι : P→M) {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V)
    (p : P) (hp : p∈V) (hImm : Injective (mfderiv IP IE ι p))
    (hSing : (mfderiv IP IE ι p).toLinearMap.range=
      (nativeHoferContactCovector α (ι p)).toLinearMap.ker) :
    let χ := extChartAt IE (ι p)
    ∃ ε c : ℝ,0<ε ∧ 0<c ∧ ball p ε⊆V ∧
      ∀ x∈ball p ε,ι x∈χ.source ∧ Injective (mfderiv IP IE ι x) ∧
        (show E from R.atPoint (ι x))∉(mfderiv IP IE ι x).toLinearMap.range ∧
        ∀ w : P,c≤‖nativeHoferChartReeb R (ι p) (χ (ι x))-fderiv ℝ (χ∘ι) x w‖ := by
  let anchor := ι p
  let χ := extChartAt IE anchor
  have hpχ : ι p∈χ.source := mem_extChartAt_source anchor
  have hιAt : ContinuousAt ι p := (hι.continuousOn p hp).continuousAt (hV.mem_nhds hp)
  have hN : V∩ι⁻¹' χ.source∈𝓝 p :=
    inter_mem (hV.mem_nhds hp) (hιAt.preimage_mem_nhds ((isOpen_extChartAt_source anchor).mem_nhds hpχ))
  obtain ⟨η,hη,hU⟩ := Metric.mem_nhds_iff.mp hN
  let U := ball p η
  have hUV : U⊆V := fun _ hx=>(hU hx).1
  have hMap : MapsTo ι U χ.source := fun _ hx=>(hU hx).2
  have hpU : p∈U := mem_ball_self hη
  let f := (χ : M→E)∘ι
  let d := fderiv ℝ f
  let r := nativeHoferChartReeb R anchor∘f
  let T := fun x=>nativeHoferTargetDChart (E:=E) anchor (ι x)
  have hχ : ContMDiffOn IE IE ∞ (χ : M→E) χ.source := by
    change ContMDiffOn IE IE ∞ (extChartAt IE anchor) (extChartAt IE anchor).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hf : ContDiffOn ℝ ∞ f U := (hχ.comp (hι.mono hUV) hMap).contDiffOn
  have hd : ContinuousOn d U := hf.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have hc : MapsTo f U χ.target := fun _ hx=>χ.map_source (hMap hx)
  have hr : ContinuousOn r U :=
    (actual_native_hofer_chart_Reeb_contDiffOn R anchor).continuousOn.comp hf.continuousOn hc
  have hD (x : P) (hx : x∈U) : d x=(T x).comp (mfderiv IP IE ι x) := by
    have hιD := ((hι x (hUV hx)).contMDiffAt (hV.mem_nhds (hUV hx))).mdifferentiableAt (by simp)
    have hX : ι x∈(chartAt E anchor).source := by
      rw [←extChartAt_source (I:=IE)]
      exact hMap hx
    have hχD : HasMFDerivAt IE IE (χ : M→E) (ι x) (T x) :=
      (mdifferentiableAt_extChartAt (I:=IE) hX).hasMFDerivAt
    exact (hχD.comp x hιD.hasMFDerivAt).hasFDerivAt.fderiv
  have hRT (x : P) (hx : x∈U) : r x=T x (R.atPoint (ι x)) := by
    change nativeHoferChartReeb R anchor (χ (ι x))=_
    unfold nativeHoferChartReeb
    rw [χ.left_inv (hMap hx)]
  have hInv : LeftInverse (T p).inverse (T p) := by
    have h : (T p).IsInvertible := isInvertible_mfderiv_extChartAt hpχ
    exact fun x=>h.inverse_apply_self x
  have hRI : (show E from R.atPoint (ι p))∉(mfderiv IP IE ι p).toLinearMap.range := by
    intro hx
    rw [hSing] at hx
    have hv := LinearMap.mem_ker.mp hx
    change nativeHoferContactCovector α (ι p) (R.atPoint (ι p))=0 at hv
    rw [native_hofer_contact_covector_apply,(hR (ι p)).1] at hv
    exact one_ne_zero hv
  have hdI : Injective (d p) := by
    rw [hD p hpU]
    exact hInv.injective.comp hImm
  have hrP : r p∉(d p).toLinearMap.range := by
    rintro ⟨w,hw⟩
    change d p w=r p at hw
    rw [hD p hpU,ContinuousLinearMap.comp_apply,hRT p hpU] at hw
    exact hRI ⟨w,hInv.injective hw⟩
  obtain ⟨ε,c,hε,hc',hB,hSep⟩ :=
    native_hofer_charted_reeb_disk_uniform_separation_near_transverse_center d r isOpen_ball hd hr p hpU hdI hrP
  refine ⟨ε,c,hε,hc',hB.trans hUV,?_⟩
  intro x hx
  have hxU : x∈U := hB hx
  have hGap (w : P) : c≤‖r x-d x w‖ := (hSep x hx).2 w
  have hX (v w : P) (h : mfderiv IP IE ι x v=mfderiv IP IE ι x w) : v=w := by
    have hEq : d x v=d x w := by
      rw [hD x hxU]
      exact congrArg (fun y : E=>T x y) h
    have he : d x (v-w)=0 := by rw [map_sub,hEq,sub_self]
    have hL := (hSep x hx).1 (0,v-w)
    rw [native_hofer_charted_reeb_disk_augment_apply,zero_smul,zero_add,he,norm_zero] at hL
    have hz' : ‖((0:ℝ),v-w)‖=0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hL hc') (norm_nonneg _)
    exact sub_eq_zero.mp (congrArg Prod.snd (norm_eq_zero.mp hz'))
  have hTrans : (show E from R.atPoint (ι x))∉(mfderiv IP IE ι x).toLinearMap.range := by
    rintro ⟨w,hw⟩
    have he : r x=d x w := by
      rw [hRT x hxU,hD x hxU,ContinuousLinearMap.comp_apply]
      exact congrArg (T x) hw.symm
    have h' := hGap w
    rw [he,sub_self,norm_zero] at h'
    exact (not_le_of_gt hc') h'
  exact ⟨hMap hxU,hX,hTrans,hGap⟩

#print axioms actual_native_hofer_original_singular_disk_reeb_transverse_open_ball
end CannasHarness.Smooth.Ch11HoferNativeBoundary
