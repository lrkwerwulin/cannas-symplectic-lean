import CannasHarness.Chapter11HoferNativeControlledOpenBallChart

/-! Genuinely nonlinear adapted charts into the original native
symplectization, not only a normal/tangent diagram in a vector
space. The inverse real slice is exactly the specified local disk
branch on the same uniform ball. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10800000
set_option synthInstance.maxHeartbeats 600000
noncomputable section
open Set Function Metric Manifold
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Z" => P×P
local notation "IZ" => 𝓘(ℝ,Z)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "F" => ℝ×E
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => ModelWithCorners.prod IR IE

/-- Exit from the chosen literal extended chart, leaving the real
symplectization coordinate unchanged. -/
def nativeHoferTargetExit (anchor : M) : OpenPartialHomeomorph F (ℝ×M) :=
  (OpenPartialHomeomorph.refl ℝ).prod {
    toPartialEquiv := (extChartAt IE anchor).symm
    open_source := by
      have h := native_hofer_actual_target_region_isOpen (E:=E) anchor
      have hEq : (extChartAt IE anchor).target=
          (fun y : E=>((0:ℝ),y)) ⁻¹' nativeHoferActualTargetRegion (E:=E) anchor := by
        ext y
        simp [nativeHoferActualTargetRegion]
      change IsOpen (extChartAt IE anchor).target
      rw [hEq]
      exact h.preimage (continuous_const.prodMk continuous_id)
    open_target := isOpen_extChartAt_source anchor
    continuousOn_toFun := (contMDiffOn_extChartAt_symm (I:=IE) (n:=∞) anchor).continuousOn
    continuousOn_invFun := by
      have h : ContMDiffOn IE IE ∞ (extChartAt IE anchor) (chartAt E anchor).source := contMDiffOn_extChartAt
      change ContinuousOn (extChartAt IE anchor) (extChartAt IE anchor).source
      rw [extChartAt_source]
      exact h.continuousOn
  }

theorem native_hofer_target_exit_source (anchor : M) :
    (nativeHoferTargetExit (E:=E) anchor).source=nativeHoferActualTargetRegion (E:=E) anchor := rfl

theorem native_hofer_target_exit_contMDiffOn (anchor : M) :
    ContMDiffOn IF IC ∞ (nativeHoferTargetExit (E:=E) anchor)
      (nativeHoferTargetExit (E:=E) anchor).source := by
  let D := nativeHoferTargetExit (E:=E) anchor
  have hM := contMDiffOn_extChartAt_symm (I:=IE) (n:=∞) anchor
  have hF : ContMDiffOn IF IR ∞ (@Prod.fst ℝ E) D.source :=
    (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contDiffOn.contMDiffOn
  have hS : ContMDiffOn IF IE ∞ (@Prod.snd ℝ E) D.source :=
    (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffOn.contMDiffOn
  exact hF.prodMk (hM.comp hS (fun _ hz=>hz.2))

theorem native_hofer_target_exit_inverse_contMDiffOn (anchor : M) :
    ContMDiffOn IC IF ∞ (nativeHoferTargetExit (E:=E) anchor).symm
      (nativeHoferTargetExit (E:=E) anchor).target := by
  let D := nativeHoferTargetExit (E:=E) anchor
  have hM : ContMDiffOn IE IE ∞ (extChartAt IE anchor) (chartAt E anchor).source := contMDiffOn_extChartAt
  have hF : ContMDiffOn IC IR ∞ (@Prod.fst ℝ M) D.target := contMDiffOn_fst
  have hS : ContMDiffOn IC IE ∞ (@Prod.snd ℝ M) D.target := contMDiffOn_snd
  have hMap : MapsTo (@Prod.snd ℝ M) D.target (chartAt E anchor).source := by
    intro z hz
    rw [←extChartAt_source (I:=IE) anchor]
    exact hz.2
  exact hF.prodMk_space (hM.comp hS hMap)

theorem native_hofer_target_exit_actual_height_disk (anchor : M)
    (ι : P→M) (height : ℝ) (p : P) (hp : ι p∈(extChartAt IE anchor).source) :
    nativeHoferTargetExit (E:=E) anchor (nativeHoferChartedHeightDisk (E:=E) anchor ι height p)
      =(height,ι p) :=
  Prod.ext rfl ((extChartAt IE anchor).left_inv hp)

variable [FiniteDimensional ℝ E]

theorem actual_native_hofer_uniform_nonlinear_boundary_chart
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
      ∃ q : NativeHoferControlledOpenBallChart (Φ p) (A p) r b,
        let G := nativeHoferTargetExit (E:=E) anchor
        let W := q.chart.trans G
        W.source=ball (0:Z) r ∧
        ContMDiffOn IZ IC ∞ W W.source ∧ ContMDiffOn IC IZ ∞ W.symm W.target ∧
        MapsTo (Φ p) (ball (0:Z) r) G.source ∧
        fderiv ℝ q.chart 0=A p ∧
        (∀ s∈ball (0:P) r,
          p+s∈U ∧ ε≤nativeCharacteristicColumnMax α ι (p+s) ∧
          W (s,0)=(height,ι (p+s)) ∧ W.symm (height,ι (p+s))=(s,0)) ∧
        ∀ y∈W.target,(W.symm y).2=0 ↔
          y∈(fun s : P=>(height,ι (p+s))) '' ball (0:P) r := by
  classical
  let A := nativeHoferChartAdaptedMatrix α R J anchor ι height
  let Φ := nativeHoferFrozenNormalChart α R J anchor ι height
  let G := nativeHoferTargetExit (E:=E) anchor
  obtain ⟨r,b,ε,hr,hb,hε,hData⟩ := actual_native_hofer_uniform_frozen_normal_chart_data he α hα
    R hR J hJ hJ₂ anchor ι height hU hι hMaps hInj hJc hK hReg
  refine ⟨r,b,ε,hr,hb,hε,fun p hp=>?_⟩
  obtain ⟨hLower,⟨e₀,he₀,hI⟩,hD⟩ := hData p hp
  have hdim : Module.finrank ℝ Z=Module.finrank ℝ F := by simp [CylinderModel,Module.finrank_prod,he]
  have heLower (z : Z) : b*‖z‖≤‖e₀ z‖ := by
    change b*‖z‖≤‖e₀.toContinuousLinearMap z‖
    rw [he₀]
    exact hLower z
  have hSmooth (z : Z) (hz : z∈ball (0:Z) r) : ContDiffAt ℝ ∞ (Φ p) z := (hD z hz).2.2.1
  have hDer (z : Z) (hz : z∈ball (0:Z) r) : ‖fderiv ℝ (Φ p) z-e₀.toContinuousLinearMap‖≤b/2 := by
    rw [he₀]
    exact (hD z hz).2.2.2.1
  let q₀ := native_hofer_controlled_nonlinear_ball_chart hdim (Φ p) e₀ hr hb heLower hI hSmooth hDer
  let q : NativeHoferControlledOpenBallChart (Φ p) (A p) r b := by
    change NativeHoferControlledOpenBallChart (Φ p) (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b
    rw [←he₀]
    exact q₀
  let W := q.chart.trans G
  have hT : MapsTo (Φ p) (ball (0:Z) r) G.source := fun z hz=>(hD z hz).2.2.2.2
  have hQT : MapsTo q.chart q.chart.source G.source := by
    rw [q.map_eq,q.source_eq]
    exact hT
  have hW : W.source=ball (0:Z) r := by
    change (q.chart.trans G).source=ball (0:Z) r
    rw [OpenPartialHomeomorph.trans_source]
    have hs : q.chart.source⊆q.chart ⁻¹' G.source := hQT
    exact (inter_eq_left.mpr hs).trans q.source_eq
  have hF : ContMDiffOn IZ IC ∞ W W.source := by
    rw [show W=q.chart.trans G from rfl,OpenPartialHomeomorph.coe_trans,hW,←q.source_eq]
    exact (native_hofer_target_exit_contMDiffOn anchor).comp q.smooth_forward.contMDiffOn hQT
  have hBW : ContMDiffOn IC IZ ∞ W.symm W.target := by
    have hT' : W.target=G.target∩G.symm ⁻¹' q.chart.target :=
      OpenPartialHomeomorph.trans_target q.chart G
    rw [show (W.symm : ℝ×M→Z)=q.chart.symm∘G.symm from rfl,hT']
    exact q.smooth_inverse.contMDiffOn.comp
      ((native_hofer_target_exit_inverse_contMDiffOn anchor).mono inter_subset_left) (fun _ y=>y.2)
  have hc : fderiv ℝ q.chart 0=A p := by
    have hpU := (hReg hp).1
    have h0 := ((native_hofer_charted_height_disk_contDiffOn anchor ι height hι hMaps p hpU).contDiffAt
      (hU.mem_nhds hpU)).differentiableAt (by simp)
    rw [q.map_eq]
    exact native_hofer_frozen_normal_chart_center_derivative α R J anchor ι height p h0
  have hPlane (s : P) (hs : s∈ball (0:P) r) : (s,0)∈W.source := by
    rw [hW,mem_ball_zero_iff,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
    exact mem_ball_zero_iff.mp hs
  have hSlice (s : P) (hs : s∈ball (0:P) r) :
      p+s∈U ∧ ε≤nativeCharacteristicColumnMax α ι (p+s) ∧
      W (s,0)=(height,ι (p+s)) ∧ W.symm (height,ι (p+s))=(s,0) := by
    have hs' := hPlane s hs
    have hz : (s,0)∈ball (0:Z) r := hW ▸ hs'
    obtain ⟨hSU,hSm,_,_,_⟩ := hD (s,0) hz
    have hEq : W (s,0)=(height,ι (p+s)) := by
      change G (q.chart (s,0))=(height,ι (p+s))
      rw [q.map_eq]
      change G (nativeHoferFrozenNormalChart α R J anchor ι height p (s,0))=(height,ι (p+s))
      rw [native_hofer_frozen_normal_chart_slice]
      exact native_hofer_target_exit_actual_height_disk anchor ι height (p+s) (hMaps hSU)
    exact ⟨hSU,hSm,hEq,hEq ▸ W.left_inv hs'⟩
  refine ⟨q,hW,hF,hBW,hT,hc,hSlice,fun y hy=>?_⟩
  constructor
  · intro hy0
    let s := (W.symm y).1
    have hz : W.symm y∈ball (0:Z) r := hW ▸ W.map_target hy
    have hs : s∈ball (0:P) r := mem_ball_zero_iff.mpr ((norm_fst_le (W.symm y)).trans_lt (mem_ball_zero_iff.mp hz))
    have hPair : (s,0)=W.symm y := Prod.ext rfl hy0.symm
    refine ⟨s,hs,?_⟩
    have hh := (hSlice s hs).2.2.1
    rw [hPair,W.right_inv hy] at hh
    exact hh.symm
  · rintro ⟨s,hs,rfl⟩
    exact congrArg Prod.snd (hSlice s hs).2.2.2

#print axioms native_hofer_target_exit_contMDiffOn
#print axioms native_hofer_target_exit_inverse_contMDiffOn
#print axioms actual_native_hofer_uniform_nonlinear_boundary_chart
end CannasHarness.Smooth.Ch11HoferNativeBoundary
