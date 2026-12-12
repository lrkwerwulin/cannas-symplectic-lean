import CannasHarness.Chapter11HoferNativeActualSmoothNormalUniformChart

/-! On the whole real slice of the varying smooth normal chart,
the actual conjugated cylindrical J is pointwise exactly standard,
not merely close to standard or standard at the center. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 670000
noncomputable section
open Set Metric Function Manifold
open scoped ContDiff Topology Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "Z" => P×P
local notation "IZ" => 𝓘(ℝ,Z)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
local notation "F" => ℝ×E

theorem actual_native_hofer_smooth_chart_J_at_slice
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) (p s : P) {r b : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b)
    (hs : (s,0)∈q.chart.source) (hp : ι (p+s)∈(extChartAt IE anchor).source)
    (hPoint : q.chart (s,0)=nativeHoferChartedHeightDisk (E:=E) anchor ι height (p+s))
    (hD : fderiv ℝ q.chart (s,0)=nativeHoferChartAdaptedMatrix α R J anchor ι height (p+s)) :
    q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor) (s,0)=nativeHoferBoundaryStandardJ := by
  let C := nativeHoferAmbientCoordinateJ α R J anchor
  let G := nativeHoferTargetExit (E:=E) anchor
  have hJp : C (q.chart (s,0))=nativeHoferChartedCylindricalJ α R J anchor (ι (p+s)) := by
    rw [hPoint]
    exact native_hofer_ambient_coordinate_J_on_target α R J anchor (height,ι (p+s)) ⟨mem_univ _,hp⟩
  apply ContinuousLinearMap.ext
  intro w
  apply (q.derivatives_inverse hs).1.injective
  change fderiv ℝ q.chart (s,0) (q.pulledOperator C (s,0) w)=
    fderiv ℝ q.chart (s,0) (nativeHoferBoundaryStandardJ w)
  rw [q.pulledOperator_intertwines C hs,hJp,hD]
  exact native_hofer_boundary_center_intertwines α R hR J hJ hJ₂ anchor ι height (p+s) hp w

variable [FiniteDimensional ℝ E]

theorem actual_native_hofer_smooth_aligned_native_boundary_chart
    (he : Module.finrank ℝ E=3) (α : Form E M 1) (hα : α.IsSmooth)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) {U K : Set P} (hU : IsOpen U)
    (hι : ContMDiffOn IP IE ∞ ι U) (hMap : MapsTo ι U (extChartAt IE anchor).source)
    (hInj : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (hJc : ContDiffOn ℝ ∞ (fun p=>nativeHoferChartedCylindricalJ α R J anchor (ι p)) U)
    (hK : IsCompact K) (hReg : K⊆nativeCharacteristicRegularPatch α ι U) :
    let Φ := nativeHoferActualSmoothAlignedChart α R J anchor ι height
    let A := nativeHoferChartAdaptedMatrix α R J anchor ι height
    let G := nativeHoferTargetExit (E:=E) anchor
    let Cₐ := nativeHoferAmbientCoordinateJ α R J anchor
    ∃ r b η : ℝ,0<r ∧ 0<b ∧ 0<η ∧ ∀ p∈K,
      ∃ q : NativeHoferControlledOpenBallChart (Φ p) (A p) r b,
        let W := q.chart.trans G
        let C := q.pulledOperator Cₐ
        W.source=ball (0:Z) r ∧
        ContMDiffOn IZ IC ∞ W W.source ∧ ContMDiffOn IC IZ ∞ W.symm W.target ∧
        (∀ s∈ball (0:P) r,p+s∈U ∧ η≤nativeCharacteristicColumnMax α ι (p+s) ∧
          W (s,0)=(height,ι (p+s)) ∧ W.symm (height,ι (p+s))=(s,0)) ∧
        (∀ y∈W.target,(W.symm y).2=0 ↔ y∈(fun s : P=>(height,ι (p+s))) '' ball (0:P) r) ∧
        (ContinuousOn Cₐ G.source→ContinuousOn C W.source) ∧
        (∀ z∈W.source,∀ v,C z (C z v)=-v) ∧
        (∀ z∈W.source,z.2=0→C z=nativeHoferBoundaryStandardJ ∧ nativeHoferBoundaryAnticommutes (C z)) := by
  let G := nativeHoferTargetExit (E:=E) anchor
  let Cₐ := nativeHoferAmbientCoordinateJ α R J anchor
  obtain ⟨r,b,η,hr,hb,hη,hAll⟩ := actual_native_hofer_smooth_aligned_uniform_ball_chart he α hα
    R hR J hJ hJ₂ anchor ι height hU hι hMap hInj hJc hK hReg
  refine ⟨r,b,η,hr,hb,hη,fun p hp=>?_⟩
  obtain ⟨q,hIm,hData⟩ := hAll p hp
  let W := q.chart.trans G
  let C := q.pulledOperator Cₐ
  have hWsource : W.source=q.chart.source := by
    change (q.chart.trans G).source=q.chart.source
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_eq_left.mpr hIm
  have hW : W.source=ball (0:Z) r := hWsource.trans q.source_eq
  have hF : ContMDiffOn IZ IC ∞ W W.source := by
    rw [show (W : Z→ℝ×M)=G∘q.chart from rfl,hWsource]
    exact (native_hofer_target_exit_contMDiffOn anchor).comp q.smooth_forward.contMDiffOn hIm
  have hInv : ContMDiffOn IC IZ ∞ W.symm W.target := by
    have hT : W.target=G.target∩G.symm ⁻¹' q.chart.target := OpenPartialHomeomorph.trans_target q.chart G
    rw [show (W.symm : ℝ×M→Z)=q.chart.symm∘G.symm from rfl,hT]
    exact q.smooth_inverse.contMDiffOn.comp
      ((native_hofer_target_exit_inverse_contMDiffOn anchor).mono inter_subset_left) (fun _ y=>y.2)
  have hPlane (s : P) (hs : s∈ball (0:P) r) : (s,0)∈W.source := by
    rw [hW,mem_ball_zero_iff,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
    exact mem_ball_zero_iff.mp hs
  have hReal (s : P) (hs : s∈ball (0:P) r) :
      p+s∈U ∧ η≤nativeCharacteristicColumnMax α ι (p+s) ∧
      W (s,0)=(height,ι (p+s)) ∧ W.symm (height,ι (p+s))=(s,0) := by
    obtain ⟨hS,hMargin,hPoint,_⟩ := hData s hs
    have hEq : W (s,0)=(height,ι (p+s)) := by
      change G (q.chart (s,0))=(height,ι (p+s))
      rw [hPoint]
      exact native_hofer_target_exit_actual_height_disk anchor ι height (p+s) (hMap hS)
    exact ⟨hS,hMargin,hEq,hEq ▸ W.left_inv (hPlane s hs)⟩
  have hPullCont (hAmb : ContinuousOn Cₐ G.source) : ContinuousOn C W.source := by
    have hSub : q.chart.target⊆G.source := by
      intro y hy
      simpa only [q.chart.right_inv hy] using hIm (q.chart.map_target hy)
    rw [hWsource]
    exact q.pulledOperator_continuousOn Cₐ (hAmb.mono hSub)
  have hSq (z : Z) (hz : z∈W.source) (v : Z) : C z (C z v)=-v := by
    have hq : z∈q.chart.source := hWsource ▸ hz
    exact q.pulledOperator_square Cₐ hq
      (native_hofer_charted_cylinder_J_square α R hR J hJ hJ₂ anchor (G (q.chart z)).2
        (G.map_source (hIm hq)).2) v
  refine ⟨q,hW,hF,hInv,hReal,?_,hPullCont,hSq,?_⟩
  · intro y hy
    constructor
    · intro h0
      let s := (W.symm y).1
      have hz : W.symm y∈ball (0:Z) r := hW ▸ W.map_target hy
      have hs : s∈ball (0:P) r :=
        mem_ball_zero_iff.mpr ((norm_fst_le (W.symm y)).trans_lt (mem_ball_zero_iff.mp hz))
      have hp : (s,0)=W.symm y := Prod.ext rfl h0.symm
      refine ⟨s,hs,?_⟩
      have hh := (hReal s hs).2.2.1
      rw [hp,W.right_inv hy] at hh
      exact hh.symm
    · rintro ⟨s,hs,rfl⟩
      exact congrArg Prod.snd (hReal s hs).2.2.2
  · intro z hz hz0
    let s := z.1
    have hs : s∈ball (0:P) r :=
      mem_ball_zero_iff.mpr ((norm_fst_le z).trans_lt (mem_ball_zero_iff.mp (hW ▸ hz)))
    have hPair : (s,0)=z := Prod.ext rfl hz0.symm
    obtain ⟨hSU,_,hPoint,hDiff⟩ := hData s hs
    have hBase : (s,0)∈q.chart.source := hWsource ▸ hPlane s hs
    have hAligned : C (s,0)=nativeHoferBoundaryStandardJ :=
      actual_native_hofer_smooth_chart_J_at_slice α R hR J hJ hJ₂ anchor ι height p s q hBase
        (hMap hSU) hPoint hDiff
    have hzJ : C z=nativeHoferBoundaryStandardJ := hPair ▸ hAligned
    refine ⟨hzJ,?_⟩
    change nativeHoferBoundaryAnticommutes (C z)
    rw [hzJ]
    exact native_hofer_target_conjugation_anticommutes

#print axioms actual_native_hofer_smooth_chart_J_at_slice
#print axioms actual_native_hofer_smooth_aligned_native_boundary_chart
end CannasHarness.Smooth.Ch11HoferNativeBoundary
