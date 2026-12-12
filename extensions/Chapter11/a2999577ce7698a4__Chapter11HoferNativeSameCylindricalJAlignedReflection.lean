import CannasHarness.Chapter11HoferNativeSmoothAlignedChartCRBridge

/-! End-to-end genuine chart and reflection interface for the same
given native cylindrical J. Its actual horizontal action is the only
remaining smoothness premise. A supplied native curve must still lie
in the chart, have the stated original disk trace, and solve CR. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 690000
noncomputable section
open Set Metric Function Manifold
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "Z" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IZ" => 𝓘(ℝ,Z)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
local notation "F" => ℝ×E

theorem actual_native_hofer_same_cylindrical_J_smooth_aligned_reflection
    (he : Module.finrank ℝ E=3) (α : Form E M 1) (hα : α.IsSmooth)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) {U K : Set P} (hU : IsOpen U)
    (hι : ContMDiffOn IP IE ∞ ι U) (hMap : MapsTo ι U (extChartAt IE anchor).source)
    (hInj : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (hHor : ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α R J anchor) (extChartAt IE anchor).target)
    (hK : IsCompact K) (hReg : K⊆nativeCharacteristicRegularPatch α ι U) :
    let G := nativeHoferTargetExit (E:=E) anchor
    let Cₐ := nativeHoferAmbientCoordinateJ α R J anchor
    ContDiffOn ℝ ∞ Cₐ G.source ∧
    ∃ r b η : ℝ,0<r ∧ 0<b ∧ 0<η ∧ ∀ p∈K,
      ∃ q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α R J anchor ι height p)
        (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b,
        let W := q.chart.trans G
        let C := q.pulledOperator Cₐ
        let RealBranch := (fun s : P=>(height,ι (p+s))) '' ball (0:P) r
        W.source=ball (0:Z) r ∧ ContMDiffOn IZ IC ∞ W W.source ∧ ContMDiffOn IC IZ ∞ W.symm W.target ∧
        ContinuousOn C W.source ∧
        (∀ y∈W.target,(W.symm y).2=0 ↔ y∈RealBranch) ∧
        (∀ z∈W.source,z.2=0→C z=nativeHoferBoundaryStandardJ) ∧
        ∀ (u : P→M) (a : P→ℝ) (Ω : Set P),
          IsOpen Ω→MapsTo nativeHoferSourceMirror Ω Ω→
          ContDiffOn ℝ 1 a (Ω∩nativeHoferCRClosedLeft)→
          ContMDiffOn IP IE 1 u (Ω∩nativeHoferCRClosedLeft)→
          MapsTo (fun z=>(a z,u z)) (Ω∩nativeHoferCRClosedLeft) W.target→
          (∀ z∈Ω,z.1=0→(a z,u z)∈RealBranch)→
          (∀ z∈Ω∩nativeHoferCROpenLeft,CylindricalCRAt α R (J (u z)) u a z)→
          let v := fun z : P=>W.symm (a z,u z)
          let f := nativeHoferEvenOddExtension v
          let Cref := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
          ContDiffOn ℝ 1 f Ω ∧ MapsTo f Ω W.source ∧ ContMDiffOn IP IC 1 (W∘f) Ω ∧
            EqOn (W∘f) (fun z=>(a z,u z)) (Ω∩nativeHoferCRClosedLeft) ∧
            ContinuousOn Cref Ω ∧
            ∀ z∈Ω,fderiv ℝ f z domainT=Cref z (fderiv ℝ f z domainS) := by
  have hAmb := actual_native_hofer_cylindrical_J_smooth_of_horizontal_action α hα R J anchor hHor
  have hDisk := actual_native_hofer_charted_disk_J_smooth_of_ambient α R J anchor ι height hι hMap hAmb
  refine ⟨hAmb,?_⟩
  obtain ⟨r,b,η,hr,hb,hη,hCharts⟩ := actual_native_hofer_smooth_aligned_native_boundary_chart he α hα R hR
    J hJ hJ₂ anchor ι height hU hι hMap hInj hDisk hK hReg
  refine ⟨r,b,η,hr,hb,hη,fun p hp=>?_⟩
  obtain ⟨q,hWs,hF,hInv,_hSlice,hBranch,hC,hSquare,hStd⟩ := hCharts p hp
  have hCont := hC hAmb.continuousOn
  refine ⟨q,hWs,hF,hInv,hCont,hBranch,fun z hz hg=>(hStd z hz hg).1,?_⟩
  intro u a Ω hΩ hMirror ha hv hIm hEdge hCR
  have hTrace (z : P) (hz : z∈Ω) (h0 : z.1=0) :
      ((q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).symm (a z,u z)).2=0 :=
    (hBranch _ (hIm ⟨hz,le_of_eq h0⟩)).mpr (hEdge z hz h0)
  exact actual_native_hofer_smooth_aligned_chart_reflects_native_curve α R hR J hJ anchor ι height p q
    ⟨hWs,hF,hInv,hCont,hSquare,fun z hz h0=>(hStd z hz h0).1⟩ u a hΩ hMirror ha hv hIm hTrace hCR

#print axioms actual_native_hofer_same_cylindrical_J_smooth_aligned_reflection
end CannasHarness.Smooth.Ch11HoferNativeBoundary
