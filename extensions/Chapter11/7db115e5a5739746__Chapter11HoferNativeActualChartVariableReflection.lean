import CannasHarness.Chapter11HoferNativeVariableRealBoundaryC1Reflection

/-! Apply the conditional reflection to the original native curve
through the actual nonlinear real-boundary chart. The reflected
coefficient is indexed by the source; the reflected native curve
on the other side is not asserted to be holomorphic for original J. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 660000
noncomputable section
open Set Filter Function Metric Manifold
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "Z" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IZ" => 𝓘(ℝ,Z)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE

theorem actual_native_hofer_boundary_chart_aligned_variable_reflection
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P) {r b : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferFrozenNormalChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b)
    (hAmb : ContinuousOn (nativeHoferAmbientCoordinateJ α R J anchor)
      (nativeHoferTargetExit (E:=E) anchor).source)
    (hMap : MapsTo q.chart q.chart.source (nativeHoferTargetExit (E:=E) anchor).source)
    (u : P→M) (a : P→ℝ) {U : Set P} (hU : IsOpen U)
    (hMirror : MapsTo nativeHoferSourceMirror U U)
    (hA : ContDiffOn ℝ 1 a (U∩nativeHoferCRClosedLeft))
    (hV : ContMDiffOn IP IE 1 u (U∩nativeHoferCRClosedLeft))
    (hIm : MapsTo (fun z=>(a z,u z)) (U∩nativeHoferCRClosedLeft)
      (q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).target)
    (hTrace : ∀ z∈U,z.1=0→
      ((q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).symm (a z,u z)).2=0)
    (hEdge : ∀ z∈U,z.1=0→
      nativeHoferBoundaryAnticommutes
        (q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
          ((q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).symm (a z,u z))))
    (hCR : ∀ z∈U∩nativeHoferCROpenLeft,CylindricalCRAt α R (J (u z)) u a z) :
    let G := nativeHoferTargetExit (E:=E) anchor
    let W := q.chart.trans G
    let v := fun z : P=>W.symm (a z,u z)
    let B := fun z : P=>q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor) (v z)
    let f := nativeHoferEvenOddExtension v
    let C := nativeHoferVariableCoefficientExtension B
    ContDiffOn ℝ 1 f U ∧ MapsTo f U W.source ∧ ContMDiffOn IP IC 1 (W∘f) U ∧
      EqOn (W∘f) (fun z=>(a z,u z)) (U∩nativeHoferCRClosedLeft) ∧
      ContinuousOn C U ∧ EqOn C B (U∩nativeHoferCRClosedLeft) ∧
      EqOn C (fun z=>nativeHoferReflectedCoefficient (B (nativeHoferSourceMirror z))) (U∩nativeHoferCRClosedRight) ∧
      (∀ z∈U,∀ w,C z (C z w)=-w) ∧
      ∀ z∈U,fderiv ℝ f z domainT=C z (fderiv ℝ f z domainS) := by
  let G := nativeHoferTargetExit (E:=E) anchor
  let W := q.chart.trans G
  let v : P→Z := fun z=>W.symm (a z,u z)
  let B : P→(Z→L[ℝ]Z) := fun z=>q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor) (v z)
  let L := U∩nativeHoferCRClosedLeft
  have hWs : W.source=q.chart.source := by
    change (q.chart.trans G).source=q.chart.source
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_eq_left.mpr hMap
  have hBack : ContMDiffOn IC IZ ∞ W.symm W.target := by
    have hT : W.target=G.target∩G.symm ⁻¹' q.chart.target := OpenPartialHomeomorph.trans_target q.chart G
    rw [show (W.symm : ℝ×M→Z)=q.chart.symm∘G.symm from rfl,hT]
    exact q.smooth_inverse.contMDiffOn.comp
      ((native_hofer_target_exit_inverse_contMDiffOn anchor).mono inter_subset_left) (fun _ y=>y.2)
  have hFore : ContMDiffOn IZ IC ∞ W W.source := by
    rw [hWs,show (W : Z→ℝ×M)=G∘q.chart from rfl]
    exact (native_hofer_target_exit_contMDiffOn anchor).comp q.smooth_forward.contMDiffOn hMap
  have hLift : ContMDiffOn IP IC 1 (fun z : P=>(a z,u z)) L := hA.contMDiffOn.prodMk hV
  have hv : ContDiffOn ℝ 1 v L := (((hBack.of_le (by simp)).comp hLift hIm).contDiffOn)
  have hVmap : MapsTo v L q.chart.source := fun _ hz=>hWs ▸ W.map_target (hIm hz)
  have hB : ContinuousOn B L :=
    (actual_native_hofer_boundary_coordinate_J_continuousOn α R J anchor ι height p q hAmb hMap).comp
      hv.continuousOn hVmap
  have hBsq (z : P) (hz : z∈L) (w : Z) : B z (B z w)=-w := by
    have hz' := hVmap hz
    exact actual_native_hofer_boundary_coordinate_J_square α R hR J hJ hJ₂ anchor ι height p q hz' (hMap hz') w
  have hLocal (z : P) (hz : z∈U∩nativeHoferCROpenLeft) :
      fderiv ℝ v z domainT=B z (fderiv ℝ v z domainS) := by
    have hzL : z∈L := ⟨hz.1,show z.1≤0 from (show z.1<0 from hz.2).le⟩
    have hN : L∈𝓝 z := inter_mem (hU.mem_nhds hz.1)
      (mem_of_superset (native_hofer_CR_open_left_isOpen.mem_nhds hz.2)
        (fun w hw=>show w.1≤0 from (show w.1<0 from hw).le))
    have hu := ((hV z hzL).contMDiffAt hN).mdifferentiableAt (by norm_num)
    have ha := ((hA z hzL).contDiffAt hN).differentiableAt (by norm_num)
    exact (actual_native_hofer_real_boundary_coordinate_CR_iff α R hR J hJ anchor ι height p q u a z
      hu ha (hIm hzL)).2.2.mp (hCR z hz)
  obtain ⟨hF,hFL,_hParity,hC,hCL,hCQ,hSq,hEquation⟩ :=
    actual_native_hofer_aligned_variable_real_boundary_reflection v B hU hMirror hTrace hv hB hBsq hEdge hLocal
  let f := nativeHoferEvenOddExtension v
  have hIn : MapsTo f U W.source := by
    intro z hz
    rw [hWs]
    by_cases h : z.1≤0
    · rw [show f z=v z from native_hofer_even_odd_left v h]
      exact hVmap ⟨hz,h⟩
    · have hx : 0≤z.1 := (lt_of_not_ge h).le
      have hp : nativeHoferSourceMirror z∈L :=
        native_hofer_source_mirror_maps_closed_pieces hMirror ⟨hz,hx⟩
      have hr : v (nativeHoferSourceMirror z)∈ball (0:Z) r := q.source_eq ▸ hVmap hp
      rw [show f z=nativeHoferTargetConjugation (v (nativeHoferSourceMirror z)) from
        native_hofer_even_odd_right v hTrace hz hx,q.source_eq,mem_ball_zero_iff,
        native_hofer_target_conjugation_norm_apply]
      exact mem_ball_zero_iff.mp hr
  have hNative : ContMDiffOn IP IC 1 (W∘f) U := (hFore.of_le (by simp)).comp hF.contMDiffOn hIn
  have hEq : EqOn (W∘f) (fun z=>(a z,u z)) L := by
    intro z hz
    change W (f z)=(a z,u z)
    rw [show f z=v z from hFL hz]
    exact W.right_inv (hIm hz)
  exact ⟨hF,hIn,hNative,hEq,hC,hCL,hCQ,hSq,hEquation⟩

#print axioms actual_native_hofer_boundary_chart_aligned_variable_reflection
end CannasHarness.Smooth.Ch11HoferNativeBoundary
