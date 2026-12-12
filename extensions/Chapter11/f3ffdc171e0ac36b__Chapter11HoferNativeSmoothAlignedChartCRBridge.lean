import CannasHarness.Chapter11HoferNativeActualCylindricalJSmooth

/-! In the actual varying smooth chart, the genuine native CR
equation gives the actual coordinate equation. Exact alignment from
the whole-slice theorem, rather than a separate assumed boundary
alignment of the coefficient, enables conditional C¹ reflection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13500000
set_option synthInstance.maxHeartbeats 680000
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
local notation "F" => ℝ×E

theorem actual_native_hofer_smooth_aligned_chart_CR_iff
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P) {r b : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b)
    (u : P→M) (a : P→ℝ) (z : P) (hu : MDifferentiableAt IP IE u z) (ha : DifferentiableAt ℝ a z)
    (hIm : (a z,u z)∈(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).target) :
    let W := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let v := fun w : P=>W.symm (a w,u w)
    let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
    CylindricalCRAt α R (J (u z)) u a z ↔ fderiv ℝ v z domainT=C (v z) (fderiv ℝ v z domainS) := by
  let G := nativeHoferTargetExit (E:=E) anchor
  let W := q.chart.trans G
  let v : P→Z := fun w=>W.symm (a w,u w)
  let y := (a z,u z)
  let x := v z
  let L := mfderiv IP IC (fun w : P=>(a w,u w)) z
  let T := fderiv ℝ q.chart.symm (G.symm y)
  let B := nativeHoferTargetChartProduct (E:=E) anchor (u z)
  let j := nativeCylindricalJAt α R J (u z)
  let Cₐ := nativeHoferAmbientCoordinateJ α R J anchor
  let C := q.pulledOperator Cₐ
  have hy₁ : y∈G.target := hIm.1
  have hy₂ : G.symm y∈q.chart.target := hIm.2
  have hp : u z∈(extChartAt IE anchor).source := hy₁.2
  have hx : x∈q.chart.source := q.chart.map_target hy₂
  have hxy : q.chart x=G.symm y := q.chart.right_inv hy₂
  have hG : HasFDerivAt (fun w=>G.symm (a w,u w)) (B.comp L) z :=
    actual_native_hofer_exit_inverse_lift_hasFDerivAt anchor u a z hu ha hp
  have hS := ((q.smooth_inverse (G.symm y) hy₂).contDiffAt (q.chart.open_target.mem_nhds hy₂)).differentiableAt (by simp)
  have hD : fderiv ℝ v z=T.comp (B.comp L) := (hS.hasFDerivAt.comp z hG).fderiv
  let Q := fderiv ℝ q.chart x
  have hInv : LeftInverse Q T := by
    change LeftInverse Q (fderiv ℝ q.chart.symm (G.symm y))
    rw [←hxy]
    exact (q.derivatives_inverse hx).2
  have hQD (w : P) : Q (fderiv ℝ v z w)=B (L w) := by
    rw [hD]
    exact hInv (B (L w))
  have hJχ : Cₐ (q.chart x)=nativeHoferChartedCylindricalJ α R J anchor (u z) := by
    rw [hxy]
    exact native_hofer_ambient_coordinate_J_on_target α R J anchor y hy₁
  have hQR : Q (C x (fderiv ℝ v z domainS))=B (j (L domainS)) := by
    change fderiv ℝ q.chart x (q.pulledOperator Cₐ x (fderiv ℝ v z domainS))=_
    rw [q.pulledOperator_intertwines Cₐ hx,hJχ]
    change nativeHoferChartedCylindricalJ α R J anchor (u z) (Q (fderiv ℝ v z domainS))=_
    rw [hQD]
    exact actual_native_hofer_chart_conjugates_cylinder_J α R J anchor (u z) hp _
  refine (actual_native_symplectization_CR_iff_product_equation α R hR J hJ u a z hu ha).trans ?_
  change L domainT=j (L domainS) ↔ fderiv ℝ v z domainT=C x (fderiv ℝ v z domainS)
  have hQi : Injective Q := (q.derivatives_inverse hx).1.injective
  have hBi : Injective B := (actual_native_hofer_chart_product_left_inverse anchor (u z) hp).injective
  constructor
  · intro h
    apply hQi
    rw [hQD,hQR,h]
  · intro h
    apply hBi
    calc
      _=Q (fderiv ℝ v z domainT) := (hQD domainT).symm
      _=Q (C x (fderiv ℝ v z domainS)) := congrArg Q h
      _=_ := hQR

/-- Use the actual uniform smooth chart package with a given native
C¹ curve. The native real trace and closed-side image and equation
remain hypotheses; exact edge alignment is supplied by the chart. -/
theorem actual_native_hofer_smooth_aligned_chart_reflects_native_curve
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P) {r b : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b)
    (hChart : let W := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
              let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
              W.source=ball (0:Z) r ∧ ContMDiffOn IZ IC ∞ W W.source ∧ ContMDiffOn IC IZ ∞ W.symm W.target ∧
              ContinuousOn C W.source ∧ (∀ z∈W.source,∀ w : Z,C z (C z w)=-w) ∧
              (∀ z∈W.source,z.2=0→C z=nativeHoferBoundaryStandardJ))
    (u : P→M) (a : P→ℝ) {Ω : Set P} (hΩ : IsOpen Ω) (hMirror : MapsTo nativeHoferSourceMirror Ω Ω)
    (hA : ContDiffOn ℝ 1 a (Ω∩nativeHoferCRClosedLeft))
    (hV : ContMDiffOn IP IE 1 u (Ω∩nativeHoferCRClosedLeft))
    (hIm : MapsTo (fun z=>(a z,u z)) (Ω∩nativeHoferCRClosedLeft)
      (q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).target)
    (hTrace : ∀ z∈Ω,z.1=0→((q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).symm (a z,u z)).2=0)
    (hCR : ∀ z∈Ω∩nativeHoferCROpenLeft,CylindricalCRAt α R (J (u z)) u a z) :
    let W := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let v := fun z : P=>W.symm (a z,u z)
    let B := fun z : P=>q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor) (v z)
    let f := nativeHoferEvenOddExtension v
    let C := nativeHoferVariableCoefficientExtension B
    ContDiffOn ℝ 1 f Ω ∧ MapsTo f Ω W.source ∧ ContMDiffOn IP IC 1 (W∘f) Ω ∧
      EqOn (W∘f) (fun z=>(a z,u z)) (Ω∩nativeHoferCRClosedLeft) ∧
      ContinuousOn C Ω ∧
      ∀ z∈Ω,fderiv ℝ f z domainT=C z (fderiv ℝ f z domainS) := by
  let G := nativeHoferTargetExit (E:=E) anchor
  let W := q.chart.trans G
  let v : P→Z := fun z=>W.symm (a z,u z)
  let Jc := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
  let B : P→(Z→L[ℝ]Z) := fun z=>Jc (v z)
  let L := Ω∩nativeHoferCRClosedLeft
  obtain ⟨hWs,hFore,hBack,hC,hC2,hStd⟩ := hChart
  have hLift : ContMDiffOn IP IC 1 (fun z : P=>(a z,u z)) L := hA.contMDiffOn.prodMk hV
  have hv : ContDiffOn ℝ 1 v L := (((hBack.of_le (by simp)).comp hLift hIm).contDiffOn)
  have hVmap : MapsTo v L W.source := fun _ hz=>W.map_target (hIm hz)
  have hB : ContinuousOn B L := hC.comp hv.continuousOn hVmap
  have hBsq (z : P) (hz : z∈L) (w : Z) : B z (B z w)=-w := hC2 (v z) (hVmap hz) w
  have hEdge (z : P) (hz : z∈Ω) (h0 : z.1=0) : nativeHoferBoundaryAnticommutes (B z) := by
    change nativeHoferBoundaryAnticommutes (Jc (v z))
    rw [show Jc (v z)=nativeHoferBoundaryStandardJ from
      hStd (v z) (hVmap ⟨hz,le_of_eq h0⟩) (hTrace z hz h0)]
    exact native_hofer_target_conjugation_anticommutes
  have hLocal (z : P) (hz : z∈Ω∩nativeHoferCROpenLeft) :
      fderiv ℝ v z domainT=B z (fderiv ℝ v z domainS) := by
    have hzL : z∈L := ⟨hz.1,show z.1≤0 from (show z.1<0 from hz.2).le⟩
    have hN : L∈𝓝 z := inter_mem (hΩ.mem_nhds hz.1)
      (mem_of_superset (native_hofer_CR_open_left_isOpen.mem_nhds hz.2)
        (fun w hw=>show w.1≤0 from (show w.1<0 from hw).le))
    have hu := ((hV z hzL).contMDiffAt hN).mdifferentiableAt (by norm_num)
    have ha := ((hA z hzL).contDiffAt hN).differentiableAt (by norm_num)
    exact (actual_native_hofer_smooth_aligned_chart_CR_iff α R hR J hJ anchor ι height p q u a z
      hu ha (hIm hzL)).mp (hCR z hz)
  obtain ⟨hF,hFL,_hParity,hCont,_hCL,_hCQ,_hSq,hEquation⟩ :=
    actual_native_hofer_aligned_variable_real_boundary_reflection v B hΩ hMirror hTrace hv hB hBsq hEdge hLocal
  let f := nativeHoferEvenOddExtension v
  have hIn : MapsTo f Ω W.source := by
    intro z hz
    by_cases h : z.1≤0
    · rw [show f z=v z from native_hofer_even_odd_left v h]
      exact hVmap ⟨hz,h⟩
    · have hx : 0≤z.1 := (lt_of_not_ge h).le
      have hp : nativeHoferSourceMirror z∈L :=
        native_hofer_source_mirror_maps_closed_pieces hMirror ⟨hz,hx⟩
      have hr : v (nativeHoferSourceMirror z)∈ball (0:Z) r := hWs ▸ hVmap hp
      rw [show f z=nativeHoferTargetConjugation (v (nativeHoferSourceMirror z)) from
        native_hofer_even_odd_right v hTrace hz hx,hWs,mem_ball_zero_iff,
        native_hofer_target_conjugation_norm_apply]
      exact mem_ball_zero_iff.mp hr
  have hNative : ContMDiffOn IP IC 1 (W∘f) Ω := (hFore.of_le (by simp)).comp hF.contMDiffOn hIn
  have hEq : EqOn (W∘f) (fun z=>(a z,u z)) L := by
    intro z hz
    change W (f z)=(a z,u z)
    rw [show f z=v z from hFL hz]
    exact W.right_inv (hIm hz)
  exact ⟨hF,hIn,hNative,hEq,hCont,hEquation⟩

#print axioms actual_native_hofer_smooth_aligned_chart_CR_iff
#print axioms actual_native_hofer_smooth_aligned_chart_reflects_native_curve
end CannasHarness.Smooth.Ch11HoferNativeBoundary
