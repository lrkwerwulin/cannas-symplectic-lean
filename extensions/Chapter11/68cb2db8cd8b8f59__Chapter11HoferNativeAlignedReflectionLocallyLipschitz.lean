import CannasHarness.Chapter11HoferNativeReflectedCoefficientBranches

/-! The coefficient of the genuinely reflected native curve is
locally Lipschitz in the same nonlinear chart. Original left CR,
actual disk trace and the same horizontal smoothness are retained.
There is no assertion that the right side satisfies the old J,
that the coefficient is C¹ across the axis, or of elliptic gain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14500000
set_option synthInstance.maxHeartbeats 720000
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

theorem actual_native_hofer_same_J_aligned_reflection_has_lipschitz_coefficients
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
    ∃ r b η : ℝ,0<r ∧ 0<b ∧ 0<η ∧ ∀ p∈K,
      ∃ q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α R J anchor ι height p)
        (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b,
        let W := q.chart.trans G
        let C := q.pulledOperator Cₐ
        let RealBranch := (fun s : P=>(height,ι (p+s))) '' ball (0:P) r
        W.source=ball (0:Z) r ∧ ContMDiffOn IZ IC ∞ W W.source ∧ ContMDiffOn IC IZ ∞ W.symm W.target ∧
        ContDiffOn ℝ ∞ C W.source ∧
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
            NativeHoferReflectedCoefficientLipschitz C v Ω ∧
            ∀ z∈Ω,fderiv ℝ f z domainT=Cref z (fderiv ℝ f z domainS) := by
  obtain ⟨hAmb,r,b,η,hr,hb,hη,hCharts⟩ := actual_native_hofer_same_cylindrical_J_smooth_aligned_reflection
    he α hα R hR J hJ hJ₂ anchor ι height hU hι hMap hInj hHor hK hReg
  refine ⟨r,b,η,hr,hb,hη,fun p hp=>?_⟩
  obtain ⟨q,hWs,hFW,hIW,_hCc,hBranch,hStd,hCurve⟩ := hCharts p hp
  let W := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
  let RealBranch := (fun s : P=>(height,ι (p+s))) '' ball (0:P) r
  have hQSource : W.source=q.chart.source := hWs.trans q.source_eq.symm
  have hCH : ContDiffOn ℝ ∞ C W.source := hQSource.symm ▸
    actual_native_hofer_pulled_cylindrical_J_contDiffOn q α R J anchor hAmb hQSource
  refine ⟨q,hWs,hFW,hIW,hCH,hBranch,hStd,?_⟩
  intro u a Ω hΩ hMirror ha hu hIm hEdge hCR
  obtain ⟨hF,hFmap,hNative,hEq,_hCref,hEqCR⟩ := hCurve u a Ω hΩ hMirror ha hu hIm hEdge hCR
  let v : P→Z := fun z=>W.symm (a z,u z)
  have hTrace (z : P) (hz : z∈Ω) (h₀ : z.1=0) : (v z).2=0 :=
    (hBranch _ (hIm ⟨hz,h₀.le⟩)).mpr (hEdge z hz h₀)
  have hB : NativeHoferReflectedCoefficientLipschitz C v Ω :=
    actual_native_hofer_reflected_coefficient_lipschitz C v hΩ (hWs ▸ hCH)
      (fun w hw h₀=>hStd w (hWs.symm ▸ hw) h₀) hTrace hF (fun z hz=>hWs ▸ hFmap hz)
  exact ⟨hF,hFmap,hNative,hEq,hB,hEqCR⟩

#print axioms actual_native_hofer_same_J_aligned_reflection_has_lipschitz_coefficients
end CannasHarness.Smooth.Ch11HoferNativeBoundary
