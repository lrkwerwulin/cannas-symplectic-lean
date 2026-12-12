import CannasHarness.Chapter11HoferNativeSmoothAlignedRealSlice

/-! Check the actual varying-normal formula, literal pulled
coefficient, true smooth inverse and exact standard form on every
real point of a common ball, under explicit ambient smoothness. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 620000
noncomputable section
open Set Metric Function Manifold
open scoped Manifold ContDiff Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "Z" => P×P
local notation "IZ" => 𝓘(ℝ,Z)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
local notation "F" => ℝ×E

theorem raw_actual_native_hofer_smooth_aligned_real_slice
    (he : Module.finrank ℝ E=3) (α : Form E M 1) (hα : α.IsSmooth)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) {U K : Set P} (hU : IsOpen U)
    (hι : ContMDiffOn IP IE ∞ ι U) (hMap : MapsTo ι U (extChartAt IE anchor).source)
    (hInj : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (hAmb : ContDiffOn ℝ ∞ (nativeHoferAmbientCoordinateJ α R J anchor)
      (nativeHoferTargetExit (E:=E) anchor).source)
    (hK : IsCompact K) (hReg : K⊆nativeCharacteristicRegularPatch α ι U) :
    let H := fun x : P=>(height,extChartAt IE anchor (ι x))
    let G := nativeHoferTargetExit (E:=E) anchor
    let Cₐ := nativeHoferAmbientCoordinateJ α R J anchor
    ∃ r b η : ℝ,0<r ∧ 0<b ∧ 0<η ∧ ∀ p∈K,
      ∃ q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α R J anchor ι height p)
        (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b,
        let W := q.chart.trans G
        let C := q.pulledOperator Cₐ
        W.source=ball (0:Z) r ∧
        (∀ z∈W.source,q.chart z=H (p+z.1)+
          nativeHoferChartedCylindricalJ α R J anchor (ι (p+z.1)) (fderiv ℝ H (p+z.1) z.2)) ∧
        ContMDiffOn IZ IC ∞ W W.source ∧ ContMDiffOn IC IZ ∞ W.symm W.target ∧
        closedBall (q.chart 0) ((b/2)*(r/2))⊆q.chart.target ∧
        (∀ y∈q.chart.target,‖fderiv ℝ q.chart.symm y‖≤(b/2)⁻¹) ∧
        (∀ y∈W.target,(W.symm y).2=0 ↔ y∈(fun s : P=>(height,ι (p+s))) '' ball (0:P) r) ∧
        ContinuousOn C W.source ∧
        (∀ z∈W.source,z.2=0→∀ w : Z,C z w=(-w.2,w.1)) := by
  have hJC := actual_native_hofer_charted_disk_J_smooth_of_ambient α R J anchor ι height hι hMap hAmb
  obtain ⟨r,b,η,hr,hb,hη,hAll⟩ := actual_native_hofer_smooth_aligned_native_boundary_chart he α hα
    R hR J hJ hJ₂ anchor ι height hU hι hMap hInj hJC hK hReg
  refine ⟨r,b,η,hr,hb,hη,fun p hp=>?_⟩
  obtain ⟨q,hW,hFW,hInv,_hReal,hBranch,hC,_hSquare,hExact⟩ := hAll p hp
  have hTarget : closedBall (q.chart 0) ((b/2)*(r/2))⊆q.chart.target := by
    rw [q.map_eq]
    exact q.definite_target
  refine ⟨q,hW,fun z _=>?_,hFW,hInv,hTarget,q.inverse_derivative_bound,hBranch,hC hAmb.continuousOn,?_⟩
  · exact congrArg (fun f : Z→F=>f z) q.map_eq
  · intro z hz hz0 w
    exact (congrArg (fun L : Z→L[ℝ]Z=>L w) (hExact z hz hz0).1).trans
      (native_hofer_boundary_standard_J_apply w)

#print axioms raw_actual_native_hofer_smooth_aligned_real_slice
