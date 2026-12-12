import CannasHarness.Chapter11HoferNativeActualNonlinearBoundaryChart

/-! Independent literal check of the genuine symplectization
chart, the frozen normal formula, and the actual inverse
Fréchet norm on the coordinate target. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11800000
noncomputable section
open Set Function Metric Manifold
open scoped Manifold ContDiff Topology
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => ℝ×ℝ
local notation "Z" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IZ" => 𝓘(ℝ,Z)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod IR IE
local notation "F" => ℝ×E

theorem actual_hofer_native_regular_open_target_boundary_chart_raw
    (he : Module.finrank ℝ E=3) (α : Form E M 1) (hα : α.IsSmooth)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E)
    (hJ : ∀ q w,Form.eval₁ α q w=0→Form.eval₁ α q (J q w)=0)
    (hJ₂ : ∀ q w,Form.eval₁ α q w=0→J q (J q w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) {U K : Set P}
    (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hMaps : MapsTo ι U (extChartAt IE anchor).source)
    (hInj : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (hJc : ContinuousOn (fun p=>nativeHoferChartedCylindricalJ α R J anchor (ι p)) K)
    (hK : IsCompact K)
    (hReg : ∀ p∈K,p∈U ∧ ∃ v : P,Form.eval₁ α (ι p) (mfderiv IP IE ι p v)≠0) :
    ∃ r b ε : ℝ,0<r ∧ 0<b ∧ 0<ε ∧ ∀ p∈K,
      let H (x : P) := (height,extChartAt IE anchor (ι x))
      let B := nativeHoferChartedCylindricalJ α R J anchor (ι p)
      let Φ (v : Z) := H (p+v.1)+B (fderiv ℝ H p v.2)
      ∃ (e : OpenPartialHomeomorph Z F) (W : OpenPartialHomeomorph Z (ℝ×M)),
        (e : Z→F)=Φ ∧
        e.source=ball 0 r ∧ W.source=ball 0 r ∧
        closedBall (H p) ((b/2)*(r/2))⊆e.target ∧
        (∀ y∈e.target,‖fderiv ℝ e.symm y‖≤(b/2)⁻¹) ∧
        ContMDiffOn IZ IC ∞ W W.source ∧ ContMDiffOn IC IZ ∞ W.symm W.target ∧
        (∀ s∈ball (0:P) r,
          p+s∈U ∧ ε≤max |Form.eval₁ α (ι (p+s)) (mfderiv IP IE ι (p+s) (1,0))|
            |Form.eval₁ α (ι (p+s)) (mfderiv IP IE ι (p+s) (0,1))| ∧
          W (s,0)=(height,ι (p+s)) ∧ W.symm (height,ι (p+s))=(s,0)) ∧
        ∀ y∈W.target,(W.symm y).2=0 ↔ y∈(fun s : P=>(height,ι (p+s))) '' ball 0 r := by
  obtain ⟨r,b,ε,hr,hb,hε,h⟩ := actual_native_hofer_uniform_nonlinear_boundary_chart he α hα
    R hR J hJ hJ₂ anchor ι height hU hι hMaps hInj hJc hK hReg
  refine ⟨r,b,ε,hr,hb,hε,fun p hp=>?_⟩
  obtain ⟨q,hSrc,hF,hW,_,_,hSlice,hInv⟩ := h p hp
  refine ⟨q.chart,q.chart.trans (nativeHoferTargetExit (E:=E) anchor),q.map_eq,q.source_eq,hSrc,
    ?_,q.inverse_derivative_bound,hF,hW,hSlice,hInv⟩
  have h0 : nativeHoferFrozenNormalChart α R J anchor ι height p (0:Z)=
      (height,extChartAt IE anchor (ι p)) := by
    change nativeHoferFrozenNormalChart α R J anchor ι height p ((0:P),0)=_
    rw [native_hofer_frozen_normal_chart_slice,add_zero]
    rfl
  change closedBall (height,extChartAt IE anchor (ι p)) ((b/2)*(r/2))⊆q.chart.target
  rw [←h0]
  exact q.definite_target

#print axioms actual_hofer_native_regular_open_target_boundary_chart_raw
#print axioms native_hofer_controlled_nonlinear_ball_chart
#print axioms actual_native_hofer_uniform_nonlinear_boundary_chart
