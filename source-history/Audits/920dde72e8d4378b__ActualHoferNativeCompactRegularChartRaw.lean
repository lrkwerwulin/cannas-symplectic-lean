import CannasHarness.Chapter11HoferNativeCompactRegularTargetChart

/-! Independent checks of both actual derivative columns and the
operator norm of the actual inverse in the chosen genuine chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "F" => ℝ×E

theorem actual_hofer_regular_native_two_columns_margin_raw
    (α : Form E M 1) (hα : α.IsSmooth) (ι : P→M) {U K : Set P}
    (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hK : IsCompact K)
    (hReg : ∀ p∈K,p∈U ∧ ∃ v : P,Form.eval₁ α (ι p) (mfderiv IP IE ι p v)≠0) :
    ∃ ε : ℝ,0<ε ∧ ∃ V : Set P,IsOpen V ∧ K⊆V ∧ V⊆U ∧
      ∀ p∈V,ε≤max |Form.eval₁ α (ι p) (mfderiv IP IE ι p (1,0))|
        |Form.eval₁ α (ι p) (mfderiv IP IE ι p (0,1))| :=
  actual_native_compact_characteristic_column_margin α hα ι hU hι hK hReg

variable [FiniteDimensional ℝ E]

theorem actual_hofer_regular_chart_matrix_inverse_bound_raw
    (he : Module.finrank ℝ E=3) (α : Form E M 1) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ q w,Form.eval₁ α q w=0→Form.eval₁ α q (J q w)=0)
    (hJ₂ : ∀ q w,Form.eval₁ α q w=0→J q (J q w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) {U K : Set P}
    (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hMaps : MapsTo ι U (extChartAt IE anchor).source)
    (hInj : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (hJc : ContinuousOn (fun p=>nativeHoferChartedCylindricalJ α R J anchor (ι p)) K)
    (hK : IsCompact K)
    (hReg : ∀ p∈K,p∈U ∧ ∃ v : P,Form.eval₁ α (ι p) (mfderiv IP IE ι p v)≠0) :
    let D (p : P) := fderiv ℝ (fun t : P=>(height,extChartAt IE anchor (ι t))) p
    let Jc (p : P) := nativeHoferChartedCylindricalJ α R J anchor (ι p)
    let A (p : P) (w : P×P) := D p w.1+Jc p (D p w.2)
    ∃ c : ℝ,0<c ∧ ∀ p∈K,
      (∀ w : P×P,c*‖w‖≤‖A p w‖) ∧
      ∃ e : (P×P)≃L[ℝ]F,(∀ w,e w=A p w) ∧ ‖e.symm.toContinuousLinearMap‖≤c⁻¹ := by
  obtain ⟨c,hc,hF⟩ := actual_native_hofer_compact_regular_chart_inverse_bound he α R hR J hJ hJ₂
    anchor ι height hU hι hMaps hInj hJc hK hReg
  refine ⟨c,hc,fun p hp=>?_⟩
  obtain ⟨hl,e,heq,hinv⟩ := hF p hp
  refine ⟨hl,e,fun w=>?_,hinv⟩
  exact congrArg (fun A : (P×P)→L[ℝ]F=>A w) heq

#print axioms actual_hofer_regular_native_two_columns_margin_raw
#print axioms actual_hofer_regular_chart_matrix_inverse_bound_raw
