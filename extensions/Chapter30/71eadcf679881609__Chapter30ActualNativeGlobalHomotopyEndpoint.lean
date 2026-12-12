import CannasHarness.Chapter30ActualNativeGlobalHomotopyPrimitive

/-! Actual intrinsic native endpoint exterior identity for the
global smooth homotopy primitive. The new narrowly replayable
chart proof retains the original native endpoint operators and no
unsupported homotopy or integral witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch06CylinderCalculus

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,ℝ×E)
local notation "IMR" => ModelWithCorners.prod IE IR

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actual_native_global_homotopy_slice_derivative
    (H : M×ℝ→M) (hH : ContMDiff IMR IE ∞ H) (p : M) (r : ℝ) :
    (show E→L[ℝ] E from mfderiv IE IE (fun x : M => H (x,r)) p) =
      (show (E×ℝ)→L[ℝ] E from mfderiv IMR IE H (p,r)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  have hJ : MDifferentiableAt IE IMR (fun x : M => (x,r)) p :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h := mfderiv_comp p (hH.mdifferentiableAt (by simp)) hJ
  rw [mfderiv_prod_left] at h
  exact h

variable {k : ℕ}

theorem actual_native_homotopy_chart_horizontal_eq
    (H : M×ℝ→M) (hH : ContMDiff IMR IE ∞ H)
    (A : Form E M (k+1)) (p : M) (r : ℝ) {y : E} (hy : y∈(chartAt E p).target) :
    cylinderHorizontal (actualNativeHomotopyChartPullback H A p) r y=
      Form.inChart (Form.pullback (fun q : M => H (q,r)) A : Form E M (k+1)) p y := by
  let q := (chartAt E p).symm y
  let J : (ℝ×E)→L[ℝ] E := mfderiv IP IE (actualNativeHomotopyChartMap (E:=E) H p) (r,y)
  let T : (E×ℝ)→L[ℝ] E := mfderiv IMR IE H (q,r)
  let L : E→L[ℝ] E := mfderiv IE IE (fun q : M => H (q,r)) q
  let D := actualNativeChartInverseDerivative p y
  have hL : L=T.comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    actual_native_global_homotopy_slice_derivative H hH q r
  apply ContinuousAlternatingMap.ext
  intro v
  change A (H (q,r)) (fun j => J (0,v j))=A (H (q,r)) (fun j => L (D (v j)))
  apply congrArg (A (H (q,r)))
  funext j
  rw [hL]
  exact actual_native_homotopy_chart_space_jet H hH p r hy (v j)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actual_native_global_homotopy_fixed_integral_zero
    (H : M×ℝ→M) (hH : ContMDiff IMR IE ∞ H) (A : Form E M (k+1))
    (p : M) (hFixed : ∀ r, H (p,r)=p) :
    actualNativeGlobalHomotopyPrimitive H A p=0 := by
  have hI (r : ℝ) : actualNativeHomotopyIntegrand H A p r=0 := by
    have hj : MDifferentiableAt IR IMR (fun t : ℝ => (p,t)) r :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have h := mfderiv_comp r (hH.mdifferentiableAt (by simp)) hj
    rw [mfderiv_prod_right] at h
    have hConst : H ∘ Prod.mk p=(fun _ : ℝ => p) := funext hFixed
    rw [hConst,mfderiv_const] at h
    let T : (E×ℝ)→L[ℝ] E := mfderiv IMR IE H (p,r)
    have hT : T (0,1)=0 := (congrArg (fun L : ℝ→L[ℝ] E => L 1) h).symm
    let V : E [⋀^Fin (k+1)]→L[ℝ] ℝ := A (H (p,r))
    change (V.curryLeft (T (0,1))).compContinuousLinearMap
      (T.comp (ContinuousLinearMap.inl ℝ E ℝ))=0
    rw [hT,map_zero]
    ext v
    rfl
  change (∫ r in (0:ℝ)..1,actualNativeHomotopyIntegrand H A p r)=0
  simp only [hI,intervalIntegral.integral_zero]

variable [FiniteDimensional ℝ E]

/-- Literal native exterior derivative of the actual intrinsic
integral, with both original endpoint pullbacks. No overlap,
chart-to-ambient derivative, integration law or endpoint equality
is assumed separately. -/
theorem actual_native_global_homotopy_primitive_exterior
    (H : M×ℝ→M) (hH : ContMDiff IMR IE ∞ H)
    (A : Form E M (k+1)) (hA : A.IsSmooth) (hcA : A.IsClosed)
    (h₁ : ∀ p : M, H (p,1)=p)
    (h₀ : (Form.pullback (fun p : M => H (p,0)) A : Form E M (k+1))=0) :
    Form.exteriorDerivative (actualNativeGlobalHomotopyPrimitive H A)=A := by
  have h1 : (fun p : M => H (p,1))=(id : M→M) := funext h₁
  have hId : (Form.pullback (id : M→M) A : Form E M (k+1))=A := by
    funext p
    unfold Form.pullback
    rw [mfderiv_id]
    ext v
    rfl
  funext p
  let c := chartAt E p
  let y := c p
  let P := actualNativeGlobalHomotopyPrimitive H A
  let L : E→L[ℝ] E := mfderiv IE IE c p
  have hy : y∈c.target := actual_native_chart_base_in_target p
  have hY := c.open_target.mem_nhds hy
  have hEq : Form.inChart P p =ᶠ[𝓝 y] actualNativeHomotopyChartPrimitive H A p :=
    Filter.mem_of_superset hY (fun _ hy' => actual_native_global_homotopy_primitive_inChart H A hH hA p hy')
  have hD : extDerivWithin (Form.inChart P p) c.target y=extDeriv (Form.inChart P p) y := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds hY]
  change (extDerivWithin (Form.inChart P p) c.target y).compContinuousLinearMap L=A p
  rw [hD,hEq.extDeriv_eq,actual_native_homotopy_chart_primitive_exterior H hH A hA hcA p hy,
    actual_native_homotopy_chart_horizontal_eq H hH A p 1 hy,
    actual_native_homotopy_chart_horizontal_eq H hH A p 0 hy,h1,hId,h₀]
  have hO : Form.inChart (0 : Form E M (k+1)) p y=0 := by ext v; rfl
  have hP : Form.inChart A p y=A p := by
    let V : E [⋀^Fin (k+1)]→L[ℝ] ℝ := A (c.symm y)
    have hV : V=A p := congrArg (fun x : M => (show E [⋀^Fin (k+1)]→L[ℝ] ℝ from A x))
      (c.left_inv (mem_chart_source E p))
    change V.compContinuousLinearMap (actualNativeChartInverseDerivative p y)=_
    rw [hV,actual_native_chart_inverse_derivative_base]
    ext v
    rfl
  have hL : L=ContinuousLinearMap.id ℝ E := mfderiv_extChartAt_self
  rw [hO,hP,hL,sub_zero]
  ext v
  rfl

#print axioms actual_native_homotopy_chart_horizontal_eq
#print axioms actual_native_global_homotopy_fixed_integral_zero
#print axioms actual_native_global_homotopy_primitive_exterior
end CannasHarness.Smooth.Ch30ActualCircleCoupling
