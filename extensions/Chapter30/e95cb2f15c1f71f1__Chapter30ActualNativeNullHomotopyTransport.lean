import CannasHarness.Chapter30ActualNativeGlobalHomotopyEndpoint

/-! Native endpoint transport for an actual closed two-form through
a genuine smooth homotopy with time jets in the kernel. Derive
both endpoint pullbacks even when neither endpoint is the
identity nor vanishes. This is the ordinary exact relative
integral argument and needs no mixed ODE derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR

variable [FiniteDimensional ℝ E]

/-- Full native homotopy formula without an identity endpoint
or zero retraction assumption. Both endpoint maps are literal
native pullbacks. -/
theorem actual_native_global_homotopy_primitive_endpoint_difference {k : ℕ}
    (H : M×ℝ→M) (hH : ContMDiff IP IE ∞ H)
    (A : Form E M (k+1)) (hA : A.IsSmooth) (hcA : A.IsClosed) :
    Form.exteriorDerivative (actualNativeGlobalHomotopyPrimitive H A)=
      Form.pullback (fun p : M => H (p,1)) A-Form.pullback (fun p : M => H (p,0)) A := by
  funext p
  let c := chartAt E p
  let y := c p
  let P := actualNativeGlobalHomotopyPrimitive H A
  let L : E→L[ℝ] E := mfderiv IE IE c p
  let A₁ : Form E M (k+1) := Form.pullback (fun p : M => H (p,1)) A
  let A₀ : Form E M (k+1) := Form.pullback (fun p : M => H (p,0)) A
  have hy : y∈c.target := actual_native_chart_base_in_target p
  have hY := c.open_target.mem_nhds hy
  have hEq : Form.inChart P p =ᶠ[𝓝 y] actualNativeHomotopyChartPrimitive H A p :=
    Filter.mem_of_superset hY (fun _ hy' => actual_native_global_homotopy_primitive_inChart H A hH hA p hy')
  have hD : extDerivWithin (Form.inChart P p) c.target y=extDeriv (Form.inChart P p) y := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds hY]
  have hAt (C : Form E M (k+1)) : Form.inChart C p y=C p := by
    let V : E [⋀^Fin (k+1)]→L[ℝ] ℝ := C (c.symm y)
    have hV : V=C p := congrArg (fun x : M => (show E [⋀^Fin (k+1)]→L[ℝ] ℝ from C x))
      (c.left_inv (mem_chart_source E p))
    change V.compContinuousLinearMap (actualNativeChartInverseDerivative p y)=_
    rw [hV,actual_native_chart_inverse_derivative_base]
    ext v
    rfl
  have hL : L=ContinuousLinearMap.id ℝ E := mfderiv_extChartAt_self
  change (extDerivWithin (Form.inChart P p) c.target y).compContinuousLinearMap L=A₁ p-A₀ p
  rw [hD,hEq.extDeriv_eq,actual_native_homotopy_chart_primitive_exterior H hH A hA hcA p hy,
    actual_native_homotopy_chart_horizontal_eq H hH A p 1 hy,
    actual_native_homotopy_chart_horizontal_eq H hH A p 0 hy]
  change (Form.inChart A₁ p y-Form.inChart A₀ p y).compContinuousLinearMap L=A₁ p-A₀ p
  rw [hAt,hAt,hL]
  ext v
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
theorem actual_native_null_homotopy_primitive_zero (H : M×ℝ→M)
    (A : Form E M 2)
    (hNull : ∀ (p : M) (r : ℝ) (v : E),
      Form.eval₂ A (H (p,r)) ((show (E×ℝ)→L[ℝ] E from mfderiv IP IE H (p,r)) (0,1)) v=0) :
    actualNativeGlobalHomotopyPrimitive H A=0 := by
  funext p
  have hI (r : ℝ) : actualNativeHomotopyIntegrand H A p r=0 := by
    let T : (E×ℝ)→L[ℝ] E := mfderiv IP IE H (p,r)
    let V : E [⋀^Fin 2]→L[ℝ] ℝ := A (H (p,r))
    apply ContinuousAlternatingMap.ext
    intro v
    change ((V.curryLeft (T (0,1))).compContinuousLinearMap (T.comp (ContinuousLinearMap.inl ℝ E ℝ))) v=0
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.curryLeft_apply_apply]
    have hv : (fun i : Fin 1 => (T.comp (ContinuousLinearMap.inl ℝ E ℝ)) (v i))=![T (v 0,0)] := by
      funext i
      fin_cases i
      rfl
    change V (Matrix.vecCons (T (0,1))
      (fun i => (T.comp (ContinuousLinearMap.inl ℝ E ℝ)) (v i)))=0
    rw [hv]
    exact hNull p r (T (v 0,0))
  change (∫ r in (0:ℝ)..1,actualNativeHomotopyIntegrand H A p r)=0
  simp only [hI,intervalIntegral.integral_zero]

/-- A true kernel tangent homotopy gives equality of its two actual
endpoint pullbacks for the same actual closed two-form. -/
theorem actual_native_closed_two_form_null_homotopy_transport (H : M×ℝ→M)
    (hH : ContMDiff IP IE ∞ H) (A : Form E M 2) (hA : A.IsSmooth) (hcA : A.IsClosed)
    (hNull : ∀ (p : M) (r : ℝ) (v : E),
      Form.eval₂ A (H (p,r)) ((show (E×ℝ)→L[ℝ] E from mfderiv IP IE H (p,r)) (0,1)) v=0) :
    (Form.pullback (fun p : M => H (p,1)) A : Form E M 2)=
      Form.pullback (fun p : M => H (p,0)) A := by
  apply sub_eq_zero.mp
  rw [← actual_native_global_homotopy_primitive_endpoint_difference H hH A hA hcA,
    actual_native_null_homotopy_primitive_zero H A hNull]
  funext p
  let c := chartAt E p
  let y := c p
  have hc : Form.inChart (0 : Form E M 1) p=(fun _ : E => (0 : E [⋀^Fin 1]→L[ℝ] ℝ)) := by
    funext x
    ext v
    rfl
  change (extDerivWithin (Form.inChart (0 : Form E M 1) p) c.target y).compContinuousLinearMap
    (show E→L[ℝ] E from mfderiv IE IE c p)=0
  rw [hc]
  unfold extDerivWithin
  rw [fderivWithin_const_apply]
  change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n:=1) (0 :
    E→L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ)).compContinuousLinearMap _=0
  rw [map_zero]
  ext v
  rfl

#print axioms actual_native_global_homotopy_primitive_endpoint_difference
#print axioms actual_native_null_homotopy_primitive_zero
#print axioms actual_native_closed_two_form_null_homotopy_transport
end CannasHarness.Smooth.Ch30ActualCircleCoupling
