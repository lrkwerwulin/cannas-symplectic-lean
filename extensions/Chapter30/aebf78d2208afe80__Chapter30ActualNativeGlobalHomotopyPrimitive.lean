import CannasHarness.Chapter30ActualNativeGlobalHomotopyCharts

/-! Intrinsic native homotopy primitive in actual charts. Narrow
global-smooth port of the author's previously verified Cannas
workspace assembly, source f50d115d9438... (chart definitions)
and 4d59e08d53d0... (coordinate transport). Exact new chart calculus
and standard atlas identities avoid any lost Gray dependencies.
This is reproducible support, not double-counted book coverage. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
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
variable {k : ℕ}

def actualNativeChartInverseDerivative (p : M) (y:E) : E→L[ℝ] E :=
  mfderiv IE IE (chartAt E p).symm y

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actual_native_chart_base_in_target (p : M) :
    chartAt E p p ∈ (chartAt E p).target :=
  (chartAt E p).map_source (mem_chart_source E p)

theorem actual_native_chart_inverse_derivative_base (p : M) :
    actualNativeChartInverseDerivative p (chartAt E p p)=ContinuousLinearMap.id ℝ E := by
  have h := mfderivWithin_range_extChartAt_symm (I:=IE) (x:=p)
  rw [show range (IE : E→E)=univ from by simp,mfderivWithin_univ] at h
  exact h

def actualNativeHomotopyIntegrand (H : M×ℝ → M) (w : Form E M (k+1)) (p : M) (t : ℝ) :
    E [⋀^Fin k]→L[ℝ] ℝ :=
  let L : (E×ℝ) →L[ℝ] E := mfderiv (ModelWithCorners.prod IE IR) IE H (p,t)
  ((show E [⋀^Fin (k+1)]→L[ℝ] ℝ from w (H (p,t))).curryLeft (L (0,1))).compContinuousLinearMap
      (L.comp (ContinuousLinearMap.inl ℝ E ℝ))

def actualNativeGlobalHomotopyPrimitive (H : M×ℝ → M) (w : Form E M (k+1)) : Form E M k :=
  fun p => show E [⋀^Fin k]→L[ℝ] ℝ from ∫ t in (0 : ℝ)..1, actualNativeHomotopyIntegrand H w p t


variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem actual_native_homotopy_chart_time_jet (H : M×ℝ → M) (hH : ContMDiff IMR IE ∞ H)
    (p : M) (t : ℝ) {y : E} (hy : y∈(chartAt E p).target) :
    (show (ℝ×E) →L[ℝ] E from mfderiv IP IE (actualNativeHomotopyChartMap (E := E) H p) (t,y)) (1,0)=
      (show (E×ℝ) →L[ℝ] E from mfderiv IMR IE H ((chartAt E p).symm y,t)) (0,1) := by
  have hΓ := ((actual_native_homotopy_chart_map_smooth H hH p) (t,y) ⟨mem_univ t,hy⟩).contMDiffAt
    ((isOpen_univ.prod (chartAt E p).open_target).mem_nhds ⟨mem_univ _,hy⟩)
  let j : ℝ → ℝ×E := fun s => (s,y)
  have hj : HasFDerivAt j (ContinuousLinearMap.inl ℝ ℝ E) t :=
    hasFDerivAt_prodMk_left t y
  have h1 := mfderiv_comp t (hΓ.mdifferentiableAt (by simp)) hj.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hj.fderiv] at h1
  have hHAt := hH.mdifferentiableAt (x:=((chartAt E p).symm y,t)) (by simp)
  have hJ : MDifferentiableAt IR IMR (fun s : ℝ => ((chartAt E p).symm y,s)) t :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h2 := mfderiv_comp t hHAt hJ
  rw [mfderiv_prod_right] at h2
  exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) (h2.symm.trans h1)).symm

omit [FiniteDimensional ℝ E] in
theorem actual_native_homotopy_chart_space_jet (H : M×ℝ → M) (hH : ContMDiff IMR IE ∞ H)
    (p : M) (t : ℝ) {y : E} (hy : y∈(chartAt E p).target) (v : E) :
    (show (ℝ×E) →L[ℝ] E from mfderiv IP IE (actualNativeHomotopyChartMap (E := E) H p) (t,y)) (0,v)=
      (show (E×ℝ) →L[ℝ] E from mfderiv IMR IE H ((chartAt E p).symm y,t))
        (actualNativeChartInverseDerivative p y v,0) := by
  have hΓ := ((actual_native_homotopy_chart_map_smooth H hH p) (t,y) ⟨mem_univ t,hy⟩).contMDiffAt
    ((isOpen_univ.prod (chartAt E p).open_target).mem_nhds ⟨mem_univ _,hy⟩)
  let j : E → ℝ×E := fun z => (t,z)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ E) y :=
    hasFDerivAt_prodMk_right t y
  have h1 := mfderiv_comp y (hΓ.mdifferentiableAt (by simp)) hj.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hj.fderiv] at h1
  have hHAt := hH.mdifferentiableAt (x:=((chartAt E p).symm y,t)) (by simp)
  have hi := (mdifferentiable_chart (I := IE) p).mdifferentiableAt_symm hy
  have hJ : MDifferentiableAt IE IMR (fun z : E => ((chartAt E p).symm z,t)) y :=
    hi.prodMk mdifferentiableAt_const
  have h2 := mfderiv_comp y hHAt hJ
  rw [mfderiv_prodMk hi mdifferentiableAt_const,mfderiv_const] at h2
  exact (congrArg (fun L : E →L[ℝ] E => L v) (h2.symm.trans h1)).symm

omit [FiniteDimensional ℝ E] in
/-- Actual coordinate transformation of the intrinsic homotopy integrand
on overlapping native charts, in every form degree. -/
theorem actual_native_homotopy_chart_integrand_eq (H : M×ℝ → M) (w : Form E M (k+1))
    (hH : ContMDiff IMR IE ∞ H)
    (p : M) (t : ℝ) {y : E} (hy : y∈(chartAt E p).target) :
    cylinderVertical (actualNativeHomotopyChartPullback H w p) t y=
      (actualNativeHomotopyIntegrand H w ((chartAt E p).symm y) t).compContinuousLinearMap
        (actualNativeChartInverseDerivative p y) := by
  apply ContinuousAlternatingMap.ext
  intro vs
  change (((show E [⋀^Fin (k+1)]→L[ℝ] ℝ from w (actualNativeHomotopyChartMap (E := E) H p (t,y))).compContinuousLinearMap
      (show (ℝ×E) →L[ℝ] E from mfderiv IP IE (actualNativeHomotopyChartMap (E := E) H p) (t,y))).curryLeft
      ((1,0) : ℝ×E)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ E) vs=
    (((show E [⋀^Fin (k+1)]→L[ℝ] ℝ from w (H ((chartAt E p).symm y,t))).curryLeft
      ((show (E×ℝ) →L[ℝ] E from mfderiv IMR IE H ((chartAt E p).symm y,t)) (0,1))).compContinuousLinearMap
      ((show (E×ℝ) →L[ℝ] E from mfderiv IMR IE H ((chartAt E p).symm y,t)).comp
        (ContinuousLinearMap.inl ℝ E ℝ))).compContinuousLinearMap (actualNativeChartInverseDerivative p y) vs
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply,Matrix.vecCons,Fin.comp_cons]
  change w (H ((chartAt E p).symm y,t))
    (Fin.cons ((show (ℝ×E) →L[ℝ] E from mfderiv IP IE (actualNativeHomotopyChartMap (E := E) H p) (t,y)) (1,0))
      (fun i => (show (ℝ×E) →L[ℝ] E from mfderiv IP IE (actualNativeHomotopyChartMap (E := E) H p) (t,y)) (0,vs i)))=
    w (H ((chartAt E p).symm y,t))
      (Fin.cons ((show (E×ℝ) →L[ℝ] E from mfderiv IMR IE H ((chartAt E p).symm y,t)) (0,1))
        (fun i => (show (E×ℝ) →L[ℝ] E from mfderiv IMR IE H ((chartAt E p).symm y,t))
          (actualNativeChartInverseDerivative p y (vs i),0)))
  rw [actual_native_homotopy_chart_time_jet H hH p t hy]
  simp only [actual_native_homotopy_chart_space_jet H hH p t hy]


omit [FiniteDimensional ℝ E] in
/-- At the native chart base there is no residual tangent change. -/
theorem actual_native_homotopy_chart_integrand_base (H : M×ℝ → M) (w : Form E M (k+1))
    (hH : ContMDiff IMR IE ∞ H)
    (p : M) (t : ℝ) :
    cylinderVertical (actualNativeHomotopyChartPullback H w p) t (chartAt E p p)=actualNativeHomotopyIntegrand H w p t := by
  have h := actual_native_homotopy_chart_integrand_eq H w hH p t (actual_native_chart_base_in_target p)
  rw [(chartAt E p).left_inv (mem_chart_source E p),actual_native_chart_inverse_derivative_base] at h
  apply ContinuousAlternatingMap.ext
  intro vs
  exact congrArg (fun A : E [⋀^Fin k]→L[ℝ] ℝ => A vs) h

/-- The intrinsic native integrand is genuinely continuous in time;
this is proved through the actual chart coefficient, not postulated. -/
theorem actual_native_homotopy_integrand_time_continuous (H : M×ℝ → M) (w : Form E M (k+1))
    (hH : ContMDiff IMR IE ∞ H) (hw : w.IsSmooth)
    (p : M) : Continuous (actualNativeHomotopyIntegrand H w p) := by
  let C : ((ℝ×E) [⋀^Fin (k+1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)).comp
      ((ContinuousLinearMap.apply ℝ ((ℝ×E) [⋀^Fin k]→L[ℝ] ℝ) ((1,0) : ℝ×E)).comp
        ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap)
  have hA : Continuous (fun t : ℝ => actualNativeHomotopyChartPullback H w p (t,chartAt E p p)) :=
    (actual_native_homotopy_chart_pullback_smooth H hH w hw p).continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _,actual_native_chart_base_in_target p⟩)
  have h := C.continuous.comp hA
  exact h.congr (fun t => actual_native_homotopy_chart_integrand_base H w hH p t)

/-- Coordinate independence of the actual integral primitive. The
bounded fixed chart map commutes with the genuine Bochner integral. -/
theorem actual_native_global_homotopy_primitive_inChart (H : M×ℝ → M) (w : Form E M (k+1))
    (hH : ContMDiff IMR IE ∞ H) (hw : w.IsSmooth)
    (p : M) {y : E} (hy : y∈(chartAt E p).target) :
    (actualNativeGlobalHomotopyPrimitive H w).inChart p y=actualNativeHomotopyChartPrimitive H w p y := by
  let q := (chartAt E p).symm y
  let C : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (actualNativeChartInverseDerivative p y)
  have hInt : IntervalIntegrable (actualNativeHomotopyIntegrand H w q) volume 0 1 :=
    (actual_native_homotopy_integrand_time_continuous H w hH hw q).intervalIntegrable 0 1
  change C (∫ t in (0 : ℝ)..1, actualNativeHomotopyIntegrand H w q t)=
    ∫ t in (0 : ℝ)..1, cylinderVertical (actualNativeHomotopyChartPullback H w p) t y
  calc
    C (∫ t in (0 : ℝ)..1, actualNativeHomotopyIntegrand H w q t)=
        ∫ t in (0 : ℝ)..1, C (actualNativeHomotopyIntegrand H w q t) :=
      (C.intervalIntegral_comp_comm hInt).symm
    _=∫ t in (0 : ℝ)..1, cylinderVertical (actualNativeHomotopyChartPullback H w p) t y := by
      apply intervalIntegral.integral_congr
      intro t _
      exact (actual_native_homotopy_chart_integrand_eq H w hH p t hy).symm


/-- Actual every-chart smoothness of the intrinsic global primitive. -/
theorem actual_native_global_homotopy_primitive_smooth
    (H : M×ℝ→M) (A : Form E M (k+1)) (hH : ContMDiff IMR IE ∞ H)
    (hA : A.IsSmooth) :
    (actualNativeGlobalHomotopyPrimitive H A).IsSmooth := by
  intro p
  exact (actual_native_homotopy_chart_primitive_smooth H hH A hA p).congr
    (fun _ hy => actual_native_global_homotopy_primitive_inChart H A hH hA p hy)

#print axioms actual_native_homotopy_chart_time_jet
#print axioms actual_native_homotopy_chart_space_jet
#print axioms actual_native_homotopy_chart_integrand_eq
#print axioms actual_native_homotopy_integrand_time_continuous
#print axioms actual_native_global_homotopy_primitive_inChart
#print axioms actual_native_global_homotopy_primitive_smooth
end CannasHarness.Smooth.Ch30ActualCircleCoupling
