import CannasHarness.Chapter06NativeHomotopyCharts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Smooth.Ch06NativeHomotopyAssembly
open Ch06NativeHomotopyCharts Ch06CylinderCalculus Ch10GrayNativeAtlasRepair
open Ch06PullbackCalculus Ch06NativeCartan
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,ℝ×E)
local notation "IMR" => ModelWithCorners.prod IE IR
variable {k : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem homotopy_smoothAt (H : M×ℝ → M) {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn IMR IE ∞ H (U ×ˢ univ)) {p : M} (hp : p∈U) (t : ℝ) :
    ContMDiffAt IMR IE ∞ H (p,t) :=
  (hH _ ⟨hp,mem_univ _⟩).contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)

omit [FiniteDimensional ℝ E] in
theorem chartHomotopy_time (H : M×ℝ → M) {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn IMR IE ∞ H (U ×ˢ univ))
    (p : M) (t : ℝ) {y : E} (hy : y∈chartPatch (E := E) p U) :
    (show (ℝ×E) →L[ℝ] E from mfderiv IP IE (chartHomotopy (E := E) H p) (t,y)) (1,0)=
      (show (E×ℝ) →L[ℝ] E from mfderiv IMR IE H ((chartAt E p).symm y,t)) (0,1) := by
  have hΓ := ((chartHomotopy_smoothOn H p hH) (t,y) ⟨mem_univ t,hy⟩).contMDiffAt
    ((isOpen_univ.prod (chartPatch_open p hU)).mem_nhds ⟨mem_univ _,hy⟩)
  let j : ℝ → ℝ×E := fun s => (s,y)
  have hj : HasFDerivAt j (ContinuousLinearMap.inl ℝ ℝ E) t :=
    hasFDerivAt_prodMk_left t y
  have h1 := mfderiv_comp t (hΓ.mdifferentiableAt (by simp)) hj.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hj.fderiv] at h1
  have hHAt := (homotopy_smoothAt H hU hH hy.2 t).mdifferentiableAt (by simp)
  have hJ : MDifferentiableAt IR IMR (fun s : ℝ => ((chartAt E p).symm y,s)) t :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h2 := mfderiv_comp t hHAt hJ
  rw [mfderiv_prod_right] at h2
  exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) (h2.symm.trans h1)).symm

omit [FiniteDimensional ℝ E] in
theorem chartHomotopy_space (H : M×ℝ → M) {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn IMR IE ∞ H (U ×ˢ univ))
    (p : M) (t : ℝ) {y : E} (hy : y∈chartPatch (E := E) p U) (v : E) :
    (show (ℝ×E) →L[ℝ] E from mfderiv IP IE (chartHomotopy (E := E) H p) (t,y)) (0,v)=
      (show (E×ℝ) →L[ℝ] E from mfderiv IMR IE H ((chartAt E p).symm y,t))
        (chartInverseDerivative p y v,0) := by
  have hΓ := ((chartHomotopy_smoothOn H p hH) (t,y) ⟨mem_univ t,hy⟩).contMDiffAt
    ((isOpen_univ.prod (chartPatch_open p hU)).mem_nhds ⟨mem_univ _,hy⟩)
  let j : E → ℝ×E := fun z => (t,z)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ E) y :=
    hasFDerivAt_prodMk_right t y
  have h1 := mfderiv_comp y (hΓ.mdifferentiableAt (by simp)) hj.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hj.fderiv] at h1
  have hHAt := (homotopy_smoothAt H hU hH hy.2 t).mdifferentiableAt (by simp)
  have hi := (mdifferentiable_chart (I := IE) p).mdifferentiableAt_symm hy.1
  have hJ : MDifferentiableAt IE IMR (fun z : E => ((chartAt E p).symm z,t)) y :=
    hi.prodMk mdifferentiableAt_const
  have h2 := mfderiv_comp y hHAt hJ
  rw [mfderiv_prodMk hi mdifferentiableAt_const,mfderiv_const] at h2
  exact (congrArg (fun L : E →L[ℝ] E => L v) (h2.symm.trans h1)).symm

omit [FiniteDimensional ℝ E] in
/-- Actual coordinate transformation of the intrinsic homotopy integrand
on overlapping native charts, in every form degree. -/
theorem chart_integrand_eq (H : M×ℝ → M) (w : Form E M (k+1))
    {U : Set M} (hU : IsOpen U) (hH : ContMDiffOn IMR IE ∞ H (U ×ˢ univ))
    (p : M) (t : ℝ) {y : E} (hy : y∈chartPatch (E := E) p U) :
    cylinderVertical (chartPullback H w p) t y=
      (nativeIntegrand H w ((chartAt E p).symm y) t).compContinuousLinearMap
        (chartInverseDerivative p y) := by
  apply ContinuousAlternatingMap.ext
  intro vs
  change (((show E [⋀^Fin (k+1)]→L[ℝ] ℝ from w (chartHomotopy (E := E) H p (t,y))).compContinuousLinearMap
      (show (ℝ×E) →L[ℝ] E from mfderiv IP IE (chartHomotopy (E := E) H p) (t,y))).curryLeft
      ((1,0) : ℝ×E)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ E) vs=
    (((show E [⋀^Fin (k+1)]→L[ℝ] ℝ from w (H ((chartAt E p).symm y,t))).curryLeft
      ((show (E×ℝ) →L[ℝ] E from mfderiv IMR IE H ((chartAt E p).symm y,t)) (0,1))).compContinuousLinearMap
      ((show (E×ℝ) →L[ℝ] E from mfderiv IMR IE H ((chartAt E p).symm y,t)).comp
        (ContinuousLinearMap.inl ℝ E ℝ))).compContinuousLinearMap (chartInverseDerivative p y) vs
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply,Matrix.vecCons,Fin.comp_cons]
  change w (H ((chartAt E p).symm y,t))
    (Fin.cons ((show (ℝ×E) →L[ℝ] E from mfderiv IP IE (chartHomotopy (E := E) H p) (t,y)) (1,0))
      (fun i => (show (ℝ×E) →L[ℝ] E from mfderiv IP IE (chartHomotopy (E := E) H p) (t,y)) (0,vs i)))=
    w (H ((chartAt E p).symm y,t))
      (Fin.cons ((show (E×ℝ) →L[ℝ] E from mfderiv IMR IE H ((chartAt E p).symm y,t)) (0,1))
        (fun i => (show (E×ℝ) →L[ℝ] E from mfderiv IMR IE H ((chartAt E p).symm y,t))
          (chartInverseDerivative p y (vs i),0)))
  rw [chartHomotopy_time H hU hH p t hy]
  simp only [chartHomotopy_space H hU hH p t hy]


omit [FiniteDimensional ℝ E] in
/-- At the native chart base there is no residual tangent change. -/
theorem chart_integrand_base (H : M×ℝ → M) (w : Form E M (k+1))
    {U : Set M} (hU : IsOpen U) (hH : ContMDiffOn IMR IE ∞ H (U ×ˢ univ))
    (p : M) (hp : p∈U) (t : ℝ) :
    cylinderVertical (chartPullback H w p) t (chartAt E p p)=nativeIntegrand H w p t := by
  have h := chart_integrand_eq H w hU hH p t (chartPatch_base p hp)
  rw [(chartAt E p).left_inv (mem_chart_source E p),chart_inverse_base] at h
  apply ContinuousAlternatingMap.ext
  intro vs
  exact congrArg (fun A : E [⋀^Fin k]→L[ℝ] ℝ => A vs) h

/-- The intrinsic native integrand is genuinely continuous in time;
this is proved through the actual chart coefficient, not postulated. -/
theorem nativeIntegrand_time_continuous (H : M×ℝ → M) (w : Form E M (k+1))
    {U : Set M} (hU : IsOpen U) (hH : ContMDiffOn IMR IE ∞ H (U ×ˢ univ))
    (hStay : ∀ x∈U, ∀ t : ℝ, H (x,t)∈U) (hw : Form.IsSmoothOn w U)
    (p : M) (hp : p∈U) : Continuous (nativeIntegrand H w p) := by
  let C : ((ℝ×E) [⋀^Fin (k+1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)).comp
      ((ContinuousLinearMap.apply ℝ ((ℝ×E) [⋀^Fin k]→L[ℝ] ℝ) ((1,0) : ℝ×E)).comp
        ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap)
  have hA : Continuous (fun t : ℝ => chartPullback H w p (t,chartAt E p p)) :=
    (chartPullback_smoothOn H w hU hH hStay hw p).continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _,chartPatch_base p hp⟩)
  have h := C.continuous.comp hA
  exact h.congr (fun t => chart_integrand_base H w hU hH p hp t)

/-- Coordinate independence of the actual integral primitive. The
bounded fixed chart map commutes with the genuine Bochner integral. -/
theorem nativePrimitive_inChart (H : M×ℝ → M) (w : Form E M (k+1))
    {U : Set M} (hU : IsOpen U) (hH : ContMDiffOn IMR IE ∞ H (U ×ˢ univ))
    (hStay : ∀ x∈U, ∀ t : ℝ, H (x,t)∈U) (hw : Form.IsSmoothOn w U)
    (p : M) {y : E} (hy : y∈chartPatch (E := E) p U) :
    (nativePrimitive H w).inChart p y=chartPrimitive H w p y := by
  let q := (chartAt E p).symm y
  let C : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (chartInverseDerivative p y)
  have hInt : IntervalIntegrable (nativeIntegrand H w q) volume 0 1 :=
    (nativeIntegrand_time_continuous H w hU hH hStay hw q hy.2).intervalIntegrable 0 1
  change C (∫ t in (0 : ℝ)..1, nativeIntegrand H w q t)=
    ∫ t in (0 : ℝ)..1, cylinderVertical (chartPullback H w p) t y
  calc
    C (∫ t in (0 : ℝ)..1, nativeIntegrand H w q t)=
        ∫ t in (0 : ℝ)..1, C (nativeIntegrand H w q t) :=
      (C.intervalIntegral_comp_comm hInt).symm
    _=∫ t in (0 : ℝ)..1, cylinderVertical (chartPullback H w p) t y := by
      apply intervalIntegral.integral_congr
      intro t _
      exact (chart_integrand_eq H w hU hH p t hy).symm

/-- The actual intrinsic primitive is C∞ on U in every native chart. -/
theorem nativePrimitive_smoothOn (H : M×ℝ → M) (w : Form E M (k+1))
    {U : Set M} (hU : IsOpen U) (hH : ContMDiffOn IMR IE ∞ H (U ×ˢ univ))
    (hStay : ∀ x∈U, ∀ t : ℝ, H (x,t)∈U) (hw : Form.IsSmoothOn w U) :
    Form.IsSmoothOn (nativePrimitive H w) U := by
  intro p
  exact (chartPrimitive_smoothOn H w hU hH hStay hw p).congr
    (fun y hy => nativePrimitive_inChart H w hU hH hStay hw p hy)

#print axioms chart_integrand_base
#print axioms nativeIntegrand_time_continuous
#print axioms nativePrimitive_inChart
#print axioms nativePrimitive_smoothOn

#print axioms chartHomotopy_time
#print axioms chartHomotopy_space
#print axioms chart_integrand_eq
end CannasHarness.Smooth.Ch06NativeHomotopyAssembly
