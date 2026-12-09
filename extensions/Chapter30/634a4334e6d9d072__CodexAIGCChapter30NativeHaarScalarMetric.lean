import CannasHarness.CodexAIGCChapter30NativeFiniteSmoothTestFunctions

/-! Average ranks of differentials of global scalar tests by actual
smooth compact Haar integration. Since the tests are global scalar
functions, all parameter differentiation stays in a fixed input chart. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 80

noncomputable section
open scoped ContDiff Manifold Topology
open Module Set Filter MeasureTheory Function
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  (a : NativeCircleAction E M) (φ : M → ℝ)

def orbitScalarCovector (g : Circle) (x : M) : E →L[ℝ] ℝ :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (φ ∘ a.act g) x

def orbitScalarChartCovector (p : M) (g : Circle) (y : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (φ ∘ a.act g ∘ (chartAt E p).symm) y

omit [FiniteDimensional ℝ E] in
theorem orbitScalarChartCovector_smooth (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ) (p : M) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ,E)) 𝓘(ℝ,E →L[ℝ] ℝ) ∞
      (uncurry (orbitScalarChartCovector a φ p)) (univ ×ˢ (chartAt E p).target) := by
  let d := chartAt E p
  have hd : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d.symm d.target := contMDiffOn_chart_symm
  have hcomp : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞
      (fun z : Circle × E => φ (a.act z.1 (d.symm z.2))) (univ ×ˢ d.target) :=
    hφ.comp_contMDiffOn (a.smooth.comp_contMDiffOn
      (contMDiffOn_fst.prodMk (hd.comp contMDiffOn_snd fun _ hy => hy.2)))
  let f : Circle → E → ℝ := fun g y => φ (a.act g (d.symm y))
  have hh : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) (∞+1)
      (uncurry f) (univ ×ˢ d.target) := by
    change ContMDiffOn ((𝓡 1).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) (∞+1)
      (fun z : Circle × E => φ (a.act z.1 (d.symm z.2))) (univ ×ˢ d.target)
    rw [show (∞ : WithTop ℕ∞)+1 = ∞ by simp]
    exact hcomp
  exact circleHaar_partialFDeriv_contMDiffOn d.open_target hh

omit [FiniteDimensional ℝ E] in
theorem orbitScalarChartCovector_eq (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
    (p : M) (g : Circle) {y : E} (hy : y ∈ (chartAt E p).target) :
    orbitScalarChartCovector a φ p g y =
      (orbitScalarCovector a φ g ((chartAt E p).symm y)).comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y) := by
  let d := chartAt E p
  have hD : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
  have h := mfderiv_comp y
    (((hφ.comp (a.translate_smooth g)) (d.symm y)).mdifferentiableAt (by simp))
    (hD.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact h

omit [FiniteDimensional ℝ E] in
theorem orbitScalarCovector_continuous (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ) (x : M) :
    Continuous (fun g : Circle => orbitScalarCovector a φ g x) := by
  let d := chartAt E x
  let y := d x
  let C : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) d x
  have hx : x ∈ d.source := mem_chart_source E x
  have hy : y ∈ d.target := d.map_source hx
  have hD := (orbitScalarChartCovector_smooth a φ hφ x).continuousOn.comp_continuous
    (f := fun g : Circle => (g,y)) (continuous_id.prodMk continuous_const) (fun g => ⟨mem_univ g,hy⟩)
  have H := ((compL ℝ E E ℝ).flip C).continuous.comp hD
  apply H.congr
  intro g
  change (orbitScalarChartCovector a φ x g y).comp C = orbitScalarCovector a φ g x
  have hh := orbitScalarChartCovector_eq a φ hφ x g hy
  change orbitScalarChartCovector a φ x g y =
    (orbitScalarCovector a φ g (d.symm y)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) d.symm y) at hh
  rw [d.left_inv hx] at hh
  rw [hh]
  ext v
  change orbitScalarCovector a φ g x ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) d.symm y) (C v)) =
    orbitScalarCovector a φ g x v
  exact congrArg (orbitScalarCovector a φ g x)
    (DFunLike.congr_fun (chart_inv_comp_deriv x hx) v)

omit [FiniteDimensional ℝ E] in
private theorem orbitScalarMetric_scalar_integrable (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
    (x : M) (v w : E) :
    Integrable (fun g : Circle => orbitScalarCovector a φ g x v * orbitScalarCovector a φ g x w)
      fixedPointCircleHaar := by
  have H := orbitScalarCovector_continuous a φ hφ x
  exact ((H.clm_apply continuous_const).mul (H.clm_apply continuous_const)).integrable_of_hasCompactSupport
    isClosed_closure.isCompact

private def haarScalarMetricLinear (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ) (x : M) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ := by
  let D := fun g => orbitScalarCovector a φ g x
  let s : E → E → ℝ := fun v w => ∫ g : Circle, D g v * D g w ∂fixedPointCircleHaar
  have hi := orbitScalarMetric_scalar_integrable a φ hφ x
  refine LinearMap.mk₂ ℝ s ?_ ?_ ?_ ?_
  · intro v u w
    change (∫ g : Circle, D g (v+u) * D g w ∂fixedPointCircleHaar) = _
    simp_rw [map_add,add_mul]
    exact integral_add (hi v w) (hi u w)
  · intro r v w
    change (∫ g : Circle, D g (r • v) * D g w ∂fixedPointCircleHaar) = r * s v w
    simp_rw [map_smul,smul_eq_mul,mul_assoc,integral_const_mul]
    rfl
  · intro v w u
    change (∫ g : Circle, D g v * D g (w+u) ∂fixedPointCircleHaar) = _
    simp_rw [map_add,mul_add]
    exact integral_add (hi v w) (hi v u)
  · intro r v w
    change (∫ g : Circle, D g v * D g (r • w) ∂fixedPointCircleHaar) = r * s v w
    simp_rw [map_smul,smul_eq_mul,mul_left_comm,integral_const_mul]
    rfl

/-- The Haar tensor is recovered from its actual scalar evaluations.
All integration here is real scalar integration. Continuity of the
two linear slots is derived in finite dimension. -/
def haarScalarMetric (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ) (x : M) : NativeMetricTensor E := by
  let B := haarScalarMetricLinear a φ hφ x
  let L : E →ₗ[ℝ] E →L[ℝ] ℝ :=
    { toFun := fun v => (B v).toContinuousLinearMap
      map_add' := fun v w => by
        apply ContinuousLinearMap.ext
        intro z
        exact DFunLike.congr_fun (B.map_add v w) z
      map_smul' := fun r v => by
        apply ContinuousLinearMap.ext
        intro z
        exact DFunLike.congr_fun (B.map_smul r v) z }
  exact L.toContinuousLinearMap

theorem haarScalarMetric_apply (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ) (x : M) (v w : E) :
    haarScalarMetric a φ hφ x v w =
      ∫ g : Circle, orbitScalarCovector a φ g x v * orbitScalarCovector a φ g x w ∂fixedPointCircleHaar := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem orbitScalarCovector_comp (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
    (g h : Circle) (x : M) (v : E) :
    orbitScalarCovector a φ g (a.act h x) (a.translateD h x v) =
      orbitScalarCovector a φ (g*h) x v := by
  have H := mfderiv_comp x (((hφ.comp (a.translate_smooth g)) (a.act h x)).mdifferentiableAt (by simp))
    ((a.translate_smooth h x).mdifferentiableAt (by simp))
  have he : (φ ∘ a.act g) ∘ a.act h = φ ∘ a.act (g*h) := by
    funext z
    exact congrArg φ (a.mul g h z)
  rw [he] at H
  exact (DFunLike.congr_fun H v).symm

theorem haarScalarMetric_invariant (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
    (h : Circle) (x : M) (v w : E) :
    haarScalarMetric a φ hφ (a.act h x) (a.translateD h x v) (a.translateD h x w) =
      haarScalarMetric a φ hφ x v w := by
  rw [haarScalarMetric_apply a φ hφ,haarScalarMetric_apply a φ hφ]
  simp_rw [orbitScalarCovector_comp a φ hφ]
  exact integral_mul_right_eq_self
    (fun g : Circle => orbitScalarCovector a φ g x v * orbitScalarCovector a φ g x w) h

theorem haarScalarMetric_self_nonneg (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ) (x : M) (v : E) :
    0 ≤ haarScalarMetric a φ hφ x v v := by
  rw [haarScalarMetric_apply a φ hφ]
  exact integral_nonneg fun g => mul_self_nonneg (orbitScalarCovector a φ g x v)

theorem haarScalarMetric_self_pos (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
    (x : M) (v : E) (hv : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) φ x v ≠ 0) :
    0 < haarScalarMetric a φ hφ x v v := by
  let f : Circle → ℝ := fun g => orbitScalarCovector a φ g x v * orbitScalarCovector a φ g x v
  have hC := (orbitScalarCovector_continuous a φ hφ x).clm_apply (continuous_const (y := v))
  have hF : Continuous f := hC.mul hC
  have hI := hF.integrable_of_hasCompactSupport (μ := fixedPointCircleHaar) isClosed_closure.isCompact
  have h₁ : f 1 ≠ 0 := by
    have hE : φ ∘ a.act 1 = φ := by
      funext q
      exact congrArg φ (a.unit q)
    change orbitScalarCovector a φ 1 x v * orbitScalarCovector a φ 1 x v ≠ 0
    rw [orbitScalarCovector,hE]
    exact mul_ne_zero hv hv
  rw [haarScalarMetric_apply a φ hφ]
  have hO : IsOpen (Function.support f) := hF.isOpen_support
  exact (integral_pos_iff_support_of_nonneg (fun g => mul_self_nonneg _) hI).2
    (hO.measure_pos _ ⟨1,h₁⟩)

theorem haarScalarMetric_chart_apply (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target) (v w : E) :
    nativeMetricInChart (haarScalarMetric a φ hφ) p y v w =
      ∫ g : Circle, orbitScalarChartCovector a φ p g y v * orbitScalarChartCovector a φ p g y w
        ∂fixedPointCircleHaar := by
  let z := (chartAt E p).symm y
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y
  change haarScalarMetric a φ hφ z (D v) (D w) = _
  rw [haarScalarMetric_apply a φ hφ]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  change (orbitScalarCovector a φ g z) (D v) * (orbitScalarCovector a φ g z) (D w) =
    orbitScalarChartCovector a φ p g y v * orbitScalarChartCovector a φ p g y w
  rw [orbitScalarChartCovector_eq a φ hφ p g hy]
  rfl

theorem haarScalarMetric_chartCoeff_smooth (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target) (v w : E) :
    ContDiffAt ℝ ∞ (fun z => nativeMetricInChart (haarScalarMetric a φ hφ) p z v w) y := by
  let U := (chartAt E p).target
  have ho : IsOpen U := (chartAt E p).open_target
  have H := orbitScalarChartCovector_smooth a φ hφ p
  have hs : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞
      (fun z : Circle × E => orbitScalarChartCovector a φ p z.1 z.2 v *
        orbitScalarChartCovector a φ p z.1 z.2 w) (univ ×ˢ U) :=
    (H.clm_apply contMDiffOn_const).mul (H.clm_apply contMDiffOn_const)
  have hI := circleHaar_integral_contDiffOn ho
    (f := fun g z => orbitScalarChartCovector a φ p g z v * orbitScalarChartCovector a φ p g z w) hs
  exact (hI.contDiffAt (ho.mem_nhds hy)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (ho.mem_nhds hy) (fun _ hz => haarScalarMetric_chart_apply a φ hφ p hz v w))

private theorem scalarContDiffAt_constTensor {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : D → ℝ} {x : D}
    (hf : ContDiffAt ℝ ∞ f x) (T : F) :
    ContDiffAt ℝ ∞ (fun z => f z • T) x :=
  hf.smul contDiffAt_const

/-- Genuine chart coefficient smoothness as a continuous bilinear
operator, obtained from the finite real scalar coordinates. -/
theorem haarScalarMetric_chartSmooth (hφ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ φ)
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    ContDiffAt ℝ ∞ (nativeMetricInChart (haarScalarMetric a φ hφ) p) y := by
  classical
  let b := Module.finBasis ℝ E
  let c (i : Fin (Module.finrank ℝ E)) := (b.coord i).toContinuousLinearMap
  let A := nativeMetricInChart (haarScalarMetric a φ hφ) p
  let R (z : E) : NativeMetricTensor E :=
    ∑ i, ∑ j, (A z (b i) (b j)) • (c i).smulRight (c j)
  have hEq (z : E) : A z = R z := by
    have K : (A z).toLinearMap = (R z).toLinearMap := by
      apply b.ext
      intro i
      have K' : (A z (b i)).toLinearMap = (R z (b i)).toLinearMap := by
        apply b.ext
        intro j
        change A z (b i) (b j) = R z (b i) (b j)
        have hc (u v : Fin (Module.finrank ℝ E)) : c u (b v) = if u = v then 1 else 0 := by
          change b.repr (b v) u = _
          by_cases H : u = v
          · subst v
            simp
          · simp [H]
        simp only [R,_root_.sum_apply,_root_.smul_apply,
          ContinuousLinearMap.smulRight_apply,smul_eq_mul,hc]
        simp
      apply ContinuousLinearMap.ext
      intro w
      exact DFunLike.congr_fun K' w
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun K v
  change ContDiffAt ℝ ∞ A y
  rw [show A = R from funext hEq]
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact scalarContDiffAt_constTensor (F := NativeMetricTensor E)
    (haarScalarMetric_chartCoeff_smooth a φ hφ p hy (b i) (b j)) ((c i).smulRight (c j))

end CannasHarness.Smooth.NativeCartanExcision
