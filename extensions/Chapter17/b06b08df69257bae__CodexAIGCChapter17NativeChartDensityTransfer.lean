import CannasHarness.CodexAIGCChapter17NativeTwoFormCutoffLocalization

/-! Native Riemannian volume and the Hodge two-form energy on actual
four-dimensional charts. The chart comparisons below do not globalize an
estimate or assert harmonic finite dimensionality. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxSynthPendingDepth 5
noncomputable section
open Set Module MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Manifold BigOperators Matrix
namespace CannasHarness.Smooth.Ch17NativeChartDensity

open Ch17HodgeStar Ch17HodgeCovector Ch17HodgeOverlap Ch17VariableHodgeStar
  Ch17HodgePositivity Ch17IntegratedAdjoint Ch17TopFormChartIntegral
  Ch17FlatTwoGaffney Ch30CartanPrincipal Ch15ChartNaturality

local notation "B₄" => Basis (Fin 4) ℝ K
local notation "Alt" => NativeAlt K
local notation "λ₄" => (volume : Measure K)

private def unitCAM (b : B₄) : Alt 0 := exteriorEquivCAM b 0 (unitWedge b)

private theorem unitCAM_apply (b : B₄) (v : Fin 0 → K) : unitCAM b v = 1 := by
  have e : v = basisTuple b (emptyIndex 4) := Subsingleton.elim _ _
  rw [e,unitCAM,unitWedge,exteriorEquivCAM_basis,basisCovector_basisTuple,if_pos rfl]

private theorem volumeCAM_apply (c : B₄) (v : Fin 4 → K) :
    exteriorEquivCAM c 4 (volumeWedge c) v = c.det v := by
  rw [volumeWedge_eq_ιMulti, exteriorEquivCAM_apply_pairing c c.toDual c.coe_toDual_self,
    exteriorPairing_decomposable, Basis.det_apply, ← Matrix.det_transpose (c.toMatrix v)]
  congr 1
  ext i j
  simp [Matrix.transpose_apply, Basis.toMatrix_apply, Basis.toDual_apply_right]

private theorem toDual_eq_sum_repr (c : B₄) (u v : K) :
    c.toDual u v = ∑ i : Fin 4, c.repr u i * c.repr v i := by
  have h := congrArg (c.toDual u) (c.sum_repr v)
  rw [_root_.map_sum] at h
  symm at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [_root_.map_smul,smul_eq_mul,c.toDual_apply_left,mul_comm]

/-- Actual Gram square-root density equals the oriented Jacobian from
the fixed chart frame to a pointwise positively oriented orthonormal frame. -/
theorem gramDensity_eq_det_orthonormal (b c : B₄) (m : PositiveInnerProduct K)
    (hc : m.bilinear = c.toDual) (hor : c.orientation = b.orientation) :
    gramDensity (gramOfMetric b m) = c.det b := by
  have hp : 0 < c.det b := (c.orientation_eq_iff_det_pos b).mp hor
  have hGram : gramOfMetric b m = (c.toMatrix b)ᵀ * c.toMatrix b := by
    ext i j
    change m.bilinear (b i) (b j) = _
    rw [hc,toDual_eq_sum_repr,Matrix.mul_apply]
    rfl
  rw [gramDensity,hGram,Matrix.det_mul,Matrix.det_transpose,← Basis.det_apply,← sq,
    Real.sqrt_sq hp.le]

section Charts
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold 𝓘(ℝ,K) ∞ M]

/-- The unit scalar as a true native degree-zero form. -/
def nativeUnitZeroForm (b : B₄) : Form K M 0 := fun _ ↦ unitCAM b

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
private theorem nativeUnitZeroForm_inChart (b c : B₄) (p : M) (y : K) :
    Form.inChart (nativeUnitZeroForm b) p y = unitCAM c := by
  ext v
  change unitCAM b _ = unitCAM c _
  rw [unitCAM_apply,unitCAM_apply]

/-- The actual oriented Riemannian volume form is the native manifold
Hodge star of 1, not a separate choice of density. -/
def nativeRiemannianVolumeFormFour (b : B₄) (g : RiemannianMetric K M) : Form K M 4 :=
  manifoldHodgeStar b (rfl : 0+4=4) g (nativeUnitZeroForm b)

/-- sqrt(det g) in the original ordered coordinate frame. -/
def nativeRiemannianChartDensity (b : B₄) (g : RiemannianMetric K M) (p : M) (y : K) : ℝ :=
  gramDensity (gramOfMetric b (metricInChart g p y))

/-- The literal top coefficient of the intrinsic volume form on its
actual chart is exactly the positive smooth Gram determinant density. -/
theorem nativeVolumeForm_chartCoefficient (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (p : M) {y : K} (hy : y ∈ (chartAt K p).target) :
    topFormCoefficient b (nativeRiemannianVolumeFormFour b g) p y =
      nativeRiemannianChartDensity b g p y := by
  obtain ⟨c,hc,hor⟩ := metric_exists_oriented_orthonormal_basis b (metricInChart g p y)
  unfold topFormCoefficient nativeRiemannianVolumeFormFour nativeRiemannianChartDensity
  rw [manifoldHodgeStar_inChart b ho (rfl : 0+4=4) g (nativeUnitZeroForm b) p hy]
  unfold starInChart
  rw [nativeUnitZeroForm_inChart b c p y,
    coordinateHodgeStar_eq_of_orthonormal_reference b c (rfl : 0+4=4) _ hc hor]
  rw [unitCAM,starCAM_exterior,hodgeStar_unit,volumeCAM_apply,
    gramDensity_eq_det_orthonormal b c _ hc hor]

theorem nativeRiemannianChartDensity_pos (b : B₄) (g : RiemannianMetric K M)
    (p : M) (y : K) : 0 < nativeRiemannianChartDensity b g p y :=
  Real.sqrt_pos.2 (gramOfMetric_det_pos b (metricInChart g p y))

theorem nativeRiemannianChartDensity_contDiffOn (b : B₄) (g : RiemannianMetric K M)
    (hg : MetricCoefficientsSmooth b g) (p : M) :
    ContDiffOn ℝ ∞ (nativeRiemannianChartDensity b g p) (chartAt K p).target :=
  gramDensity_smooth (fun y ↦ gramOfMetric b (metricInChart g p y)) (chartAt K p).target
    (hg p) (fun y _ ↦ gramOfMetric_det_pos b (metricInChart g p y))

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
/-- An actual smaller coordinate closed ball is inside the chosen chart;
its inverse chart image is a compact subset of the manifold chart source. -/
theorem nativeCompactCoordinateBall_exists (p : M) :
    ∃ r > 0, Metric.closedBall (chartAt K p p) r ⊆ (chartAt K p).target ∧
      IsCompact ((chartAt K p).symm '' Metric.closedBall (chartAt K p p) r) ∧
      (chartAt K p).symm '' Metric.closedBall (chartAt K p p) r ⊆ (chartAt K p).source := by
  let q := chartAt K p p
  have hq : q ∈ (chartAt K p).target := (chartAt K p).map_source (mem_chart_source K p)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ((chartAt K p).open_target.mem_nhds hq)
  have hs : Metric.closedBall q (r/2) ⊆ (chartAt K p).target := by
    intro y hy
    apply hsub
    have hdist : dist y q ≤ r/2 := hy
    exact hdist.trans_lt (by linarith)
  refine ⟨r/2,by linarith,hs,?_,?_⟩
  · exact (isCompact_closedBall q (r/2)).image_of_continuousOn
      ((chartAt K p).continuousOn_symm.mono hs)
  · rintro _ ⟨y,hy,rfl⟩
    exact (chartAt K p).map_target (hs hy)

/-- Positive lower and upper bounds for the actual density on any
nonempty compact set contained in one genuine chart. -/
theorem nativeRiemannianChartDensity_bounds_compact (b : B₄) (g : RiemannianMetric K M)
    (hg : MetricCoefficientsSmooth b g) (p : M) {s : Set K}
    (hsc : IsCompact s) (hsn : s.Nonempty) (hs : s ⊆ (chartAt K p).target) :
    ∃ a > 0, ∃ B > 0, ∀ y ∈ s,
      a ≤ nativeRiemannianChartDensity b g p y ∧ nativeRiemannianChartDensity b g p y ≤ B := by
  let ρ := nativeRiemannianChartDensity b g p
  have hρ : ContinuousOn ρ s := (nativeRiemannianChartDensity_contDiffOn b g hg p).continuousOn.mono hs
  obtain ⟨a,ha,hmin⟩ := hsc.exists_isMinOn hsn hρ
  obtain ⟨B,hB,hmax⟩ := hsc.exists_isMaxOn hsn hρ
  exact ⟨ρ a,nativeRiemannianChartDensity_pos b g p a,ρ B,
    nativeRiemannianChartDensity_pos b g p B,fun _ hy ↦ ⟨hmin hy,hmax hy⟩⟩

/-- The native volume integral in a chart equals the weighted
Euclidean volume with its genuine determinant density. -/
theorem nativeRiemannianVolume_chartIntegral (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (p : M) {s : Set K}
    (hsm : MeasurableSet s) (hs : s ⊆ (chartAt K p).target) :
    topFormChartIntegral λ₄ b (nativeRiemannianVolumeFormFour b g) p s =
      ∫ y in s, nativeRiemannianChartDensity b g p y ∂λ₄ := by
  unfold topFormChartIntegral
  exact setIntegral_congr_fun hsm (fun _ hy ↦ nativeVolumeForm_chartCoefficient b ho g p (hs hy))

/-- The underlying comparison for arbitrary nonnegative continuous
chart weights. Constants are uniform in the weight. -/
theorem nativeRiemannianChartDensity_integral_compare (b : B₄)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) (p : M) {s : Set K}
    (hsc : IsCompact s) (hsn : s.Nonempty) (hs : s ⊆ (chartAt K p).target) :
    ∃ a > 0, ∃ B > 0, ∀ f : K → ℝ, ContinuousOn f s → (∀ y ∈ s, 0 ≤ f y) →
      a * (∫ y in s, f y ∂λ₄) ≤ (∫ y in s, nativeRiemannianChartDensity b g p y * f y ∂λ₄) ∧
      (∫ y in s, nativeRiemannianChartDensity b g p y * f y ∂λ₄) ≤ B * (∫ y in s, f y ∂λ₄) := by
  obtain ⟨a,ha,B,hB,hh⟩ := nativeRiemannianChartDensity_bounds_compact b g hg p hsc hsn hs
  refine ⟨a,ha,B,hB,?_⟩
  intro f hf hfn
  let ρ := nativeRiemannianChartDensity b g p
  have hρ : ContinuousOn ρ s := (nativeRiemannianChartDensity_contDiffOn b g hg p).continuousOn.mono hs
  have hI : IntegrableOn f s λ₄ := hf.integrableOn_compact hsc
  have hW : IntegrableOn (fun y ↦ ρ y * f y) s λ₄ := (hρ.mul hf).integrableOn_compact hsc
  have hL : (∫ y in s, a*f y ∂λ₄) ≤ ∫ y in s, ρ y*f y ∂λ₄ :=
    setIntegral_mono_on (hI.const_mul a) hW hsc.measurableSet
      (fun y hy ↦ mul_le_mul_of_nonneg_right (hh y hy).1 (hfn y hy))
  have hR : (∫ y in s, ρ y*f y ∂λ₄) ≤ ∫ y in s, B*f y ∂λ₄ :=
    setIntegral_mono_on hW (hI.const_mul B) hsc.measurableSet
      (fun y hy ↦ mul_le_mul_of_nonneg_right (hh y hy).2 (hfn y hy))
  rw [integral_const_mul] at hL hR
  exact ⟨hL,hR⟩


/-- The exact Jacobian change-of-variables law for the genuine
Riemannian density, on actual oriented chart overlaps. -/
theorem nativeRiemannianChartDensity_transition (b : B₄)
    (ho : PositiveAtlas b M) (g : RiemannianMetric K M) (p q : M) (y : K)
    (hy : y ∈ (chartTransition (E := K) p q).source) :
    nativeRiemannianChartDensity b g p y =
      (fderiv ℝ (chartTransition (E := K) p q) y).det *
        nativeRiemannianChartDensity b g q (chartTransition (E := K) p q y) := by
  have hy₁ : y ∈ (chartAt K p).target :=
    ((chartTransition_source (E := K) p q) ▸ hy).1
  have hy₂ := chartTransition_mapsTo p q hy
  rw [← nativeVolumeForm_chartCoefficient b ho g p hy₁,
    ← nativeVolumeForm_chartCoefficient b ho g q hy₂]
  exact topFormCoefficient_overlap b (nativeRiemannianVolumeFormFour b g) p q y hy

/-- The weighted volumes of one actual region agree in two positive charts. -/
theorem nativeRiemannianChartDensity_sameRegion (b : B₄)
    (ho : PositiveAtlas b M) (g : RiemannianMetric K M) (p q : M) (R : Set M)
    (hp : R ⊆ (chartAt K p).source) (hq : R ⊆ (chartAt K q).source)
    (hmp : MeasurableSet (chartAt K p '' R)) (hmq : MeasurableSet (chartAt K q '' R)) :
    (∫ y in chartAt K q '' R, nativeRiemannianChartDensity b g q y ∂λ₄) =
       ∫ y in chartAt K p '' R, nativeRiemannianChartDensity b g p y ∂λ₄ := by
  have hp' : chartAt K p '' R ⊆ (chartAt K p).target := by
    rintro _ ⟨x,hx,rfl⟩
    exact (chartAt K p).map_source (hp hx)
  have hq' : chartAt K q '' R ⊆ (chartAt K q).target := by
    rintro _ ⟨x,hx,rfl⟩
    exact (chartAt K q).map_source (hq hx)
  rw [← nativeRiemannianVolume_chartIntegral b ho g q hmq hq',
    ← nativeRiemannianVolume_chartIntegral b ho g p hmp hp']
  exact topFormChartIntegral_sameRegion λ₄ b ho (nativeRiemannianVolumeFormFour b g) p q R hp hq hmp

/-- Pointwise coefficient of the actual native two-form pairing. -/
def nativeChartTwoHodgeQuadratic (b : B₄) (m : PositiveInnerProduct K) (A : Alt 2) : ℝ :=
  wedgeCAM b A (coordinateHodgeStar b (rfl : 2+2=4) (gramOfMetric b m) A) b

/-- The chart formula is genuinely the top coefficient of the original
manifold A ∧ *A. -/
theorem nativeTwoHodge_chartCoefficient (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (A : Form K M 2) (p : M)
    {y : K} (hy : y ∈ (chartAt K p).target) :
    topFormCoefficient b (formWedgeTo b (rfl : 2+2=4) A
      (manifoldHodgeStar b (rfl : 2+2=4) g A)) p y =
      nativeChartTwoHodgeQuadratic b (metricInChart g p y) (Form.inChart A p y) := by
  change Form.inChart (formWedge b A (manifoldHodgeStar b (rfl : 2+2=4) g A)) p y b = _
  rw [formWedge_inChart,manifoldHodgeStar_inChart b ho (rfl : 2+2=4) g A p hy]
  rfl

private theorem inverseChart_mdiff (p : M) :
    (chartAt K p).MDifferentiable 𝓘(ℝ,K) 𝓘(ℝ,K) := by
  constructor
  · intro x hx
    have h : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ (chartAt K p) x :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx
    exact (h.mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · intro y hy
    have h : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ (chartAt K p).symm y :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
    exact (h.mdifferentiableAt (by simp)).mdifferentiableWithinAt

/-- Every actual model covector is attainable at a chart point. Only
pointwise readback is needed, so no global smooth extension is claimed. -/
private theorem chartTwoCovector_exists_form (p : M) (y : K)
    (hy : y ∈ (chartAt K p).target) (α : Alt 2) :
    ∃ A : Form K M 2, Form.inChart A p y = α := by
  let e : K ≃L[ℝ] K := (inverseChart_mdiff p).symm.mfderiv hy
  let A : Form K M 2 := fun _ ↦ α.compContinuousLinearMap e.symm.toContinuousLinearMap
  refine ⟨A,?_⟩
  ext v
  change α (fun i ↦ e.symm (e (v i))) = α v
  simp

/-- Exact norm-squared formula in any oriented pointwise orthonormal
frame. There is no differentiability assumption on the choice of frame. -/
theorem nativeChartTwoHodgeQuadratic_eq_orthonormal (b c : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (p : M) {y : K} (hy : y ∈ (chartAt K p).target)
    (hc : (metricInChart g p y).bilinear = c.toDual) (hor : c.orientation = b.orientation)
    (α : Alt 2) :
    nativeChartTwoHodgeQuadratic b (metricInChart g p y) α =
      (nativeRiemannianChartDensity b g p y) *
        ∑ i : Index 4 2, (α (basisTuple c i))^2 := by
  obtain ⟨A,hA⟩ := chartTwoCovector_exists_form p y hy α
  have hh := topFormCoefficient_hodgePairing_eq b c ho (rfl : 2+2=4) g A A p hy hc hor
  rw [nativeTwoHodge_chartCoefficient b ho g A p hy,hA] at hh
  unfold nativeRiemannianChartDensity
  rw [hh,gramDensity_eq_det_orthonormal b c _ hc hor]
  simp only [pow_two]

theorem nativeChartTwoHodgeQuadratic_pos (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (p : M) {y : K} (hy : y ∈ (chartAt K p).target)
    (α : Alt 2) :
    0 ≤ nativeChartTwoHodgeQuadratic b (metricInChart g p y) α ∧
      (0 < nativeChartTwoHodgeQuadratic b (metricInChart g p y) α ↔ α ≠ 0) := by
  obtain ⟨A,hA⟩ := chartTwoCovector_exists_form p y hy α
  have hh := topFormCoefficient_hodgePairing_self b ho (rfl : 2+2=4) g A p hy
  rw [nativeTwoHodge_chartCoefficient b ho g A p hy,hA] at hh
  exact hh

private def topEval3 (b : B₄) : Alt 4 →L[ℝ] ℝ :=
  (show Alt 4 →ₗ[ℝ] ℝ from
    { toFun := fun A ↦ A b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).mkContinuous
      (∏ i, ‖b i‖) (fun A ↦ (A.le_opNorm b).trans_eq (mul_comm _ _))

/-- Joint smoothness in the model chart point and the covector variable,
without choosing a smoothly varying orthonormal basis. -/
theorem nativeChartTwoHodgeQuadratic_contDiffOn (b : B₄) (g : RiemannianMetric K M)
    (hg : MetricCoefficientsSmooth b g) (p : M) :
    ContDiffOn ℝ ∞ (fun z : K × Alt 2 ↦ nativeChartTwoHodgeQuadratic b
      (metricInChart g p z.1) z.2) ((chartAt K p).target ×ˢ (univ : Set (Alt 2))) := by
  let V := (chartAt K p).target ×ˢ (univ : Set (Alt 2))
  let m (z : K × Alt 2) := metricInChart g p z.1
  let S (z : K × Alt 2) := coordinateHodgeStar b (rfl : 2+2=4) (gramOfMetric b (m z)) z.2
  let W : Alt 2 →L[ℝ] Alt 2 →L[ℝ] Alt 4 := wedgeCAMCLM b
  have hM : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ (m z).bilinear (b i) (b j)) V := by
    intro i j
    have hh : ContDiffOn ℝ ∞ (fun y ↦ (metricInChart g p y).bilinear (b i) (b j))
        (chartAt K p).target := hg p i j
    exact hh.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)
  have hS : ContDiffOn ℝ ∞ S V :=
    coordinateHodgeStar_smooth_of_metric b (rfl : 2+2=4) m Prod.snd V hM contDiff_snd.contDiffOn
  have hW : ContDiffOn ℝ ∞ (fun z : K × Alt 2 ↦ W z.2) V :=
    W.contDiff.comp_contDiffOn contDiff_snd.contDiffOn
  exact (topEval3 b).contDiff.comp_contDiffOn (hW.clm_apply hS)


private theorem chartTwoQuadratic_smul (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (p : M) {y : K} (hy : y ∈ (chartAt K p).target)
    (t : ℝ) (α : Alt 2) :
    nativeChartTwoHodgeQuadratic b (metricInChart g p y) (t • α) =
      t^2 * nativeChartTwoHodgeQuadratic b (metricInChart g p y) α := by
  obtain ⟨c,hc,hor⟩ := metric_exists_oriented_orthonormal_basis b (metricInChart g p y)
  rw [nativeChartTwoHodgeQuadratic_eq_orthonormal b c ho g p hy hc hor (t • α),
    nativeChartTwoHodgeQuadratic_eq_orthonormal b c ho g p hy hc hor α]
  simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  ring

private def normalizedCovector (α : Alt 2) : Alt 2 := (‖α‖)⁻¹ • α

private theorem normalizedCovector_mem_sphere (α : Alt 2) (hα : α ≠ 0) :
    normalizedCovector α ∈ Metric.sphere (0 : Alt 2) 1 := by
  have hn : 0 < ‖α‖ := norm_pos_iff.mpr hα
  change dist (normalizedCovector α) 0 = 1
  rw [dist_zero_right,normalizedCovector,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hn),inv_mul_cancel₀ hn.ne']

private theorem covector_eq_norm_smul (α : Alt 2) (hα : α ≠ 0) :
    α = ‖α‖ • normalizedCovector α := by
  have hn : ‖α‖ ≠ 0 := (norm_pos_iff.mpr hα).ne'
  rw [normalizedCovector,smul_smul,mul_inv_cancel₀ hn,one_smul]

/-- Uniform pointwise equivalence between the true Hodge energy density
and the fixed model covector norm on a compact chart set. Compactness is
applied on the product with the actual finite-dimensional unit sphere. -/
theorem nativeChartTwoHodgeQuadratic_bounds_compact (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) (p : M) {s : Set K}
    (hsc : IsCompact s) (hsn : s.Nonempty) (hs : s ⊆ (chartAt K p).target) :
    ∃ a > 0, ∃ B > 0, ∀ y ∈ s, ∀ α : Alt 2,
      a*‖α‖^2 ≤ nativeChartTwoHodgeQuadratic b (metricInChart g p y) α ∧
      nativeChartTwoHodgeQuadratic b (metricInChart g p y) α ≤ B*‖α‖^2 := by
  letI : FiniteDimensional ℝ (Alt 2) :=
    FiniteDimensional.of_injective (exteriorEquivCAM b 2).symm.toLinearMap
      (exteriorEquivCAM b 2).symm.injective
  let σ := Metric.sphere (0 : Alt 2) 1
  let P := s ×ˢ σ
  let Q (z : K × Alt 2) := nativeChartTwoHodgeQuadratic b (metricInChart g p z.1) z.2
  let i : Index 4 2 := Ch17HodgeFrameFour.p01
  let α₀ := basisCovector b i
  have hα₀ : α₀ ≠ 0 := by
    intro h
    have hh : α₀ (basisTuple b i) = 1 := by
      change basisCovector b i (basisTuple b i) = _
      rw [basisCovector_basisTuple,if_pos rfl]
    rw [h] at hh
    exact zero_ne_one hh
  have hPc : IsCompact P := hsc.prod (isCompact_sphere _ _)
  have hPn : P.Nonempty := hsn.prod ⟨normalizedCovector α₀,normalizedCovector_mem_sphere α₀ hα₀⟩
  have hQc : ContinuousOn Q P :=
    (nativeChartTwoHodgeQuadratic_contDiffOn b g hg p).continuousOn.mono
      (fun _ hz ↦ ⟨hs hz.1,mem_univ _⟩)
  have hp (z : K × Alt 2) (hz : z ∈ P) : 0 < Q z := by
    have hzn : ‖z.2‖ = 1 := by
      simpa only [dist_zero_right] using (show dist z.2 0 = 1 from hz.2)
    have hneq : z.2 ≠ 0 := by
      intro hh
      simp [hh] at hzn
    exact (nativeChartTwoHodgeQuadratic_pos b ho g p (hs hz.1) z.2).2.mpr hneq
  obtain ⟨z₁,hz₁,hmin⟩ := hPc.exists_isMinOn hPn hQc
  obtain ⟨z₂,hz₂,hmax⟩ := hPc.exists_isMaxOn hPn hQc
  refine ⟨Q z₁,hp z₁ hz₁,Q z₂,hp z₂ hz₂,?_⟩
  intro y hy α
  by_cases hα : α = 0
  · subst α
    have hzero : nativeChartTwoHodgeQuadratic b (metricInChart g p y) 0 = 0 := by
      have h := chartTwoQuadratic_smul b ho g p (hs hy) 0 (0 : Alt 2)
      simpa using h
    simp [hzero]
  · have hv : (y,normalizedCovector α) ∈ P := ⟨hy,normalizedCovector_mem_sphere α hα⟩
    have h₁ : Q z₁ ≤ Q (y,normalizedCovector α) := hmin hv
    have h₂ : Q (y,normalizedCovector α) ≤ Q z₂ := hmax hv
    have he : nativeChartTwoHodgeQuadratic b (metricInChart g p y) α =
        ‖α‖^2 * Q (y,normalizedCovector α) := by
      conv_lhs => rw [covector_eq_norm_smul α hα]
      exact chartTwoQuadratic_smul b ho g p (hs hy) ‖α‖ (normalizedCovector α)
    rw [he]
    exact ⟨by rw [mul_comm (Q z₁)]; exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _),
      by rw [mul_comm (Q z₂)]; exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)⟩

/-- The true metric norm-squared after removing the native volume
density; the next theorem computes it in every oriented orthonormal frame. -/
def nativeChartTwoMetricNormSq (b : B₄) (g : RiemannianMetric K M) (p : M)
    (y : K) (α : Alt 2) : ℝ :=
  nativeChartTwoHodgeQuadratic b (metricInChart g p y) α / nativeRiemannianChartDensity b g p y

theorem nativeChartTwoMetricNormSq_eq_orthonormal (b c : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (p : M) {y : K} (hy : y ∈ (chartAt K p).target)
    (hc : (metricInChart g p y).bilinear = c.toDual) (hor : c.orientation = b.orientation)
    (α : Alt 2) :
    nativeChartTwoMetricNormSq b g p y α = ∑ i : Index 4 2, (α (basisTuple c i))^2 := by
  unfold nativeChartTwoMetricNormSq
  rw [nativeChartTwoHodgeQuadratic_eq_orthonormal b c ho g p hy hc hor α,
    mul_comm (nativeRiemannianChartDensity b g p y),
    mul_div_cancel_right₀ _ (nativeRiemannianChartDensity_pos b g p y).ne']

/-- Uniform equivalence of the unweighted metric cotangent norm and the
fixed model norm on a genuine compact chart set. -/
theorem nativeChartTwoMetricNormSq_bounds_compact (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) (p : M) {s : Set K}
    (hsc : IsCompact s) (hsn : s.Nonempty) (hs : s ⊆ (chartAt K p).target) :
    ∃ a > 0, ∃ B > 0, ∀ y ∈ s, ∀ α : Alt 2,
      a*‖α‖^2 ≤ nativeChartTwoMetricNormSq b g p y α ∧
      nativeChartTwoMetricNormSq b g p y α ≤ B*‖α‖^2 := by
  obtain ⟨a,ha,B,hB,hq⟩ := nativeChartTwoHodgeQuadratic_bounds_compact b ho g hg p hsc hsn hs
  obtain ⟨l,hl,H,hH,hρ⟩ := nativeRiemannianChartDensity_bounds_compact b g hg p hsc hsn hs
  refine ⟨a/H,div_pos ha hH,B/l,div_pos hB hl,?_⟩
  intro y hy α
  let ρ := nativeRiemannianChartDensity b g p y
  have hpρ : 0 < ρ := nativeRiemannianChartDensity_pos b g p y
  have h₁ := (hq y hy α).1
  have h₂ := (hq y hy α).2
  have hρ₁ : l ≤ ρ := (hρ y hy).1
  have hρ₂ : ρ ≤ H := (hρ y hy).2
  change (a/H)*‖α‖^2 ≤ _/ρ ∧ _/ρ ≤ (B/l)*‖α‖^2
  constructor
  · apply (le_div_iff₀ hpρ).2
    calc
      (a/H)*‖α‖^2*ρ ≤ (a/H)*‖α‖^2*H :=
        mul_le_mul_of_nonneg_left hρ₂ (mul_nonneg (div_nonneg ha.le hH.le) (sq_nonneg _))
      _ = a*‖α‖^2 := by rw [mul_right_comm,div_mul_cancel₀ _ hH.ne']
      _ ≤ _ := h₁
  · apply (div_le_iff₀ hpρ).2
    calc
      _ ≤ B*‖α‖^2 := h₂
      _ = (B/l)*‖α‖^2*l := by rw [mul_right_comm,div_mul_cancel₀ _ hl.ne']
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hρ₁ (mul_nonneg (div_nonneg hB.le hl.le) (sq_nonneg _))

/-- The actual top form A ∧ *A used in the native Hodge self-pairing. -/
def nativeTwoHodgeTopForm (b : B₄) (g : RiemannianMetric K M) (A : Form K M 2) : Form K M 4 :=
  formWedgeTo b (rfl : 2+2=4) A (manifoldHodgeStar b (rfl : 2+2=4) g A)

/-- The actual Haar chart integral of the native Hodge self-pairing. -/
def nativeTwoHodgeChartMass (b : B₄) (g : RiemannianMetric K M) (A : Form K M 2)
    (p : M) (s : Set K) : ℝ :=
  topFormChartIntegral λ₄ b (nativeTwoHodgeTopForm b g A) p s

/-- Comparison of the actual Haar chart integral of the native Hodge
self-pairing with the unweighted coordinate L² mass. -/
theorem nativeTwoHodgeChartIntegral_compare_compact (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) (p : M) {s : Set K}
    (hsc : IsCompact s) (hsn : s.Nonempty) (hs : s ⊆ (chartAt K p).target) :
    ∃ a > 0, ∃ B > 0, ∀ A : Form K M 2, A.IsSmooth →
      a * (∫ y in s, ‖Form.inChart A p y‖^2 ∂λ₄) ≤ nativeTwoHodgeChartMass b g A p s ∧
      nativeTwoHodgeChartMass b g A p s ≤ B * (∫ y in s, ‖Form.inChart A p y‖^2 ∂λ₄) := by
  obtain ⟨a,ha,B,hB,hh⟩ := nativeChartTwoHodgeQuadratic_bounds_compact b ho g hg p hsc hsn hs
  refine ⟨a,ha,B,hB,?_⟩
  intro A hA
  let N (y : K) := ‖Form.inChart A p y‖^2
  let Q (y : K) := nativeChartTwoHodgeQuadratic b (metricInChart g p y) (Form.inChart A p y)
  let T := nativeTwoHodgeTopForm b g A
  have hTs : T.IsSmooth :=
    formWedgeTo_isSmooth b (rfl : 2+2=4) A _ hA
      (manifoldHodgeStar_isSmooth b ho (rfl : 2+2=4) g hg A hA)
  have hQe : EqOn (topFormCoefficient b T p) Q s :=
    fun y hy ↦ nativeTwoHodge_chartCoefficient b ho g A p (hs hy)
  have hTc : ContinuousOn (topFormCoefficient b T p) s :=
    (topFormCoefficient_isSmooth b T hTs p).continuousOn.mono hs
  have hN : IntegrableOn N s λ₄ :=
    (((hA p).continuousOn.mono hs).norm.pow 2).integrableOn_compact hsc
  have hQcont : ContinuousOn Q s := hTc.congr (fun _ hy ↦ (hQe hy).symm)
  have hQ : IntegrableOn Q s λ₄ := hQcont.integrableOn_compact hsc
  have e : nativeTwoHodgeChartMass b g A p s = ∫ y in s, Q y ∂λ₄ :=
    setIntegral_congr_fun hsc.measurableSet hQe
  have hL : (∫ y in s, a*N y ∂λ₄) ≤ ∫ y in s, Q y ∂λ₄ :=
    setIntegral_mono_on (hN.const_mul a) hQ hsc.measurableSet
      (fun y hy ↦ (hh y hy (Form.inChart A p y)).1)
  have hR : (∫ y in s, Q y ∂λ₄) ≤ ∫ y in s, B*N y ∂λ₄ :=
    setIntegral_mono_on hQ (hN.const_mul B) hsc.measurableSet
      (fun y hy ↦ (hh y hy (Form.inChart A p y)).2)
  rw [integral_const_mul] at hL hR
  exact ⟨hL.trans_eq e.symm,e.trans_le hR⟩


open Ch17NativeTwoFormCutoff Ch17ManifoldHodgeLaplacian

/-- Smoothness of the actual Gram field is independent of the fixed
basis used to test it. -/
theorem nativeMetricCoefficientsSmooth_change_frame (b c : B₄)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) :
    MetricCoefficientsSmooth c g := by
  intro p i j
  have hG : ContDiffOn ℝ ∞ (fun y ↦ chartMetricBilinearCLM b (metricInChart g p y))
      (chartAt K p).target :=
    chartMetricBilinearCLM_contDiffOn b (metricInChart g p) _ (hg p)
  have hi : ContDiffOn ℝ ∞ (fun y ↦ chartMetricBilinearCLM b (metricInChart g p y) (c i))
      (chartAt K p).target := hG.clm_apply contDiffOn_const
  have hij : ContDiffOn ℝ ∞ (fun y ↦ chartMetricBilinearCLM b (metricInChart g p y) (c i) (c j))
      (chartAt K p).target := hi.clm_apply contDiffOn_const
  simpa only [chartMetricBilinearCLM_apply] using hij

/-- The actual manifold star is unchanged under an oriented change of
the constant coordinate reference frame. -/
theorem nativeManifoldHodgeStar_eq_orientedFrame {k l : ℕ} (b c : B₄)
    (ho : PositiveAtlas b M) (hor : c.orientation = b.orientation)
    (h : k+l=4) (g : RiemannianMetric K M) (A : Form K M k) :
    manifoldHodgeStar b h g A = manifoldHodgeStar c h g A := by
  apply form_eq_of_inChart
  intro p y hy
  have hc : PositiveAtlas c M := ho
  rw [manifoldHodgeStar_inChart b ho h g A p hy,manifoldHodgeStar_inChart c hc h g A p hy]
  unfold starInChart
  obtain ⟨d,hd,hdor⟩ := metric_exists_oriented_orthonormal_basis b (metricInChart g p y)
  exact coordinateHodgeStar_eq_of_oriented_frames b c d h (metricInChart g p y)
    hd hdor (hdor.trans hor.symm) (Form.inChart A p y)

theorem nativeManifoldDeltaTwo_eq_orientedFrame (b c : B₄)
    (ho : PositiveAtlas b M) (hor : c.orientation = b.orientation)
    (g : RiemannianMetric K M) (A : Form K M 2) :
    manifoldMetricCodifferential b (k := 1) (by decide) g A =
      manifoldMetricCodifferential c (k := 1) (by decide) g A := by
  unfold manifoldMetricCodifferential
  simp only [nativeManifoldHodgeStar_eq_orientedFrame b c ho hor]

/-- An actual model form, obtained by multiplying the manifold chart
coefficients by a fixed smooth scalar cutoff. -/
def nativeChartCutoffExtension {k : ℕ} (p : M) (χ : K → ℝ) (A : Form K M k) :
    Form K K k := fun y ↦ χ y • Form.inChart A p y

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
/-- Chart coefficients only need to be smooth on the chart target.
The compactly supported cutoff gives a genuine globally smooth model form. -/
theorem nativeChartCutoffExtension_isSmooth {k : ℕ} (p : M) (χ : K → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hsub : tsupport χ ⊆ (chartAt K p).target)
    (A : Form K M k) (hA : A.IsSmooth) : (nativeChartCutoffExtension p χ A).IsSmooth := by
  apply (isSmooth_flatForm_iff _).2
  change ContDiff ℝ ∞ (fun y ↦ χ y • Form.inChart A p y)
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ (chartAt K p).target
  · exact ((hχ.contDiffOn.smul (hA p)) y hy).contDiffAt ((chartAt K p).open_target.mem_nhds hy)
  · have hn : y ∉ tsupport χ := fun ht ↦ hy (hsub ht)
    rw [notMem_tsupport_iff_eventuallyEq] at hn
    have he : (fun z ↦ χ z • Form.inChart A p z) =ᶠ[nhds y] (fun _ : K ↦ (0 : Alt k)) := by
      filter_upwards [hn] with z hz
      change χ z = 0 at hz
      rw [hz,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem modelExteriorWithin_eq_global {k : ℕ} {s : Set K}
    (hs : IsOpen s) {y : K} (hy : y ∈ s) (A : K → Alt k) :
    extDerivWithin A s y = extDeriv A y := by
  unfold extDerivWithin extDeriv
  rw [fderivWithin_of_isOpen hs hy]

private theorem metricDeltaTwo_eq_local_agreement (b : B₄) (g : K → PositiveInnerProduct K)
    {s t : Set K} (hs : IsOpen s) (ht : IsOpen t)
    (A B : K → Alt 2) (hAB : EqOn A B s) {y : K} (hy : y ∈ s) (hyt : y ∈ t) :
    metricCodifferentialWithin b (k := 1) (by decide) g s A y =
      metricCodifferentialWithin b (k := 1) (by decide) g t B y := by
  let S (F : K → Alt 2) (z : K) := coordinateHodgeStar b (rfl : 2+2=4) (gramOfMetric b (g z)) (F z)
  have he : EqOn (S A) (S B) s := by
    intro z hz
    dsimp only [S]
    rw [hAB hz]
  change ((-1 : ℝ)^13) • coordinateHodgeStar b (rfl : 3+1=4) (gramOfMetric b (g y))
      (extDerivWithin (S A) s y) =
    ((-1 : ℝ)^13) • coordinateHodgeStar b (rfl : 3+1=4) (gramOfMetric b (g y))
      (extDerivWithin (S B) t y)
  rw [extDerivWithin_congr' he hy,modelExteriorWithin_eq_global hs hy (S B),
    modelExteriorWithin_eq_global ht hyt (S B)]

/-- All 24 actual coefficient derivatives in a frozen frame,
without changing the original manifold chart. -/
def nativeManifoldChartTwoJetEnergy (b : B₄) (A : Form K M 2) (p : M) (y : K) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 6,
    (fderiv ℝ (Form.inChart A p) y (b i) (basisTuple b (Ch17HodgeFrameFour.pairEnum j)))^2


/-- An actual manifold chart version of the two-form interior estimate.
The model coordinates are the original chart, with a frozen orthonormal
frame chosen only at the center. The right side is the genuine native
Hodge self-pairing integral over the larger compact chart, not a proxy
unweighted norm. No finite-cover or global compactness assertion is used. -/
theorem nativeTwoHodgeInteriorEstimate_compactChart (b : B₄)
    (ho : PositiveAtlas b M) (g : RiemannianMetric K M)
    (hg : MetricCoefficientsSmooth b g) (p : M) :
    let q := chartAt K p p
    ∃ c : B₄, c.orientation = b.orientation ∧ (metricInChart g p q).bilinear = c.toDual ∧
      ∃ r > 0, ∃ R > r, Metric.closedBall q R ⊆ (chartAt K p).target ∧
       IsCompact ((chartAt K p).symm '' Metric.closedBall q R) ∧
       ∃ L ≥ 0, ∀ A : Form K M 2, A.IsSmooth → A.exteriorDerivative = 0 →
        manifoldMetricCodifferential b (k := 1) (by decide) g A = 0 →
        (∫ y in Metric.ball q r, nativeManifoldChartTwoJetEnergy c A p y ∂λ₄) ≤
          L * nativeTwoHodgeChartMass b g A p (Metric.closedBall q R) := by
  dsimp only
  let q := chartAt K p p
  obtain ⟨R,hR,hRsub,hRc,_⟩ := nativeCompactCoordinateBall_exists p
  let s := Metric.closedBall q R
  have hsc : IsCompact s := isCompact_closedBall q R
  have hsn : s.Nonempty := ⟨q,Metric.mem_closedBall_self hR.le⟩
  obtain ⟨a,ha,_,_,hMass⟩ := nativeTwoHodgeChartIntegral_compare_compact b ho g hg p hsc hsn hRsub
  obtain ⟨c,hc,hcor⟩ := metric_exists_oriented_orthonormal_basis b (metricInChart g p q)
  have hgc : MetricCoefficientsSmooth c g := nativeMetricCoefficientsSmooth_change_frame b c g hg
  have hoc : PositiveAtlas c M := ho
  let V := Metric.ball q (R/4)
  have hV : IsOpen V := Metric.isOpen_ball
  have hqV : q ∈ V := Metric.mem_ball_self (by linarith)
  have hVs : V ⊆ s := by
    intro y hy
    have hy' : dist y q < R/4 := hy
    exact hy'.le.trans (by linarith)
  have hVt : V ⊆ (chartAt K p).target := hVs.trans hRsub
  let φ : ContDiffBump q :=
    { rIn := R/4, rOut := R/2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  let χ : K → ℝ := φ
  have hχ : ContDiff ℝ ∞ χ := φ.contDiff
  have hχs : tsupport χ ⊆ s := by
    change tsupport (φ : K → ℝ) ⊆ s
    rw [φ.tsupport_eq]
    intro y hy
    have hy' : dist y q ≤ R/2 := hy
    exact hy'.trans (by linarith)
  have hχt := hχs.trans hRsub
  let m := metricInChart g p
  have hm : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ (m y).bilinear (c i) (c j)) V := by
    intro i j
    have h : ContDiffOn ℝ ∞ (fun y ↦ (m y).bilinear (c i) (c j)) (chartAt K p).target :=
      hgc p i j
    exact h.mono hVt
  obtain ⟨r₀,hr₀,R₀,hrR,hR₀V,L,hL,hEst⟩ :=
    nativeTwoIntegrated_interiorCaccioppoli_local c m hV hqV hc hm
  let r := min r₀ (R/8)
  have hr : 0 < r := lt_min hr₀ (by linarith)
  have hrR' : r < R := (min_le_right r₀ (R/8)).trans_lt (by linarith)
  have hrR₀ : Metric.ball q r ⊆ Metric.ball q r₀ := by
    intro y hy
    change dist y q < r at hy
    exact hy.trans_le (min_le_left r₀ (R/8))
  have hInnerV : Metric.ball q r₀ ⊆ V := by
    intro y hy
    apply hR₀V
    exact (show dist y q < r₀ from hy).trans hrR
  refine ⟨c,hcor,hc,r,hr,R,hrR',hRsub,hRc,L/a,div_nonneg hL ha.le,?_⟩
  intro A hA hd hδ
  let F := Form.inChart A p
  let B := nativeChartCutoffExtension p χ A
  have hB : B.IsSmooth := nativeChartCutoffExtension_isSmooth p χ hχ hχt A hA
  have hAgree : EqOn (flatCoefficients B) F V := by
    intro y hy
    have hφ : χ y = 1 := φ.one_of_mem_closedBall
      ((show dist y q < R/4 from hy).le)
    change χ y • F y = F y
    rw [hφ,one_smul]
  have hBd : ∀ y ∈ V, flatCoefficients B.exteriorDerivative y = 0 := by
    intro y hy
    have hyt := hVt hy
    have hChart : extDerivWithin F (chartAt K p).target y = 0 := by
      rw [← realExteriorDerivative_inChart A hA p hyt,hd]
      rfl
    rw [← flatD_eq_exteriorDerivative]
    change extDeriv (flatCoefficients B) y = 0
    rw [← modelExteriorWithin_eq_global hV hy (flatCoefficients B),
      extDerivWithin_congr' hAgree hy,
      modelExteriorWithin_eq_global hV hy F,
      ← modelExteriorWithin_eq_global (chartAt K p).open_target hyt F]
    exact hChart
  have hBc : ∀ y ∈ V, metricCodifferentialWithin c (k := 1) (by decide) m V (flatCoefficients B) y = 0 := by
    intro y hy
    have hyt := hVt hy
    have hδc : manifoldMetricCodifferential c (k := 1) (by decide) g A = 0 :=
      (nativeManifoldDeltaTwo_eq_orientedFrame b c ho hcor g A).symm.trans hδ
    rw [metricDeltaTwo_eq_local_agreement c m hV (chartAt K p).open_target _ _ hAgree hy hyt]
    rw [← manifoldMetricCodifferential_inChart c hoc (by decide) g hgc A hA p hyt,hδc]
    rfl
  have hJet : EqOn (nativeManifoldChartTwoJetEnergy c A p) (nativeTwoDerivativeEnergy c B)
      (Metric.ball q r₀) := by
    intro y hy
    have he : flatCoefficients B =ᶠ[nhds y] F := by
      filter_upwards [hV.mem_nhds (hInnerV hy)] with z hz
      exact hAgree hz
    change (∑ i : Fin 4, ∑ j : Fin 6,
        (fderiv ℝ F y (c i) (basisTuple c (Ch17HodgeFrameFour.pairEnum j)))^2) =
      ∑ i : Fin 4, ∑ j : Fin 6,
        (fderiv ℝ (flatCoefficients B) y (c i) (basisTuple c (Ch17HodgeFrameFour.pairEnum j)))^2
    rw [he.fderiv_eq]
  let J := nativeTwoDerivativeEnergy c B
  have hBs : tsupport (flatCoefficients B) ⊆ tsupport χ := by
    apply closure_mono
    intro y hy hz
    apply hy
    change χ y • F y = 0
    rw [hz,zero_smul]
  have hBcomp : HasCompactSupport (flatCoefficients B) :=
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hBs
  have hJi : IntegrableOn J (Metric.ball q r₀) λ₄ :=
    (nativeTwoDerivativeEnergy_integrable c B hB hBcomp).integrableOn
  have hJpos (y : K) : 0 ≤ J y := by
    unfold J nativeTwoDerivativeEnergy
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsJet : (∫ y in Metric.ball q r, nativeManifoldChartTwoJetEnergy c A p y ∂λ₄) ≤
      ∫ y in Metric.ball q r₀, nativeTwoDerivativeEnergy c B y ∂λ₄ := by
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet (hJet.mono hrR₀)]
    exact setIntegral_mono_set hJi (ae_of_all _ hJpos) (ae_of_all _ hrR₀)
  have hmEq : (∫ y in Metric.ball q R₀, ‖flatCoefficients B y‖^2 ∂λ₄) =
      ∫ y in Metric.ball q R₀, ‖F y‖^2 ∂λ₄ :=
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun y hy ↦ by rw [hAgree (hR₀V hy)])
  have hFi : IntegrableOn (fun y ↦ ‖F y‖^2) s λ₄ :=
    (((hA p).continuousOn.mono hRsub).norm.pow 2).integrableOn_compact hsc
  have hmMono : (∫ y in Metric.ball q R₀, ‖F y‖^2 ∂λ₄) ≤ ∫ y in s, ‖F y‖^2 ∂λ₄ :=
    setIntegral_mono_set hFi (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ (hR₀V.trans hVs))
  have hMass' := (hMass A hA).1
  let Jg := nativeTwoHodgeChartMass b g A p s
  have hfinal : (∫ y in s, ‖F y‖^2 ∂λ₄) ≤ Jg/a := (le_div_iff₀ ha).2 (by
    rw [mul_comm]
    exact hMass')
  calc
    _ ≤ ∫ y in Metric.ball q r₀, nativeTwoDerivativeEnergy c B y ∂λ₄ := hsJet
    _ ≤ L * (∫ y in Metric.ball q R₀, ‖flatCoefficients B y‖^2 ∂λ₄) := hEst B hB hBd hBc
    _ ≤ L * (∫ y in s, ‖F y‖^2 ∂λ₄) := by
      rw [hmEq]
      exact mul_le_mul_of_nonneg_left hmMono hL
    _ ≤ L*(Jg/a) := mul_le_mul_of_nonneg_left hfinal hL
    _ = _ := by change L*(Jg/a) = (L/a)*Jg; ring

end Charts
end CannasHarness.Smooth.Ch17NativeChartDensity
