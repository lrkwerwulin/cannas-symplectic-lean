import CannasHarness.CodexAIGCChapter17NativeCodifferentialTwoPrincipal
import CannasHarness.CodexAIGCChapter17NativeFlatTwoGaffneyLocalIntegrated
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Native cutoff identities for the actual manifold forms and their
coordinate analytic inputs. No global estimate or harmonic finiteness
is asserted here. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxSynthPendingDepth 5
noncomputable section

open Set Module MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch17NativeTwoFormCutoff

open Ch15ChartNaturality Ch17HodgeOverlap Ch17HodgeCovector Ch17VariableHodgeStar
  Ch17PrincipalSymbol Ch17ManifoldHodgeLaplacian Ch30CartanPrincipal

section Pullback
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Genuine alternating wedge by a covector commutes with linear pullback. -/
theorem nativeWedgeCovector_pullback_clm {k : ℕ} (e : E →L[ℝ] E)
    (ξ : E →L[ℝ] ℝ) (A : NativeAlt E k) :
    (wedgeCovector ξ A).compContinuousLinearMap e =
      wedgeCovector (ξ.comp e) (A.compContinuousLinearMap e) := by
  ext v
  simp only [compContinuousLinearMap_apply, wedgeCovector_apply, ContinuousLinearMap.comp_apply]
  rfl

theorem nativeWedgeCovector_norm_le {k : ℕ} (ξ : E →L[ℝ] ℝ) (A : NativeAlt E k) :
    ‖wedgeCovector ξ A‖ ≤ ((k : ℝ)+1)*‖ξ‖*‖A‖ := by
  unfold wedgeCovector
  calc
    ‖alternatizeUncurryFin (ξ.smulRight A)‖ ≤ (↑k+1)*‖ξ.smulRight A‖ :=
      norm_alternatizeUncurryFin_le _
    _ = _ := by rw [ContinuousLinearMap.norm_smulRight_apply, mul_assoc]

theorem nativeContraction_norm_le {k : ℕ} (A : NativeAlt E (k+1)) (X : E) :
    ‖A.curryLeft X‖ ≤ ‖A‖*‖X‖ := by
  simpa only [norm_curryLeft] using A.curryLeft.le_opNorm X

/-- The ordinary musical dual commutes with a surjective linear pullback of
the positive inner product, using its actual bilinear characterization. -/
theorem nativeMetricDualFour_map_pullback (b : Basis (Fin 4) ℝ E)
    (g g' : PositiveInnerProduct E) (e : E →L[ℝ] E) (he : Function.Surjective e)
    (hmetric : ∀ u v, g'.bilinear u v = g.bilinear (e u) (e v))
    (ξ : E →L[ℝ] ℝ) :
    e (nativeMetricDualFour b g' (ξ.comp e)) = nativeMetricDualFour b g ξ := by
  let X := nativeMetricDualFour b g' (ξ.comp e)
  have hX : g'.bilinear X = (ξ.comp e).toLinearMap := nativeMetricDualFour_bilinear b g' _
  have hY : g.bilinear (e X) = ξ.toLinearMap := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := he v
    have hv := DFunLike.congr_fun hX w
    rw [hmetric] at hv
    exact hv
  exact (nativeMetricDualFour_existsUnique b g ξ).unique hY (nativeMetricDualFour_bilinear b g ξ)

end Pullback

section Manifold
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Literal cutoff multiplication of an actual native manifold form. -/
def cutoffForm {k : ℕ} (χ : M → ℝ) (A : Form E M k) : Form E M k :=
  fun q ↦ χ q • A q

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem cutoffForm_inChart {k : ℕ} (χ : M → ℝ) (A : Form E M k) (p : M) :
    Form.inChart (cutoffForm χ A) p =
      fun y ↦ χ ((chartAt E p).symm y) • Form.inChart A p y := by
  funext y
  ext v
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem inChart_addForm {k : ℕ} (A B : Form E M k) (p : M) (y : E) :
    Form.inChart (fun q ↦ A q + B q) p y = Form.inChart A p y + Form.inChart B p y := by
  ext v
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem inChart_subForm {k : ℕ} (A B : Form E M k) (p : M) (y : E) :
    Form.inChart (fun q ↦ A q - B q) p y = Form.inChart A p y - Form.inChart B p y := by
  ext v
  rfl

private theorem cutoffChart_smooth (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ) (p : M) :
    ContDiffOn ℝ ∞ (fun y ↦ χ ((chartAt E p).symm y)) (chartAt E p).target :=
  contMDiffOn_iff_contDiffOn.mp (hχ.comp_contMDiffOn contMDiffOn_chart_symm)

theorem cutoffForm_isSmooth {k : ℕ} (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ)
    (A : Form E M k) (hA : A.IsSmooth) : (cutoffForm χ A).IsSmooth := by
  intro p
  rw [cutoffForm_inChart]
  exact (cutoffChart_smooth χ hχ p).smul (hA p)

private abbrev invDeriv (p : M) (y : E) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y

private abbrev scalarDerivative (χ : M → ℝ) (q : M) : E →L[ℝ] ℝ :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) χ q

private abbrev modelTensor {k : ℕ} (A : Form E M k) (q : M) : NativeAlt E k := A q

private theorem cutoffChart_derivative (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ)
    (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    fderivWithin ℝ (fun z ↦ χ ((chartAt E p).symm z)) (chartAt E p).target y =
      (scalarDerivative χ ((chartAt E p).symm y)).comp (invDeriv p y) := by
  change fderivWithin ℝ (χ ∘ (chartAt E p).symm) _ _ = _
  rw [fderivWithin_of_isOpen (chartAt E p).open_target hy, ← mfderiv_eq_fderiv]
  have hm : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
  exact mfderiv_comp y (hχ.contMDiffAt.mdifferentiableAt (by simp))
    (hm.mdifferentiableAt (by simp))

/-- The actual intrinsic zeroth-order correction in the exterior rule. -/
def cutoffExteriorTerm {k : ℕ} (χ : M → ℝ) (A : Form E M k) : Form E M (k+1) :=
  fun q ↦ (show NativeAlt E (k+1) from
    wedgeCovector (E := E) (scalarDerivative (E := E) χ q) (modelTensor A q))

private theorem cutoffExteriorTerm_inChart {k : ℕ} (χ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ) (A : Form E M k)
    (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    Form.inChart (cutoffExteriorTerm χ A) p y =
      wedgeCovector (fderivWithin ℝ (fun z ↦ χ ((chartAt E p).symm z)) (chartAt E p).target y)
        (Form.inChart A p y) := by
  let q := (chartAt E p).symm y
  change (wedgeCovector (scalarDerivative (E := E) χ q) (modelTensor A q)).compContinuousLinearMap (invDeriv p y) =
    wedgeCovector (fderivWithin ℝ (fun z ↦ χ ((chartAt E p).symm z)) (chartAt E p).target y)
      ((modelTensor A q).compContinuousLinearMap (invDeriv p y))
  rw [nativeWedgeCovector_pullback_clm, cutoffChart_derivative χ hχ p y hy]

/-- Full intrinsic cutoff product for the original real exterior derivative. -/
theorem nativeExteriorDerivative_cutoff {k : ℕ} (χ : M → ℝ)
    (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ) (A : Form E M k) (hA : A.IsSmooth) :
    (cutoffForm χ A).exteriorDerivative =
      (fun q ↦ cutoffForm χ A.exteriorDerivative q + cutoffExteriorTerm χ A q) := by
  apply form_eq_of_inChart
  intro p y hy
  rw [realExteriorDerivative_inChart _ (cutoffForm_isSmooth χ hχ A hA) p hy, cutoffForm_inChart,
    inChart_addForm,cutoffForm_inChart]
  dsimp only
  rw [realExteriorDerivative_inChart A hA p hy,cutoffExteriorTerm_inChart χ hχ A p y hy]
  exact nativeExteriorDerivative_productWithin ((chartAt E p).open_target.uniqueDiffOn y hy)
    (fun z ↦ χ ((chartAt E p).symm z)) (Form.inChart A p)
    ((cutoffChart_smooth χ hχ p y hy).differentiableWithinAt (by simp))
    ((hA p y hy).differentiableWithinAt (by simp))

/-- The actual contraction with the metric gradient of the cutoff, on
the tangent space at the point, independent of a chart derivative. -/
def cutoffContractionTerm (b : Basis (Fin 4) ℝ E) (g : RiemannianMetric E M)
    (χ : M → ℝ) (A : Form E M 2) : Form E M 1 :=
  fun q ↦ (modelTensor A q).curryLeft (nativeMetricDualFour b (g q) (scalarDerivative χ q))

private theorem inverseDeriv_surjective (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    Function.Surjective (invDeriv p y) := by
  let q := (chartAt E p).symm y
  have hs : q ∈ (chartAt E p).source := (chartAt E p).map_target hy
  have he : chartAt E p q = y := (chartAt E p).right_inv hy
  have h := chartInverse_forwardDeriv p q hs
  rw [he] at h
  intro v
  exact ⟨mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) q v,DFunLike.congr_fun h v⟩

private theorem metricInChart_eval (g : RiemannianMetric E M) (p : M)
    (y : E) (hy : y ∈ (chartAt E p).target) (u v : E) :
    (metricInChart g p y).bilinear u v =
      (g ((chartAt E p).symm y)).bilinear (invDeriv p y u) (invDeriv p y v) := by
  unfold metricInChart
  rw [dif_pos hy]
  rfl

private theorem cutoffContractionTerm_inChart (b : Basis (Fin 4) ℝ E)
    (g : RiemannianMetric E M) (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ)
    (A : Form E M 2) (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    Form.inChart (cutoffContractionTerm b g χ A) p y =
      (Form.inChart A p y).curryLeft (nativeMetricDualFour b (metricInChart g p y)
        (fderivWithin ℝ (fun z ↦ χ ((chartAt E p).symm z)) (chartAt E p).target y)) := by
  let q := (chartAt E p).symm y
  let ξ : E →L[ℝ] ℝ := scalarDerivative χ q
  let e := invDeriv p y
  have hDual : e (nativeMetricDualFour b (metricInChart g p y) (ξ.comp e)) =
      nativeMetricDualFour b (g q) ξ :=
    nativeMetricDualFour_map_pullback b (g q) (metricInChart g p y) e (inverseDeriv_surjective p y hy)
      (metricInChart_eval g p y hy) ξ
  rw [cutoffChart_derivative χ hχ p y hy]
  change ((modelTensor A q).curryLeft (nativeMetricDualFour b (g q) ξ)).compContinuousLinearMap e =
    ((modelTensor A q).compContinuousLinearMap e).curryLeft (nativeMetricDualFour b (metricInChart g p y) (ξ.comp e))
  rw [curryLeft_compContinuousLinearMap,hDual]

variable [FiniteDimensional ℝ E]

/-- Full intrinsic signed δ₂ cutoff product on the actual manifold, with
the negative metric-gradient contraction, not merely principal evaluation
at a zero of χ. -/
theorem nativeManifoldCodifferentialTwo_cutoff (b : Basis (Fin 4) ℝ E)
    (ho : PositiveAtlas b M) (g : RiemannianMetric E M) (hg : MetricCoefficientsSmooth b g)
    (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ)
    (A : Form E M 2) (hA : A.IsSmooth) :
    manifoldMetricCodifferential b (k := 1) (by decide) g (cutoffForm χ A) =
      (fun q ↦ cutoffForm χ (manifoldMetricCodifferential b (k := 1) (by decide) g A) q -
        cutoffContractionTerm b g χ A q) := by
  apply form_eq_of_inChart
  intro p y hy
  rw [manifoldMetricCodifferential_inChart b ho (by decide) g hg _ (cutoffForm_isSmooth χ hχ A hA) p hy,
    cutoffForm_inChart, inChart_subForm,cutoffForm_inChart]
  dsimp only
  rw [manifoldMetricCodifferential_inChart b ho (by decide) g hg A hA p hy,
    cutoffContractionTerm_inChart b g χ hχ A p y hy]
  rw [nativeMetricCodifferentialWithin_product b (k := 1) (by decide) (metricInChart g p)
      (chartAt E p).open_target hy (hg p) (fun z ↦ χ ((chartAt E p).symm z)) (Form.inChart A p)
      ((cutoffChart_smooth χ hχ p y hy).differentiableWithinAt (by simp)) (hA p),
    nativeMetricCodiffStarTerm_two, sub_eq_add_neg]

end Manifold

section ManifoldBounds
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Pointwise norm of the actual zeroth-order exterior cutoff correction. -/
theorem cutoffExteriorTerm_norm_le {k : ℕ} (χ : M → ℝ) (A : Form E M k) (q : M) :
    ‖modelTensor (E := E) (cutoffExteriorTerm χ A) q‖ ≤
      ((k : ℝ)+1)*‖scalarDerivative (E := E) χ q‖*‖modelTensor (E := E) A q‖ :=
  nativeWedgeCovector_norm_le _ _

/-- Pointwise norm of the actual contraction by the metric cutoff gradient. -/
theorem cutoffContractionTerm_norm_le (b : Basis (Fin 4) ℝ E) (g : RiemannianMetric E M)
    (χ : M → ℝ) (A : Form E M 2) (q : M) :
    ‖modelTensor (E := E) (cutoffContractionTerm b g χ A) q‖ ≤
      ‖modelTensor (E := E) A q‖*‖nativeMetricDualFour b (g q) (scalarDerivative (E := E) χ q)‖ :=
  nativeContraction_norm_le _ _

end ManifoldBounds

section EuclideanLocalization
open Ch17FlatTwoGaffney
local notation "B₄" => Basis (Fin 4) ℝ K
local notation "Alt" => NativeAlt K
local notation "λ₄" => (volume : Measure K)

/-- Multiplying an arbitrary smooth form by a supported cutoff never
enlarges the closed support beyond the support of the cutoff. -/
theorem nativeFlatCutoff_tsupport_subset (χ : K → ℝ) (A : Form K K 2) :
    tsupport (flatCoefficients (cutoffForm χ A)) ⊆ tsupport χ := by
  apply closure_mono
  intro x hx hz
  apply hx
  change χ x • flatCoefficients A x = 0
  rw [hz,zero_smul]

private theorem metricDualZero (b : B₄) (g : PositiveInnerProduct K) :
    nativeMetricDualFour b g (0 : K →L[ℝ] ℝ) = 0 := by
  have hh : g.bilinear (0 : K) = (0 : K →L[ℝ] ℝ).toLinearMap := by
    rw [_root_.map_zero]
    rfl
  exact (nativeMetricDualFour_existsUnique b g (0 : K →L[ℝ] ℝ)).unique
    (nativeMetricDualFour_bilinear b g _) hh

/-- The actual coordinate codifferential is local: outside the closed
support of the argument it is zero, even if the metric is only smooth
on an open set not containing the point. -/
theorem nativeMetricDeltaTwo_zero_off_tsupport (b : B₄) (g : K → PositiveInnerProduct K)
    (U : Set K) (B : K → Alt 2) {x : K} (hx : x ∉ tsupport B) :
    metricCodifferentialWithin b (k := 1) (by decide) g U B x = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hx
  let S (y : K) := coordinateHodgeStar b (rfl : 2+2=4) (gramOfMetric b (g y)) (B y)
  have hS : S =ᶠ[nhds x] (fun _ : K ↦ (0 : Alt 2)) := by
    filter_upwards [hx] with y hy
    change B y = 0 at hy
    change coordinateHodgeStar b (rfl : 2+2=4) (gramOfMetric b (g y)) (B y) = 0
    rw [hy,← nativeCoordinateStarCLM_apply b (rfl : 2+2=4),_root_.map_zero]
  have hD : fderivWithin ℝ S U x = 0 := by
    rw [hS.fderivWithin_eq_of_nhds,fderivWithin_const_apply]
  change ((-1 : ℝ)^13) • coordinateHodgeStar b (rfl : 3+1=4) (gramOfMetric b (g x))
    ((alternatizeUncurryFinCLM ℝ K ℝ) (fderivWithin ℝ S U x)) = _
  rw [hD,_root_.map_zero,← nativeCoordinateStarCLM_apply b (rfl : 3+1=4),_root_.map_zero,smul_zero]

private theorem dCutoff_closed (χ : K → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (A : Form K K 2) (hA : A.IsSmooth) {U : Set K} (hs : tsupport χ ⊆ U)
    (hd : ∀ x ∈ U, flatCoefficients A.exteriorDerivative x = 0) (x : K) :
    flatCoefficients (cutoffForm χ A).exteriorDerivative x =
      wedgeCovector (fderiv ℝ χ x) (flatCoefficients A x) := by
  have h := congrFun (nativeExteriorDerivative_cutoff χ hχ.contMDiff A hA) x
  change flatCoefficients (cutoffForm χ A).exteriorDerivative x =
    χ x • flatCoefficients A.exteriorDerivative x +
      wedgeCovector (scalarDerivative χ x) (flatCoefficients A x) at h
  have hscalar : scalarDerivative χ x = fderiv ℝ χ x := mfderiv_eq_fderiv
  rw [hscalar] at h
  have hz : χ x • flatCoefficients A.exteriorDerivative x = 0 := by
    by_cases hx : x ∈ U
    · rw [hd x hx,smul_zero]
    · have hh : x ∉ tsupport χ := fun ht ↦ hx (hs ht)
      rw [image_eq_zero_of_notMem_tsupport hh,zero_smul]
  simpa only [hz,zero_add] using h

private theorem deltaCutoff_coclosed (b : B₄) (g : K → PositiveInnerProduct K)
    {U : Set K} (hU : IsOpen U)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ (g y).bilinear (b i) (b j)) U)
    (χ : K → ℝ) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ U)
    (A : Form K K 2) (hA : A.IsSmooth)
    (hδ : ∀ x ∈ U, metricCodifferentialWithin b (k := 1) (by decide) g U (flatCoefficients A) x = 0)
    (x : K) :
    metricCodifferentialWithin b (k := 1) (by decide) g U (flatCoefficients (cutoffForm χ A)) x =
      -(flatCoefficients A x).curryLeft (nativeMetricDualFour b (g x) (fderiv ℝ χ x)) := by
  by_cases hx : x ∈ U
  · change metricCodifferentialWithin b (k := 1) (by decide) g U
      (fun y ↦ χ y • flatCoefficients A y) x = _
    rw [nativeMetricCodifferentialWithin_product b (k := 1) (by decide) g hU hx hg χ _
        ((hχ.differentiable (by simp) x).differentiableWithinAt) ((isSmooth_flatForm_iff A).mp hA).contDiffOn,
      hδ x hx,smul_zero,zero_add,nativeMetricCodiffStarTerm_two,fderivWithin_of_isOpen hU hx]
  · have hxχ : x ∉ tsupport χ := fun h ↦ hx (hs h)
    have hxA : x ∉ tsupport (flatCoefficients (cutoffForm χ A)) :=
      fun h ↦ hxχ (nativeFlatCutoff_tsupport_subset χ A h)
    rw [nativeMetricDeltaTwo_zero_off_tsupport b g U _ hxA,
      fderiv_of_notMem_tsupport ℝ hxχ,metricDualZero,_root_.map_zero,neg_zero]

private def exteriorTuples (b : B₄) : Fin 4 → Fin 3 → K :=
  ![![b 0,b 1,b 2],![b 0,b 1,b 3],![b 0,b 2,b 3],![b 1,b 2,b 3]]

/-- Squared rows of the actual exterior cutoff error. -/
def nativeTwoCutoffExteriorErrorEnergy (b : B₄) (χ : K → ℝ) (A : Form K K 2) (x : K) : ℝ :=
  ∑ j : Fin 4, (wedgeCovector (fderiv ℝ χ x) (flatCoefficients A x) (exteriorTuples b j))^2

/-- Squared rows of the actual metric-gradient contraction cutoff error. -/
def nativeTwoCutoffContractionErrorEnergy (b : B₄) (g : K → PositiveInnerProduct K)
    (χ : K → ℝ) (A : Form K K 2) (x : K) : ℝ :=
  ∑ j : Fin 4, ((flatCoefficients A x).curryLeft
    (nativeMetricDualFour b (g x) (fderiv ℝ χ x)) ![b j])^2

private theorem cutoffExteriorEnergy_eq_actual_closed (b : B₄)
    (χ : K → ℝ) (hχ : ContDiff ℝ ∞ χ) (A : Form K K 2) (hA : A.IsSmooth)
    {U : Set K} (hs : tsupport χ ⊆ U)
    (hd : ∀ x ∈ U, flatCoefficients A.exteriorDerivative x = 0) :
    nativeTwoExteriorEnergy b (cutoffForm χ A) = nativeTwoCutoffExteriorErrorEnergy b χ A := by
  funext x
  change (∑ j : Fin 4, (flatCoefficients (cutoffForm χ A).exteriorDerivative x (exteriorTuples b j))^2) = _
  rw [dCutoff_closed χ hχ A hA hs hd x]
  rfl

private theorem cutoffContractionEnergy_eq_actual_coclosed (b : B₄) (g : K → PositiveInnerProduct K)
    {U : Set K} (hU : IsOpen U)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ (g y).bilinear (b i) (b j)) U)
    (χ : K → ℝ) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ U) (A : Form K K 2)
    (hA : A.IsSmooth)
    (hδ : ∀ x ∈ U, metricCodifferentialWithin b (k := 1) (by decide) g U (flatCoefficients A) x = 0) :
    nativeTwoVariableDeltaEnergy b g U (cutoffForm χ A) = nativeTwoCutoffContractionErrorEnergy b g χ A := by
  funext x
  change (∑ j : Fin 4, (metricCodifferentialWithin b (k := 1) (by decide) g U
    (flatCoefficients (cutoffForm χ A)) x ![b j])^2) = _
  rw [deltaCutoff_coclosed b g hU hg χ hχ hs A hA hδ x]
  simp only [ContinuousAlternatingMap.neg_apply,neg_sq,nativeTwoCutoffContractionErrorEnergy]

/-- The verified local integrated Gaffney estimate applies to a cutoff
of any locally closed and coclosed smooth native two-form. The right
side has only actual zeroth-order cutoff terms, with no derivative of
the original form. The measure and row norms are the fixed Euclidean
coordinate ones, not a global Riemannian norm. -/
theorem nativeTwoIntegrated_harmonicCutoff_local (b : B₄) (g : K → PositiveInnerProduct K)
    {U : Set K} {p : K} (hU : IsOpen U) (hp : p ∈ U) (hbp : (g p).bilinear = b.toDual)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ (g y).bilinear (b i) (b j)) U) :
    ∃ r > 0, Metric.ball p r ⊆ U ∧ ∃ M ≥ 0,
      ∀ (χ : K → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Metric.ball p r →
      ∀ (A : Form K K 2), A.IsSmooth →
        (∀ x ∈ U, flatCoefficients A.exteriorDerivative x = 0) →
        (∀ x ∈ U, metricCodifferentialWithin b (k := 1) (by decide) g U (flatCoefficients A) x = 0) →
        (∫ x, nativeTwoDerivativeEnergy b (cutoffForm χ A) x ∂λ₄) ≤
          2 * (∫ x, nativeTwoCutoffExteriorErrorEnergy b χ A x ∂λ₄) +
          4 * (∫ x, nativeTwoCutoffContractionErrorEnergy b g χ A x ∂λ₄) +
          M * (∫ x, (χ x)^2 * ‖flatCoefficients A x‖^2 ∂λ₄) := by
  obtain ⟨r,hr,hball,M,hM,hh⟩ := nativeTwoIntegrated_localGaffney b g hU hp hbp hg
  refine ⟨r,hr,hball,M,hM,?_⟩
  intro χ hχ hs A hA hd hδ
  let B := cutoffForm χ A
  have hχU : tsupport χ ⊆ U := hs.trans hball
  have hB : B.IsSmooth := cutoffForm_isSmooth χ hχ.contMDiff A hA
  have hb : tsupport (flatCoefficients B) ⊆ Metric.ball p r :=
    (nativeFlatCutoff_tsupport_subset χ A).trans hs
  have hc : HasCompactSupport (flatCoefficients B) :=
    (isCompact_closedBall p r).of_isClosed_subset (isClosed_tsupport _)
      (hb.trans Metric.ball_subset_closedBall)
  have hE : nativeTwoExteriorEnergy b B = nativeTwoCutoffExteriorErrorEnergy b χ A :=
    cutoffExteriorEnergy_eq_actual_closed b χ hχ A hA hχU hd
  have hD : nativeTwoVariableDeltaEnergy b g U B = nativeTwoCutoffContractionErrorEnergy b g χ A :=
    cutoffContractionEnergy_eq_actual_coclosed b g hU hg χ hχ hχU A hA hδ
  have h0 : (fun x ↦ ‖flatCoefficients B x‖^2) =
      fun x ↦ (χ x)^2 * ‖flatCoefficients A x‖^2 := by
    funext x
    change ‖χ x • flatCoefficients A x‖^2 = _
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hResult := hh B hB hc hb
  rw [hE,hD,h0] at hResult
  exact hResult


private def chartBasisCoord (b : B₄) (i : Fin 4) : K →L[ℝ] ℝ :=
  (b.coord i).toContinuousLinearMap

/-- The actual positive bilinear form, bundled with the fixed model
operator norm by its finite Gram matrix in b. -/
def chartMetricBilinearCLM (b : B₄) (m : PositiveInnerProduct K) :
    K →L[ℝ] K →L[ℝ] ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (m.bilinear (b i) (b j)) • (chartBasisCoord b i).smulRight (chartBasisCoord b j)

theorem chartMetricBilinearCLM_apply (b : B₄) (m : PositiveInnerProduct K) (v w : K) :
    chartMetricBilinearCLM b m v w = m.bilinear v w := by
  change (∑ i : Fin 4, ∑ j : Fin 4,
    (m.bilinear (b i) (b j)) • (chartBasisCoord b i).smulRight (chartBasisCoord b j)) v w = _
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  change (∑ i : Fin 4, ∑ j : Fin 4, m.bilinear (b i) (b j) *
      ((b.repr v i) * (b.repr w j))) = _
  calc
    _ = m.bilinear (∑ i : Fin 4, b.repr v i • b i) (∑ j : Fin 4, b.repr w j • b j) := by
      have hv : m.bilinear (∑ i : Fin 4, b.repr v i • b i) =
          ∑ i : Fin 4, m.bilinear (b.repr v i • b i) := by rw [_root_.map_sum]
      rw [hv,LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [_root_.map_smul,LinearMap.smul_apply,_root_.map_sum,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [_root_.map_smul,smul_eq_mul]
      ring
    _ = _ := by rw [b.sum_repr,b.sum_repr]

theorem chartMetricBilinearCLM_contDiffOn (b : B₄) (g : K → PositiveInnerProduct K)
    (U : Set K) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ (g y).bilinear (b i) (b j)) U) :
    ContDiffOn ℝ ∞ (fun y ↦ chartMetricBilinearCLM b (g y)) U := by
  unfold chartMetricBilinearCLM
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact (hg i j).smul contDiffOn_const

private def bSquare (b : B₄) : ℝ := ∑ i : Fin 4, ‖b i‖^2
private theorem bSquare_nonneg (b : B₄) : 0 ≤ bSquare b :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem frozenMetric_modelNorm_le (b : B₄) (m : PositiveInnerProduct K)
    (hm : m.bilinear = b.toDual) (v : K) :
    ‖v‖ ≤ bSquare b * ‖chartMetricBilinearCLM b m v‖ := by
  let T := chartMetricBilinearCLM b m v
  have hcoord (i : Fin 4) : b.repr v i = T (b i) := by
    change b.repr v i = chartMetricBilinearCLM b m v (b i)
    rw [chartMetricBilinearCLM_apply,hm,b.toDual_apply_left]
  calc
    ‖v‖ = ‖∑ i : Fin 4, b.repr v i • b i‖ := congrArg norm (b.sum_repr v).symm
    _ ≤ ∑ i : Fin 4, ‖b.repr v i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, ‖T‖*‖b i‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,hcoord i]
      calc
        ‖T (b i)‖*‖b i‖ ≤ (‖T‖*‖b i‖)*‖b i‖ :=
          mul_le_mul_of_nonneg_right (T.le_opNorm (b i)) (norm_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [bSquare,← Finset.mul_sum,mul_comm]

/-- A true local uniform bound on the metric dual in a fixed Euclidean
model norm, derived from the smooth Gram coefficients and orthonormality
at the basepoint, not assumed as a cutoff hypothesis. -/
theorem nativeMetricDualFour_norm_le_locally (b : B₄) (g : K → PositiveInnerProduct K)
    {U : Set K} {p : K} (hU : IsOpen U) (hp : p ∈ U) (hbp : (g p).bilinear = b.toDual)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ (g y).bilinear (b i) (b j)) U) :
    ∃ r > 0, Metric.ball p r ⊆ U ∧ ∃ c ≥ 0, ∀ x ∈ Metric.ball p r,
      ∀ ξ : K →L[ℝ] ℝ, ‖nativeMetricDualFour b (g x) ξ‖ ≤ c*‖ξ‖ := by
  let B := bSquare b
  have hB : 0 ≤ B := bSquare_nonneg b
  let ε : ℝ := 1/(2*(1+B))
  have hden : 0 < 2*(1+B) := by linarith
  have hε : 0 < ε := one_div_pos.mpr hden
  have hsmall : B*ε ≤ (1/2 : ℝ) := by
    calc
      B*ε = B/(2*(1+B)) := by unfold ε; ring
      _ ≤ 1/2 := (div_le_iff₀ hden).mpr (by linarith)
  let G (x : K) := chartMetricBilinearCLM b (g x)
  have hG : ContinuousAt G p :=
    ((chartMetricBilinearCLM_contDiffOn b g U hg).continuousOn p hp).continuousAt (hU.mem_nhds hp)
  obtain ⟨rU,hrU,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  obtain ⟨rG,hrG,hnear⟩ := Metric.continuousAt_iff.mp hG ε hε
  have hsub : Metric.ball p (min rU rG) ⊆ Metric.ball p rU := by
    intro x hx
    change dist x p < min rU rG at hx
    exact hx.trans_le (min_le_left _ _)
  refine ⟨min rU rG,lt_min hrU hrG,hsub.trans hball,2*B,mul_nonneg (by norm_num) hB,?_⟩
  intro x hx ξ
  let X := nativeMetricDualFour b (g x) ξ
  have hdist : dist x p < rG := (show dist x p < min rU rG from hx).trans_le (min_le_right _ _)
  have hclose : ‖G p-G x‖ < ε := by
    rw [norm_sub_rev,← dist_eq_norm]
    exact hnear hdist
  have hD : G x X = ξ := by
    apply ContinuousLinearMap.ext
    intro w
    change chartMetricBilinearCLM b (g x) X w = ξ w
    rw [chartMetricBilinearCLM_apply]
    exact DFunLike.congr_fun (nativeMetricDualFour_bilinear b (g x) ξ) w
  have hOp : ‖G p X‖ ≤ ‖ξ‖ + ε*‖X‖ := by
    calc
      ‖G p X‖ = ‖G x X + (G p-G x) X‖ := by
        rw [_root_.sub_apply,add_comm ((G x) X),sub_add_cancel]
      _ ≤ ‖G x X‖ + ‖(G p-G x) X‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [hD]
        exact add_le_add_right (((G p-G x).le_opNorm X).trans
          (mul_le_mul_of_nonneg_right hclose.le (norm_nonneg _))) _
  have hbase : ‖X‖ ≤ B*‖G p X‖ := frozenMetric_modelNorm_le b (g p) hbp X
  have h1 : ‖X‖ ≤ B*(‖ξ‖+ε*‖X‖) := hbase.trans (mul_le_mul_of_nonneg_left hOp hB)
  have h2 : (B*ε)*‖X‖ ≤ (1/2 : ℝ)*‖X‖ :=
    mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  change ‖X‖ ≤ 2*B*‖ξ‖
  linarith only [h1,h2]


private def cutoffRowWeight {k : ℕ} (t : Fin 4 → Fin k → K) : ℝ :=
  ∑ j : Fin 4, (∏ i : Fin k, ‖t j i‖)^2

private theorem cutoffRowWeight_nonneg {k : ℕ} (t : Fin 4 → Fin k → K) :
    0 ≤ cutoffRowWeight t :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem cutoffRows_le_of_norm_le {k : ℕ} (t : Fin 4 → Fin k → K) (α : Alt k)
    {c : ℝ} (h : ‖α‖ ≤ c) :
    (∑ j : Fin 4, (α (t j))^2) ≤ cutoffRowWeight t * c^2 := by
  calc
    _ ≤ ∑ j : Fin 4, (∏ i : Fin k, ‖t j i‖)^2*c^2 := by
      apply Finset.sum_le_sum
      intro j _
      let q := ∏ i : Fin k, ‖t j i‖
      have hq : 0 ≤ q := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      have hv : ‖α (t j)‖ ≤ c*q :=
        (α.le_opNorm (t j)).trans (mul_le_mul_of_nonneg_right h hq)
      calc
        (α (t j))^2 = ‖α (t j)‖^2 := by rw [Real.norm_eq_abs,sq_abs]
        _ ≤ (c*q)^2 := by
          simpa only [pow_two] using mul_le_mul hv hv (norm_nonneg _) ((norm_nonneg _).trans hv)
        _ = _ := by change (c*q)^2 = q^2*c^2; ring
    _ = _ := by rw [cutoffRowWeight,Finset.sum_mul]

/-- Local L²-mass control for a cutoff of a closed and coclosed smooth
native two-form. Both zeroth-order losses involve only the form value,
and the uniform coefficient of ‖dχ‖² is derived from the actual Gram
field, not assumed. Fixed Euclidean measure and model operator norms. -/
theorem nativeTwoIntegrated_harmonicCutoff_mass_local (b : B₄) (g : K → PositiveInnerProduct K)
    {U : Set K} {p : K} (hU : IsOpen U) (hp : p ∈ U) (hbp : (g p).bilinear = b.toDual)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ (g y).bilinear (b i) (b j)) U) :
    ∃ r > 0, Metric.ball p r ⊆ U ∧ ∃ M ≥ 0, ∃ L ≥ 0,
      ∀ (χ : K → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Metric.ball p r →
      ∀ (A : Form K K 2), A.IsSmooth →
        (∀ x ∈ U, flatCoefficients A.exteriorDerivative x = 0) →
        (∀ x ∈ U, metricCodifferentialWithin b (k := 1) (by decide) g U (flatCoefficients A) x = 0) →
        (∫ x, nativeTwoDerivativeEnergy b (cutoffForm χ A) x ∂λ₄) ≤
          L * (∫ x, ‖fderiv ℝ χ x‖^2 * ‖flatCoefficients A x‖^2 ∂λ₄) +
          M * (∫ x, (χ x)^2 * ‖flatCoefficients A x‖^2 ∂λ₄) := by
  obtain ⟨r₀,hr₀,hball,M,hM,hh⟩ := nativeTwoIntegrated_harmonicCutoff_local b g hU hp hbp hg
  obtain ⟨r₁,hr₁,_,c,_,hdual⟩ := nativeMetricDualFour_norm_le_locally b g hU hp hbp hg
  let t (j : Fin 4) : Fin 1 → K := ![b j]
  let D := cutoffRowWeight (exteriorTuples b) * 9
  let E := cutoffRowWeight t * c^2
  have hD : 0 ≤ D := mul_nonneg (cutoffRowWeight_nonneg _) (by norm_num)
  have hE : 0 ≤ E := mul_nonneg (cutoffRowWeight_nonneg _) (sq_nonneg _)
  have hsub₀ : Metric.ball p (min r₀ r₁) ⊆ Metric.ball p r₀ := by
    intro x hx
    change dist x p < min r₀ r₁ at hx
    exact hx.trans_le (min_le_left _ _)
  have hsub₁ : Metric.ball p (min r₀ r₁) ⊆ Metric.ball p r₁ := by
    intro x hx
    change dist x p < min r₀ r₁ at hx
    exact hx.trans_le (min_le_right _ _)
  refine ⟨min r₀ r₁,lt_min hr₀ hr₁,hsub₀.trans hball,M,hM,2*D+4*E,
    add_nonneg (mul_nonneg (by norm_num) hD) (mul_nonneg (by norm_num) hE),?_⟩
  intro χ hχ hs A hA hd hδ
  have hχU : tsupport χ ⊆ U := hs.trans (hsub₀.trans hball)
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall p (min r₀ r₁)).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans Metric.ball_subset_closedBall)
  let N (x : K) := ‖fderiv ℝ χ x‖^2 * ‖flatCoefficients A x‖^2
  have hχD : Continuous (fderiv ℝ χ) :=
    (hχ.fderiv_right (by rw [ENat.coe_top_add_one])).continuous
  have hN : Integrable N λ₄ := by
    have ht : HasCompactSupport (fun x ↦ ‖fderiv ℝ χ x‖^2) :=
      (hc.fderiv ℝ).comp_left (g := fun T : K →L[ℝ] ℝ ↦ ‖T‖^2) (by simp)
    have hcont : Continuous N :=
      (hχD.norm.pow 2).mul (((isSmooth_flatForm_iff A).mp hA).continuous.norm.pow 2)
    exact hcont.integrable_of_hasCompactSupport ht.mul_right
  have he₀ (x : K) : nativeTwoCutoffExteriorErrorEnergy b χ A x ≤ D*N x := by
    have hn := nativeWedgeCovector_norm_le (fderiv ℝ χ x) (flatCoefficients A x)
    norm_num at hn
    calc
      _ ≤ cutoffRowWeight (exteriorTuples b) * (3*‖fderiv ℝ χ x‖*‖flatCoefficients A x‖)^2 :=
        cutoffRows_le_of_norm_le _ _ hn
      _ = _ := by dsimp only [D,N]; ring
  have hgrad (x : K) : ‖nativeMetricDualFour b (g x) (fderiv ℝ χ x)‖ ≤ c*‖fderiv ℝ χ x‖ := by
    by_cases hx : x ∈ Metric.ball p r₁
    · exact hdual x hx _
    · have hxt : x ∉ tsupport χ := fun ht ↦ hx (hsub₁ (hs ht))
      simp [fderiv_of_notMem_tsupport ℝ hxt,metricDualZero]
  have he₁ (x : K) : nativeTwoCutoffContractionErrorEnergy b g χ A x ≤ E*N x := by
    have hn := (nativeContraction_norm_le (flatCoefficients A x)
      (nativeMetricDualFour b (g x) (fderiv ℝ χ x))).trans
      (mul_le_mul_of_nonneg_left (hgrad x) (norm_nonneg _))
    calc
      _ ≤ cutoffRowWeight t * (‖flatCoefficients A x‖*(c*‖fderiv ℝ χ x‖))^2 :=
        cutoffRows_le_of_norm_le t _ hn
      _ = _ := by dsimp only [E,N]; ring
  let B := cutoffForm χ A
  have hB : B.IsSmooth := cutoffForm_isSmooth χ hχ.contMDiff A hA
  have hb := nativeFlatCutoff_tsupport_subset χ A
  have hBc : HasCompactSupport (flatCoefficients B) :=
    hc.of_isClosed_subset (isClosed_tsupport _) hb
  have hE₀i : Integrable (nativeTwoCutoffExteriorErrorEnergy b χ A) λ₄ := by
    rw [← cutoffExteriorEnergy_eq_actual_closed b χ hχ A hA hχU hd]
    exact nativeTwoExteriorEnergy_integrable b B hB hBc
  have hE₁i : Integrable (nativeTwoCutoffContractionErrorEnergy b g χ A) λ₄ := by
    rw [← cutoffContractionEnergy_eq_actual_coclosed b g hU hg χ hχ hχU A hA hδ]
    exact nativeTwoVariableDeltaEnergy_integrable b g hU hg B hB hBc (hb.trans hχU)
  have hi₀ : (∫ x, nativeTwoCutoffExteriorErrorEnergy b χ A x ∂λ₄) ≤ ∫ x, D*N x ∂λ₄ :=
    integral_mono hE₀i (hN.const_mul D) he₀
  have hi₁ : (∫ x, nativeTwoCutoffContractionErrorEnergy b g χ A x ∂λ₄) ≤ ∫ x, E*N x ∂λ₄ :=
    integral_mono hE₁i (hN.const_mul E) he₁
  rw [integral_const_mul] at hi₀ hi₁
  have hh' := hh χ hχ (hs.trans hsub₀) A hA hd hδ
  change _ ≤ (2*D+4*E)*(∫ x, N x ∂λ₄) + _
  linarith only [hh',hi₀,hi₁]


private theorem coordinateDerivativeEnergy_nonneg (b : B₄) (A : Form K K 2) (x : K) :
    0 ≤ nativeTwoDerivativeEnergy b A x := by
  unfold nativeTwoDerivativeEnergy
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem weightedMass_le_ball {p : K} {r : ℝ} (A : Form K K 2) (hA : A.IsSmooth)
    (w : K → ℝ) (hw : Continuous w) (hc : HasCompactSupport w)
    (B : ℝ) (hB : ∀ x, w x ≤ B) (hz : ∀ x ∉ Metric.ball p r, w x = 0) :
    (∫ x, w x * ‖flatCoefficients A x‖^2 ∂λ₄) ≤ B * (∫ x in Metric.ball p r, ‖flatCoefficients A x‖^2 ∂λ₄) := by
  let s := Metric.ball p r
  let M (x : K) := ‖flatCoefficients A x‖^2
  have hm : Continuous M := (((isSmooth_flatForm_iff A).mp hA).continuous.norm.pow 2)
  have hmI : IntegrableOn M s λ₄ :=
    (hm.continuousOn.integrableOn_compact (isCompact_closedBall p r)).mono_set Metric.ball_subset_closedBall
  have hL : Integrable (fun x ↦ w x * M x) λ₄ :=
    (hw.mul hm).integrable_of_hasCompactSupport hc.mul_right
  have hR_on : IntegrableOn (fun x ↦ B*M x) s λ₄ := hmI.const_mul B
  have hR : Integrable (s.indicator (fun x ↦ B*M x)) λ₄ :=
    IntegrableOn.integrable_indicator hR_on Metric.isOpen_ball.measurableSet
  have hpt (x : K) : w x * M x ≤ s.indicator (fun y ↦ B*M y) x := by
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (hB x) (sq_nonneg _)
    · rw [hz x hx,zero_mul,Set.indicator_of_notMem hx]
  have h := integral_mono hL hR hpt
  rw [integral_indicator Metric.isOpen_ball.measurableSet,integral_const_mul] at h
  exact h

/-- Interior Caccioppoli estimate for the genuine native closed and
coclosed two-forms, after choosing an actual smooth bump of value one on
the inner ball. Constants and radii are independent of the form.
The densities and measure here are the fixed Euclidean coordinate ones. -/
theorem nativeTwoIntegrated_interiorCaccioppoli_local (b : B₄) (g : K → PositiveInnerProduct K)
    {U : Set K} {p : K} (hU : IsOpen U) (hp : p ∈ U) (hbp : (g p).bilinear = b.toDual)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ (g y).bilinear (b i) (b j)) U) :
    ∃ r > 0, ∃ R > r, Metric.ball p R ⊆ U ∧ ∃ B ≥ 0,
      ∀ (A : Form K K 2), A.IsSmooth →
        (∀ x ∈ U, flatCoefficients A.exteriorDerivative x = 0) →
        (∀ x ∈ U, metricCodifferentialWithin b (k := 1) (by decide) g U (flatCoefficients A) x = 0) →
        (∫ x in Metric.ball p r, nativeTwoDerivativeEnergy b A x ∂λ₄) ≤
          B * (∫ x in Metric.ball p R, ‖flatCoefficients A x‖^2 ∂λ₄) := by
  obtain ⟨R,hR,hball,M,hM,L,hL,hcut⟩ := nativeTwoIntegrated_harmonicCutoff_mass_local b g hU hp hbp hg
  let φ : ContDiffBump p :=
    { rIn := R/2, rOut := 3*R/4, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  let χ : K → ℝ := φ
  have hχ : ContDiff ℝ ∞ χ := φ.contDiff
  have hs : tsupport χ ⊆ Metric.ball p R := by
    change tsupport (φ : K → ℝ) ⊆ _
    rw [φ.tsupport_eq]
    intro x hx
    have hdist : dist x p ≤ 3*R/4 := hx
    exact hdist.trans_lt (by linarith)
  have hc : HasCompactSupport χ := φ.hasCompactSupport
  have hχD : Continuous (fderiv ℝ χ) := (hχ.fderiv_right (by rw [ENat.coe_top_add_one])).continuous
  have hcD : HasCompactSupport (fderiv ℝ χ) := hc.fderiv ℝ
  obtain ⟨d₀,hd₀⟩ := hχD.norm.bddAbove_range_of_hasCompactSupport hcD.norm
  have hdV (x : K) : ‖fderiv ℝ χ x‖ ≤ d₀ := hd₀ (Set.mem_range_self x)
  have hdPos : 0 ≤ d₀ := (norm_nonneg _).trans (hdV p)
  refine ⟨R/2,by linarith,R,by linarith,hball,L*d₀^2+M,
    add_nonneg (mul_nonneg hL (sq_nonneg _)) hM,?_⟩
  intro A hA hd hδ
  let cut := cutoffForm χ A
  have hcutSm : cut.IsSmooth := cutoffForm_isSmooth χ hχ.contMDiff A hA
  have hcutS : HasCompactSupport (flatCoefficients cut) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (nativeFlatCutoff_tsupport_subset χ A)
  have hu₀ : (∫ x, ‖fderiv ℝ χ x‖^2 * ‖flatCoefficients A x‖^2 ∂λ₄) ≤
      d₀^2 * (∫ x in Metric.ball p R, ‖flatCoefficients A x‖^2 ∂λ₄) := by
    apply weightedMass_le_ball A hA (fun x ↦ ‖fderiv ℝ χ x‖^2) (hχD.norm.pow 2)
      (hcD.comp_left (g := fun T : K →L[ℝ] ℝ ↦ ‖T‖^2) (by simp)) (d₀^2)
    · intro x
      simpa only [pow_two] using mul_le_mul (hdV x) (hdV x) (norm_nonneg _) hdPos
    · intro x hx
      have hn : x ∉ tsupport χ := fun ht ↦ hx (hs ht)
      rw [fderiv_of_notMem_tsupport ℝ hn,norm_zero]
      norm_num
  have hu₁ : (∫ x, (χ x)^2 * ‖flatCoefficients A x‖^2 ∂λ₄) ≤
      (∫ x in Metric.ball p R, ‖flatCoefficients A x‖^2 ∂λ₄) := by
    have haux := weightedMass_le_ball A hA (r := R) (p := p) (fun x ↦ (χ x)^2)
      (hχ.continuous.pow 2) (hc.comp_left (g := fun t : ℝ ↦ t^2) (by simp)) 1
      (fun x ↦ by
        have h₀ : 0 ≤ χ x := φ.nonneg
        have h₁ : χ x ≤ 1 := φ.le_one
        nlinarith only [h₀,h₁,mul_nonneg h₀ (sub_nonneg.mpr h₁)])
      (fun x hx ↦ by
        have hn : x ∉ tsupport χ := fun ht ↦ hx (hs ht)
        rw [image_eq_zero_of_notMem_tsupport hn]
        norm_num)
    simpa only [one_mul] using haux
  have he : EqOn (nativeTwoDerivativeEnergy b A) (nativeTwoDerivativeEnergy b cut)
      (Metric.ball p (R/2)) := by
    intro x hx
    have hφ := φ.eventuallyEq_one_of_mem_ball (show x ∈ Metric.ball p φ.rIn from hx)
    have hf : flatCoefficients cut =ᶠ[nhds x] flatCoefficients A := by
      filter_upwards [hφ] with y hy
      change χ y = 1 at hy
      change χ y • flatCoefficients A y = flatCoefficients A y
      rw [hy,one_smul]
    unfold nativeTwoDerivativeEnergy
    rw [hf.fderiv_eq]
  have hlocal : (∫ x in Metric.ball p (R/2), nativeTwoDerivativeEnergy b A x ∂λ₄) ≤
      ∫ x, nativeTwoDerivativeEnergy b cut x ∂λ₄ := by
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet he]
    exact setIntegral_le_integral (nativeTwoDerivativeEnergy_integrable b cut hcutSm hcutS)
      (ae_of_all _ (coordinateDerivativeEnergy_nonneg b cut))
  have H := hcut χ hχ hs A hA hd hδ
  calc
    _ ≤ ∫ x, nativeTwoDerivativeEnergy b cut x ∂λ₄ := hlocal
    _ ≤ L * (∫ x, ‖fderiv ℝ χ x‖^2 * ‖flatCoefficients A x‖^2 ∂λ₄) +
      M * (∫ x, (χ x)^2 * ‖flatCoefficients A x‖^2 ∂λ₄) := H
    _ ≤ L * (d₀^2*(∫ x in Metric.ball p R, ‖flatCoefficients A x‖^2 ∂λ₄)) +
      M * (∫ x in Metric.ball p R, ‖flatCoefficients A x‖^2 ∂λ₄) :=
      add_le_add (mul_le_mul_of_nonneg_left hu₀ hL) (mul_le_mul_of_nonneg_left hu₁ hM)
    _ = _ := by ring

end EuclideanLocalization

end CannasHarness.Smooth.Ch17NativeTwoFormCutoff
