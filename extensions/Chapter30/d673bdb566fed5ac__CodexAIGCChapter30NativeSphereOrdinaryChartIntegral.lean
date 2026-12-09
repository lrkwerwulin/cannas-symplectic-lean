import CannasHarness.CodexAIGCChapter30NativeSphereConeChartMeasure

/-! The real compact sphere cone/Haar integration agrees, chart by
chart, with the usual signed outward hypersurface integral of top forms. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators ENNReal
open Set Filter Metric Module MeasureTheory
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeHigherWeight

variable {m : ℕ}

/-- Exact transported sphere area in any actual chart, on all Borel
sets of the genuine open target. -/
theorem sphereArea_comap_chart (p : Sphere m) :
    (sphereArea m).comap (fun y : (chartAt (SphereModel m) p).target =>
      (chartAt (SphereModel m) p).symm y.val) =
      ((volume : Measure (SphereModel m)).comap (Subtype.val :
        (chartAt (SphereModel m) p).target → SphereModel m)).withDensity
        (fun y => ENNReal.ofReal |topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y.val|) := by
  let e := chartAt (SphereModel m) p
  let f : e.target → Sphere m := fun y => e.symm y.val
  let i : e.target → SphereModel m := Subtype.val
  let g := fun z : SphereModel m =>
    ENNReal.ofReal |topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p z|
  have hf : MeasurableEmbedding f := sphereChartInverse_measurableEmbedding p
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe e.open_target.measurableSet
  apply Measure.ext
  intro S hS
  change (sphereArea m).comap f S = ((volume : Measure (SphereModel m)).comap i).withDensity (g ∘ i) S
  rw [Measure.comap_apply f hf.injective (fun _ hs => hf.measurableSet_image' hs) _ hS,withDensity_apply _ hS]
  have hI := setLIntegral_subtype (μ := (volume : Measure (SphereModel m))) e.open_target.measurableSet S g
  change _ = ∫⁻ y in S, g y.val ∂(volume : Measure (SphereModel m)).comap i
  rw [hI]
  have he : f '' S = e.symm '' (i '' S) := by
    rw [← Set.image_comp]
    rfl
  rw [he]
  exact sphereArea_chartDensity p (hi.measurableSet_image' hS) (Subtype.coe_image_subset _ _)

def sphereOrientedDensity (A : Form (SphereModel m) (Sphere m) (m*2+1)) (q : Sphere m) : ℝ :=
  (show NativeAlt (SphereModel m) (m*2+1) from A q) (sphereChartBasis m) /
    (show NativeAlt (SphereModel m) (m*2+1) from sphereOutwardVolume m q) (sphereChartBasis m)

/-- The real scalar compared to the actual outward volume intrinsically. -/
theorem sphereForm_eq_density_smul (A : Form (SphereModel m) (Sphere m) (m*2+1)) (q : Sphere m) :
    A q = sphereOrientedDensity A q • sphereOutwardVolume m q := by
  let b := sphereChartBasis m
  let V : NativeAlt (SphereModel m) (m*2+1) := sphereOutwardVolume m q
  let B : NativeAlt (SphereModel m) (m*2+1) := A q
  have hV : V b ≠ 0 := sphereOutwardVolume_basis_ne_zero q b
  apply ContinuousAlternatingMap.ext
  intro v
  have ha := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b B.toAlternatingMap) v
  have hv := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b V.toAlternatingMap) v
  change B v = B b * b.det v at ha
  change V v = V b * b.det v at hv
  change B v = (B b / V b) * V v
  rw [ha,hv,← mul_assoc,div_mul_cancel₀ _ hV]

theorem sphereTopCoeff_density (A : Form (SphereModel m) (Sphere m) (m*2+1))
    (p : Sphere m) (y : SphereModel m) :
    topFormCoefficient (sphereChartBasis m) A p y =
      sphereOrientedDensity A ((chartAt (SphereModel m) p).symm y) *
        topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y := by
  let e := chartAt (SphereModel m) p
  let B := sphereChartBasis m
  unfold topFormCoefficient Form.inChart Form.pullback
  rw [sphereForm_eq_density_smul A (e.symm y)]
  rfl

/-- The actual ordinary signed chart integrand: positive orientations
use the coefficient unchanged, negative coordinates reverse its sign. -/
def sphereSignedChartCoeff (A : Form (SphereModel m) (Sphere m) (m*2+1))
    (p : Sphere m) (y : SphereModel m) : ℝ :=
  let C := topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y
  if 0 ≤ C then topFormCoefficient (sphereChartBasis m) A p y
    else -topFormCoefficient (sphereChartBasis m) A p y

theorem sphereSignedChartCoeff_correct (A : Form (SphereModel m) (Sphere m) (m*2+1))
    (p : Sphere m) (y : SphereModel m) :
    sphereSignedChartCoeff A p y =
      |topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y| *
        sphereOrientedDensity A ((chartAt (SphereModel m) p).symm y) := by
  unfold sphereSignedChartCoeff
  let C := topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y
  by_cases h : 0 ≤ C
  · rw [if_pos h,abs_of_nonneg h,sphereTopCoeff_density,mul_comm]
  · rw [if_neg h,abs_of_neg (lt_of_not_ge h),sphereTopCoeff_density]
    ring

theorem sphereChartDensity_measurable (p : Sphere m) :
    Measurable (fun y : (chartAt (SphereModel m) p).target =>
      ENNReal.ofReal |topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y.val|) := by
  obtain ⟨g,hg,he⟩ := sphereChartCoeff_measurableExtension p
  have ee : (g ∘ (Subtype.val : (chartAt (SphereModel m) p).target → SphereModel m)) =
      (fun y : (chartAt (SphereModel m) p).target =>
        ENNReal.ofReal |topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y.val|) :=
    funext fun y => he y.val y.property
  rw [← ee]
  exact hg.comp measurable_subtype_coe

/-- Actual local Bochner integral of the oriented hypersurface top
form. This spells out equality to ordinary signed chart integration,
not merely agreement on the single model angular form. -/
theorem sphereOriented_setIntegral_chart (A : Form (SphereModel m) (Sphere m) (m*2+1))
    (p : Sphere m) :
    (∫ q in (chartAt (SphereModel m) p).source, sphereOrientedDensity A q ∂sphereArea m) =
      ∫ y in (chartAt (SphereModel m) p).target, sphereSignedChartCoeff A p y := by
  let e := chartAt (SphereModel m) p
  let i : e.target → SphereModel m := Subtype.val
  let f : e.target → Sphere m := fun y => e.symm y.val
  have hf : MeasurableEmbedding f := sphereChartInverse_measurableEmbedding p
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe e.open_target.measurableSet
  have hr : range f = e.source := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact e.map_target y.property
    · intro hx
      exact ⟨⟨e x,e.map_source hx⟩,e.left_inv hx⟩
  have hmap₁ := hf.map_comap (sphereArea m)
  rw [hr] at hmap₁
  have hmap₂ := hi.map_comap (volume : Measure (SphereModel m))
  rw [Subtype.range_coe] at hmap₂
  change (∫ q, sphereOrientedDensity A q ∂(sphereArea m).restrict e.source) =
    ∫ y, sphereSignedChartCoeff A p y ∂(volume : Measure (SphereModel m)).restrict e.target
  rw [← hmap₁,← hmap₂,hf.integral_map,hi.integral_map,sphereArea_comap_chart]
  have hm := sphereChartDensity_measurable p
  have hfinite : ∀ᵐ y : e.target ∂(volume : Measure (SphereModel m)).comap i,
       ENNReal.ofReal |topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y.val| < (⊤ : ℝ≥0∞) :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hfinite]
  apply integral_congr_ae
  filter_upwards with y
  change (ENNReal.ofReal |topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y.val|).toReal •
    sphereOrientedDensity A (f y) = sphereSignedChartCoeff A p y.val
  rw [ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul,sphereSignedChartCoeff_correct]

private theorem nativeRegrade_eval {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] {k l : ℕ}
    (h : k=l) (A : Form E N k) (p : N) (v : Fin l → E) :
    (show NativeAlt E l from regradeForm h A p) v =
      (show NativeAlt E k from A p) (v ∘ finCongr h) := by
  subst l
  rfl

def sphereFormRegrade (A : Form (SphereModel m) (Sphere m) (2*m+1)) :
    Form (SphereModel m) (Sphere m) (m*2+1) :=
  regradeForm (by omega) A

/-- The arity transport between the actual volume and residue
conventions does not change the intrinsic oriented scalar. -/
theorem sphereOrientedDensity_regrade (A : Form (SphereModel m) (Sphere m) (2*m+1))
    (q : Sphere m) :
    sphereOrientedDensity (sphereFormRegrade A) q =
      (show NativeAlt (SphereModel m) (2*m+1) from A q) (spherePairTangentBasis m) /
      (show NativeAlt (SphereModel m) (2*m+1) from sphereOutwardPairVolume m q)
        (spherePairTangentBasis m) := by
  let b := sphereChartBasis m
  let c := spherePairTangentBasis m
  let e := spherePairDim m
  have hC : (c : Fin (2*m+1) → SphereModel m) = b ∘ e := by
    funext i
    change ((EuclideanSpace.basisFun (Fin (m*2+1)) ℝ).toBasis.reindex e.symm) i = b (e i)
    rw [Basis.reindex_apply,Equiv.symm_symm]
    rfl
  have hB : (c : Fin (2*m+1) → SphereModel m) ∘ e.symm = b := by
    rw [hC]
    funext i
    change b (e (e.symm i)) = b i
    rw [e.apply_symm_apply]
  have hN : (show NativeAlt (SphereModel m) (m*2+1) from sphereFormRegrade A q) b =
       (show NativeAlt (SphereModel m) (2*m+1) from A q) c := by
    unfold sphereFormRegrade
    rw [nativeRegrade_eval]
    exact congrArg (fun u : Fin (2*m+1) → SphereModel m =>
      (show NativeAlt (SphereModel m) (2*m+1) from A q) u) hC.symm
  have hV := sphereOutwardPairVolume_same q (c : Fin (2*m+1) → SphereModel m)
  rw [hB] at hV
  unfold sphereOrientedDensity
  change (show NativeAlt (SphereModel m) (m*2+1) from sphereFormRegrade A q) b /
      (show NativeAlt (SphereModel m) (m*2+1) from sphereOutwardVolume m q) b = _
  rw [hN,hV]

/-- The previously verified cone/Haar residue integral uses exactly
the ordinary intrinsic outward density in the native sphere charts. -/
theorem sphereConeIntegral_eq_orientedIntegral (A : Form (SphereModel m) (Sphere m) (2*m+1)) :
    sphereConeIntegral A = ∫ q : Sphere m, sphereOrientedDensity (sphereFormRegrade A) q ∂sphereArea m := by
  unfold sphereConeIntegral
  exact integral_congr_ae (Eventually.of_forall fun q => (sphereOrientedDensity_regrade A q).symm)

theorem sphereAngular_ordinaryIntegral (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0) :
    (∫ q : Sphere m, sphereOrientedDensity (sphereFormRegrade (sphereAngularTop w)) q ∂sphereArea m) =
      (2*Real.pi)^(m+1) / ∏ i, (w i : ℝ) := by
  rw [← sphereConeIntegral_eq_orientedIntegral]
  exact sphereAngularTop_coneIntegral w hw

end CannasHarness.Smooth.NativeHigherWeight
