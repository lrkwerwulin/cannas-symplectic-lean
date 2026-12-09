import CannasHarness.CodexAIGCChapter30NativeSphereConeCoordinateVolume
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Identification of the actual sphere's cone-Haar measure with its
ordinary Euclidean hypersurface density on each native chart. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators Pointwise ENNReal Interval
open Set Filter Metric Module MeasureTheory
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeHigherWeight

variable {m : ℕ}

theorem sphereConeUnpack_surjective (m : ℕ) : Function.Surjective (sphereConeUnpack m) := by
  rintro ⟨r,y⟩
  refine ⟨Fin.cons r (WithLp.ofLp y),?_⟩
  rw [sphereConeUnpack_apply]
  rfl

def sphereAmbientMeasurableEquiv (m : ℕ) : Model (m+1) ≃ᵐ ConePi m :=
  (sphereAmbientOrthonormal m).measurableEquiv.trans
    (MeasurableEquiv.toLp 2 (ConePi m)).symm

theorem sphereAmbientCoordinates_volume_image (m : ℕ) (S : Set (Model (m+1))) :
    volume (sphereAmbientCoordinates m '' S) = volume S := by
  let e := sphereAmbientMeasurableEquiv m
  have H : MeasurePreserving e := sphereAmbientCoordinates_measurePreserving m
  change volume (e '' S) = volume S
  rw [← H.map_eq,e.map_apply,e.injective.preimage_image]

theorem sphereChartCoeff_measurableExtension (p : Sphere m) :
    ∃ g : SphereModel m → ℝ≥0∞, Measurable g ∧
      ∀ y ∈ (chartAt (SphereModel m) p).target,
        g y = ENNReal.ofReal |topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y| := by
  let e := chartAt (SphereModel m) p
  let s := e.target
  let F := fun y : SphereModel m =>
    ENNReal.ofReal |topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y|
  have hV : (sphereOutwardVolume m).IsSmooth := by
    let V := (sphereAmbientVolume m).curryLeft
    let R : Form (Model (m+1)) (Model (m+1)) (m*2+1) := fun z => V z
    have hR : R.IsSmooth := by
      intro p
      have h : Form.inChart R p = V := by
        funext y
        unfold Form.inChart Form.pullback
        rw [chartAt_self_eq,OpenPartialHomeomorph.refl_symm]
        change (V y).compContinuousLinearMap
          (mfderiv 𝓘(ℝ,Model (m+1)) 𝓘(ℝ,Model (m+1)) (id : Model (m+1) → Model (m+1)) y) = V y
        rw [mfderiv_id]
        rfl
      rw [h]
      exact V.contDiff.contDiffOn
    change (Form.pullback (E := SphereModel m) (sphereInclusion m) R).IsSmooth
    exact nativePullback_isSmooth R hR (sphereInclusion_smooth m)
  have hc := (topFormCoefficient_isSmooth (sphereChartBasis m) (sphereOutwardVolume m) hV p).continuousOn
  have hF : ContinuousOn F s := ENNReal.continuous_ofReal.comp_continuousOn hc.abs
  let g : SphereModel m → ℝ≥0∞ := (Subtype.val : s → SphereModel m).extend
    (fun y : s => F y.val) (fun _ => 0)
  have hg : Measurable g :=
    (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurable_extend
      hF.restrict.measurable measurable_const
  refine ⟨g,hg,fun y hy => ?_⟩
  have hj : Function.Injective (Subtype.val : s → SphereModel m) := Subtype.val_injective
  exact hj.extend_apply _ _ ⟨y,hy⟩

/-- Exact cone volume change of coordinates over a native sphere chart,
with the true signed differential and no normalized-area hypothesis. -/
theorem sphereConeChart_volume (p : Sphere m)
    {I : Set ℝ} (hI : MeasurableSet I) (hpos : I ⊆ Ioi 0)
    {U : Set (SphereModel m)} (hU : MeasurableSet U)
    (hUt : U ⊆ (chartAt (SphereModel m) p).target) :
    volume (sphereConeChart p '' (I ×ˢ U)) =
      (∫⁻ r in I, ENNReal.ofReal (r^(m*2+1))) *
        (∫⁻ y in U, ENNReal.ofReal |topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y|) := by
  obtain ⟨g,hgm,hg⟩ := sphereChartCoeff_measurableExtension p
  let T : Set (ℝ × SphereModel m) := I ×ˢ U
  let L := sphereConeUnpack m
  let A := sphereAmbientCoordinates m
  let W : Set (ConePi m) := L ⁻¹' T
  let f : ℝ × SphereModel m → ℝ≥0∞ := fun z => ENNReal.ofReal (z.1^(m*2+1)) * g z.2
  have hmT : MeasurableSet T := hI.prod hU
  have hmW : MeasurableSet W := hmT.preimage L.continuous.measurable
  have hmF : Measurable f := (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).mul
    (hgm.comp measurable_snd)
  have hder (z : ConePi m) (hz : z ∈ W) :
      HasFDerivWithinAt (sphereConePi p) (sphereConePiDeriv p z) W z :=
    (sphereConePi_hasFDerivAt p (hUt hz.2)).hasFDerivWithinAt
  have hinj : InjOn (sphereConePi p) W := by
    intro z hz q hq he
    apply sphereConeUnpack_injective m
    apply (sphereConeChart_injOn p) ⟨hpos hz.1,hUt hz.2⟩ ⟨hpos hq.1,hUt hq.2⟩
    exact sphereAmbientCoordinates_injective m he
  have hImg : sphereConePi p '' W = A '' (sphereConeChart p '' T) := by
    change ((A ∘ sphereConeChart p) ∘ L) '' (L ⁻¹' T) = _
    rw [Set.image_comp,(sphereConeUnpack_surjective m).image_preimage,Set.image_comp]
  have hJac := lintegral_abs_det_fderiv_eq_addHaar_image
    (volume : Measure (ConePi m)) hmW hder hinj
  rw [hImg,sphereAmbientCoordinates_volume_image] at hJac
  change volume (sphereConeChart p '' T) = _
  rw [← hJac]
  have heq (z : ConePi m) (hz : z ∈ W) :
      ENNReal.ofReal |(sphereConePiDeriv p z).det| = f (L z) := by
    have hnorm : 0 ≤ (L z).1 ^ (m*2+1) := pow_nonneg (hpos hz.1).le _
    rw [sphereConePiDeriv_det,sphereConeSignedJacobian_eq p (L z).1 (hUt hz.2),
      abs_mul,abs_of_nonneg hnorm,ENNReal.ofReal_mul hnorm]
    change _ = ENNReal.ofReal ((L z).1^(m*2+1)) * g (L z).2
    rw [hg _ (hUt hz.2)]
  rw [setLIntegral_congr_fun hmW heq, (sphereConeUnpack_measurePreserving m).setLIntegral_comp_preimage hmT hmF]
  change (∫⁻ z in I ×ˢ U, ENNReal.ofReal (z.1^(m*2+1)) * g z.2
    ∂(volume : Measure ℝ).prod (volume : Measure (SphereModel m))) = _
  have hr : AEMeasurable (fun r : ℝ => ENNReal.ofReal (r^(m*2+1)))
      ((volume : Measure ℝ).restrict I) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).aemeasurable
  rw [← Measure.prod_restrict,lintegral_prod_mul hr hgm.aemeasurable]
  congr 1
  exact setLIntegral_congr_fun hU (fun y hy => hg y (hUt hy))

private theorem radial_unit_power (d : ℕ) :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r^d)) =
      ENNReal.ofReal (1/((d:ℝ)+1)) := by
  have hI : IntegrableOn (fun r : ℝ => r^d) (Ioo 0 1) :=
    ((continuous_id.pow d).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hn : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioo 0 1), 0 ≤ r^d :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun r hr => pow_nonneg hr.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hI hn,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_pow]
  simp

theorem sphereChartInverse_measurableEmbedding (p : Sphere m) :
    MeasurableEmbedding (fun y : (chartAt (SphereModel m) p).target =>
      (chartAt (SphereModel m) p).symm y.val) := by
  let e := chartAt (SphereModel m) p
  exact (MeasurableEmbedding.subtype_coe e.open_source.measurableSet).comp
    e.toHomeomorphSourceTarget.symm.measurableEmbedding

/-- For every measurable part of a true native sphere chart, the literal
cone-Haar measure is the Lebesgue integral of the ordinary absolute
Euclidean hypersurface coefficient. Positive orientation is still
tracked by the signed chart determinant in the preceding theorem. -/
theorem sphereArea_chartDensity (p : Sphere m) {U : Set (SphereModel m)}
    (hU : MeasurableSet U) (hUt : U ⊆ (chartAt (SphereModel m) p).target) :
    (sphereArea m) ((chartAt (SphereModel m) p).symm '' U) =
      ∫⁻ y in U, ENNReal.ofReal |topFormCoefficient (sphereChartBasis m) (sphereOutwardVolume m) p y| := by
  let e := chartAt (SphereModel m) p
  let S : Set (Sphere m) := e.symm '' U
  let I : Set ℝ := Ioo 0 1
  let f : e.target → Sphere m := fun y => e.symm y.val
  have hE : MeasurableEmbedding f := sphereChartInverse_measurableEmbedding p
  have he : S = f '' ((Subtype.val : e.target → SphereModel m) ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hUt hy⟩,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,rfl⟩
  have hS : MeasurableSet S := he ▸ hE.measurableSet_image.mpr (hU.preimage measurable_subtype_coe)
  rw [sphereArea, Measure.toSphere_apply' _ hS]
  change (Module.finrank ℝ (Model (m+1)) : ℕ) * volume (I • ((Subtype.val : Sphere m → Model (m+1)) '' S)) = _
  have hImage : (Subtype.val : Sphere m → Model (m+1)) '' S = sphereChartParam p '' U := by
    rw [show S = e.symm '' U from rfl,Set.image_image]
    rfl
  rw [hImage,← sphereConeChart_image p I U,sphereConeChart_volume p measurableSet_Ioo
    (fun _ h => h.1) hU hUt,radial_unit_power]
  have hdim : Module.finrank ℝ (Model (m+1)) = (m*2+1)+1 := (sphereAmbientDim m).out
  rw [hdim,← mul_assoc]
  have hM : (((m*2+1)+1 : ℕ):ℝ≥0∞) * ENNReal.ofReal (1/(((m*2+1:ℕ):ℝ)+1)) = 1 := by
    let d : ℕ := (m*2+1)+1
    have hcast : (((m*2+1:ℕ):ℝ)+1) = (d:ℝ) := by
      simp only [d,Nat.cast_add,Nat.cast_one]
    rw [hcast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    change ENNReal.ofReal ((d:ℝ)*(1/(d:ℝ))) = 1
    have hd : (d:ℝ) ≠ 0 := by dsimp [d]; positivity
    rw [mul_one_div,div_self hd,ENNReal.ofReal_one]
  rw [hM,one_mul]

end CannasHarness.Smooth.NativeHigherWeight
