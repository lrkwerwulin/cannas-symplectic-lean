import CannasHarness.Chapter05ActualTopFormDensity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Coordinate volumes constructed independently on the original atlas.
Compatibility across any genuine overlap, and naturality under
a preserving diffeomorphism, are proved by change of variables. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section
open Set Filter Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch05VolumeRecurrence

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [MeasurableSpace M] [BorelSpace M]
local notation "V" => Eu n
local notation "IV" => 𝓘(ℝ,V)

def measurableChartVolumeDensity (w : NativeVolumeDensity n M) (p : M) : V→ℝ≥0∞ := by
  classical
  exact (chartAt V p).target.piecewise (fun y => ENNReal.ofReal (chartVolumeDensity w p y)) (fun _ => 0)

omit [MeasurableSpace M] [BorelSpace M] in
theorem measurableChartVolumeDensity_on (w : NativeVolumeDensity n M) (p : M)
    {y : V} (hy : y∈(chartAt V p).target) :
    measurableChartVolumeDensity w p y=ENNReal.ofReal (chartVolumeDensity w p y) := by
  classical
  exact piecewise_eq_of_mem _ _ _ hy

omit [MeasurableSpace M] [BorelSpace M] in
theorem measurableChartVolumeDensity_measurable (w : NativeVolumeDensity n M) (p : M) :
    Measurable (measurableChartVolumeDensity w p) := by
  classical
  exact (ENNReal.continuous_ofReal.comp_continuousOn
    (chartVolumeDensity_continuous w p)).measurable_piecewise continuous_const.continuousOn
      (chartAt V p).open_target.measurableSet

private def extendVolumeChartInverse (p : M) : V→M := by
  classical
  exact (chartAt V p).target.piecewise (chartAt V p).symm (fun _ => p)

private theorem extendVolumeChartInverse_measurable (p : M) : Measurable (extendVolumeChartInverse (n:=n) p) := by
  classical
  exact (chartAt V p).continuousOn_symm.measurable_piecewise continuous_const.continuousOn
    (chartAt V p).open_target.measurableSet

def localChartVolume (w : NativeVolumeDensity n M) (p : M) : Measure M :=
  let c := chartAt V p
  Measure.map (extendVolumeChartInverse (n:=n) p)
    (((volume : Measure V).restrict c.target).withDensity (measurableChartVolumeDensity w p))

omit [MeasurableSpace M] [BorelSpace M] in
private theorem volume_chart_image_eq_preimage (p : M) (B : Set M)
    (hB : B⊆(chartAt V p).source) :
    (chartAt V p) '' B =
      extendVolumeChartInverse (n:=n) p ⁻¹' B ∩ (chartAt V p).target := by
  classical
  let c := chartAt V p
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hy := c.map_source (hB hx)
    refine ⟨?_,hy⟩
    change extendVolumeChartInverse (n:=n) p (c x) ∈ B
    rw [extendVolumeChartInverse,piecewise_eq_of_mem _ _ _ hy,c.left_inv (hB hx)]
    exact hx
  · rintro ⟨hy,ht⟩
    change extendVolumeChartInverse (n:=n) p y ∈ B at hy
    rw [extendVolumeChartInverse,piecewise_eq_of_mem _ _ _ ht] at hy
    exact ⟨c.symm y,hy,c.right_inv ht⟩

theorem native_volume_chart_image_measurable (p : M) {B : Set M}
    (hB : MeasurableSet B) (hBC : B⊆(chartAt V p).source) :
    MeasurableSet ((chartAt V p) '' B) := by
  rw [volume_chart_image_eq_preimage p B hBC]
  exact ((extendVolumeChartInverse_measurable p) hB).inter
    (chartAt V p).open_target.measurableSet

theorem localChartVolume_apply (w : NativeVolumeDensity n M) (p : M) (B : Set M)
    (hB : MeasurableSet B) (hBC : B⊆(chartAt V p).source) :
    localChartVolume w p B =
      ∫⁻ y in (chartAt V p) '' B, measurableChartVolumeDensity w p y ∂volume := by
  let g := extendVolumeChartInverse (n:=n) p
  have hg : Measurable g := extendVolumeChartInverse_measurable p
  unfold localChartVolume
  rw [Measure.map_apply hg hB,withDensity_apply _ (hg hB),Measure.restrict_restrict (hg hB),
    volume_chart_image_eq_preimage p B hBC]

variable [IsManifold 𝓘(ℝ,Eu n) ∞ M]

private theorem volume_patch_change_aux (w : NativeVolumeDensity n M) {f : M→M}
    (hf : ContMDiff IV IV ∞ f) (hInj : Injective f)
    (hPres : PreservesVolumeDensity w f)
    (p q : M) (B : Set M) (hB : MeasurableSet B) (hIB : MeasurableSet (f '' B))
    (hp : B⊆(chartAt V p).source) (hq : (f '' B)⊆(chartAt V q).source) :
    localChartVolume w p B=localChartVolume w q (f '' B) := by
  let c := chartAt V p
  let d := chartAt V q
  let t : V→V := d ∘ f ∘ c.symm
  let U := c '' B
  have hU : MeasurableSet U := native_volume_chart_image_measurable p hB hp
  have hyc (y : V) (hy : y∈U) : y∈c.target := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact c.map_source (hp hz)
  have hyd (y : V) (hy : y∈U) : f (c.symm y)∈d.source := by
    obtain ⟨z,hz,rfl⟩ := hy
    rw [c.left_inv (hp hz)]
    exact hq ⟨z,hz,rfl⟩
  have hc : ContMDiffOn IV IV ∞ c.symm c.target := contMDiffOn_chart_symm
  have hd : ContMDiffOn IV IV ∞ d d.source := contMDiffOn_chart
  have hder (y : V) (hy : y∈U) : HasFDerivWithinAt t (fderiv ℝ t y) U y := by
    have hfC := hf.contMDiffAt.comp y (hc.contMDiffAt (c.open_target.mem_nhds (hyc y hy)))
    have H := (hd.contMDiffAt (d.open_source.mem_nhds (hyd y hy))).comp y hfC
    exact (H.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hT : InjOn t U := fun x hx y hy H => c.symm.injOn (hyc x hx) (hyc y hy)
    (hInj (d.injOn (hyd x hx) (hyd y hy) H))
  have hImage : t '' U=d '' (f '' B) := by
    ext v
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨f z,⟨z,hz,rfl⟩,congrArg (d ∘ f) (c.left_inv (hp hz)).symm⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨c z,⟨z,hz,rfl⟩,congrArg (d ∘ f) (c.left_inv (hp hz))⟩
  rw [localChartVolume_apply w p B hB hp,localChartVolume_apply w q (f '' B) hIB hq]
  change (∫⁻ y in U, measurableChartVolumeDensity w p y ∂volume) =
    ∫⁻ y in d '' (f '' B), measurableChartVolumeDensity w q y ∂volume
  rw [← hImage,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU hder hT]
  apply setLIntegral_congr_fun hU
  intro y hy
  change measurableChartVolumeDensity w p y =
    ENNReal.ofReal |LinearMap.det (fderiv ℝ t y).toLinearMap| * measurableChartVolumeDensity w q (t y)
  have hTy : t y ∈ (chartAt V q).target := d.map_source (hyd y hy)
  rw [measurableChartVolumeDensity_on w p (hyc y hy),
    measurableChartVolumeDensity_on w q hTy,
    volume_map_coordinate_jacobian w hf hPres p q y (hyc y hy) (hyd y hy),
    ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

theorem native_volume_chart_overlap (w : NativeVolumeDensity n M) (p q : M)
    (B : Set M) (hB : MeasurableSet B)
    (hp : B⊆(chartAt V p).source) (hq : B⊆(chartAt V q).source) :
    localChartVolume w p B=localChartVolume w q B := by
  have hi : Form.pullback (id : M→M) w.representative=w.representative := by
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    change w.representative x ((mfderiv IV IV (id : M→M) x) ∘ v)=w.representative x v
    rw [mfderiv_id]
    rfl
  have hIB : MeasurableSet ((id : M→M) '' B) := by simpa only [image_id] using hB
  have hIq : (id : M→M) '' B ⊆ (chartAt V q).source := by simpa only [image_id] using hq
  simpa only [image_id] using volume_patch_change_aux w contMDiff_id injective_id
    (preservesVolumeDensity_of_signed w _ hi) p q B hB hIB hp hIq

theorem native_volume_diffeomorphism_chart_measure (w : NativeVolumeDensity n M)
    (f : M ≃ₘ⟮IV,IV⟯ M) (hPres : PreservesVolumeDensity w f)
    (p q : M) (B : Set M) (hB : MeasurableSet B)
    (hp : B⊆(chartAt V p).source) (hq : (f '' B)⊆(chartAt V q).source) :
    localChartVolume w p B=localChartVolume w q (f '' B) :=
  volume_patch_change_aux w f.contMDiff_toFun f.injective hPres p q B hB
    (f.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hB) hp hq

#print axioms localChartVolume_apply
#print axioms native_volume_chart_overlap
#print axioms native_volume_diffeomorphism_chart_measure
end CannasHarness.Smooth.Ch05VolumeRecurrence
