import CannasHarness.Chapter30ActualNativeOrientedChartIntegral
import CannasHarness.Chapter30ActualSymplectomorphismLiouvilleMeasure
import CannasHarness.Chapter30ActualNativeFiniteCoverHamiltonian

/-! The genuine Liouville measures of two symplectic forms on
the same original manifold are related by the magnitude of the
normalized top-form ratio. Positive orientation therefore yields
the signed integral of the actual transported Liouville volume. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Module
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30NativeVolume
open Ch30ActualTopWedge Ch30FiniteCoverVolume

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "volF" => actualOriginalSmoothSymplecticVolume
local notation "Rat" => actualOrientedTopRatio
variable [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]

theorem actual_oriented_symplectic_volume_ratio_ne_zero
    (w v : SymplecticForm ES M) (x : M) : Rat w (volF v) x≠0 := by
  intro h
  apply actual_original_symplectic_volume_ne_zero v x
  rw [actual_oriented_top_ratio_times_reference w (volF v) x,h,zero_smul]

theorem actual_oriented_top_signed_chart_reweight
    (w v : SymplecticForm ES M) (p : M) (y : ES)
    (hy : y∈(chartAt ES p).target) :
    actualSignedLiouvilleInChart v p y =
      Rat w (volF v) ((chartAt ES p).symm y) * actualSignedLiouvilleInChart w p y := by
  rw [actualSignedLiouvilleInChart,actual_signed_liouville_coordinates_eq_native_top_eval]
  exact actual_oriented_top_ratio_chart_mul w (volF v) p y hy

section SameManifold
variable [MeasurableSpace M] [BorelSpace M]

omit [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] in
theorem actual_native_partial_inverse_image_measurable
    (p : M) (U : Set ES) (hU : MeasurableSet U) (hT : U⊆(chartAt ES p).target) :
    MeasurableSet ((chartAt ES p).symm '' U) := by
  classical
  let c := chartAt ES p
  let f := c.source.piecewise c (fun _ => c p)
  have hm : Measurable f := c.continuousOn.measurable_piecewise
    continuousOn_const c.open_source.measurableSet
  have hs : c.symm '' U = c.source ∩ f ⁻¹' U := by
    rw [c.symm_image_eq_source_inter_preimage hT]
    ext x
    constructor <;> rintro ⟨hx,hx'⟩ <;> refine ⟨hx,?_⟩
    · simpa only [mem_preimage,f,Set.piecewise_eq_of_mem _ _ _ hx] using hx'
    · simpa only [mem_preimage,f,Set.piecewise_eq_of_mem _ _ _ hx] using hx'
  rw [hs]
  exact c.open_source.measurableSet.inter (hU.preimage hm)

/-- Actual Liouville measure of the second symplectic form.
The input is the specified original Borel measure of the first form.
No equality of measures or chart Jacobian is postulated. -/
def actualNativeReweightedLiouville (w v : SymplecticForm ES M) (η : LiouvilleMeasure w) :
    LiouvilleMeasure v := by
  classical
  let f := fun x => ENNReal.ofReal |Rat w (volF v) x|
  have hf : Measurable f := ((actual_oriented_top_ratio_continuous w (volF v)
    (actual_original_symplectic_volume_smooth v)).abs.measurable).ennreal_ofReal
  refine ⟨η.measure.withDensity f,?_⟩
  intro p U hU hT
  let c := chartAt ES p
  let g := U.piecewise c.symm (fun _ => p)
  let a := fun y => ENNReal.ofReal |actualSignedLiouvilleInChart w p y|
  have hA : AEMeasurable a (volume.restrict U) :=
    ((actual_signed_liouville_chart_continuousOn w p).abs.mono hT).aemeasurable hU |>.ennreal_ofReal
  obtain ⟨hg,hMap⟩ := actual_oriented_top_chart_map w η p U hU hT
  have hIm := actual_native_partial_inverse_image_measurable p U hU hT
  change (η.measure.withDensity f) (c.symm '' U)=_
  rw [withDensity_apply _ hIm,←hMap,lintegral_map hf hg]
  change (∫⁻ y,(f ∘ g) y ∂(volume.restrict U).withDensity a)=_
  rw [lintegral_withDensity_eq_lintegral_mul₀ hA ((hf.comp hg).aemeasurable)]
  apply setLIntegral_congr_fun hU
  intro y hy
  have hG : g y=c.symm y := Set.piecewise_eq_of_mem U _ _ hy
  change a y * f (g y)=ENNReal.ofReal (liouvilleDensity v p y)
  rw [hG,←actual_signed_liouville_chart_abs v p y (hT hy),
    actual_oriented_top_signed_chart_reweight w v p y (hT hy),abs_mul]
  unfold a f
  rw [ENNReal.ofReal_mul (abs_nonneg _),mul_comm]

theorem actual_reweighted_liouville_total_mass_signed
    (w v : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (h : ∀ x,0≤Rat w (volF v) x) :
    ((actualNativeReweightedLiouville w v η).measure univ).toReal =
      actualOrientedTopIntegral w η (volF v) := by
  let f := fun x => Rat w (volF v) x
  have hm := (actual_oriented_top_ratio_continuous w (volF v)
    (actual_original_symplectic_volume_smooth v)).aestronglyMeasurable (μ:=η.measure)
  unfold actualNativeReweightedLiouville actualOrientedTopIntegral
  change ((η.measure.withDensity (fun x=>ENNReal.ofReal |f x|)) univ).toReal =
    ∫ x,f x ∂η.measure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h) hm]
  congr 1
  apply lintegral_congr
  intro x
  rw [abs_of_nonneg (h x)]
end SameManifold

section Diffeomorphism
variable [MeasurableSpace M] [BorelSpace M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (RealCoordinates (2*n)) N]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ N] [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]

/-- Use the actual *given* native diffeomorphism, with no assumption
that it is itself a Moser map between the reference and moving forms.
Only the separately verified reference-orientation comparison is
needed to remove the absolute value in the signed integral. -/
theorem actual_oriented_top_integral_eq_transported_liouville
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (η : LiouvilleMeasure w) (ν : LiouvilleMeasure v) (e : M ≃ₘ⟮IE,IE⟯ N)
    (h : ∀ x,0≤Rat w (Form.pullback e (volF v)) x) :
    actualOrientedTopIntegral w η (Form.pullback e (volF v))=(ν.measure univ).toReal := by
  let W := actualNativeLocalDiffPullbackSymplectic e e.isLocalDiffeomorph v
  have hs : IsSymplectomorphism W v e := rfl
  have ht : Form.pullback e (volF v)=volF W :=
    actual_original_symplectomorphism_preserves_normalized_top_volume W v e hs
  rw [ht] at h ⊢
  let η' := actualNativeReweightedLiouville w W η
  have hE : Measure.map e η'.measure=ν.measure :=
    actual_original_symplectomorphism_liouville_map_eq W v η' ν e hs
  rw [←actual_reweighted_liouville_total_mass_signed w W η h,←hE,
    Measure.map_apply e.continuous.measurable MeasurableSet.univ,preimage_univ]
end Diffeomorphism

#print axioms actual_oriented_symplectic_volume_ratio_ne_zero
#print axioms actual_native_partial_inverse_image_measurable
#print axioms actualNativeReweightedLiouville
#print axioms actual_reweighted_liouville_total_mass_signed
#print axioms actual_oriented_top_integral_eq_transported_liouville
end CannasHarness.Smooth.Ch30NativeVolume
