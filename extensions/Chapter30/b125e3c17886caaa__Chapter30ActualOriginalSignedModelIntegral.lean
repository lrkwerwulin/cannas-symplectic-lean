import CannasHarness.Chapter30ActualSignedAmbientBorelVolume
import CannasHarness.Chapter30ActualOriginalSignedAmbientNormalForm
import CannasHarness.Chapter30ActualNativeOrientedTopRatio
import CannasHarness.Chapter30ActualLiouvilleLocalFiniteness

/-! Cannas da Silva, §30.3 p203 b011, actual fixed signed
model integral: the true original Borel Hamiltonian measure and
the symplectically oriented normalized top-form integral over
the same original physical cylinder. No b013 wedge expansion,
b015 Fubini formula or b017 density is inferred or repeated. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9300000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
open Set Function Topology TopologicalSpace Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open Ch30ActualBasicBand Ch30NativeVolume Ch30ActualTopWedge
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K] {M : Type} {n : ℕ}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (RealCoordinates (2*n)) M] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "VM" => (EL×ℝ)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IJ" => 𝓘(ℝ,VM)
local instance actualOriginalSignedMeasureCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "L" => ActualNativeFixedLevel μ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "hν" => actual_rank_one_original_tube_clock_smooth hμ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation:max "Clock(" a ")" => BookNativeMomentClock a
local notation:max "Band(" a ")" => L×Clock(a)
local notation:max "Ambient(" a ")" => bookNativeActualMomentBand ν (ContMDiff.continuous hν) a

/-- On the actual chosen open physical interval, the genuine
DH measure of every Borel set is the model mass and, as a real
integral, exactly the actual integral of σ^n/n! in the symplectic
orientation. The resulting volume is finite. -/
theorem exists_actual_original_signed_model_top_integral
    (η : LiouvilleMeasure w) (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL),Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      BookNativePeriodOneAlphaNormalized Act α →
      ∃ (δ : ℝ) (_hδ : 0<δ) (e : Diffeomorph IJ IS (Band(δ)) (Ambient(δ)) ∞),
        let O := Ambient(δ)
        letI : MeasurableSpace (Band(δ)) := borel (Band(δ))
        letI : BorelSpace (Band(δ)) := ⟨rfl⟩
        letI := actualSignedVolumeSourceAtlas O e
        letI := actual_signed_volume_source_isManifold O e
        let S := actualSignedVolumeSourceSymplectic O e w
        let ξ := actualSignedVolumeSourceLiouville O e w η
        let W := (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form
        let σ := actualNativeSignedClockModel δ π W α
        let Ω := actualOriginalSmoothSymplecticVolume S
        let k (x : Band(δ)) : ℝ := x.2.val
        (∀ x : Band(δ),
          ((Form.pullback (E:=VM) (F:=ES) (id : Band(δ)→Band(δ)) Ω) x).toAlternatingMap=
            actualNormalizedTopExterior (actualPairedChartOrder n) (σ x).toAlternatingMap) ∧
        ∀ U : Set ℝ,MeasurableSet U → U⊆Ioo (-δ) δ →
          duistermaatHeckmanMeasure η ν U=ξ.measure (k ⁻¹' U) ∧
          ξ.measure (k ⁻¹' U)<(⊤:ℝ≥0∞) ∧
          (duistermaatHeckmanMeasure η ν U).toReal=
            ∫ x in k ⁻¹' U, actualOrientedTopRatio S Ω x ∂ξ.measure := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  intro α hα hI hN
  obtain ⟨δ,hd,e,_hS,hForm,hClock,_hMoment,_hEq,_hZero⟩ :=
    exists_actual_original_signed_ambient_normal_form hμ c hω hFree hP α hα hI hN
  let O := Ambient(δ)
  letI : MeasurableSpace (Band(δ)) := borel (Band(δ))
  letI : BorelSpace (Band(δ)) := ⟨rfl⟩
  letI := actualSignedVolumeSourceAtlas O e
  letI := actual_signed_volume_source_isManifold O e
  let S := actualSignedVolumeSourceSymplectic O e w
  let ξ := actualSignedVolumeSourceLiouville O e w η
  let k (x : Band(δ)) : ℝ := x.2.val
  let j : O→M := Subtype.val
  have hk : Measurable k := (continuous_subtype_val.comp continuous_snd).measurable
  have hm : Measurable ν := (hν).continuous.measurable
  have hφ : Measurable (j ∘ (e : Band(δ)→O)) :=
    measurable_subtype_coe.comp e.continuous.measurable
  have he : ν ∘ (j ∘ (e : Band(δ)→O))=k := funext hClock
  have hPush : Measure.map k ξ.measure=Measure.map ν (η.measure.restrict O) := by
    rw [←actual_signed_volume_source_pushforward O e w η,Measure.map_map hm hφ,he]
  refine ⟨δ,hd,e,(actual_signed_volume_source_normalized_top O e w _ hForm),?_⟩
  intro U hU hSub
  have hSet : (ν ⁻¹' U) ∩ (O : Set M)=ν ⁻¹' U := inter_eq_left.mpr (preimage_mono hSub)
  have hv : duistermaatHeckmanMeasure η ν U=ξ.measure (k ⁻¹' U) := by
    unfold duistermaatHeckmanMeasure
    rw [←Measure.map_apply hk hU,hPush,Measure.map_apply hm hU,
      Measure.map_apply hm hU,Measure.restrict_apply (hm hU),hSet]
  letI := Ch30IndependentUpstairsDensity.actual_native_Liouville_locally_finite w η
  have hComp : IsCompact (ν ⁻¹' Icc (-δ) δ) :=
    (actual_rank_one_original_tube_clock_proper c hP).isCompact_preimage isCompact_Icc
  have hFin : ξ.measure (k ⁻¹' U)<(⊤:ℝ≥0∞) := by
    rw [←hv,duistermaatHeckmanMeasure,Measure.map_apply hm hU]
    exact (measure_mono (preimage_mono (hSub.trans Ioo_subset_Icc_self))).trans_lt hComp.measure_lt_top
  refine ⟨hv,hFin,?_⟩
  change (duistermaatHeckmanMeasure η ν U).toReal=
    ∫ x in k ⁻¹' U,actualOrientedTopRatio S (actualOriginalSmoothSymplecticVolume S) x ∂ξ.measure
  rw [hv]
  simp [measureReal_def]

#print axioms exists_actual_original_signed_model_top_integral
end CannasHarness.Smooth.Ch30ActualFullSignedBand
