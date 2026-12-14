import CannasHarness.Chapter30ActualRankOneMarkedDualHaar
import CannasHarness.Chapter30ActualFreeOriginalReducedLiouville

/-! Exact real-clock disintegration on the original free regular
Borel band. The source measure is the original ambient Liouville;
the target density is the actual native reduced measure, not an
abstract slice volume. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000
noncomputable section
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualTransverseTube
open Ch30ActualPhaseCoarea Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open CannasHarness.Chapter29StandardCircleProductManifold

section Weight
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem actual_clock_push_weight_eq (e : X≃ᵐY) (ν : Measure X)
    (f : X→ℝ≥0∞) (hf : Measurable f) :
    Measure.map e (ν.withDensity f) = (Measure.map e ν).withDensity (f∘(e).symm) := by
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply e.measurable hU,withDensity_apply _ (e.measurable hU),
    withDensity_apply _ hU,
    setLIntegral_map hU (hf.comp (e).symm.measurable) e.measurable]
  apply setLIntegral_congr_fun (e.measurable hU)
  intro x _
  simp
end Weight

variable {K : Type} [Fintype K] [Unique K] [DecidableEq K] {M : Type} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M] [SecondCountableTopology M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local instance actualScalarOriginalMarkedCharts : ChartedSpace D G := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) {J : Set ℝ}
local notation "e" => actualRankOneOriginalCenteredDual c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
variable (hReg : (actualRankOneOriginalCenteredClock μ c) ⁻¹' J ⊆ actualBookOriginalRegularPointSet (n:=n) μ)
  (hFree : ∀ x : M, actualRankOneOriginalCenteredClock μ c x∈J → ψ.stabilizer x=⊥)

def actualRankOneOriginalScalarFreeBandDensity (t : ℝ) : ℝ≥0∞ :=
  actualFreeOriginalReducedLiouvilleBandDensity (J:=e ⁻¹' J) hμ hω hReg hFree ((e).symm t)

omit [DecidableEq K] in
theorem actual_rank_one_scalar_free_band_density_on (t : ℝ) (ht : t∈J) :
    let a := (e).symm t
    let hR : ∀ x : ActualNativeFixedLevel μ a, Surjective
        (mfderiv 𝓘(ℝ,ES) 𝓘(ℝ,TD) μ x.val : ES→L[ℝ]TD) := fun x=>hReg (by
      change e (μ x.val) ∈ J
      rw [x.property,(e).apply_symm_apply]; exact ht)
    let hF : ∀ x : ActualNativeFixedLevel μ a,ψ.stabilizer x.val=⊥ := fun x=>hFree x.val (by
      change e (μ x.val) ∈ J
      rw [x.property,(e).apply_symm_apply]; exact ht)
    letI := actualFreeOriginalQuotientChartedSpace hμ a hω hR hF
    letI := actual_free_original_quotient_isManifold hμ a hω hR hF
    letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := borel _
    letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := ⟨rfl⟩
    actualRankOneOriginalScalarFreeBandDensity hμ c hω hReg hFree t =
      (actualFreeOriginalReducedLiouville hμ a hω hR hF).measure univ := by
  dsimp only
  have ht' : (e).symm t ∈ e ⁻¹' J := by
    change e ((e).symm t)∈J
    rwa [(e).apply_symm_apply]
  unfold actualRankOneOriginalScalarFreeBandDensity actualFreeOriginalReducedLiouvilleBandDensity
  rw [dif_pos ht']

omit [DecidableEq K] in
theorem actual_rank_one_scalar_free_band_density_off (t : ℝ) (ht : t∉J) :
    actualRankOneOriginalScalarFreeBandDensity hμ c hω hReg hFree t = 0 := by
  have ht' : (e).symm t ∉ e ⁻¹' J := by
    change e ((e).symm t)∉J
    rwa [(e).apply_symm_apply]
  unfold actualRankOneOriginalScalarFreeBandDensity actualFreeOriginalReducedLiouvilleBandDensity
  rw [dif_neg ht']

variable [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel K→L[ℝ]ℝ)] [BorelSpace (CircleProductModel K→L[ℝ]ℝ)]

theorem actual_original_rank_one_real_clock_free_band_measure (η : LiouvilleMeasure w)
    (hJ : MeasurableSet J) :
    let ρ := actualRankOneOriginalScalarFreeBandDensity hμ c hω hReg hFree
    Measurable ρ ∧
      Measure.map ν (η.measure.restrict (ν ⁻¹' J)) = (volume : Measure ℝ).withDensity ρ := by
  let χ := (e).toMeasurableEquiv
  let θ := actualFreeOriginalReducedLiouvilleBandDensity (J:=e ⁻¹' J) hμ hω hReg hFree
  obtain ⟨hm,hMeasure⟩ := actual_original_free_regular_band_reduced_liouville_measure
    (J:=e ⁻¹' J) hμ hω hReg hFree η (χ.measurable hJ)
  have hθ : Measurable θ := hm
  have hM : Measure.map μ (η.measure.restrict (μ ⁻¹' (e ⁻¹' J))) =
      (actualRankOneMarkedDualMeasure K).withDensity θ := hMeasure
  refine ⟨hθ.comp χ.symm.measurable,?_⟩
  change Measure.map (χ∘μ) (η.measure.restrict (μ ⁻¹' (e ⁻¹' J))) =
    (volume : Measure ℝ).withDensity (θ∘χ.symm)
  rw [←Measure.map_map χ.measurable hμ.smooth.continuous.measurable,hM,actual_clock_push_weight_eq χ _ θ hθ,
    show Measure.map χ (actualRankOneMarkedDualMeasure K) = (volume : Measure ℝ) from
      actual_rank_one_centered_dual_haar_to_volume c]

#print axioms actual_rank_one_scalar_free_band_density_on
#print axioms actual_rank_one_scalar_free_band_density_off
#print axioms actual_original_rank_one_real_clock_free_band_measure
end CannasHarness.Smooth.Ch30ActualTransverseTube
