import CannasHarness.Chapter30ActualDHRealRNSignedTests
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! An actual positive compactly supported smooth test detects
the missing term when the original global kernel is infinite.
Thus §30.1's uncorrected signed RN law has a precise boundary,
not merely a formal convention at infinite RN values. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Filter Topology MeasureTheory Manifold
open scoped ContDiff ENNReal Manifold

namespace CannasHarness.Smooth.Ch30ActualRNTest
open Ch30ActualAffineSupport Ch30LiteralLiouville Ch30CriticalTarget
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I M F : Type} [Fintype I] {n : ℕ}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M]
  [ChartedSpace (RealCoordinates (2*n)) M] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]
local notation "ER" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ER)
local notation "DD" => CircleProductModel I
local notation "GG" => (I→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local instance stockRNFailureAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace I

/-- The actual original map has a smooth compactly supported
nonnegative probe with positive original integral and zero
ambient RN integral. No finite total volume or proper angular
fundamental-domain witness is supplied. -/
theorem actual_original_coordinate_DH_infinite_kernel_smooth_RN_failure
    (ψ : SmoothAction DD GG ER M) (w : SymplecticForm ER M) (η : LiouvilleMeasure w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (hP : IsProperMap μ) (e : TD ≃L[ℝ]F)
    (lam : Measure F) [lam.IsAddHaarMeasure] (hInf : ¬Finite (actualGlobalSmoothActionKernel ψ)) :
    let ν := duistermaatHeckmanMeasure η (e ∘ μ)
    let ρ := actualDHRealRNFactor ν lam
    ∃ h : F→ℝ,ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ (∀ x,0≤h x) ∧
      0<(∫ x,h x ∂ν) ∧ (∫ x,h x*ρ x ∂lam)=0 := by
  let f : M→F := e ∘ μ
  let ν := duistermaatHeckmanMeasure η f
  let C := actualOriginalCoordinateCriticalValues (n:=n) μ e
  let ρ := actualDHRealRNFactor ν lam
  have hf : Continuous f := e.continuous.comp hμ.smooth.continuous
  have hF : IsProperMap f := e.toHomeomorph.isProperMap.comp hP
  letI : IsFiniteMeasureOnCompacts ν := actual_native_proper_DH_finite_on_compacts (n:=n) w η f hF
  have hZ := actual_original_coordinate_critical_values_closed_haar_null (n:=n) ψ w μ hμ hP e lam
  have hRange : C=range f := by
    rw [show C=actualOriginalCoordinateCriticalValues (n:=n) μ e from rfl,
      actual_original_coordinate_critical_values_eq_image (n:=n) μ hμ.smooth e,
      actual_infinite_kernel_critical_values_eq_range ψ w μ hμ hInf,range_comp]
  have hNull : ν Cᶜ=0 := by
    rw [hRange]
    change Measure.map f η.measure (range f)ᶜ=0
    rw [Measure.map_apply hf.measurable hF.isClosed_range.measurableSet.compl,
      preimage_compl,preimage_range,compl_univ,measure_empty]
  have hSing : ν ⟂ₘ lam :=
    ⟨Cᶜ,hZ.1.isOpen_compl.measurableSet,hNull,by simpa only [compl_compl] using hZ.2⟩
  have hR : ν.rnDeriv lam =ᵐ[lam] 0 := (Measure.rnDeriv_eq_zero ν lam).mpr hSing
  let p : M := Classical.choice ‹Nonempty M›
  let b : ContDiffBump (f p) := ⟨1,2,by norm_num,by norm_num⟩
  have hb1 : b (f p)=1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [b]))
  have hbSmooth : ContDiff ℝ ∞ (fun x : F=>b x) := b.contDiff
  have hbCont : Continuous (fun x : F=>b x) := hbSmooth.continuous
  have hI : Integrable (fun x=>b x) ν := hbCont.integrable_of_hasCompactSupport b.hasCompactSupport
  have hIp : Integrable (fun x=>b (f x)) η.measure := hI.comp_measurable hf.measurable
  letI : η.measure.IsOpenPosMeasure := actual_original_liouville_charges_nonempty_open w η
  have hPos : 0<(∫ y,b y ∂ν) := by
    change 0<(∫ y,b y ∂Measure.map f η.measure)
    rw [integral_map hf.measurable.aemeasurable hI.aestronglyMeasurable]
    exact integral_pos_of_integrable_nonneg_nonzero (x:=p) (hbCont.comp hf) hIp
      (fun x=>b.nonneg' (f x)) (by rw [hb1]; norm_num)
  have hZero : (∫ y,b y*ρ y ∂lam)=0 := by
    have hAE : (fun y=>b y*ρ y) =ᵐ[lam] 0 := by
      filter_upwards [hR] with y hy
      simp only [ρ,actualDHRealRNFactor,Pi.zero_apply] at hy ⊢
      rw [hy,ENNReal.toReal_zero,mul_zero]
    rw [integral_congr_ae hAE]
    simp only [Pi.zero_apply,integral_zero]
  exact ⟨b,hbSmooth,b.hasCompactSupport,b.nonneg',hPos,hZero⟩

variable [PreconnectedSpace M]

/-- For the original signed tests the finite-kernel correction
is sharp. This does not assert any new polynomial regularity. -/
theorem actual_original_coordinate_DH_all_smooth_RN_tests_iff_finite_kernel
    (ψ : SmoothAction DD GG ER M) (w : SymplecticForm ER M) (η : LiouvilleMeasure w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (hP : IsProperMap μ) (e : TD ≃L[ℝ]F)
    (lam : Measure F) [lam.IsAddHaarMeasure] :
    let ν := duistermaatHeckmanMeasure η (e ∘ μ)
    let ρ := actualDHRealRNFactor ν lam
    (∀ h : F→ℝ,ContDiff ℝ ∞ h → HasCompactSupport h →
      (∫ x,h x ∂ν)=(∫ x,h x*ρ x ∂lam)) ↔ Finite (actualGlobalSmoothActionKernel ψ) := by
  constructor
  · intro h
    by_contra hInf
    obtain ⟨f,hf,hc,_,hPos,hZero⟩ :=
      actual_original_coordinate_DH_infinite_kernel_smooth_RN_failure (n:=n) ψ w η μ hμ hP e lam hInf
    have hEq := h f hf hc
    rw [hEq,hZero] at hPos
    exact (lt_irrefl 0 hPos)
  · intro hFin h hf hc
    exact (actual_original_coordinate_DH_compact_test_eq_RN_of_finite_kernel (n:=n) ψ w η μ hμ hP e lam
      hFin h hf.continuous hc).2.2

#print axioms actual_original_coordinate_DH_infinite_kernel_smooth_RN_failure
#print axioms actual_original_coordinate_DH_all_smooth_RN_tests_iff_finite_kernel
end CannasHarness.Smooth.Ch30ActualRNTest
