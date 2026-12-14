import CannasHarness.Chapter30ActualDHNativeLebesgueSplit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The printed signed test identity, using the actual original
Liouville pushforward and its native real Radon–Nikodym factor.
For arbitrary kernels an explicit critical-value integral is
needed; the finite-kernel hypothesis removes it, not effectivity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Set Function Filter Topology MeasureTheory Manifold
open scoped ContDiff ENNReal Manifold

namespace CannasHarness.Smooth.Ch30ActualRNTest
open Ch30ActualAffineSupport Ch30LiteralLiouville
open CannasHarness.Chapter29StandardCircleProductManifold

def actualDHRealRNFactor {F : Type*} [MeasurableSpace F] (ν lam : Measure F) : F→ℝ :=
  fun x=>(ν.rnDeriv lam x).toReal

theorem actual_DH_real_RN_factor_measurable_nonnegative
    {F : Type*} [MeasurableSpace F] (ν lam : Measure F) :
    Measurable (actualDHRealRNFactor ν lam) ∧ ∀ x,0≤actualDHRealRNFactor ν lam x :=
  ⟨(Measure.measurable_rnDeriv ν lam).ennreal_toReal,fun _=>ENNReal.toReal_nonneg⟩

variable {I M F : Type} [Fintype I] {n : ℕ}
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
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
local instance stockRNTestsAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace I

/-- Real signed Bochner identity for every integrable test, with
the exact missing original singular term retained. The bulk
integrand is the actual canonical RN real factor, not an input. -/
theorem actual_original_coordinate_DH_signed_test_with_critical_term
    (ψ : SmoothAction DD GG ER M) (w : SymplecticForm ER M) (η : LiouvilleMeasure w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (hP : IsProperMap μ) (e : TD ≃L[ℝ]F)
    (lam : Measure F) [lam.IsAddHaarMeasure] (h : F→ℝ)
    (hInt : Integrable h (duistermaatHeckmanMeasure η (e ∘ μ))) :
    let ν := duistermaatHeckmanMeasure η (e ∘ μ)
    let C := actualOriginalCoordinateCriticalValues (n:=n) μ e
    let ρ := actualDHRealRNFactor ν lam
    Integrable (fun x=>h x*ρ x) lam ∧ IntegrableOn h C ν ∧
      (∫ x,h x ∂ν)=(∫ x,h x*ρ x ∂lam)+(∫ x in C,h x ∂ν) := by
  let ν := duistermaatHeckmanMeasure η (e ∘ μ)
  let C := actualOriginalCoordinateCriticalValues (n:=n) μ e
  let ρ := actualDHRealRNFactor ν lam
  have hF : IsProperMap (e ∘ μ) := e.toHomeomorph.isProperMap.comp hP
  letI : IsFiniteMeasureOnCompacts ν := actual_native_proper_DH_finite_on_compacts (n:=n) w η (e ∘ μ) hF
  have hSplit := actual_original_proper_coordinate_DH_Lebesgue_split (n:=n) ψ w η μ hμ hP e lam
  have hA : Integrable h (lam.withDensity (ν.rnDeriv lam)) :=
    hInt.mono_measure (Measure.withDensity_rnDeriv_le ν lam)
  have hS : Integrable h (ν.singularPart lam) :=
    hInt.mono_measure (Measure.singularPart_le ν lam)
  have hNon : Integrable (fun x=>h x*ρ x) lam := by
    simpa only [ρ,actualDHRealRNFactor,smul_eq_mul,mul_comm] using
      (integrable_withDensity_iff_integrable_smul' (Measure.measurable_rnDeriv ν lam)
        (Measure.rnDeriv_lt_top ν lam)).mp hA
  have hEq : (∫ x,h x ∂lam.withDensity (ν.rnDeriv lam))=(∫ x,h x*ρ x ∂lam) := by
    simpa only [ρ,actualDHRealRNFactor,smul_eq_mul,mul_comm] using
      (integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ν lam)
        (Measure.rnDeriv_lt_top ν lam) h)
  refine ⟨hNon,hInt.mono_measure Measure.restrict_le_self,?_⟩
  calc
    (∫ x,h x ∂ν)=(∫ x,h x ∂lam.withDensity (ν.rnDeriv lam))+(∫ x,h x ∂ν.singularPart lam) := by
      rw [←integral_add_measure hA hS,Measure.rnDeriv_add_singularPart ν lam]
    _ = (∫ x,h x*ρ x ∂lam)+(∫ x in C,h x ∂ν) := by
      rw [hEq,hSplit.1]

variable [Nonempty M] [PreconnectedSpace M]

/-- The actual original §30.1 signed identity for a continuous
compactly supported h, hence in particular for printed smooth h.
A genuinely nontrivial finite kernel is allowed. Integrability
on both actual sides follows from properness and the RN law. -/
theorem actual_original_coordinate_DH_compact_test_eq_RN_of_finite_kernel
    (ψ : SmoothAction DD GG ER M) (w : SymplecticForm ER M) (η : LiouvilleMeasure w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (hP : IsProperMap μ) (e : TD ≃L[ℝ]F)
    (lam : Measure F) [lam.IsAddHaarMeasure] (hFin : Finite (actualGlobalSmoothActionKernel ψ))
    (h : F→ℝ) (hh : Continuous h) (hc : HasCompactSupport h) :
    let ν := duistermaatHeckmanMeasure η (e ∘ μ)
    let ρ := actualDHRealRNFactor ν lam
    Integrable h ν ∧ Integrable (fun x=>h x*ρ x) lam ∧
      (∫ x,h x ∂ν)=(∫ x,h x*ρ x ∂lam) := by
  let ν := duistermaatHeckmanMeasure η (e ∘ μ)
  let C := actualOriginalCoordinateCriticalValues (n:=n) μ e
  let ρ := actualDHRealRNFactor ν lam
  have hF : IsProperMap (e ∘ μ) := e.toHomeomorph.isProperMap.comp hP
  letI : IsFiniteMeasureOnCompacts ν := actual_native_proper_DH_finite_on_compacts (n:=n) w η (e ∘ μ) hF
  have hI : Integrable h ν := hh.integrable_of_hasCompactSupport hc
  have hAC : ν ≪ lam :=
    (actual_original_liouville_whole_DH_in_linear_coordinates_ac_iff_finite_kernel ψ w η μ hμ e lam).mpr hFin
  have hSplit := actual_original_proper_coordinate_DH_Lebesgue_split (n:=n) ψ w η μ hμ hP e lam
  have hS : ν.restrict C=0 := hSplit.1.symm.trans (Measure.singularPart_eq_zero_of_ac hAC)
  obtain ⟨hJ,_,hEq⟩ :=
    actual_original_coordinate_DH_signed_test_with_critical_term (n:=n) ψ w η μ hμ hP e lam h hI
  refine ⟨hI,hJ,?_⟩
  change (∫ x,h x ∂ν)=(∫ x,h x*ρ x ∂lam)+(∫ x in C,h x ∂ν) at hEq
  rwa [hS,integral_zero_measure,add_zero] at hEq

#print axioms actualDHRealRNFactor
#print axioms actual_DH_real_RN_factor_measurable_nonnegative
#print axioms actual_original_coordinate_DH_signed_test_with_critical_term
#print axioms actual_original_coordinate_DH_compact_test_eq_RN_of_finite_kernel
end CannasHarness.Smooth.Ch30ActualRNTest
