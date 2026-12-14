import CannasHarness.Chapter30ActualProperLiouvilleRNCarrier
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-! The canonical Lebesgue split of the original proper
Liouville pushforward: its singular part is exactly the
critical-VALUE restriction and its actual RN weighted
measure is precisely the regular-VALUE restriction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Filter Topology MeasureTheory Manifold
open scoped ContDiff ENNReal Manifold

namespace CannasHarness.Smooth.Ch30ActualRNTest
open Ch30DirectRegularSource Ch30LiteralLiouville
open CannasHarness.Chapter29StandardCircleProductManifold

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
local notation "IF" => 𝓘(ℝ,F)
local instance stockRNSplitAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace I

/-- No global kernel or ambient connectedness assumption.
The AC equality is about the entire regular-value restriction;
at a critical value the restriction does not drop its regular
preimages. -/
theorem actual_original_proper_coordinate_DH_Lebesgue_split
    (ψ : SmoothAction DD GG ER M) (w : SymplecticForm ER M) (η : LiouvilleMeasure w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (hP : IsProperMap μ) (e : TD ≃L[ℝ]F)
    (lam : Measure F) [lam.IsAddHaarMeasure] :
    let ν := duistermaatHeckmanMeasure η (e ∘ μ)
    let C := actualOriginalCoordinateCriticalValues (n:=n) μ e
    ν.singularPart lam=ν.restrict C ∧
      lam.withDensity (ν.rnDeriv lam)=ν.restrict Cᶜ := by
  let ν := duistermaatHeckmanMeasure η (e ∘ μ)
  let C := actualOriginalCoordinateCriticalValues (n:=n) μ e
  let a := ν.restrict Cᶜ
  let s := ν.restrict C
  have hF : IsProperMap (e ∘ μ) := e.toHomeomorph.isProperMap.comp hP
  letI : IsFiniteMeasureOnCompacts ν := actual_native_proper_DH_finite_on_compacts (n:=n) w η (e ∘ μ) hF
  letI : SigmaFinite a := inferInstanceAs (SigmaFinite (ν.restrict Cᶜ))
  have hZ := actual_original_coordinate_critical_values_closed_haar_null (n:=n) ψ w μ hμ hP e lam
  have hCm : MeasurableSet C := hZ.1.measurableSet
  have hReg : (e ∘ μ) ⁻¹' Cᶜ ⊆ actualNativeRegularSource (E:=ER) (e ∘ μ) := by
    intro p hp
    by_contra hn
    exact hp ⟨p,hn,rfl⟩
  have hf : ContMDiff IE IF ∞ (e ∘ μ) :=
    e.contDiff.contMDiff.comp hμ.smooth
  have hA : a ≪ lam :=
    (actual_native_regular_value_restriction_eq_and_ac (e ∘ μ) hf η.measure volume
      (actual_original_liouville_native_chart_haar_ac w η) lam Cᶜ hCm.compl hReg).2
  have hS : s ⟂ₘ lam := by
    refine ⟨Cᶜ,hCm.compl,?_,?_⟩
    · change ν.restrict C Cᶜ=0
      rw [Measure.restrict_apply hCm.compl,compl_inter_self,measure_empty]
    · simpa only [compl_compl] using hZ.2
  have hR : lam.withDensity (a.rnDeriv lam)=a := by
    have he := Measure.haveLebesgueDecomposition_add a lam
    rw [Measure.singularPart_eq_zero_of_ac hA,zero_add] at he
    exact he.symm
  have hD : ν=s+lam.withDensity (a.rnDeriv lam) := by
    rw [hR]
    exact (ν.restrict_add_restrict_compl hCm).symm
  exact ⟨(Measure.eq_singularPart (Measure.measurable_rnDeriv a lam) hS hD).symm,
    (Measure.eq_withDensity_rnDeriv (Measure.measurable_rnDeriv a lam) hS hD).symm.trans hR⟩

#print axioms actual_original_proper_coordinate_DH_Lebesgue_split
end CannasHarness.Smooth.Ch30ActualRNTest
