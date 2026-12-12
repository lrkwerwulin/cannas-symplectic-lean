import CannasHarness.Chapter27ActualScalarFunctionalSplit
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! A true nonzero scalar linear functional pulls back every
measurable Lebesgue-null set to an actual volume-null set, by
the exact kernel splitting and product Haar. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set MeasureTheory Measure
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch27ActualRegularChart

theorem actual_euclidean_nondegenerate_scalar_preimage_null {m : ℕ}
    (D : EuclideanSpace ℝ (Fin m)→L[ℝ] ℝ) (hD : D≠0)
    (N : Set ℝ) (hNm : MeasurableSet N) (hNull : (volume:Measure ℝ) N=0) :
    (volume:Measure (EuclideanSpace ℝ (Fin m))) (D ⁻¹' N)=0 := by
  let E := EuclideanSpace ℝ (Fin m)
  let K := LinearMap.ker D.toLinearMap
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μK : Measure K := Measure.addHaar
  let ν : Measure (ℝ×K) := (volume : Measure ℝ).prod μK
  let μ : Measure E := volume
  obtain ⟨L,hL⟩ := exists_actual_scalar_functional_split D hD
  letI : IsAddHaarMeasure μK := inferInstance
  letI : IsAddHaarMeasure ν := inferInstance
  letI : IsAddHaarMeasure (μ.map L) := L.isAddHaarMeasure_map μ
  have hProd : ν (N×ˢ(univ:Set K))=0 := by
    change (volume.prod μK) (N×ˢ(univ:Set K))=0
    rw [Measure.prod_prod,hNull,zero_mul]
  have hM : (μ.map L) (N×ˢ(univ:Set K))=0 := by
    rw [isAddLeftInvariant_eq_smul (μ.map L) ν,Measure.smul_apply,hProd,smul_zero]
  rw [Measure.map_apply L.continuous.measurable (hNm.prod MeasurableSet.univ)] at hM
  have hP : (L : E→ℝ×K) ⁻¹' (N×ˢ(univ:Set K))=D ⁻¹' N := by
    ext y
    change ((L y).1∈N ∧ (L y).2∈(univ:Set K)) ↔ D y∈N
    simp [hL]
  rwa [hP] at hM

#print axioms actual_euclidean_nondegenerate_scalar_preimage_null
end CannasHarness.Smooth.Ch30BookCircle
