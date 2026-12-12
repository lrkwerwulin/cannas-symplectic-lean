import CannasHarness.Chapter30ActualFiniteSurjectiveSplitChart
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Actual Lebesgue/Haar null preimage under a true finite-dimensional
surjection. Includes a zero-dimensional target or an infinite
total measure on the actual kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Function MeasureTheory Measure
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem actual_euclidean_surjection_preimage_haar_null {m : ℕ}
    (D : EuclideanSpace ℝ (Fin m)→L[ℝ]F) (hD : Surjective D)
    (ν : Measure F) [IsAddHaarMeasure ν]
    (N : Set F) (hNm : MeasurableSet N) (hNull : ν N=0) :
    (volume:Measure (EuclideanSpace ℝ (Fin m))) (D ⁻¹' N)=0 := by
  let E := EuclideanSpace ℝ (Fin m)
  let K := LinearMap.ker D.toLinearMap
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let μK : Measure K := Measure.addHaar
  let P : Measure (F×K) := ν.prod μK
  let μ : Measure E := volume
  obtain ⟨L,hL⟩ := exists_actual_surjection_functional_split D hD
  letI : IsAddHaarMeasure μK := inferInstance
  letI : IsAddHaarMeasure P := inferInstance
  letI : IsAddHaarMeasure (μ.map L) := L.isAddHaarMeasure_map μ
  have hProd : P (N×ˢ(univ:Set K))=0 := by
    change (ν.prod μK) (N×ˢ(univ:Set K))=0
    rw [Measure.prod_prod,hNull,zero_mul]
  have hM : (μ.map L) (N×ˢ(univ:Set K))=0 := by
    rw [isAddLeftInvariant_eq_smul (μ.map L) P,Measure.smul_apply,hProd,smul_zero]
  rw [Measure.map_apply L.continuous.measurable (hNm.prod MeasurableSet.univ)] at hM
  have hP : (L : E→F×K) ⁻¹' (N×ˢ(univ:Set K))=D ⁻¹' N := by
    ext y
    change ((L y).1∈N ∧ (L y).2∈(univ:Set K)) ↔ D y∈N
    simp [hL]
  rwa [hP] at hM

#print axioms actual_euclidean_surjection_preimage_haar_null
end CannasHarness.Smooth.Ch30BookCircle
