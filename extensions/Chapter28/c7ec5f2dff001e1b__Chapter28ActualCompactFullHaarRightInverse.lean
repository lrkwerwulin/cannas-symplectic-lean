import CannasHarness.Chapter28ActualCompactFullHaarProjection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure
namespace CannasHarness.Chapter28ActualCompactFullHaarRightInverse
open CannasHarness.Chapter28ActualCompactFullHaarProjection

variable {H Z F : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem actualCompactFullHaarSection_integrable
    (R : H →* (Z ≃L[ℝ] Z)) (hR : Continuous (fun h : H ↦ (R h).toContinuousLinearMap))
    (s : F →ₗ[ℝ] Z) (u : F) :
    Integrable (fun h : H ↦ R h (s u)) actualCompactWholeHaar :=
  (hR.clm_apply continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integral of the translated values of the chosen right inverse
against the normalized Haar probability on the entire compact group.
It remains a linear map into the same original invariant carrier. -/
def actualCompactFullHaarAveragedSection
    (R : H →* (Z ≃L[ℝ] Z)) (hR : Continuous (fun h : H ↦ (R h).toContinuousLinearMap))
    (s : F →ₗ[ℝ] Z) : F →ₗ[ℝ] Z where
  toFun u := ∫ h : H, R h (s u) ∂actualCompactWholeHaar
  map_add' u v := by
    simp_rw [map_add]
    exact integral_add (actualCompactFullHaarSection_integrable R hR s u)
      (actualCompactFullHaarSection_integrable R hR s v)
  map_smul' t u := by
    simp_rw [RingHom.id_apply,map_smul]
    exact integral_smul t (fun h : H ↦ R h (s u))

theorem actualCompactFullHaarAveragedSection_apply
    (R : H →* (Z ≃L[ℝ] Z)) (hR : Continuous (fun h : H ↦ (R h).toContinuousLinearMap))
    (s : F →ₗ[ℝ] Z) (u : F) :
    actualCompactFullHaarAveragedSection R hR s u =
      ∫ h : H, R h (s u) ∂actualCompactWholeHaar := rfl

variable [CompleteSpace Z]

/-- Every value is fixed by the whole compact group, not merely by
a phase image near its identity. -/
theorem actualCompactFullHaarAveragedSection_fixed
    (R : H →* (Z ≃L[ℝ] Z)) (hR : Continuous (fun h : H ↦ (R h).toContinuousLinearMap))
    (s : F →ₗ[ℝ] Z) (k : H) (u : F) :
    R k (actualCompactFullHaarAveragedSection R hR s u) =
      actualCompactFullHaarAveragedSection R hR s u := by
  simp only [actualCompactFullHaarAveragedSection_apply]
  have hi := actualCompactFullHaarSection_integrable R hR s u
  calc
    R k (∫ h : H, R h (s u) ∂actualCompactWholeHaar) =
        ∫ h : H, R k (R h (s u)) ∂actualCompactWholeHaar :=
      ((R k).toContinuousLinearMap.integral_comp_comm hi).symm
    _ = ∫ h : H, R (k*h) (s u) ∂actualCompactWholeHaar := by
      apply integral_congr_ae (Eventually.of_forall _)
      intro h
      rw [map_mul]
      rfl
    _ = ∫ h : H, R h (s u) ∂actualCompactWholeHaar :=
      integral_mul_left_eq_self (μ := actualCompactWholeHaar) (fun h : H ↦ R h (s u)) k

variable [CompleteSpace F]

/-- A right inverse to an invariant readout remains a right inverse
after averaging over the literal whole group. -/
theorem actualCompactFullHaarAveragedSection_rightInverse
    (R : H →* (Z ≃L[ℝ] Z)) (hR : Continuous (fun h : H ↦ (R h).toContinuousLinearMap))
    (s : F →ₗ[ℝ] Z) (A : Z →L[ℝ] F) (hA : ∀ (h : H) (z : Z), A (R h z) = A z)
    (hs : RightInverse s A) :
    RightInverse (actualCompactFullHaarAveragedSection R hR s) A := by
  intro u
  rw [actualCompactFullHaarAveragedSection_apply,← A.integral_comp_comm
    (actualCompactFullHaarSection_integrable R hR s u)]
  have hu (h : H) : A (R h (s u)) = u := (hA h (s u)).trans (hs u)
  simp_rw [hu,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

/-- Choose an ordinary linear right inverse from the actual surjective
readout, then average. The two maps are not assumed equivariant. -/
theorem exists_actualCompactFullHaarFixedRightInverse
    (R : H →* (Z ≃L[ℝ] Z)) (hR : Continuous (fun h : H ↦ (R h).toContinuousLinearMap))
    (A : Z →L[ℝ] F) (hSurj : Surjective A) (hA : ∀ (h : H) (z : Z), A (R h z) = A z) :
    ∃ s : F →ₗ[ℝ] Z, RightInverse s A ∧
      let C := actualCompactFullHaarAveragedSection R hR s
      RightInverse C A ∧ ∀ (h : H) (u : F), R h (C u) = C u := by
  obtain ⟨s,hs⟩ := A.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hSurj)
  have hS (u : F) : A (s u) = u := congrArg (fun g : F →ₗ[ℝ] F ↦ g u) hs
  exact ⟨s,hS,actualCompactFullHaarAveragedSection_rightInverse R hR s A hA hS,
    actualCompactFullHaarAveragedSection_fixed R hR s⟩

#print axioms actualCompactFullHaarAveragedSection_apply
#print axioms actualCompactFullHaarAveragedSection_fixed
#print axioms actualCompactFullHaarAveragedSection_rightInverse
#print axioms exists_actualCompactFullHaarFixedRightInverse
end CannasHarness.Chapter28ActualCompactFullHaarRightInverse
