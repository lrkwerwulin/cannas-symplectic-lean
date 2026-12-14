import CannasHarness.Chapter28ActualCompactFullHaarProjection
import CannasHarness.Chapter28ActualStockHaarSliceMetric

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualWholeHaarSliceMetric
open CannasHarness.Chapter28ActualCompactFullHaarProjection
open CannasHarness.Chapter28ActualStockHaarSliceMetric

variable {H E : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [CompactSpace H] [MeasurableSpace H] [BorelSpace H] in
private theorem actualWholeHaarSliceMetric_integrand_continuous
    (R : H →* (E ≃L[ℝ] E))
    (hR : Continuous (fun h : H ↦ (R h).toContinuousLinearMap))
    (B : BilinForm ℝ E) (x y : E) :
    Continuous (fun h : H ↦ B (R h⁻¹ x) (R h⁻¹ y)) := by
  have hInv : Continuous (fun h : H ↦ (R h⁻¹).toContinuousLinearMap) :=
    hR.comp continuous_inv
  exact (actualFiniteRealBilinear_continuous B).comp
    ((hInv.clm_apply continuous_const).prodMk (hInv.clm_apply continuous_const))

private theorem actualWholeHaarSliceMetric_integrable
    (R : H →* (E ≃L[ℝ] E))
    (hR : Continuous (fun h : H ↦ (R h).toContinuousLinearMap))
    (B : BilinForm ℝ E) (x y : E) :
    Integrable (fun h : H ↦ B (R h⁻¹ x) (R h⁻¹ y)) actualCompactWholeHaar :=
  (actualWholeHaarSliceMetric_integrand_continuous R hR B x y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The literal inverse-action Haar average over the entire compact
group; no identification of its components with a stock torus. -/
def actualWholeHaarSliceMetric
    (R : H →* (E ≃L[ℝ] E))
    (hR : Continuous (fun h : H ↦ (R h).toContinuousLinearMap))
    (B : BilinForm ℝ E) : BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun x y ↦ ∫ h : H, B (R h⁻¹ x) (R h⁻¹ y) ∂actualCompactWholeHaar)
    (by
      intro x y z
      simp_rw [map_add,LinearMap.add_apply]
      exact integral_add (actualWholeHaarSliceMetric_integrable R hR B x z)
        (actualWholeHaarSliceMetric_integrable R hR B y z))
    (by
      intro t x y
      simp_rw [map_smul,LinearMap.smul_apply]
      exact integral_smul t _)
    (by
      intro x y z
      simp_rw [map_add]
      exact integral_add (actualWholeHaarSliceMetric_integrable R hR B x y)
        (actualWholeHaarSliceMetric_integrable R hR B x z))
    (by
      intro t x y
      simp_rw [map_smul]
      exact integral_smul t _)

theorem actualWholeHaarSliceMetric_eval
    (R : H →* (E ≃L[ℝ] E))
    (hR : Continuous (fun h : H ↦ (R h).toContinuousLinearMap))
    (B : BilinForm ℝ E) (x y : E) :
    actualWholeHaarSliceMetric R hR B x y =
      ∫ h : H, B (R h⁻¹ x) (R h⁻¹ y) ∂actualCompactWholeHaar := rfl

/-- Since each R(h) is invertible, the actual diagonal integrand
attains a strictly positive minimum. The inverse action makes the
invariance calculation a left translate without commutativity. -/
theorem actualWholeHaarSliceMetric_properties
    (R : H →* (E ≃L[ℝ] E))
    (hR : Continuous (fun h : H ↦ (R h).toContinuousLinearMap))
    (B : BilinForm ℝ E) (hSym : ∀ x y : E, B x y = B y x)
    (hPos : ∀ x : E, x ≠ 0 → 0 < B x x) :
    let g := actualWholeHaarSliceMetric R hR B
    (∀ x y : E, g x y = g y x) ∧ (∀ x : E, x ≠ 0 → 0 < g x x) ∧
      ∀ (h : H) (x y : E), g (R h x) (R h y) = g x y := by
  let ν := actualCompactWholeHaar (H := H)
  refine ⟨?_,?_,?_⟩
  · intro x y
    exact integral_congr_ae (Eventually.of_forall (fun h ↦ hSym (R h⁻¹ x) (R h⁻¹ y)))
  · intro x hx
    let f (h : H) := B (R h⁻¹ x) (R h⁻¹ x)
    have hC : Continuous f := actualWholeHaarSliceMetric_integrand_continuous R hR B x x
    obtain ⟨h,-,hMin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ : Set H).Nonempty)
      hC.continuousOn
    have hPosF (k : H) : 0 < f k :=
      hPos (R k⁻¹ x) (fun he ↦ hx ((R k⁻¹).injective (he.trans ((R k⁻¹).map_zero).symm)))
    have hle : (∫ _ : H,f h ∂ν) ≤ ∫ k : H,f k ∂ν :=
      integral_mono (integrable_const _) (actualWholeHaarSliceMetric_integrable R hR B x x)
        (fun k ↦ hMin (mem_univ k))
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hle
    exact (hPosF h).trans_le hle
  · intro h x y
    change (∫ k : H,B (R k⁻¹ (R h x)) (R k⁻¹ (R h y)) ∂ν) =
      ∫ k : H,B (R k⁻¹ x) (R k⁻¹ y) ∂ν
    rw [← integral_mul_left_eq_self (μ := ν)
      (fun k : H ↦ B (R k⁻¹ (R h x)) (R k⁻¹ (R h y))) h]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro k
    have he : R ((h*k)⁻¹) * R h = R k⁻¹ := by
      rw [← map_mul]
      simp [mul_inv_rev,mul_assoc]
    exact congrArg (fun A : E ≃L[ℝ] E ↦ B (A x) (A y)) he

#print axioms actualWholeHaarSliceMetric_eval
#print axioms actualWholeHaarSliceMetric_properties
end CannasHarness.Chapter28ActualWholeHaarSliceMetric
