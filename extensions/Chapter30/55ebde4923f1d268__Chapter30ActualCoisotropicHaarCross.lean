import CannasHarness.Chapter30ActualCoisotropicCrossCorrection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Genuine Haar integration of a mixed pairing comparison. It
preserves the marked embedding and the mixed part, not necessarily
the full two-form. No averaging of non-linear symplectic maps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section
open Set Function Filter MeasureTheory
namespace CannasHarness.Smooth.Ch30ActualCoisotropicLinearExtension
open LinearMap

variable {H V₀ V₁ W : Type*} [Group H]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem actual_linearRep_mul_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : H →* (V≃L[ℝ]V)) (g h : H) (v : V) :
    ρ (g*h) v = ρ g (ρ h v) := by rw [map_mul]; rfl

theorem actual_linearRep_apply_inv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : H →* (V≃L[ℝ]V)) (g : H) (v : V) :
    ρ g (ρ g⁻¹ v) = v := by rw [← actual_linearRep_mul_apply,mul_inv_cancel,map_one]; rfl

def actualHaarCrossConjugate (ρ₀ : H→*(V₀≃L[ℝ]V₀)) (ρ₁ : H→*(V₁≃L[ℝ]V₁))
    (L : V₀→ₗ[ℝ]V₁) (g : H) (x : V₀) : V₁ :=
  ρ₁ g (L (ρ₀ g⁻¹ x))

section Average
variable [TopologicalSpace H] [IsTopologicalGroup H]

theorem actual_haarCrossConjugate_continuous
    (ρ₀ : H→*(V₀≃L[ℝ]V₀)) (ρ₁ : H→*(V₁≃L[ℝ]V₁))
    (hρ₀ : Continuous (fun p : H×V₀ ↦ ρ₀ p.1 p.2))
    (hρ₁ : Continuous (fun p : H×V₁ ↦ ρ₁ p.1 p.2))
    (L : V₀→ₗ[ℝ]V₁) (x : V₀) :
    Continuous (fun g : H ↦ actualHaarCrossConjugate ρ₀ ρ₁ L g x) := by
  have hv : Continuous (fun g : H ↦ ρ₀ g⁻¹ x) :=
    hρ₀.comp (continuous_inv.prodMk (continuous_const : Continuous (fun _ : H ↦ x)))
  have hL : Continuous (fun g : H ↦ L (ρ₀ g⁻¹ x)) := L.continuous_of_finiteDimensional.comp hv
  exact hρ₁.comp (continuous_id.prodMk hL)

variable [CompactSpace H] [MeasurableSpace H] [BorelSpace H]

theorem actual_haarCrossConjugate_integrable (μ : Measure H) [IsFiniteMeasure μ]
    (ρ₀ : H→*(V₀≃L[ℝ]V₀)) (ρ₁ : H→*(V₁≃L[ℝ]V₁))
    (hρ₀ : Continuous (fun p : H×V₀ ↦ ρ₀ p.1 p.2))
    (hρ₁ : Continuous (fun p : H×V₁ ↦ ρ₁ p.1 p.2))
    (L : V₀→ₗ[ℝ]V₁) (x : V₀) :
    Integrable (fun g : H ↦ actualHaarCrossConjugate ρ₀ ρ₁ L g x) μ :=
  (actual_haarCrossConjugate_continuous ρ₀ ρ₁ hρ₀ hρ₁ L x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable [FiniteDimensional ℝ V₁]

/-- Actual vector-valued integral, with integrability supplied by the
genuine continuous compact-group conjugation family. -/
def actualHaarCrossAverage (μ : Measure H) [IsFiniteMeasure μ]
    (ρ₀ : H→*(V₀≃L[ℝ]V₀)) (ρ₁ : H→*(V₁≃L[ℝ]V₁))
    (hρ₀ : Continuous (fun p : H×V₀ ↦ ρ₀ p.1 p.2))
    (hρ₁ : Continuous (fun p : H×V₁ ↦ ρ₁ p.1 p.2))
    (L : V₀→ₗ[ℝ]V₁) : V₀→ₗ[ℝ]V₁ where
  toFun x := ∫ g, actualHaarCrossConjugate ρ₀ ρ₁ L g x ∂μ
  map_add' x y := by
    have hi := actual_haarCrossConjugate_integrable μ ρ₀ ρ₁ hρ₀ hρ₁ L x
    have hj := actual_haarCrossConjugate_integrable μ ρ₀ ρ₁ hρ₀ hρ₁ L y
    calc
      (∫ g, actualHaarCrossConjugate ρ₀ ρ₁ L g (x+y) ∂μ) =
          ∫ g, actualHaarCrossConjugate ρ₀ ρ₁ L g x +
            actualHaarCrossConjugate ρ₀ ρ₁ L g y ∂μ :=
        integral_congr_ae (Eventually.of_forall (fun _ ↦ by simp [actualHaarCrossConjugate]))
      _ = _ := integral_add hi hj
  map_smul' c x := by
    change (∫ g, actualHaarCrossConjugate ρ₀ ρ₁ L g (c • x) ∂μ) = _
    calc
      _ = ∫ g, c • actualHaarCrossConjugate ρ₀ ρ₁ L g x ∂μ :=
        integral_congr_ae (Eventually.of_forall (fun _ ↦ by simp [actualHaarCrossConjugate]))
      _ = _ := integral_smul c _

omit [FiniteDimensional ℝ V₁] in
theorem actual_haarCrossAverage_intertwines [MeasurableMul H] (μ : Measure H)
    [IsFiniteMeasure μ] [Measure.IsMulLeftInvariant μ]
    (ρ₀ : H→*(V₀≃L[ℝ]V₀)) (ρ₁ : H→*(V₁≃L[ℝ]V₁))
    (hρ₀ : Continuous (fun p : H×V₀ ↦ ρ₀ p.1 p.2))
    (hρ₁ : Continuous (fun p : H×V₁ ↦ ρ₁ p.1 p.2))
    (L : V₀→ₗ[ℝ]V₁) (h : H) (x : V₀) :
    actualHaarCrossAverage μ ρ₀ ρ₁ hρ₀ hρ₁ L (ρ₀ h x) =
      ρ₁ h (actualHaarCrossAverage μ ρ₀ ρ₁ hρ₀ hρ₁ L x) := by
  let c := actualHaarCrossConjugate ρ₀ ρ₁ L
  have hk (g : H) : ρ₀ (h*g)⁻¹ (ρ₀ h x) = ρ₀ g⁻¹ x := by
    rw [← actual_linearRep_mul_apply]
    simp [mul_inv_rev,mul_assoc]
  calc
    _ = ∫ g, c g (ρ₀ h x) ∂μ := rfl
    _ = ∫ g, c (h*g) (ρ₀ h x) ∂μ := (integral_mul_left_eq_self (c · (ρ₀ h x)) h).symm
    _ = ∫ g, ρ₁ h (c g x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with g
      change ρ₁ (h*g) (L (ρ₀ (h*g)⁻¹ (ρ₀ h x))) = ρ₁ h (ρ₁ g (L (ρ₀ g⁻¹ x)))
      rw [hk,actual_linearRep_mul_apply]
    _ = _ := (ρ₁ h).integral_comp_comm (fun g ↦ c g x)

/-- Haar averaging preserves both exact parts of the given mixed map.
No assumption is made about faithfulness or commutativity. -/
def actualHaarTangentCrossComparison (μ : Measure H) [IsProbabilityMeasure μ]
    (A : LinearMap.BilinForm ℝ V₀) (B : LinearMap.BilinForm ℝ V₁)
    (j₀ : W→ₗ[ℝ]V₀) (j₁ : W→ₗ[ℝ]V₁)
    (ρ₀ : H→*(V₀≃L[ℝ]V₀)) (ρ₁ : H→*(V₁≃L[ℝ]V₁)) (ρW : H→*(W≃L[ℝ]W))
    (hρ₀ : Continuous (fun p : H×V₀ ↦ ρ₀ p.1 p.2))
    (hρ₁ : Continuous (fun p : H×V₁ ↦ ρ₁ p.1 p.2))
    (hj₀ : ∀ g t, ρ₀ g (j₀ t) = j₀ (ρW g t))
    (hj₁ : ∀ g t, ρ₁ g (j₁ t) = j₁ (ρW g t))
    (hA : ∀ g v w, A (ρ₀ g v) (ρ₀ g w) = A v w)
    (hB : ∀ g v w, B (ρ₁ g v) (ρ₁ g w) = B v w)
    (L : ActualTangentCrossComparison A B j₀ j₁) :
    ActualTangentCrossComparison A B j₀ j₁ where
  lin := actualHaarCrossAverage μ ρ₀ ρ₁ hρ₀ hρ₁ L.lin
  fixes t := by
    change (∫ g, actualHaarCrossConjugate ρ₀ ρ₁ L.lin g (j₀ t) ∂μ) = j₁ t
    calc
      _ = ∫ _ : H, j₁ t ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with g
        rw [actualHaarCrossConjugate,hj₀,L.fixes,hj₁,actual_linearRep_apply_inv_apply]
      _ = _ := by simp
  cross x t := by
    let c := actualHaarCrossConjugate ρ₀ ρ₁ L.lin
    let C : V₁→L[ℝ]ℝ := (B.flip (j₁ t)).toContinuousLinearMap
    have hP (g : H) : B (c g x) (j₁ t) = A x (j₀ t) := by
      let u := ρW g⁻¹ t
      have h0 : ρ₀ g (j₀ u) = j₀ t := by rw [hj₀,actual_linearRep_apply_inv_apply]
      have h1 : ρ₁ g (j₁ u) = j₁ t := by rw [hj₁,actual_linearRep_apply_inv_apply]
      calc
        B (c g x) (j₁ t) = B (ρ₁ g (L.lin (ρ₀ g⁻¹ x))) (ρ₁ g (j₁ u)) := by rw [h1]; rfl
        _ = B (L.lin (ρ₀ g⁻¹ x)) (j₁ u) := hB _ _ _
        _ = A (ρ₀ g⁻¹ x) (j₀ u) := L.cross _ _
        _ = A (ρ₀ g (ρ₀ g⁻¹ x)) (ρ₀ g (j₀ u)) := (hA _ _ _).symm
        _ = A x (j₀ t) := by rw [actual_linearRep_apply_inv_apply,h0]
    change C (∫ g, c g x ∂μ) = A x (j₀ t)
    calc
      C (∫ g, c g x ∂μ) = ∫ g, C (c g x) ∂μ :=
        (C.integral_comp_comm (actual_haarCrossConjugate_integrable μ ρ₀ ρ₁ hρ₀ hρ₁ L.lin x)).symm
      _ = ∫ _ : H, A x (j₀ t) ∂μ := integral_congr_ae (Eventually.of_forall hP)
      _ = _ := by simp

end Average

#print axioms actual_haarCrossConjugate_integrable
#print axioms actualHaarCrossAverage
#print axioms actual_haarCrossAverage_intertwines
#print axioms actualHaarTangentCrossComparison
end CannasHarness.Smooth.Ch30ActualCoisotropicLinearExtension
