import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.LinearAlgebra.BilinearForm.Basic

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace
namespace CannasHarness.NativeInvariantMetric

variable {G V : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def orbitPairing (ρ : G →* (V ≃ₗ[ℝ] V)) (u v : V) (g : G) : ℝ :=
  ⟪ρ g⁻¹ u, ρ g⁻¹ v⟫_ℝ

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_orbitPairing (ρ : G →* (V ≃ₗ[ℝ] V))
    (hc : ∀ v : V, Continuous (fun g : G => ρ g v)) (u v : V) :
    Continuous (orbitPairing ρ u v) :=
  ((hc u).comp continuous_inv).inner ((hc v).comp continuous_inv)

variable (ρ : G →* (V ≃ₗ[ℝ] V))
  (hc : ∀ v : V, Continuous (fun g : G => ρ g v))
  (μ : Measure G) [IsFiniteMeasure μ]

include hc in
theorem integrable_orbitPairing (u v : V) : Integrable (orbitPairing ρ u v) μ :=
  (continuous_orbitPairing ρ hc u v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def averagedPairing : LinearMap.BilinForm ℝ V where
  toFun u :=
    { toFun := fun v => ∫ g, orbitPairing ρ u v g ∂μ
      map_add' := fun v w => by
        simp only [orbitPairing, map_add, inner_add_right]
        exact integral_add (integrable_orbitPairing ρ hc μ u v)
          (integrable_orbitPairing ρ hc μ u w)
      map_smul' := fun a v => by
        simp only [orbitPairing, map_smul, inner_smul_right,
          RingHom.id_apply, smul_eq_mul]
        exact integral_const_mul _ _ }
  map_add' u v := by
    ext w
    change (∫ g, orbitPairing ρ (u + v) w g ∂μ) =
      (∫ g, orbitPairing ρ u w g ∂μ) + ∫ g, orbitPairing ρ v w g ∂μ
    simp only [orbitPairing, map_add, inner_add_left]
    exact integral_add (integrable_orbitPairing ρ hc μ u w)
      (integrable_orbitPairing ρ hc μ v w)
  map_smul' a u := by
    ext w
    change (∫ g, orbitPairing ρ (a • u) w g ∂μ) = a * ∫ g, orbitPairing ρ u w g ∂μ
    simp only [orbitPairing, map_smul, real_inner_smul_left]
    exact integral_const_mul _ _

theorem averagedPairing_symmetric (u v : V) :
    averagedPairing ρ hc μ u v = averagedPairing ρ hc μ v u := by
  change (∫ g, orbitPairing ρ u v g ∂μ) = ∫ g, orbitPairing ρ v u g ∂μ
  congr 1
  funext g
  exact real_inner_comm _ _

theorem averagedPairing_positive [Measure.IsOpenPosMeasure μ] {u : V} (hu : u ≠ 0) :
    0 < averagedPairing ρ hc μ u u := by
  change 0 < ∫ g, orbitPairing ρ u u g ∂μ
  refine (continuous_orbitPairing ρ hc u u).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun g => real_inner_self_nonneg) (x := 1) ?_
  simpa [orbitPairing] using hu

theorem averagedPairing_invariant [IsMulLeftInvariant μ] (h : G) (u v : V) :
    averagedPairing ρ hc μ (ρ h u) (ρ h v) = averagedPairing ρ hc μ u v := by
  change (∫ g, orbitPairing ρ (ρ h u) (ρ h v) g ∂μ) = ∫ g, orbitPairing ρ u v g ∂μ
  convert integral_mul_left_eq_self (μ := μ) (orbitPairing ρ u v) h⁻¹ using 2
  simp [orbitPairing, mul_inv_rev, map_mul, LinearEquiv.mul_apply]


section CanonicalHaar

open TopologicalSpace

/-- Mathlib's Haar construction normalized at the whole compact group. -/
def compactHaar : Measure G :=
  haarMeasure (⊤ : PositiveCompacts G)

instance : IsHaarMeasure (compactHaar (G := G)) :=
  isHaarMeasure_haarMeasure _

theorem compactHaar_mass : compactHaar (G := G) Set.univ = 1 := by
  exact haarMeasure_self (K₀ := (⊤ : PositiveCompacts G))

include hc in
theorem exists_invariant_metric :
    ∃ b : LinearMap.BilinForm ℝ V,
      (∀ u v, b u v = b v u) ∧
      (∀ u ≠ 0, 0 < b u u) ∧
      (∀ g : G, ∀ u v, b (ρ g u) (ρ g v) = b u v) := by
  refine ⟨averagedPairing ρ hc compactHaar, averagedPairing_symmetric ρ hc compactHaar,
    fun _ hu => averagedPairing_positive ρ hc compactHaar hu,
    averagedPairing_invariant ρ hc compactHaar⟩

end CanonicalHaar

end CannasHarness.NativeInvariantMetric
