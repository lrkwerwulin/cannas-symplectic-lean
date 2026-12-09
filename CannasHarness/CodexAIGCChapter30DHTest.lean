import CannasHarness.CodexAIGCVolume

/-! §30.1 PDF199:b007 and b009: test integration for the literal DH
pushforward, and a null-image obstruction to the printed global density
if properness is retained without a rank hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal Manifold ContDiff
namespace CannasHarness.Smooth
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (RealCoordinates (2*n)) X]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ X] [MeasurableSpace X]
  {w : SymplecticForm (RealCoordinates (2*n)) X}

/-- The literal pushforward integration rule, in the smooth test-function
case and without needing compact support for this change of variables. -/
theorem dh_integral_smooth_test {m : ℕ} (η : LiouvilleMeasure w)
    (μ : X → RealCoordinates m) (hμ : Measurable μ) (f : RealCoordinates m → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    (∫ y, f y ∂duistermaatHeckmanMeasure η μ) = ∫ x, f (μ x) ∂η.measure :=
  integral_map_of_stronglyMeasurable hμ hf.continuous.stronglyMeasurable

/-- A nonzero Liouville measure supported by any Lebesgue-null image set
cannot push forward to the printed global Lebesgue density. -/
theorem dh_not_absolutelyContinuous_of_null_image {m : ℕ} (η : LiouvilleMeasure w)
    (μ : X → RealCoordinates m) (hμ : Measurable μ) (hη : η.measure univ ≠ 0)
    {S : Set (RealCoordinates m)} (hS : MeasurableSet S) (h0 : volume S = 0)
    (hr : range μ ⊆ S) :
    ¬ (duistermaatHeckmanMeasure η μ).AbsolutelyContinuous volume := by
  intro ha
  have he := ha h0
  change η.measure.map μ S = 0 at he
  rw [Measure.map_apply hμ hS,
    show μ ⁻¹' S = univ from eq_univ_of_forall (fun x => hr (mem_range_self x))] at he
  exact hη he

/-- Even a proper constant moment-coordinate map can have total mass at a
single target point: compactness and properness alone cannot force a
Lebesgue-density expression. This is the measure obstruction, without
packaging an additional trivial action into an abstract statement type. -/
theorem dh_proper_const_has_no_density [CompactSpace X] (η : LiouvilleMeasure w)
    (hη : η.measure univ ≠ 0) (z : RealCoordinates 1) :
    IsProperMap (fun _ : X => z) ∧
      ¬ ∃ f : RealCoordinates 1 → ℝ,
        duistermaatHeckmanMeasure η (fun _ : X => z) =
          (volume : Measure (RealCoordinates 1)).withDensity (fun y => ENNReal.ofReal (f y)) := by
  refine ⟨isProperMap_const z,?_⟩
  rintro ⟨f,hf⟩
  have ha := dh_not_absolutelyContinuous_of_null_image η (fun _ : X => z) measurable_const hη
    (measurableSet_singleton z) (measure_singleton z) (fun y ⟨_,hy⟩ => hy ▸ rfl)
  exact ha (hf ▸ withDensity_absolutelyContinuous _ _)

#print axioms dh_integral_smooth_test
#print axioms dh_not_absolutelyContinuous_of_null_image
#print axioms dh_proper_const_has_no_density
end CannasHarness.Smooth
