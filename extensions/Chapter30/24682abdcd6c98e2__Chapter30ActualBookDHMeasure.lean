import CannasHarness.Chapter30ActualBookCompactFreeBandDensity
import CannasHarness.Chapter30ActualCircleClockDensityScale

/-! Restrict the original DH measure to the actual full moment
band, and then retain the literal period-one clock, including
markings of negative infinitesimal scale. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 45000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal BigOperators CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {n : ℕ} {G F Z B M : Type*}
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G] [IsManifold 𝓘(ℝ,ℝ) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*(n+1))) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*(n+1))) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "V" => RealCoordinates (2*(n+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,F×ℝ)
variable {c : ℝ} {O : Opens M}
local notation "J" => nativeMomentInterval c


/-- The symmetric period window is pushed to the symmetric
window at its exact absolute scale, also for negative k. -/
theorem book_clock_preimage_scaled_window (k c : ℝ) (hk : k≠0) :
    (fun t : ℝ => k*t) ⁻¹' Ioo (-(|k| *c)) (|k| *c)=Ioo (-c) c := by
  ext t
  change k*t∈Ioo (-(|k| *c)) (|k| *c) ↔ t∈Ioo (-c) c
  calc
    _ ↔ |k*t| < |k| * c := abs_lt.symm
    _ ↔ |t| < c := by rw [abs_mul,mul_lt_mul_iff_right₀ (abs_pos.mpr hk)]
    _ ↔ _ := abs_lt

/-- Density normalization restricted to the actual clock
window; this derives the rescaling on the same measure. -/
theorem actual_circle_clock_density_rescale_on_band (k c : ℝ) (hk : k≠0)
    (g : ℝ→ℝ≥0∞) (hg : Measurable g) :
    Measure.map (fun t : ℝ => k*t)
      (((volume : Measure ℝ).restrict (Ioo (-c) c)).withDensity
        (fun t => ENNReal.ofReal |k| * g t)) =
      ((volume : Measure ℝ).restrict (Ioo (-(|k| *c)) (|k| *c))).withDensity (fun t => g (t/k)) := by
  rw [←restrict_withDensity measurableSet_Ioo,
    ←book_clock_preimage_scaled_window k c hk,
    ←Measure.restrict_map (measurable_const_mul k) measurableSet_Ioo,
    actual_circle_clock_density_old_argument k hk g hg,
    restrict_withDensity measurableSet_Ioo]

/-- The restriction of the literal original DH measure to the
clock of the book's period-one generator, with its density
exactly the native reduced Liouville volume of the same level. -/
theorem actual_book_period_one_DH_measure_on_compact_free_band
    (hc : 0<c)
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π)
    (j : ActualBookCircleMarking G)
    (ψ : Diffeomorph IT IV (Z×J) O ∞)
    (μ : M→ℝ) (hμ : ContMDiff IV IR ∞ μ) (hμModel : ∀ q : Z×J, μ (ψ q:M)=(q.2:ℝ))
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n+1) w)
    (omega β : Form E B 2) (hω : omega.IsSmooth) (hβs : β.IsSmooth)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hModel : (Form.pullback (fun p : Z×J => (ψ p:M)) w.form : Form (F×ℝ) (Z×J) 2)=
      actualNativeCouplingForm (Form.pullback π omega) α)
    (wred : J→SymplecticForm E B) (hred : ∀ t, (wred t).form=omega-(t:ℝ) • β)
    (ηred : ∀ t : J, LiouvilleMeasure (n:=n) (wred t))
    (hBand : (O:Set M)=μ ⁻¹' Ioo (-c) c) :
    let ρ : ℝ→ℝ≥0∞ := fun s => actualBookFootprintReducedMass (n:=n) wred ηred univ (s/j.scale)
    let μbook : M→ℝ := fun p => j.scale*μ p
    let Ibook : Set ℝ := Ioo (-(|j.scale| *c)) (|j.scale| *c)
    Measurable ρ ∧ (duistermaatHeckmanMeasure η μbook).restrict Ibook =
      ((volume : Measure ℝ).restrict Ibook).withDensity ρ := by
  have h := actual_book_compact_free_band_moment_eq_reduced_volume hc φ π hπ j ψ μ hμ hμModel
    w η omega β hω hβs α hα hβ hNorm hModel wred hred ηred
  let k := j.scale
  let g : ℝ→ℝ≥0∞ := actualBookFootprintReducedMass (n:=n) wred ηred univ
  let f : ℝ→ℝ := fun t => k*t
  let a : ℝ≥0∞ := ENNReal.ofReal |k|
  let I : Set ℝ := Ioo (-c) c
  let Jbook : Set ℝ := Ioo (-(|k| *c)) (|k| *c)
  have hk : k≠0 := j.scale_ne_zero
  have ha : Measurable (fun t => a*g t) := h.1
  have ha0 : a≠0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hk)).ne'
  have haTop : a≠(⊤:ℝ≥0∞) := ENNReal.ofReal_ne_top
  have he : (fun t => a⁻¹*(a*g t))=g := by
    funext t
    rw [←mul_assoc,ENNReal.inv_mul_cancel ha0 haTop,one_mul]
  have hg : Measurable g := he ▸ (measurable_const.mul ha : Measurable (fun t => a⁻¹*(a*g t)))
  have hf : Measurable f := measurable_const_mul k
  have hm : Measurable μ := hμ.continuous.measurable
  have hp : (f∘μ) ⁻¹' Jbook=(O:Set M) := by
    rw [preimage_comp,show f ⁻¹' Jbook=I from book_clock_preimage_scaled_window k c hk]
    exact hBand.symm
  change Measurable (fun s => g (s/k)) ∧
    (Measure.map (f∘μ) η.measure).restrict Jbook =
      ((volume : Measure ℝ).restrict Jbook).withDensity (fun s => g (s/k))
  refine ⟨hg.comp (measurable_id.div_const k),?_⟩
  rw [Measure.restrict_map (hf.comp hm) measurableSet_Ioo,hp,←Measure.map_map hf hm,h.2]
  exact actual_circle_clock_density_rescale_on_band k c hk g hg

#print axioms book_clock_preimage_scaled_window
#print axioms actual_circle_clock_density_rescale_on_band
#print axioms actual_book_period_one_DH_measure_on_compact_free_band
end CannasHarness.Smooth.Ch30BookCircle
