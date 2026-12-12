import CannasHarness.Chapter30ActualBookPhysicalFootprintMarginal

/-! The exact local physical moment marginal is the original
reduced bundled Liouville mass of the corresponding base footprint,
not merely an unspecified measurable coordinate density. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

section Base
variable {n : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B] [MeasurableSpace B]
local notation "E" => RealCoordinates (2*n)

/-- A true base coordinate integral is the original bundled
reduced measure of the exact native base footprint, with the
explicit measured angular scale separated. -/
theorem actual_book_reduced_weight_integral_eq_footprint_mass
    (omega β : Form E B 2) (b : B) (A : Set E)
    (hA : MeasurableSet A) (hAs : A⊆(chartAt E b).target) (k t : ℝ)
    (w : SymplecticForm E B) (η : LiouvilleMeasure (n:=n) w) (hw : w.form=omega-t • β) :
    (∫⁻ x in A, bookReducedAffineClockWeight (n:=n) omega β b k (x,t) ∂volume) =
      ENNReal.ofReal |k| * η.measure ((chartAt E b).symm '' A) := by
  calc
    _ = ∫⁻ x in A, ENNReal.ofReal |k| * ENNReal.ofReal (liouvilleDensity (n:=n) w b x) ∂volume := by
      apply setLIntegral_congr_fun hA
      intro x hx
      change bookReducedAffineClockWeight (n:=n) omega β b k (x,t)=
        ENNReal.ofReal |k| * ENNReal.ofReal (liouvilleDensity (n:=n) w b x)
      rw [book_reduced_affine_clock_weight_apply (n:=n) omega β b k (x,t) (hAs hx),
        book_reduced_affine_chart_coefficient_eq_liouville (n:=n) omega β b (x,t) w hw,
        ENNReal.ofReal_mul (abs_nonneg _)]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,η.local_density b A hA hAs]

end Base

variable {n : ℕ} {G F Z B M : Type*}
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G] [IsManifold 𝓘(ℝ,ℝ) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B] [MeasurableSpace B]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*(n+1))) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*(n+1))) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "V" => RealCoordinates (2*(n+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,F×ℝ)
variable {c : ℝ} {O : Opens M}
local notation "J" => nativeMomentInterval c

/-- Extend the actual reduced mass by zero outside the retained
moment interval, solely to make the Borel clock integral a
function on the original real moment line. -/
def actualBookFootprintReducedMass (wred : J→SymplecticForm E B)
    (ηred : ∀ t : J, LiouvilleMeasure (n:=n) (wred t)) (S : Set B) (t : ℝ) : ℝ≥0∞ := by
  classical
  exact if ht : t∈Ioo (-c) c then (ηred ⟨t,ht⟩).measure S else 0

/-- The actual local footprint DH measure equals the actual
reduced footprint volumes integrated against the moment clock.
The marked generator's true absolute scale is explicit; the
familiar coefficient one is obtained in the book clock. -/
theorem actual_book_physical_footprint_pushforward_eq_reduced_mass
    (hc : 0<c) (b : B)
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
    (ηred : ∀ t : J, LiouvilleMeasure (n:=n) (wred t)) :
    ∃ U : Opens B, b∈U ∧
      ∀ A : Set E, A⊆bookActualPrincipalBaseDomain (n:=n) U b → MeasurableSet A →
        ∀ T : Set ℝ, MeasurableSet T →
        Measure.map μ (η.measure.restrict ((fun p : Z×J => (ψ p:M)) ''
          {q | π q.1∈(chartAt E b).symm '' A})) T =
          ∫⁻ t in T∩Ioo (-c) c, ENNReal.ofReal |j.scale| *
            actualBookFootprintReducedMass (n:=n) wred ηred ((chartAt E b).symm '' A) t ∂volume := by
  obtain ⟨U,hb,h⟩ := actual_book_ambient_physical_footprint_marginal hc b φ π hπ j ψ
    μ hμ hμModel w η omega β hω hβs α hα hβ hNorm hModel wred hred
  refine ⟨U,hb,?_⟩
  intro A hAS hAm T hTm
  rw [h A hAS hAm T hTm]
  apply setLIntegral_congr_fun (hTm.inter measurableSet_Ioo)
  intro t ht
  have hAS' : A⊆(chartAt E b).target := fun x hx => (hAS hx).1
  let s : J := ⟨t,ht.2⟩
  change (∫⁻ x in A, bookReducedAffineClockWeight (n:=n) omega β b j.scale (x,t) ∂volume)=
    ENNReal.ofReal |j.scale| * actualBookFootprintReducedMass (n:=n) wred ηred ((chartAt E b).symm '' A) t
  rw [actual_book_reduced_weight_integral_eq_footprint_mass (n:=n) omega β b A hAm hAS'
    j.scale t (wred s) (ηred s) (hred s)]
  have he : actualBookFootprintReducedMass (n:=n) wred ηred ((chartAt E b).symm '' A) t =
      (ηred s).measure ((chartAt E b).symm '' A) := by
    simp [actualBookFootprintReducedMass,ht.2,s]
  rw [he]

#print axioms actual_book_reduced_weight_integral_eq_footprint_mass
#print axioms actual_book_physical_footprint_pushforward_eq_reduced_mass
end CannasHarness.Smooth.Ch30BookCircle
