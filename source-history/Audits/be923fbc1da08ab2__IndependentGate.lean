import CannasHarness.Chapter30ActualBookFootprintReducedVolume

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 31000000
noncomputable section
open Set Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30BookCircle
namespace CannasHarness.Smooth.Ch30BookCircle.RawAudit
open Ch30ActualCircleCoupling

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

theorem raw_actual_whole_physical_footprint_unit_scale_reduced_mass
    (hc : 0<c) (b : B)
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π)
    (j : ActualBookCircleMarking G) (hk : j.scale=1)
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
      ∀ A : Set E, A⊆bookActualPrincipalBaseDomain (n:=n) U b→MeasurableSet A→
        ∀ T : Set ℝ, MeasurableSet T→
          Measure.map μ (η.measure.restrict ((fun p : Z×J => (ψ p:M)) ''
            {q | π q.1∈(chartAt E b).symm '' A})) T =
            ∫⁻ t in T∩Ioo (-c) c,
              actualBookFootprintReducedMass (n:=n) wred ηred ((chartAt E b).symm '' A) t ∂volume := by
  obtain ⟨U,hU,h⟩ := actual_book_physical_footprint_pushforward_eq_reduced_mass hc b φ π hπ j ψ μ hμ
    hμModel w η omega β hω hβs α hα hβ hNorm hModel wred hred ηred
  refine ⟨U,hU,?_⟩
  intro A hAS hAm T hTm
  simpa only [hk,abs_one,ENNReal.ofReal_one,one_mul] using h A hAS hAm T hTm

#print axioms raw_actual_whole_physical_footprint_unit_scale_reduced_mass
end CannasHarness.Smooth.Ch30BookCircle.RawAudit
