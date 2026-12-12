import CannasHarness.Chapter30ActualDHOriginalFreeChamber

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 34000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal Polynomial
namespace CannasHarness.Smooth.Ch30BookCircle.RawFullFreeChamber
open Ch25BasicDescent

variable {n : ℕ} {G : Type} {M : Type*}
  [CommGroup G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G] [CompactSpace G] [PreconnectedSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [T2Space M] [LindelofSpace M]
  [ChartedSpace (RealCoordinates (2*(n+1))) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*(n+1))) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "V" => RealCoordinates (2*(n+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)


variable {U : Set ℝ}

/-- Literal original period-one DH on the whole connected open
region; the true local geometric data have no polynomial witness. -/
theorem raw_original_free_chamber_one_period_one_poly
    (hU : IsOpen U) (hCon : IsPreconnected U)
    (ψ : SmoothAction ℝ G V M) (j : ActualBookCircleMarking G)
    (w : SymplecticForm V M) (hψ : ψ.IsSymplectic w)
    (μ : M→ℝ) (hμ : ContMDiff IV IR ∞ μ) (hProper : IsProperMap μ)
    (hμInv : ∀ g p, μ (ψ.action g p)=μ p)
    (hHam : ∀ (p : M) (v : V), (show V→L[ℝ] ℝ from mfderiv IV IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (levels : ∀ a∈U, Nonempty (ActualBookOriginalFreeReductionAt ψ j w μ a)) :
    let η := actualBookNativeLiouvilleMeasure (m:=n+1) w
    let μbook : M→ℝ := fun p => j.scale*μ p
    ∃ P : ℝ[X], P.natDegree≤n ∧ (∀ t∈U,0≤P.eval t) ∧
      (duistermaatHeckmanMeasure η μbook).restrict U =
        ((volume:Measure ℝ).restrict U).withDensity (fun t => ENNReal.ofReal (P.eval t)) :=
  actual_book_DH_polynomial_on_original_free_chamber hU hCon ψ j w hψ μ hμ hProper hμInv hHam levels

#print axioms raw_original_free_chamber_one_period_one_poly
end CannasHarness.Smooth.Ch30BookCircle.RawFullFreeChamber
