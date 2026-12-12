import CannasHarness.Chapter30ActualOriginalFreeZeroDHDensity

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 41000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal Polynomial
namespace CannasHarness.Smooth.Ch30BookCircle.RawOriginal
open Ch30ActualCircleCoupling Ch25BasicDescent

variable {n : ℕ} {G : Type} {F Z B M : Type*}
  [CommGroup G] [TopologicalSpace G] [T2Space G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G] [CompactSpace G] [PreconnectedSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace M] [T2Space M] [LindelofSpace M]
  [ChartedSpace (RealCoordinates (2*(n+1))) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*(n+1))) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "V" => RealCoordinates (2*(n+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,F)


/-- The original theorem is invoked without supplying a
moment tube, curvature, family or either volume measure. -/
theorem raw_original_free_zero_native_unit_clock
    (ψ : SmoothAction ℝ G V M) (φ : SmoothAction ℝ G F Z) (j : ActualBookCircleMarking G)
    (w : SymplecticForm V M) (hψ : ψ.IsSymplectic w)
    (μ : M→ℝ) (hμ : ContMDiff IV IR ∞ μ) (hProper : IsProperMap μ)
    (hμInv : ∀ g p, μ (ψ.action g p)=μ p)
    (i : ClosedSubmanifold F Z V M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ g z, i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hHam : ∀ (p : M) (v : V), (show V→L[ℝ] ℝ from mfderiv IV IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (π : Z→B) (hπ : IsPrincipalBundle (F:=E) φ π) (w₀ : SymplecticForm E B)
    (hR₀ : IsReducedSymplecticForm (EZ:=F) (EQ:=E) i.inclusion π w w₀)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hαInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v)
    (hUnit : j.scale=1) :
    ∃ d : ℝ, 0<d ∧ ∃ P : ℝ[X], P.natDegree≤n ∧ (∀ s∈Ioo (-d) d,0≤P.eval s) ∧
      (duistermaatHeckmanMeasure (actualBookNativeLiouvilleMeasure (m:=n+1) w) μ).restrict (Ioo (-d) d) =
        ((volume : Measure ℝ).restrict (Ioo (-d) d)).withDensity (fun s => ENNReal.ofReal (P.eval s)) := by
  have h := actual_book_period_one_DH_local_polynomial_from_free_original_zero
    ψ φ j w hψ μ hμ hProper hμInv i hLevel hI hHam π hπ w₀ hR₀ α hα hNorm hαInv
  simpa only [hUnit,one_mul] using h

#print axioms raw_original_free_zero_native_unit_clock
end CannasHarness.Smooth.Ch30BookCircle.RawOriginal
