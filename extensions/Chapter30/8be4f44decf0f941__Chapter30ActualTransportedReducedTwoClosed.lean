import CannasHarness.Chapter30ActualFixedOrbitReductionSectionClosed
import CannasHarness.Chapter30ActualTransportedReducedTwoSmooth

/-! Closedness of the actual native two-form on the unchanged
transported quotient, with literal original sign and unreplaced
chart coefficient. All pointwise geometry is imported exactly. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1750000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

variable {ι G E F H V M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction G M]
  [TopologicalSpace G] [ChartedSpace V G] [CompactSpace G]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  [IsManifold 𝓘(ℝ,H) ∞ (BookPhysicalMomentQuotient μ hInv c)]
  (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IV" => 𝓘(ℝ,V)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualTransportedClosedReducedBandProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- The same actual originally descended native field is closed in
those same quotient chart coordinates. The ambient closedness
hypothesis refers to its own actual chart exterior derivative. -/
theorem book_actual_transported_reduced_two_closed
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M) (hΩs : BookNativeTwoSmoothInCharts Ω)
    (hΩd : BookNativeTwoClosedInCharts Ω)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (hFree₀ : ∀ (g : G) (z : L₀), g • z = z → g = 1)
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1))
    (hAct : ContMDiff ((IV).prod IE) IE ∞ (fun z : G×M => z.1 • z.2))
    (hΩg : ∀ g : G, bookNativeTwoPullback (E:=E) (F:=E) (fun x : M => g • x) Ω = Ω)
    (hΩ : ∀ (y : Lt) (v : E), (∀ w : E, Ω y.val ![v,w] = 0) → v = 0)
    (hHam : ∀ (y : Lt) (a : Y) (v : E),
      Ω y.val ![bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m y.val a,v] =
        ∑ k, a k * (show Y from mfderiv IE IY μ y.val v) k) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    BookNativeTwoClosedInCharts (bookActualTransportedReducedTwoTensor t P Ω A₀) := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  letI : IsManifold IH ∞ Qt := book_actual_transported_fixed_orbit_manifold (H:=H) t P
  let A := book_actual_transported_fixed_orbit_projection t P A₀
  let i : Lt → M := Subtype.val
  let Γ := bookActualTransportedReducedTwoTensor t P Ω A₀
  have hi : ContMDiff IF IE ∞ i := book_actual_transported_level_inclusion_smooth t P hF
  have hΓ := (book_actual_transported_reduced_two_tensor t P m Ω A₀ hFree₀ hμ hF hB hAct hΩg hΩ hHam).1
  exact book_actual_fixed_orbit_two_closed_from_original A i hi Ω hΩs hΩd Γ hΓ

end Cannas.ActualBookNearbyFree
