import CannasHarness.Chapter30ActualCanonicalZeroClockReduction
import CannasHarness.Chapter30ActualNativeClosedTwoDiffeomorphTransport

/-! The true reference symplectic field on the original quotient
atlas. The literal zero physical map need not be the identity, and
the full marked signed coupling remains an explicit hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

section CanonicalReference
variable {ι G E F H M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  [IsManifold 𝓘(ℝ,H) ∞ (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "p₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "z₀" => (bookActualPhysicalZeroClock P)
local notation "Lz" => (BookPhysicalMomentFibre μ hInv (c+Subtype.val (bookActualPhysicalZeroClock P)))
local notation "Qz" => (BookPhysicalMomentQuotient μ hInv (c+Subtype.val (bookActualPhysicalZeroClock P)))
local notation "IH" => 𝓘(ℝ,H)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualCanonicalZeroSymplecticBandProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G] [CompleteSpace V] [CompleteSpace H]
  [FiniteDimensional ℝ F] [CompactSpace G] [T2Space M]
local notation "IV" => 𝓘(ℝ,V)

/-- The canonical reference reduction is the smooth, closed,
pointwise nondegenerate field on this existing reference quotient.
This is the same field whose pullback is the literal original
ambient restriction, not a new identity comparison of charts. -/
theorem book_actual_zero_clock_canonical_reference_symplectic
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (hΩs : BookNativeTwoSmoothInCharts Ω) (hΩd : BookNativeTwoClosedInCharts Ω)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    {α : ι → L₀ → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (hFree₀ : ∀ (g : G) (z : L₀), g • z = z → g = 1)
    (hμ : ContMDiff IE IY ∞ μ)
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c r,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun b : U => (P.physical.symm b).1))
    (hAct : ContMDiff ((IV).prod IE) IE ∞ (fun z : G×M => z.1 • z.2))
    (hΩg : ∀ g : G, bookNativeTwoPullback (E:=E) (F:=E) (fun x : M => g • x) Ω = Ω)
    (hΩ : ∀ (y : Lz) (v : E), (∀ w : E, Ω y.val ![v,w] = 0) → v = 0)
    (hHam : ∀ (y : Lz) (a : Y) (v : E),
      Ω y.val ![bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m y.val a,v] =
        ∑ k, a k * (show Y from mfderiv IE IY μ y.val v) k) :
    let Ω₀ := bookActualCanonicalReferenceTwoTensor P Ω A₀
    BookActualReferenceReducedTensor (F:=F) Ω Ω₀ ∧
      BookNativeTwoSmoothInCharts Ω₀ ∧ BookNativeTwoClosedInCharts Ω₀ ∧
      (∀ (x : Q₀) (v : H), (∀ w : H, Ω₀ x ![v,w] = 0) → v = 0) ∧
      ∀ Γ : BookNativeTwoForm H Q₀, BookActualReferenceReducedTensor (F:=F) Ω Γ → Γ = Ω₀ := by
  letI := bookActualTransportedLevelAtlas (F:=F) z₀ P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) z₀ P
  letI : IsManifold IH ∞ Qz := book_actual_transported_fixed_orbit_manifold (H:=H) z₀ P
  let d := bookActualTransportedFixedOrbitDiffeomorph (H:=H) z₀ P
  let Γ := bookActualTransportedReducedTwoTensor z₀ P Ω A₀
  have hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P) := K.smoothPhysical
  have hS : BookNativeTwoSmoothInCharts Γ :=
    book_actual_transported_reduced_two_smooth z₀ P m Ω hΩs A₀ hFree₀ hμ hF hB hAct hΩg hΩ hHam
  have hD : BookNativeTwoClosedInCharts Γ :=
    book_actual_transported_reduced_two_closed z₀ P m Ω hΩs hΩd A₀ hFree₀ hμ hF hB hAct hΩg hΩ hHam
  have hN := (book_actual_transported_reduced_two_tensor z₀ P m Ω A₀ hFree₀ hμ hF hB hAct hΩg hΩ hHam).2.1
  obtain ⟨h₁,h₂⟩ := book_actual_native_two_pullback_smooth_closed (d : Q₀ → Qz) d.contMDiff Γ hS hD
  obtain ⟨hR,hUn⟩ :=
    book_actual_zero_clock_canonical_reference_reduction P m Ω A₀ K hFree₀ hμ hB hAct hΩg hΩ hHam
  exact ⟨hR,h₁,h₂,book_actual_native_two_diffeomorph_pullback_nondegenerate d Γ hN,hUn⟩

end CanonicalReference
end Cannas.ActualBookNearbyFree
