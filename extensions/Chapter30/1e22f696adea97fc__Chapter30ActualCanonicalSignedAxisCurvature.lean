import CannasHarness.Chapter30ActualCanonicalPhysicalReducedLayer
import CannasHarness.Chapter30ActualPhysicalAxisCurvatureDescent

/-! Actual canonical axial descent. The already verified axial
formula is used only after building all individual input reductions
and calibrating the original reference field. No axis or target
quotient forms are supplied and the original physical K is explicit. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2050000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

variable {ι G E F H M : Type*} [Fintype ι] [DecidableEq ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "p₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualCanonicalAxisBandProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- Extract the coefficient from the same canonical reference form
and actual transported reduction on the indicated physical axis.
No curvature tensor on the quotient is part of the definition. -/
def bookActualCanonicalAxisCurvature
    (Ω : BookNativeTwoForm E M) (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (a : ℝ) (ha : |a| < r) (j : ι) : BookNativeTwoForm H Q₀ :=
  a⁻¹ • (bookActualCanonicalReferenceTwoTensor P Ω A₀ -
    bookActualCanonicalNativeTransportedTwoTensor (bookActualMarkedAxisClock a ha j) P Ω A₀)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G] [CompleteSpace V] [CompleteSpace H]
  [FiniteDimensional ℝ F] [CompactSpace G] [T2Space M]

/-- The true marked coefficients of the explicit physical coupling
descend uniquely, and the literal transported reduced tensor at
each physical clock is the canonical reference field minus the
weighted descended coefficients. This constructs the required
individual reductions, rather than assuming reduction data at
the reference, axes, or arbitrary target. -/
theorem book_actual_canonical_signed_axis_curvature
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : ι → L₀ → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (a : ℝ) (ha : |a| < r) (ha₀ : a ≠ 0) :
    let Ω₀ := bookActualCanonicalReferenceTwoTensor P Ω A₀
    let γ := bookActualCanonicalAxisCurvature P Ω A₀ a ha
    (∀ j, bookNativeTwoPullback (E:=F) (F:=H) p₀ (γ j) = κ j) ∧
    (∀ t : ↥(bookActualClockOpens Y r),
      bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀ = Ω₀ - ∑ j, t.val j • γ j) ∧
    ∀ η : ι → BookNativeTwoForm H Q₀,
      (∀ j, bookNativeTwoPullback (E:=F) (F:=H) p₀ (η j) = κ j) → η = γ := by
  let Ω₀ := bookActualCanonicalReferenceTwoTensor P Ω A₀
  let γ := bookActualCanonicalAxisCurvature P Ω A₀ a ha
  let z₀ := bookActualPhysicalZeroClock P
  have hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P) := K.smoothPhysical
  let B (t : ↥(bookActualClockOpens Y r)) : BookActualIndividualReducedLayer (F:=F) (F':=F) (H':=H) t P Ω :=
    bookActualCanonicalBandReducedLayer P t m Ω A₀ D hF
  have hTrans (t : ↥(bookActualClockOpens Y r)) :
      bookActualIndividualTransportedTensor t P A₀ (B t) =
        bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀ :=
    book_actual_canonical_band_layer_transport_eq P t m Ω A₀ D hF
  have B₀ : BookActualReferenceReducedTensor (F:=F) Ω Ω₀ :=
    (book_actual_zero_clock_canonical_reference_reduction P m Ω A₀ K D.freeReference
      D.smoothMoment D.smoothInverseFirst D.smoothAction D.invariant
      (fun y => D.nondegenerate y.val (bookActualBandLayerIncl z₀ y).property)
      (fun y => D.hamiltonian y.val (bookActualBandLayerIncl z₀ y).property)).1
  let axes (j : ι) := B (bookActualMarkedAxisClock a ha j)
  have hAxis : bookActualAxialCurvature P A₀ Ω₀ a ha axes = γ := by
    funext j
    change a⁻¹ • (Ω₀ - bookActualIndividualTransportedTensor (bookActualMarkedAxisClock a ha j) P A₀
      (B (bookActualMarkedAxisClock a ha j))) = γ j
    rw [hTrans]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro j
    have h := book_actual_axial_curvature_pullback P A₀ Ω₀ a ha axes K B₀ ha₀ j
    rw [hAxis] at h
    exact h
  · intro t
    have h := book_actual_fixed_reduced_affine_from_axial_curvature P A₀ Ω₀ a ha axes K B₀ ha₀ t (B t)
    rw [hTrans,hAxis] at h
    exact h
  · intro η hη
    have h := book_actual_axial_curvature_unique P A₀ Ω₀ a ha axes K B₀ ha₀ η hη
    rw [hAxis] at h
    exact h

end Cannas.ActualBookNearbyFree
