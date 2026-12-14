import CannasHarness.Chapter30ActualPhysicalAxisReductionTensor

/-! Read every actual curvature coefficient on the original reference
quotient from a genuine small nonzero axial reduction. The old
signed comparison supplies the entire original-level pullback.
We do not assume the resulting curvature descent. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {ι G E F F' H H' M : Type*} [Fintype ι] [DecidableEq ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup H'] [NormedSpace ℝ H']
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "p₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "i₀" => (Subtype.val : L₀ → M)
variable (P : BookActualMomentBandHomeo μ hInv c r)
  (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=BookPhysicalMomentFibre μ hInv c))
  {Ω : BookNativeTwoForm E M}
  (ω₀ : BookNativeTwoForm H (BookPhysicalMomentQuotient μ hInv c))
variable (a : ℝ) (ha : |a| < r)
variable (axes : ∀ j : ι, BookActualIndividualReducedLayer (F:=F) (F':=F') (H':=H')
  (bookActualMarkedAxisClock a ha j) P Ω)

/-- The actual curvature tensor candidate on the same reference
quotient, with the sign from the book. Its only nonreference input
is the genuine reduction on the literal level of this axis. -/
def bookActualAxialCurvature (j : ι) : BookNativeTwoForm H (BookPhysicalMomentQuotient μ hInv c) :=
  a⁻¹ • (ω₀ - bookActualIndividualTransportedTensor
    (bookActualMarkedAxisClock a ha j) P A₀ (axes j))

variable {α : ι → BookPhysicalMomentFibre μ hInv c → F →L[ℝ] ℝ}
  {κ : ι → BookNativeTwoForm F (BookPhysicalMomentFibre μ hInv c)}
variable (K : BookActualSignedCouplingEval P Ω
      (bookNativeTwoPullback (E:=F) (F:=E) (Subtype.val : BookPhysicalMomentFibre μ hInv c → M) Ω)
      α κ)
  (B₀ : BookActualReferenceReducedTensor (F:=F) Ω ω₀)

include K B₀ in
/-- The new tensor really pulls back to the input original
curvature coefficient. No descent assumption is used. -/
theorem book_actual_axial_curvature_pullback (ha₀ : a ≠ 0) (j : ι) :
    bookNativeTwoPullback (E:=F) (F:=H) p₀ (bookActualAxialCurvature P A₀ ω₀ a ha axes j) = κ j := by
  have h := book_actual_individual_transported_signed_pullback (bookActualMarkedAxisClock a ha j)
    P A₀ (axes j) ω₀ K B₀
  rw [book_actual_marked_axis_weighted_sum a ha j κ] at h
  rw [bookActualAxialCurvature,book_native_two_pullback_scaled_difference]
  exact book_axis_extract_signed_coefficient ha₀ _ _ _ h

include K B₀ in
/-- Uniqueness is on the entire literal reference quotient, by the
actual projection's verified local right-split native derivative. -/
theorem book_actual_axial_curvature_unique (ha₀ : a ≠ 0)
    (γ : ι → BookNativeTwoForm H (BookPhysicalMomentQuotient μ hInv c))
    (hγ : ∀ j, bookNativeTwoPullback (E:=F) (F:=H) p₀ (γ j) = κ j) :
    γ = bookActualAxialCurvature P A₀ ω₀ a ha axes := by
  funext j
  apply book_actual_fixed_orbit_two_pullback_injective A₀
  rw [hγ j,book_actual_axial_curvature_pullback P A₀ ω₀ a ha axes K B₀ ha₀ j]

include K B₀ in
/-- For the same reference quotient, ambient coupling and original
connection, the coefficient does not depend on the nonzero sample
size or the supplied individual reduction atlases at its axes. -/
theorem book_actual_axial_curvature_independent (ha₀ : a ≠ 0)
    (b : ℝ) (hb : |b| < r) (hb₀ : b ≠ 0)
    (otherAxes : ∀ j : ι, BookActualIndividualReducedLayer (F:=F) (F':=F') (H':=H')
      (bookActualMarkedAxisClock b hb j) P Ω) :
    bookActualAxialCurvature P A₀ ω₀ b hb otherAxes =
      bookActualAxialCurvature P A₀ ω₀ a ha axes :=
  book_actual_axial_curvature_unique P A₀ ω₀ a ha axes K B₀ ha₀ _
    (book_actual_axial_curvature_pullback P A₀ ω₀ b hb otherAxes K B₀ hb₀)

include K B₀ in
/-- Exact downstairs affine formula on the same reference quotient
for any separately supplied actual regular reduction in the band.
Here all of the downstairs curvature tensors are derived, not given.
No smoothness of any quotient as a family over the band is asserted. -/
theorem book_actual_fixed_reduced_affine_from_axial_curvature (ha₀ : a ≠ 0)
    (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
    (B : BookActualIndividualReducedLayer (F:=F) (F':=F') (H':=H') t P Ω) :
    bookActualIndividualTransportedTensor t P A₀ B =
      ω₀ - ∑ j, t.val j • bookActualAxialCurvature P A₀ ω₀ a ha axes j := by
  apply book_actual_fixed_orbit_two_pullback_injective A₀
  rw [book_actual_individual_transported_signed_pullback t P A₀ B ω₀ K B₀,
    book_native_two_pullback_affine]
  simp only [book_actual_axial_curvature_pullback P A₀ ω₀ a ha axes K B₀ ha₀]

end Cannas.ActualBookNearbyFree
