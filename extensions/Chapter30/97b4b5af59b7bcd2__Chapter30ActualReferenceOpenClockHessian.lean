import CannasHarness.Chapter30ActualSignedTopClockHessianSymmetry
import CannasHarness.Chapter30ActualReferenceOpenClockFrechet

/-! The genuine Hessian of the unchanged original physical
reference top tensor. Only the original open clock is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace Filter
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
local notation "Y" => (BookActualClockCoordinates ι)
local notation "W" => (bookActualClockOpens Y r)
local instance bookActualReferenceHessianProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

variable {n : ℕ}
local notation "TopA" => (H [⋀^BookTopPairSlots n]→L[ℝ] ℝ)
local instance bookActualReferenceHessianFirstOperatorGroup :
    NormedAddCommGroup (Y →L[ℝ] TopA) := ContinuousLinearMap.toNormedAddCommGroup
local instance bookActualReferenceHessianFirstOperatorScalar :
    NormedSpace ℝ (Y →L[ℝ] TopA) := ContinuousLinearMap.toNormedSpace
local instance bookActualReferenceHessianSecondOperatorGroup :
    NormedAddCommGroup (Y →L[ℝ] (Y →L[ℝ] TopA)) := ContinuousLinearMap.toNormedAddCommGroup

/-- The actual canonically compared reference chart Hessian as
a curried continuous bilinear map on the original marked clock. -/
def bookActualCanonicalReferenceTopClockHessian (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (a : ℝ) (ha : |a| < r) (b : Q₀) (y : H) : Y → Y →L[ℝ] (Y →L[ℝ] TopA) :=
  bookActualSignedTopClockHessian (n:=n)
    (bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G] [CompleteSpace V] [CompleteSpace H]
  [FiniteDimensional ℝ F] [CompactSpace G] [T2Space M]

section TrueHessian
variable (m : BookActualClockCoordinates ι ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
  (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=BookPhysicalMomentFibre μ hInv c))
  (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
  {α : ι → BookPhysicalMomentFibre μ hInv c → F →L[ℝ] ℝ}
  {κ : ι → BookNativeTwoForm F (BookPhysicalMomentFibre μ hInv c)}
  (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E)
    (Subtype.val : BookPhysicalMomentFibre μ hInv c → M) Ω) α κ)
  (a : ℝ) (ha : |a| < r) (ha₀ : a ≠ 0)
  (b : BookPhysicalMomentQuotient μ hInv c) (y : (chartAt H b).target)

include m D K ha₀ in
/-- Genuine second Fréchet derivative: differentiate the first
Fréchet derivative of the actual field, not an auxiliary scalar
frame evaluation or a separately given operator. -/
theorem book_actual_canonical_reference_top_open_clock_hasSecondFDerivAt (t : ↥W) :
    HasFDerivAt
      (fun x : Y => fderiv ℝ (bookActualCanonicalReferenceTopOpenClockMap (n:=n) P Ω A₀ b y.val) x)
      (bookActualCanonicalReferenceTopClockHessian (n:=n) P Ω A₀ a ha b y.val t.val) t.val := by
  let B := bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y.val
  apply (book_actual_signed_top_clock_derivative_hasFDerivAt (n:=n) B t.val).congr_of_eventuallyEq
  have ho : IsOpen (W : Set Y) := Metric.isOpen_ball
  have ht : t.val ∈ (W : Set Y) := t.property
  filter_upwards [ho.mem_nhds ht] with x hx
  exact (book_actual_canonical_reference_top_open_clock_hasFDerivAt (n:=n) P m Ω A₀ D K
    a ha ha₀ b y ⟨x,hx⟩).fderiv

include m D K a ha ha₀ in
/-- Norm continuity of the true second derivative operators
over the same original open physical clock. -/
theorem book_actual_canonical_reference_top_open_clock_second_fderiv_continuousOn :
    ContinuousOn (fun x : Y => fderiv ℝ (fun z : Y =>
      fderiv ℝ (bookActualCanonicalReferenceTopOpenClockMap (n:=n) P Ω A₀ b y.val) z) x)
      (W : Set Y) := by
  let B := bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y.val
  apply (book_actual_signed_top_clock_hessian_continuous (n:=n) B).continuousOn.congr
  intro x hx
  exact (book_actual_canonical_reference_top_open_clock_hasSecondFDerivAt (n:=n) P m Ω A₀ D K
    a ha ha₀ b y ⟨x,hx⟩).fderiv

include m D K a ha ha₀ in
/-- Exchange the two actual marked directions in the identical
native iterated Fréchet derivative. The result is equality of
continuous alternating tensors. -/
theorem book_actual_canonical_reference_top_open_clock_second_fderiv_symmetric
    (t : ↥W) (u v : Y) :
    let Φ := bookActualCanonicalReferenceTopOpenClockMap (n:=n) P Ω A₀ b y.val
    (fderiv ℝ (fun z : Y => fderiv ℝ Φ z) t.val) u v =
      (fderiv ℝ (fun z : Y => fderiv ℝ Φ z) t.val) v u := by
  dsimp only
  rw [(book_actual_canonical_reference_top_open_clock_hasSecondFDerivAt (n:=n) P m Ω A₀ D K
    a ha ha₀ b y t).fderiv]
  exact book_actual_signed_top_clock_hessian_symmetric
    (bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y.val) t.val u v

end TrueHessian
end Cannas.ActualBookNearbyFree
