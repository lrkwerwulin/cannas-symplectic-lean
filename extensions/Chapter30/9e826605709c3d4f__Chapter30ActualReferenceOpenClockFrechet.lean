import CannasHarness.Chapter30ActualSignedTopClockFrechet
import CannasHarness.Chapter30ActualReferenceAffineClockTopVariation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! A genuine full Fréchet derivative on the original open physical
time window, and its agreement with the earlier exact line variation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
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
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "W" => (bookActualClockOpens Y r)
local instance bookActualReferenceTopClockProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

variable {n : ℕ}
local notation "TopA" => (H [⋀^BookTopPairSlots n]→L[ℝ] ℝ)

/-- Actual field as a function of all native clock coordinates
on the true open band. The arbitrary value outside is not used
by the derivative on the band. -/
def bookActualCanonicalReferenceTopOpenClockMap (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀)) (b : Q₀) (y : H) (x : Y) : TopA := by
  classical
  exact if hx : x ∈ (W : Set Y) then
    bookActualCanonicalTransportedTopInChart P n ⟨x,hx⟩ Ω A₀ b y else 0

omit [DecidableEq ι] in
theorem book_actual_canonical_reference_top_open_clock_apply (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀)) (b : Q₀) (y : H) (t : ↥W) :
    bookActualCanonicalReferenceTopOpenClockMap (n:=n) P Ω A₀ b y t.val =
      bookActualCanonicalTransportedTopInChart P n t Ω A₀ b y := by
  have ht : t.val ∈ (W : Set Y) := t.property
  unfold bookActualCanonicalReferenceTopOpenClockMap
  rw [dif_pos ht]

/-- The exact signed derivative candidate for the original Q₀
in one true chart. It is valued in continuous linear maps on the
full native marked clock space. -/
def bookActualCanonicalReferenceTopClockDerivative (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (a : ℝ) (ha : |a| < r) (b : Q₀) (y : H) : Y → (Y →L[ℝ] TopA) :=
  bookActualSignedTopClockDerivative (n:=n)
    (bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G] [CompleteSpace V] [CompleteSpace H]
  [FiniteDimensional ℝ F] [CompactSpace G] [T2Space M]

section TrueDerivative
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
/-- Joint Fréchet derivative of the *actual* compared tensor, using
only values inside its literal open physical window. -/
theorem book_actual_canonical_reference_top_open_clock_hasFDerivAt (t : ↥W) :
    HasFDerivAt (bookActualCanonicalReferenceTopOpenClockMap (n:=n) P Ω A₀ b y.val)
      (bookActualCanonicalReferenceTopClockDerivative (n:=n) P Ω A₀ a ha b y.val t.val)
      t.val := by
  let B := bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y.val
  apply (book_actual_signed_top_clock_hasFDerivAt (n:=n) B t.val).congr_of_eventuallyEq
  have ho : IsOpen (W : Set Y) := Metric.isOpen_ball
  have ht : t.val ∈ (W : Set Y) := t.property
  filter_upwards [ho.mem_nhds ht] with x hx
  let q : ↥W := ⟨x,hx⟩
  change bookActualCanonicalReferenceTopOpenClockMap (n:=n) P Ω A₀ b y.val q.val =
    bookActualSignedTopClockTensor B q.val
  rw [book_actual_canonical_reference_top_open_clock_apply]
  exact ((book_actual_canonical_reference_chart_top_polynomial (n:=n) P m Ω A₀ D K
    a ha ha₀ b y (fun _ => 0)).2 q).1

include m D K a ha ha₀ in
/-- Norm-continuity of the actual derivative operators over the full
original clock window, not only of their scalar or line readings. -/
theorem book_actual_canonical_reference_top_open_clock_fderiv_continuousOn :
    ContinuousOn (fun x : Y =>
      fderiv ℝ (bookActualCanonicalReferenceTopOpenClockMap (n:=n) P Ω A₀ b y.val) x)
      (W : Set Y) := by
  let B := bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y.val
  apply (book_actual_signed_top_clock_derivative_continuous (n:=n) B).continuousOn.congr
  intro x hx
  exact (book_actual_canonical_reference_top_open_clock_hasFDerivAt (n:=n) P m Ω A₀ D K
    a ha ha₀ b y ⟨x,hx⟩).fderiv

include m D K ha₀ in
/-- Evaluating the genuine continuous linear derivative in a marked
direction gives the prior normalized one-slot signed variation.
Here the true full derivative is proved first, not inferred from
the existence of all directional derivatives. -/
theorem book_actual_canonical_reference_top_clock_derivative_apply (t : ↥W) (u : Y) :
    bookActualCanonicalReferenceTopClockDerivative (n:=n) P Ω A₀ a ha b y.val t.val u =
      bookActualTopLineVariation (n:=n)
        (bookActualNativeTwoInChart (bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀) b y.val)
        (bookActualCanonicalReferenceSignedClockTangent P Ω A₀ a ha b y.val u) := by
  let l : ℝ → Y := fun s => t.val + s • u
  let Φ := bookActualCanonicalReferenceTopOpenClockMap (n:=n) P Ω A₀ b y.val
  have hL : HasDerivAt l u 0 := by
    have h : HasDerivAt (fun s : ℝ => s • u) u 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const u
    exact (hasDerivAt_const_add_iff t.val).2 h
  have h0 : t.val = l 0 := by simp [l]
  have hF := HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
    (book_actual_canonical_reference_top_open_clock_hasFDerivAt (n:=n) P m Ω A₀ D K
      a ha ha₀ b y t) hL h0
  have hE : (fun s : ℝ =>
      bookActualCanonicalTransportedTopInChart P n (bookActualInsideAffineClock t u s) Ω A₀ b y.val)
      =ᶠ[𝓝 (0:ℝ)] Φ ∘ l := by
    filter_upwards [book_actual_inside_affine_clock_eventually t u] with s hs
    change (bookActualInsideAffineClock t u s).val = l s at hs
    change bookActualCanonicalTransportedTopInChart P n (bookActualInsideAffineClock t u s) Ω A₀ b y.val =
      Φ (l s)
    rw [← hs]
    exact (book_actual_canonical_reference_top_open_clock_apply (n:=n) P Ω A₀ b y.val
      (bookActualInsideAffineClock t u s)).symm
  exact (hF.congr_of_eventuallyEq hE).unique
    (book_actual_canonical_reference_top_affine_clock_hasDerivAt (n:=n) P m Ω A₀ D K
      a ha ha₀ t u b y)

end TrueDerivative
end Cannas.ActualBookNearbyFree
