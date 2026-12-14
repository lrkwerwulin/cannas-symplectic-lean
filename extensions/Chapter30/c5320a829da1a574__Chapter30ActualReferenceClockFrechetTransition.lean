import CannasHarness.Chapter30ActualReferenceOpenClockFrechet
import CannasHarness.Chapter30ActualReferenceTopSignedTransition

/-! Chart covariance of the genuine full clock derivative under
the actual native reference overlap derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

section LinearChange
variable {J H H' : Type*} [Fintype J]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup H'] [NormedSpace ℝ H']
  {n : ℕ}

/-- Natural transformation of the tensor-valued derivative in
every slot of the genuine bounded clock operator. -/
theorem book_actual_signed_top_clock_derivative_linear_change
    (B : Option J → H [⋀^Fin 2]→L[ℝ] ℝ) (L : H' →L[ℝ] H) (x u : J → ℝ) :
    bookActualSignedTopClockDerivative (n:=n) (fun j => (B j).compContinuousLinearMap L) x u =
      (bookActualSignedTopClockDerivative (n:=n) B x u).compContinuousLinearMap L := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [bookActualSignedTopClockDerivative,sum_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    book_actual_mixed_normalized_top_exterior_pullback,ContinuousAlternatingMap.compContinuousLinearMap_apply]

end LinearChange

section Physical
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
  [IsManifold 𝓘(ℝ,H) ∞ (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "W" => (bookActualClockOpens Y r)
local instance bookActualFrechetTransitionProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- The actual reference and axial two-form coefficients all
transition by the same true chart derivative, with no clock
choice or new sign convention. -/
theorem book_actual_canonical_reference_top_clock_derivative_true_transition {n : ℕ}
    (Ω : BookNativeTwoForm E M) (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (a : ℝ) (ha : |a| < r) (b b' : Q₀) (y : H)
    (hy : y ∈ (chartAt H b).target)
    (hy' : (chartAt H b).symm y ∈ (chartAt H b').source) (x u : Y) :
    let T := (chartAt H b' : Q₀ → H) ∘ ((chartAt H b).symm : H → Q₀)
    let L := fderiv ℝ T y
    bookActualCanonicalReferenceTopClockDerivative (n:=n) P Ω A₀ a ha b y x u =
      (bookActualCanonicalReferenceTopClockDerivative (n:=n) P Ω A₀ a ha b' (T y) x u).compContinuousLinearMap L := by
  let T := (chartAt H b' : Q₀ → H) ∘ ((chartAt H b).symm : H → Q₀)
  let L := fderiv ℝ T y
  let B := bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b' (T y)
  have hB : bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y =
      fun j => (B j).compContinuousLinearMap L := by
    funext j
    cases j with
    | none => exact book_actual_native_chart_two_true_transition _ b b' y hy hy'
    | some i => exact book_actual_native_chart_two_true_transition _ b b' y hy hy'
  change bookActualSignedTopClockDerivative (n:=n)
      (bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y) x u =
    (bookActualSignedTopClockDerivative (n:=n) B x u).compContinuousLinearMap L
  rw [hB]
  exact book_actual_signed_top_clock_derivative_linear_change B L x u

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G] [CompleteSpace V] [CompleteSpace H]
  [FiniteDimensional ℝ F] [CompactSpace G] [T2Space M]

/-- The covariance is an equality of the genuine Fréchet derivatives
of the two actual native clock maps on their overlap. -/
theorem book_actual_canonical_reference_top_fderiv_true_transition {n : ℕ}
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : ι → L₀ → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (a : ℝ) (ha : |a| < r) (ha₀ : a ≠ 0) (b b' : Q₀)
    (y : (chartAt H b).target) (hy' : (chartAt H b).symm y.val ∈ (chartAt H b').source)
    (t : ↥W) (u : Y) :
    let T := (chartAt H b' : Q₀ → H) ∘ ((chartAt H b).symm : H → Q₀)
    let L := fderiv ℝ T y.val
    (fderiv ℝ (bookActualCanonicalReferenceTopOpenClockMap (n:=n) P Ω A₀ b y.val) t.val) u =
      ((fderiv ℝ (bookActualCanonicalReferenceTopOpenClockMap (n:=n) P Ω A₀ b' (T y.val))
        t.val) u).compContinuousLinearMap L := by
  let T := (chartAt H b' : Q₀ → H) ∘ ((chartAt H b).symm : H → Q₀)
  let L := fderiv ℝ T y.val
  let y' : (chartAt H b').target := ⟨T y.val,(chartAt H b').map_source hy'⟩
  have h := (book_actual_canonical_reference_top_open_clock_hasFDerivAt (n:=n)
    P m Ω A₀ D K a ha ha₀ b y t).fderiv
  have h' := (book_actual_canonical_reference_top_open_clock_hasFDerivAt (n:=n)
    P m Ω A₀ D K a ha ha₀ b' y' t).fderiv
  change (fderiv ℝ (bookActualCanonicalReferenceTopOpenClockMap (n:=n) P Ω A₀ b y.val) t.val) u =
    ((fderiv ℝ (bookActualCanonicalReferenceTopOpenClockMap (n:=n) P Ω A₀ b' y'.val) t.val)
      u).compContinuousLinearMap L
  rw [h,h']
  exact book_actual_canonical_reference_top_clock_derivative_true_transition (n:=n)
    P Ω A₀ a ha b b' y.val y.property hy' t.val u

end Physical
end Cannas.ActualBookNearbyFree
