import CannasHarness.Chapter30ActualNormalizedTopTensorVariation
import CannasHarness.Chapter30ActualReferenceChartTopPolynomial

/-! The original physical open moment clock and the same actual
native reduced form on the reference quotient vary together. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1750000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace Filter
open scoped ContDiff Manifold BigOperators

section Clock
variable {ι : Type*} [Fintype ι] {r : ℝ}
local notation "Y" => (BookActualClockCoordinates ι)
local notation "W" => (bookActualClockOpens Y r)

/-- An actual native clock along the line germ. The value outside
the window is immaterial; near zero the line stays inside the true
original clock domain, as proved below. -/
def bookActualInsideAffineClock (t : ↥W) (u : Y) (s : ℝ) : ↥W := by
  classical
  exact if h : t.val + s • u ∈ (W : Set Y) then ⟨t.val + s • u,h⟩ else t

theorem book_actual_inside_affine_clock_eventually (t : ↥W) (u : Y) :
    (fun s : ℝ => (bookActualInsideAffineClock t u s).val) =ᶠ[𝓝 (0:ℝ)]
      fun s : ℝ => t.val + s • u := by
  have hc : ContinuousAt (fun s : ℝ => t.val + s • u) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have ht : t.val + (0:ℝ) • u ∈ (W : Set Y) := by
    rw [zero_smul,add_zero]
    exact t.property
  have ho : IsOpen (W : Set Y) := Metric.isOpen_ball
  have hm := hc (ho.mem_nhds ht)
  filter_upwards [hm] with s hs
  change t.val + s • u ∈ (W : Set Y) at hs
  unfold bookActualInsideAffineClock
  rw [dif_pos hs]
end Clock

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
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "W" => (bookActualClockOpens Y r)
local notation "A₂" => (H [⋀^Fin 2]→L[ℝ] ℝ)
local instance bookActualAxisVariationProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

/-- Exact signed directional curvature in the unchanged reference
chart, with the minus inherited from the original coupling. -/
def bookActualCanonicalReferenceSignedClockTangent
    (Ω : BookNativeTwoForm E M) (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (a : ℝ) (ha : |a| < r) (b : Q₀) (y : H) (u : Y) : A₂ :=
  ∑ j, (-u j) • bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y (some j)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G] [CompleteSpace V] [CompleteSpace H]
  [FiniteDimensional ℝ F] [CompactSpace G] [T2Space M]

/-- Compare the same true reduced chart two-forms at two actual
affinely related clocks, not clocks belonging to different bands. -/
theorem book_actual_canonical_reference_chart_affine_line
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : ι → L₀ → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (a : ℝ) (ha : |a| < r) (ha₀ : a ≠ 0)
    (t t' : ↥W) (u : Y) (s : ℝ) (ht' : t'.val = t.val + s • u) (b : Q₀) (y : H) :
    bookActualNativeTwoInChart (bookActualCanonicalNativeTransportedTwoTensor t' P Ω A₀) b y =
      bookActualNativeTwoInChart (bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀) b y +
        s • bookActualCanonicalReferenceSignedClockTangent P Ω A₀ a ha b y u := by
  let B := bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y
  have h (q : ↥W) :
      bookActualNativeTwoInChart (bookActualCanonicalNativeTransportedTwoTensor q P Ω A₀) b y =
        B none + ∑ j, (-(q.val j)) • B (some j) := by
    rw [book_actual_canonical_reference_chart_affine_coefficients P m Ω A₀ D K a ha ha₀ q b y,
      Fintype.sum_option]
    simp only [bookTopClockWeight,one_smul,B]
  rw [h t',h t,ht']
  have hterm (j : ι) : (-((t.val+s•u) j)) • B (some j) =
      (-(t.val j)) • B (some j) + s • ((-u j) • B (some j)) := by
    have hscalar : -((t.val+s•u) j) = -(t.val j) + s * (-(u j)) := by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hscalar,add_smul,smul_smul]
  simp only [hterm,Finset.sum_add_distrib,← Finset.smul_sum,
    bookActualCanonicalReferenceSignedClockTangent,B,add_assoc]

/-- Genuine derivative in the normed space of the same continuous
alternating tensors, along every true original affine clock direction
and at every starting clock of the open physical window. -/
theorem book_actual_canonical_reference_top_affine_clock_hasDerivAt {n : ℕ}
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : ι → L₀ → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (a : ℝ) (ha : |a| < r) (ha₀ : a ≠ 0) (t : ↥W) (u : Y)
    (b : Q₀) (y : (chartAt H b).target) :
    HasDerivAt (fun s : ℝ =>
      bookActualCanonicalTransportedTopInChart P n (bookActualInsideAffineClock t u s) Ω A₀ b y.val)
      (bookActualTopLineVariation (n:=n)
        (bookActualNativeTwoInChart (bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀) b y.val)
        (bookActualCanonicalReferenceSignedClockTangent P Ω A₀ a ha b y.val u)) 0 := by
  let A := bookActualNativeTwoInChart (bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀) b y.val
  let B := bookActualCanonicalReferenceSignedClockTangent P Ω A₀ a ha b y.val u
  apply (book_actual_normalized_top_line_hasDerivAt (n:=n) A B).congr_of_eventuallyEq
  filter_upwards [book_actual_inside_affine_clock_eventually t u] with s hs
  unfold bookActualCanonicalTransportedTopInChart
  congr 1
  funext _
  exact book_actual_canonical_reference_chart_affine_line P m Ω A₀ D K a ha ha₀
    t (bookActualInsideAffineClock t u s) u s hs b y.val

end Physical
end Cannas.ActualBookNearbyFree
