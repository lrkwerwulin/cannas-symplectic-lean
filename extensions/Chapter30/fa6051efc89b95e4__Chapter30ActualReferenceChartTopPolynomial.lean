import CannasHarness.Chapter30ActualReferenceTopTensorExpansion

/-! The actual same quotient chart and actual compared tensor are
used for each clock. Individual reduced fields and the descent of
the signed coefficients are supplied by the already accepted theorem. -/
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
local instance bookActualCanonicalTopBandProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))


local notation "A₂" => (H [⋀^Fin 2]→L[ℝ] ℝ)

/-- The actual reference and actual descended coefficient fields
read in one unchanged original chart. -/
def bookActualCanonicalReferenceChartCoefficients
    (Ω : BookNativeTwoForm E M) (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (a : ℝ) (ha : |a| < r) (b : Q₀) (y : H) : Option ι → A₂
  | none => bookActualNativeTwoInChart (bookActualCanonicalReferenceTwoTensor P Ω A₀) b y
  | some j => bookActualNativeTwoInChart (bookActualCanonicalAxisCurvature P Ω A₀ a ha j) b y

/-- The alternating tensor of the canonically compared actual
physical reduced field, in the actual native reference chart. -/
def bookActualCanonicalTransportedTopInChart
    (n : ℕ) (t : ↥(bookActualClockOpens Y r))
    (Ω : BookNativeTwoForm E M) (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (b : Q₀) (y : H) : H [⋀^BookTopPairSlots n]→L[ℝ] ℝ :=
  bookActualMixedNormalizedTopExterior
    (fun _ : Fin n => bookActualNativeTwoInChart (bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀) b y)

/-- The signed evaluation of the mixed actual exterior coefficients
in one fixed ordered chart frame. -/
def bookActualCanonicalReferenceTopChartPolynomial {n : ℕ}
    (Ω : BookNativeTwoForm E M) (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (a : ℝ) (ha : |a| < r) (b : Q₀) (y : H) (v : BookTopPairSlots n → H) : MvPolynomial ι ℝ :=
  bookActualSignedTopFramePolynomial (bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y) v

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G] [CompleteSpace V] [CompleteSpace H]
  [FiniteDimensional ℝ F] [CompactSpace G] [T2Space M]

/-- Read the already accepted actual affine field equation on the
literal reference chart, with the exact signed pointwise derivative
of its inverse. No unrelated coordinate family replaces the field. -/
theorem book_actual_canonical_reference_chart_affine_coefficients
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : ι → L₀ → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (a : ℝ) (ha : |a| < r) (ha₀ : a ≠ 0)
    (t : ↥(bookActualClockOpens Y r)) (b : Q₀) (y : H) :
    bookActualNativeTwoInChart (bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀) b y =
      ∑ j, bookTopClockWeight t.val j • bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y j := by
  let B := bookActualCanonicalReferenceTwoTensor P Ω A₀
  let γ := bookActualCanonicalAxisCurvature P Ω A₀ a ha
  let f : H → Q₀ := (chartAt H b).symm
  have hT := (book_actual_canonical_signed_axis_curvature P m Ω A₀ D K a ha ha₀).2.1 t
  have hPB :
      bookActualNativeTwoInChart (B - ∑ j, t.val j • γ j) b y =
        bookActualNativeTwoInChart B b y - ∑ j, t.val j • bookActualNativeTwoInChart (γ j) b y := by
    have h := book_native_two_pullback_affine (E:=H) (F:=H) f B γ t.val
    have hY := congrArg (fun A : BookNativeTwoForm H H => A y) h
    simpa only [bookActualNativeTwoInChart,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply] using hY
  rw [hT]
  refine hPB.trans ?_
  rw [Fintype.sum_option]
  simp [bookActualCanonicalReferenceChartCoefficients,bookTopClockWeight,B,γ,sub_eq_add_neg]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact (neg_smul (t.val j) (bookActualNativeTwoInChart (γ j) b y)).symm

/-- Both the true mixed alternating-field expansion and the
ordinary signed scalar polynomial in the same actual chart frame.
The top degree is read when the tuple is a full reference basis. -/
theorem book_actual_canonical_reference_chart_top_polynomial {n : ℕ}
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : ι → L₀ → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (a : ℝ) (ha : |a| < r) (ha₀ : a ≠ 0)
    (b : Q₀) (y : (chartAt H b).target) (v : BookTopPairSlots n → H) :
    let B := bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y.val
    let p := bookActualCanonicalReferenceTopChartPolynomial P Ω A₀ a ha b y.val v
    p.totalDegree ≤ n ∧ ∀ t : ↥(bookActualClockOpens Y r),
      bookActualCanonicalTransportedTopInChart P n t Ω A₀ b y.val =
        ∑ f : Fin n → Option ι, (∏ i, bookTopClockWeight t.val (f i)) •
          bookActualMixedNormalizedTopExterior (fun i => B (f i)) ∧
      MvPolynomial.eval t.val p = bookActualCanonicalTransportedTopInChart P n t Ω A₀ b y.val v := by
  let B := bookActualCanonicalReferenceChartCoefficients P Ω A₀ a ha b y.val
  refine ⟨book_actual_signed_top_frame_polynomial_degree B v,?_⟩
  intro t
  have h := book_actual_canonical_reference_chart_affine_coefficients P m Ω A₀ D K a ha ha₀ t b y.val
  change bookActualMixedNormalizedTopExterior (fun _ : Fin n =>
      bookActualNativeTwoInChart (bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀) b y.val) = _ ∧ _
  constructor
  · rw [h]
    exact book_actual_mixed_normalized_top_sum_expansion B (bookTopClockWeight t.val)
  · change MvPolynomial.eval t.val (bookActualSignedTopFramePolynomial B v) =
      bookActualMixedNormalizedTopExterior (fun _ : Fin n =>
        bookActualNativeTwoInChart (bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀) b y.val) v
    rw [h]
    exact book_actual_signed_top_frame_polynomial_eval B v t.val

end Cannas.ActualBookNearbyFree
