import CannasHarness.Chapter30ActualVectorDHConnectedRegions

/-! Every genuine connected open set of regular values of
the actual original proper Hamiltonian torus moment has
one actual polynomial density. This statement does not
assume freeness, effective torus, a quotient or a given
local polynomial. Singular values are not in the region. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Metric
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I M : Type} [Fintype I] [DecidableEq I] {n : ℕ}
local notation "Y" => I→ℝ
local notation "EA" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,EA)
local notation "BD" => CircleProductModel I
local notation "G" => I→Circle
local notation "TD" => BD→L[ℝ]ℝ
variable [TopologicalSpace M] [T2Space M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]

theorem actual_original_proper_book_torus_DH_connected_open_regular_polynomial :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction BD G EA M) (w : SymplecticForm EA M) (μ : M→TD),
      IsMomentMap ψ w μ → ψ.IsSymplectic w → IsProperMap μ →
    ∀ η : LiouvilleMeasure (n:=n) w,
      let f : M→Y := actualBookTorusDualCoordinates ∘ μ
      ∀ U : Set Y, IsOpen U → IsPreconnected U →
        U⊆actualNativeRegularMomentValueSet (E:=EA) f →
        ∃ P : MvPolynomial I ℝ,P.totalDegree≤n-Fintype.card I ∧
          BookNativeVectorDHOnWindow (Measure.map f η.measure) U P := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ hS hProper η
  dsimp only
  intro U hU hConn hSub
  let f : M→Y := actualBookTorusDualCoordinates ∘ μ
  let ν := Measure.map f η.measure
  refine actual_book_native_vector_DH_one_polynomial_on_connected_open_region
    ν U hU hConn (n-Fintype.card I) ?_
  intro x hx
  obtain ⟨r,hr,P,hP,hd⟩ := actual_original_proper_book_torus_DH_local_polynomial ψ w μ hμ hS hProper η x (hSub hx)
  let V := ball x r∩U
  have hV : IsOpen V := isOpen_ball.inter hU
  exact ⟨V,hV,⟨mem_ball_self hr,hx⟩,inter_subset_right,P,hP,
    book_native_vector_DH_on_window_restrict ν (ball x r) V P hV.measurableSet inter_subset_left hd⟩

#print axioms actual_original_proper_book_torus_DH_connected_open_regular_polynomial
end CannasHarness.Smooth.Ch30BookCircle
