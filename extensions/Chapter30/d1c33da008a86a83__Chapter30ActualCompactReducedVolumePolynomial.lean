import CannasHarness.Chapter30ActualCompactChartReducedMassPolynomial
import CannasHarness.Chapter30ActualBookNativeBorelCellCoordinates
import CannasHarness.Chapter30ActualFiniteDensityCover

/-! A single polynomial for the total genuine compact reduced
Liouville volume. The finite Borel cells are constructed from
precompact domains of the original smooth quotient atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 33000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Manifold Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold BigOperators Polynomial ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable {n : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B]
  [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
local notation "E" => RealCoordinates (2*n)
variable {c : ℝ}
local notation "I" => Ioo (-c) c

omit [IsManifold 𝓘(ℝ,E) ∞ B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] in
private theorem actual_native_chart_precompact_owner (b : B) :
    ∃ U : Opens B, b∈U ∧ (U:Set B)⊆(chartAt E b).source ∧
      ∃ K : Set E, IsCompact K ∧ K⊆(chartAt E b).target ∧ (chartAt E b) '' (U:Set B)⊆K := by
  let C := chartAt E b
  have hb : b∈C.source := mem_chart_source E b
  obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp C.open_target (C b) (C.map_source hb)
  let U : Opens B := ⟨C.source ∩ C ⁻¹' ball (C b) (r/2), C.isOpen_inter_preimage isOpen_ball⟩
  refine ⟨U,⟨hb,mem_ball_self (by positivity)⟩, inter_subset_left,closedBall (C b) (r/2),
    isCompact_closedBall ..,?_,?_⟩
  · exact (closedBall_subset_ball (by linarith : r/2<r)).trans hR
  · rintro _ ⟨u,hu,rfl⟩
    exact ball_subset_closedBall hu.2

/-- The mass of the entire native compact reduced manifold is
the nonnegative value of one degree-≤n real polynomial on the
whole affine window, with no supplied integrability/polynomial. -/
theorem actual_book_compact_reduced_total_mass_polynomial (hc : 0<c)
    (omega β : Form E B 2) (hω : omega.IsSmooth) (hβ : β.IsSmooth)
    (wred : I→SymplecticForm E B) (hred : ∀ t, (wred t).form=omega-(t:ℝ)•β)
    (ηred : ∀ t, LiouvilleMeasure (n:=n) (wred t)) :
    ∃ P : ℝ[X], P.natDegree≤n ∧ ∀ t : I, 0≤P.eval t.1 ∧
      (ηred t).measure univ=ENNReal.ofReal (P.eval t.1) := by
  choose U hU hUs K hKC hKT hUK using (fun b : B => actual_native_chart_precompact_owner (n:=n) b)
  obtain ⟨k,b,S,hS,hSM,hSD,hSC⟩ := actual_compact_cover_finite_borel_cells U hU
  let A : Fin k→Set E := fun i => (chartAt E (b i)) '' S i
  have hAC (i : Fin k) := actual_book_native_borel_cell_coordinates (n:=n)
    (U (b i)) (b i) (S i) (hSM i)
    (fun _ hy => ⟨hS i hy,hUs (b i) (hS i hy)⟩)
  have hPoly (i : Fin k) : ∃ P : ℝ[X], P.natDegree≤n ∧ ∀ t : I, 0≤P.eval t.1 ∧
      (ηred t).measure (S i)=ENNReal.ofReal (P.eval t.1) := by
    obtain ⟨P,hP,H⟩ := actual_book_compact_chart_reduced_mass_polynomial hc omega β hω hβ
      (b i) (A i) (K (b i)) (hAC i).1
      ((image_mono (hS i)).trans (hUK (b i))) (hKC (b i)) (hKT (b i)) wred hred ηred
    refine ⟨P,hP,fun t => ⟨(H t).1,?_⟩⟩
    rw [←(hAC i).2.2]
    exact (H t).2
  choose P hPD hP using hPoly
  refine ⟨∑ i, P i,Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => hPD i),fun t => ?_⟩
  rw [Polynomial.eval_finsetSum]
  refine ⟨Finset.sum_nonneg (fun i _ => (hP i t).1),?_⟩
  have hMass := measure_iUnion (μ:=(ηred t).measure) hSD hSM
  rw [hSC,tsum_fintype] at hMass
  rw [hMass,ENNReal.ofReal_sum_of_nonneg (fun i _ => (hP i t).1)]
  exact Finset.sum_congr rfl (fun i _ => (hP i t).2)

#print axioms actual_book_compact_reduced_total_mass_polynomial
end CannasHarness.Smooth.Ch30BookCircle
