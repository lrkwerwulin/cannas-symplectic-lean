import CannasHarness.Chapter30ActualCouplingPhysicalCellMarginal
import CannasHarness.Chapter30ActualTorusCompactChartCells
import CannasHarness.Chapter30ActualTorusPhysicalCellImage

/-! Add the genuine original disjoint chart cells in the
actual open moment tube. The full original restricted Liouville
pushforward, in the translated moment variable, equals one
multivariate polynomial density on the true moment ball. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Metric TopologicalSpace
open scoped ContDiff Manifold ENNReal BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling
variable {K I : Type*} [Fintype K] [Fintype I] [DecidableEq I] {n : ℕ}
  {Z M : Type*} [TopologicalSpace Z] [TopologicalSpace M] {c : ℝ}
local notation "EF" => EuclideanSpace ℝ K
local notation "Y" => I→ℝ
local notation "H" => EF×Y
local notation "V" => RealCoordinates (2*n)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "VB" => actualNativeVectorDomainBall Y c
local notation "N" => Z×VB
variable [ChartedSpace (EuclideanSpace ℝ K) Z] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ K) ∞ Z] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]

theorem actual_book_torus_physical_band_polynomial_marginal
    (e : Fin (2*n)≃K⊕I) (U : Opens M) (d : Diffeomorph IH IV N U ∞)
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n) w)
    (β : Form EF Z 2) (α : I→Form EF Z 1) (hα : ∀ i,(α i).IsSmooth) (hc : 0<c)
    (hΩ : (actualNativeVectorCouplingForm (A:=VB) β α).IsSymplectic)
    (hP : Form.pullback (fun p : N => (d p:M)) w.form=actualNativeVectorCouplingForm (A:=VB) β α)
    (f₀ : M→Y) (hf₀ : Measurable f₀) (hf : ∀ p : N,f₀ (d p:M)=(p.2:Y)) :
    ∃ Q : MvPolynomial I ℝ,Q.totalDegree≤n-Fintype.card I ∧ (∀ t∈ball 0 c,0≤MvPolynomial.eval t Q) ∧
      Measure.map f₀ (η.measure.restrict (U:Set M))=
        ((volume : Measure Y).restrict (ball 0 c)).withDensity
          (fun t => ENNReal.ofReal (MvPolynomial.eval t Q)) := by
  classical
  let t₀ : VB := ⟨0,Metric.mem_ball_self hc⟩
  let W : Set Y := ball 0 c
  obtain ⟨k,z,S,C,hSC,hSD,h⟩ := actual_native_compact_torus_level_finite_chart_cells (K:=K) (Z:=Z)
  let P : Fin k→Set M := fun j => bookNativeActualBandAmbientCell U d (S j)
  have hC : ⋃ j,P j=(U:Set M) := book_native_actual_band_ambient_cell_cover U d S hSC
  have hDisj : Pairwise (Disjoint on P) := book_native_actual_band_ambient_cell_disjoint U d S hSD
  have hMeas (j : Fin k) : MeasurableSet (P j) := book_native_actual_band_ambient_cell_measurable U d _ (h j).1
  have hMarg (j : Fin k) : ∃ Q : MvPolynomial I ℝ,Q.totalDegree≤n-Fintype.card I ∧
      (∀ t∈W,0≤MvPolynomial.eval t Q) ∧
      (∀ T : Set Y,MeasurableSet T → Measure.map f₀ (η.measure.restrict (P j)) T =
        ∫⁻ t in T∩W, ENNReal.ofReal (MvPolynomial.eval t Q) ∂volume) := by
    obtain ⟨_,hs,hD,hDC,hCC,hCt⟩ := h j
    let D := (chartAt EF (z j)) '' S j
    obtain ⟨Q,hQ,hPos,hLocal⟩ := actual_book_torus_physical_chart_cell_marginal e U d w η β α
      hα hc hΩ hP (z j) D (C j) hD hDC hCC hCt
    refine ⟨Q,hQ,hPos,?_⟩
    intro T hT
    rw [Measure.map_apply hf₀ hT,Measure.restrict_apply (hf₀ hT),
      show f₀ ⁻¹' T∩P j=_ from book_native_actual_band_ambient_cell_test_image e U d (z j) t₀ (S j) hs f₀ hf T]
    exact hLocal T hT
  choose Q hQ hPos hLoc using hMarg
  let q := ∑ j,Q j
  have hDegree : q.totalDegree≤n-Fintype.card I :=
    MvPolynomial.totalDegree_finsetSum_le (fun j _ => hQ j)
  have hEval (t : Y) : MvPolynomial.eval t q=∑ j,MvPolynomial.eval t (Q j) := map_sum _ _ _
  have hp (t : Y) (ht : t∈W) : 0≤MvPolynomial.eval t q := by
    rw [hEval]
    exact Finset.sum_nonneg fun j _ => hPos j t ht
  refine ⟨q,hDegree,hp,?_⟩
  have hG (j : Fin k) : Measurable (fun t : Y => ENNReal.ofReal (MvPolynomial.eval t (Q j))) := by
    apply ENNReal.continuous_ofReal.measurable.comp
    have hev (p : MvPolynomial I ℝ) : Continuous (fun t : Y => MvPolynomial.eval t p) := by
      have he : (fun t : Y => MvPolynomial.eval t p)=
          fun t => ∑ s∈p.support,p.coeff s*s.prod (fun i a => t i^a) := by
        funext t
        simpa only [map_sum,MvPolynomial.eval_monomial] using congrArg (MvPolynomial.eval t) p.as_sum
      rw [he]
      apply continuous_finsetSum
      intro s _
      apply continuous_const.mul
      exact continuous_finsetProd _ (fun i _ => (continuous_apply i).pow (s i))
    exact (hev (Q j)).measurable
  let ρ : Y→ℝ≥0∞ := fun t => ∑ j,ENNReal.ofReal (MvPolynomial.eval t (Q j))
  have he := actual_pushforward_finite_cover_density η.measure f₀ hf₀ volume P U hC hMeas hDisj W
    (fun j t => ENNReal.ofReal (MvPolynomial.eval t (Q j))) hG hLoc
  change Measure.map f₀ (η.measure.restrict (U:Set M))=(volume.restrict W).withDensity ρ at he
  rw [he]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with t ht
  change (∑ j,ENNReal.ofReal (MvPolynomial.eval t (Q j))) = ENNReal.ofReal (MvPolynomial.eval t q)
  rw [hEval,ENNReal.ofReal_sum_of_nonneg (fun j _ => hPos j t ht)]

#print axioms actual_book_torus_physical_band_polynomial_marginal
end CannasHarness.Smooth.Ch30BookCircle
