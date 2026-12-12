import CannasHarness.Chapter28OriginalSurfacePoleComparison

/-! Actual original dimension-one Delzant singular-pole local uniqueness:
original effective connected Hamiltonian Circle SURFACE, endpoint of a
specified original moment interval, compared with the actual bounded-
interval reduction. All charts, primitive weights and comparison maps
are CONSTRUCTED. This is local uniqueness, not global gluing/classification.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28EffectiveSurfacePoleUniqueness
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeWeightedCircleBoundary
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalProjectiveAtlas
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalMomentFibers
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter28OriginalSurfaceBoundaryNormal
open CannasHarness.Chapter28EffectiveCirclePrimitiveWeight
open CannasHarness.Chapter28OriginalSurfacePoleComparison
local instance : Fact (Module.finrank ℝ ℂ = 1+1) := Complex.finrank_real_complex_fact

/-- A genuine original surface chart contains another original point;
no isolated-point/topology surrogate is assumed in endpoint arguments. -/
theorem source_contains_other_point {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X ℂ) (p : X) (hp : p ∈ e.source) (he0 : e p = 0) :
    ∃ q ∈ e.source, q ≠ p := by
  have h0 : (0 : ℂ) ∈ e.target := by simpa only [he0] using e.map_source hp
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp e.open_target 0 h0
  let z : ℂ := (r/2 : ℝ)
  have hz : z ∈ ball 0 r := by
    rw [mem_ball,dist_zero_right]
    change ‖((r/2 : ℝ) : ℂ)‖ < r
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    linarith
  have hzt := hball hz
  refine ⟨e.symm z,e.map_target hzt,?_⟩
  intro he
  have hz0 : z = 0 := (e.right_inv hzt).symm.trans (by rw [he,he0])
  exact (Complex.ofReal_ne_zero.mpr (half_pos hr).ne') hz0

/-- The literal original global moment interval determines WHICH
primitive local weight and hence which actual model pole occurs. -/
theorem endpoint_determines_primitive_pole {X : Type*} [TopologicalSpace X]
    (H : X → ℝ) (p : X) (k : ℤ) (e : OpenPartialHomeomorph X ℂ)
    (hp : p ∈ e.source) (he0 : e p = 0) (hk : k = 1 ∨ k = -1)
    (hNormal : ∀ q ∈ e.source, H q = H p-Real.pi*(k : ℝ)*‖e q‖^2)
    (a b : ℝ) (hBound : ∀ q : X, a ≤ H q ∧ H q ≤ b) (hEndpoint : H p = a ∨ H p = b) :
    ∃ i : Fin 2, k = poleWeight i ∧ H p = if i = 0 then b else a := by
  obtain ⟨q,hq,hne⟩ := source_contains_other_point e p hp he0
  have hs := constructed_original_normal_strict_extremum H p k e hp he0 hNormal hq hne
  rcases hk with hk|hk
  · refine ⟨0,by simp [poleWeight,hk],?_⟩
    rcases hEndpoint with ha|hb
    · have hlt := hs.1 (by omega)
      have hlow := (hBound q).1
      rw [ha] at hlt
      linarith
    · simpa only [ite_true] using hb
  · refine ⟨1,by simp [poleWeight,hk],?_⟩
    rcases hEndpoint with ha|hb
    · simpa using ha
    · have hlt := hs.2 (by omega)
      have hupp := (hBound q).2
      rw [hb] at hlt
      linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [PreconnectedSpace M]
variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => hFact.out
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold MI ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab

/-- RAW ORIGINAL-input singular-pole local uniqueness in dimension one.
No chart, comparison map, primitive weight, transformed form or affine
moment formula is supplied. The explicit original moment interval bounds
and endpoint value select the actual upper/lower CP1-type reduction pole.
This does NOT assert that the local comparisons globally glue. -/
theorem exists_actual_surface_interval_pole_comparison
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (hEff : ψ.IsEffective) (p : M) (hp : ∀ u : Circle, ψ.action u p = p)
    (hη : ∀ u : Circle, Form.pullback (ψ.action u) η.form = η.form)
    (H : M → ℝ) (hH : ContMDiff MI RI 1 H)
    (hHam : ∀ (q : M) (v : ℂ), mfderiv MI RI H q v = η.form q ![ψ.fundamental unitPeriodGenerator q,v])
    (hBound : ∀ q : M, a ≤ H q ∧ H q ≤ b) (hEndpoint : H p = a ∨ H p = b) :
    ∃ i : Fin 2, H p = (if i = 0 then b else a) ∧
      ∃ F : OpenPartialHomeomorph M (OrbitQuotient a b),
        p ∈ F.source ∧ (if i = 0 then upperPole hab else lowerPole hab) ∈ F.target ∧
        F p = (if i = 0 then upperPole hab else lowerPole hab) ∧
        ContMDiffOn MI MI ∞ F F.source ∧ ContMDiffOn MI MI ∞ F.symm F.target ∧
        (∀ (u : Circle) (q : M), ψ.action u q ∈ F.source ↔ q ∈ F.source) ∧
        (∀ (u : Circle) (y : OrbitQuotient a b), y ∈ F.target → residualAction u y ∈ F.target) ∧
        (∀ (u : Circle) (q : M), q ∈ F.source → F (ψ.action u q) = residualAction u (F q)) ∧
        (∀ q ∈ F.source, residualMoment a b (F q) = H q) ∧
        ∀ q ∈ F.source, Form.pullback F (actualQuotientSymplecticForm hab).form q = η.form q := by
  have hIso := original_effective_fixedPoint_isolated ψ η hEff p hp hη
  obtain ⟨k,hk,e,hep,he0,heF,heI,heSrc,heEq,heForm,heMoment⟩ :=
    exists_original_surface_boundaryNormal ψ η p hp hη H hH hHam hIso
  have hPrimitive := original_effective_weight_primitive ψ hEff p k hk e hep heSrc heEq
  obtain ⟨i,hki,hi⟩ := endpoint_determines_primitive_pole H p k e hep he0 hPrimitive heMoment a b hBound hEndpoint
  refine ⟨i,hi,?_⟩
  have hEqI : ∀ (u : Circle) (q : M), q ∈ e.source →
      e (ψ.action u q) = (weightedCircleAction (poleWeight i)).action u (e q) := by
    rw [← hki]
    exact heEq
  have hMomentI : ∀ q ∈ e.source, H q = H p-Real.pi*(poleWeight i : ℝ)*‖e q‖^2 := by
    rw [← hki]
    exact heMoment
  exact compare_constructed_surfaceChart_with_interval_pole ψ η H p i e hep he0 heF heI heSrc hEqI heForm hMomentI hi

end CannasHarness.Chapter28EffectiveSurfacePoleUniqueness
