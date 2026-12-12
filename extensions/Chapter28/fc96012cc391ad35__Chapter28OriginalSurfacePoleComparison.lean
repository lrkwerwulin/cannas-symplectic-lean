import CannasHarness.Chapter28EffectiveCirclePrimitiveWeight
import CannasHarness.Chapter29IntervalBoundaryNormalForm

/-! An actual original primitive surface chart compares with the actual
CP1-type bounded-interval reduction POLE, preserving the original native
forms and the literal residual moment. This helper is used below with
CONSTRUCTED original charts, not as a conditional final uniqueness claim.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalSurfacePoleComparison
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeWeightedCircleBoundary
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualSymplectic
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalProjectiveAtlas
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalMomentFibers
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalBoundaryNormalForm
open CannasHarness.Chapter29IntervalDarbouxRadial
local instance : Fact (Module.finrank ℝ ℂ = 1+1) := Complex.finrank_real_complex_fact

def poleWeight (i : Fin 2) : ℤ := if i = 0 then 1 else -1

theorem poleCharacter_eq_weight (i : Fin 2) (u : Circle) :
    chartCharacter i u = ((u^(poleWeight i) : Circle) : ℂ) := by
  fin_cases i <;> simp [chartCharacter,poleWeight]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => hFact.out
local notation "MI" => 𝓘(ℝ,ℂ)
local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold MI ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab

/-- Genuine two-original-manifold local comparison at a primitive fixed
pole. Every conclusion is on original points and native derivatives.
The final theorem constructs the original chart used by this helper. -/
theorem compare_constructed_surfaceChart_with_interval_pole
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M) (H : M → ℝ)
    (p : M) (i : Fin 2) (e : OpenPartialHomeomorph M ℂ)
    (hep : p ∈ e.source) (he0 : e p = 0)
    (heF : ContMDiffOn MI MI ∞ e e.source) (heI : ContMDiffOn MI MI ∞ e.symm e.target)
    (heSrc : ∀ (u : Circle) (q : M), ψ.action u q ∈ e.source ↔ q ∈ e.source)
    (heEq : ∀ (u : Circle) (q : M), q ∈ e.source → e (ψ.action u q) = (weightedCircleAction (poleWeight i)).action u (e q))
    (heForm : ∀ q ∈ e.source, Form.pullback e (fun _ ↦ planeAlternating) q = η.form q)
    (heMoment : ∀ q ∈ e.source, H q = H p-Real.pi*(poleWeight i : ℝ)*‖e q‖^2)
    (hEndpoint : H p = if i = 0 then b else a) :
    ∃ F : OpenPartialHomeomorph M (OrbitQuotient a b),
      p ∈ F.source ∧ (if i = 0 then upperPole hab else lowerPole hab) ∈ F.target ∧
      F p = (if i = 0 then upperPole hab else lowerPole hab) ∧
      ContMDiffOn MI MI ∞ F F.source ∧ ContMDiffOn MI MI ∞ F.symm F.target ∧
      (∀ (u : Circle) (q : M), ψ.action u q ∈ F.source ↔ q ∈ F.source) ∧
      (∀ (u : Circle) (y : OrbitQuotient a b), y ∈ F.target → residualAction u y ∈ F.target) ∧
      (∀ (u : Circle) (q : M), q ∈ F.source → F (ψ.action u q) = residualAction u (F q)) ∧
      (∀ q ∈ F.source, residualMoment a b (F q) = H q) ∧
      ∀ q ∈ F.source, Form.pullback F (actualQuotientSymplecticForm hab).form q = η.form q := by
  let B := boundaryChart hab i
  let F := e.trans B
  have hpF : p ∈ F.source := ⟨hep,by change e p ∈ B.source;rw [he0,boundaryChart_source];exact zero_mem_diskDomain hab⟩
  have hF0 : F p = if i = 0 then upperPole hab else lowerPole hab := by
    change B (e p) = _
    rw [he0,boundaryChart_zero]
  have hF : ContMDiffOn MI MI ∞ F F.source :=
    (boundaryChart_contMDiffOn i).comp (heF.mono (fun _ hq ↦ hq.1)) (fun _ hq ↦ hq.2)
  have hI : ContMDiffOn MI MI ∞ F.symm F.target :=
    heI.comp ((boundaryChart_symm_contMDiffOn i).mono (fun _ hy ↦ hy.1)) (fun _ hy ↦ hy.2)
  have hPres (u : Circle) (q : M) (hq : q ∈ F.source) : ψ.action u q ∈ F.source := by
    refine ⟨(heSrc u q).mpr hq.1,?_⟩
    change e (ψ.action u q) ∈ B.source
    rw [heEq u q hq.1,boundaryChart_source]
    have hdisk : e q ∈ diskDomain a b := boundaryChart_source hab i ▸ hq.2
    change ‖(((u^(poleWeight i) : Circle) : ℂ)*e q)‖^2 < radiusSquared a b
    change ‖e q‖^2 < radiusSquared a b at hdisk
    simpa only [norm_mul,Circle.norm_coe,one_mul] using hdisk
  have hEq (u : Circle) (q : M) (hq : q ∈ F.source) : F (ψ.action u q) = residualAction u (F q) := by
    change B (e (ψ.action u q)) = residualAction u (B (e q))
    rw [heEq u q hq.1]
    have hh := boundaryChart_equivariant hab i u (e q)
    rw [poleCharacter_eq_weight] at hh
    exact hh.symm
  refine ⟨F,hpF,by rw [← hF0];exact F.map_source hpF,hF0,hF,hI,?_,?_,hEq,?_,?_⟩
  · intro u q
    refine ⟨fun hq ↦ ?_,hPres u q⟩
    have hh := hPres u⁻¹ (ψ.action u q) hq
    have he : ψ.action u⁻¹ (ψ.action u q) = q := by rw [← ψ.mul,inv_mul_cancel,ψ.one]
    rwa [he] at hh
  · intro u y hy
    have hx := F.map_target hy
    have hp := F.map_source (hPres u (F.symm y) hx)
    rwa [hEq u (F.symm y) hx,F.right_inv hy] at hp
  · intro q hq
    have hz : e q ∈ diskDomain a b := boundaryChart_source hab i ▸ hq.2
    have hh := boundaryChart_moment hab i hz
    change residualMoment a b (B (e q)) = H q
    rw [hh,heMoment q hq.1,hEndpoint]
    fin_cases i <;> simp [poleWeight]
  · intro q hq
    have hz : e q ∈ diskDomain a b := boundaryChart_source hab i ▸ hq.2
    have hB := boundaryChart_pullback_form i hz
    have hd := mfderiv_comp q
      ((((boundaryChart_contMDiffOn i) (e q) hq.2).contMDiffAt (B.open_source.mem_nhds hq.2)).mdifferentiableAt (by simp))
      (((heF q hq.1).contMDiffAt (e.open_source.mem_nhds hq.1)).mdifferentiableAt (by simp))
    change ((actualQuotientSymplecticForm hab).form (B (e q))).compContinuousLinearMap (mfderiv MI MI (B ∘ e) q) = η.form q
    rw [hd]
    change (((actualQuotientSymplecticForm hab).form (B (e q))).compContinuousLinearMap
      (mfderiv MI MI B (e q))).compContinuousLinearMap (mfderiv MI MI e q) = _
    change ((actualQuotientSymplecticForm hab).form (B (e q))).compContinuousLinearMap
      (mfderiv MI MI B (e q)) = planeAlternating at hB
    rw [hB]
    exact heForm q hq.1

end CannasHarness.Chapter28OriginalSurfacePoleComparison
