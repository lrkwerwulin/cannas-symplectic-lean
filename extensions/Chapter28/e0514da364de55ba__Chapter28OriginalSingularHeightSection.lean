import CannasHarness.Chapter28OriginalCircleOrbitQuotient
import CannasHarness.Chapter28SignedRadialHeight

/-! Actual ORIGINAL singular height sections, using the original
constructed primitive symplectic chart and a genuine continuous radial
square-root section at its endpoint. The final theorem has raw original
inputs, not a supplied chart or local fiber-connectedness premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalSingularHeightSection
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalMomentFibers
open CannasHarness.Chapter28NativeWeightedCircleBoundary
open CannasHarness.Chapter28OriginalSurfaceBoundaryNormal
open CannasHarness.Chapter28EffectiveCirclePrimitiveWeight
open CannasHarness.Chapter28OriginalSurfacePoleComparison
open CannasHarness.Chapter28OriginalCircleOrbitQuotient
open CannasHarness.Chapter28SignedRadialHeight
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Use an actually constructed original primitive weighted chart to
build the literal original section on its half-open real height interval.
This helper's chart premise is discharged by the raw existence theorem. -/
theorem original_pole_heightSection_of_constructed_normal
    (ψ : SmoothAction CircleModel Circle ℂ M) (H : M → ℝ) (p : M)
    (i : Fin 2) (e : OpenPartialHomeomorph M ℂ) (hep : p ∈ e.source) (he0 : e p = 0)
    (heSrc : ∀ (u : Circle) (q : M), ψ.action u q ∈ e.source ↔ q ∈ e.source)
    (heEq : ∀ (u : Circle) (q : M), q ∈ e.source →
      e (ψ.action u q) = (((u^(poleWeight i) : Circle) : ℂ))*e q)
    (heMoment : ∀ q ∈ e.source, H q = poleHeight i (H p) (e q)) :
    Nonempty (OriginalHeightSectionAt ψ H p) := by
  have h0 : (0 : ℂ) ∈ e.target := by simpa only [he0] using e.map_source hep
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp e.open_target 0 h0
  let W := e.source ∩ e ⁻¹' ball 0 r
  let J := poleHeights i (H p) r
  let σ : ℝ → M := fun t ↦ e.symm (poleRoot i (H p) t)
  have hRoot (t : ℝ) (ht : t ∈ J) : poleRoot i (H p) t ∈ e.target :=
    hBall (poleRoot_mem_ball i (H p) r hr t ht)
  have hσW (t : ℝ) (ht : t ∈ J) : σ t ∈ W := by
    refine ⟨e.map_target (hRoot t ht),?_⟩
    change e (e.symm (poleRoot i (H p) t)) ∈ ball 0 r
    rw [e.right_inv (hRoot t ht)]
    exact poleRoot_mem_ball i (H p) r hr t ht
  have hRight (t : ℝ) (ht : t ∈ J) : H (σ t) = t := by
    rw [heMoment (σ t) (hσW t ht).1]
    change poleHeight i (H p) (e (e.symm (poleRoot i (H p) t))) = t
    rw [e.right_inv (hRoot t ht)]
    exact poleHeight_root i (H p) r t ht
  have hMem (q : M) (hq : q ∈ W) : H q ∈ J := by
    rw [heMoment q hq.1]
    exact poleHeight_mem i (H p) r hr (e q) hq.2
  have hσ : ContinuousOn σ J :=
    e.continuousOn_symm.comp (poleRoot_continuous i (H p)).continuousOn hRoot
  refine ⟨⟨W,e.isOpen_inter_preimage isOpen_ball,⟨hep,by change e p ∈ ball 0 r;rw [he0];exact mem_ball_self hr⟩,
    J,poleHeights_ordConnected i (H p) r,σ,hσ,hσW,hMem,hRight,?_⟩⟩
  intro q hq
  have hs := hσW (H q) (hMem q hq)
  have hHeight : poleHeight i (H p) (e (σ (H q))) = poleHeight i (H p) (e q) :=
    (heMoment (σ (H q)) hs.1).symm.trans ((hRight (H q) (hMem q hq)).trans (heMoment q hq.1))
  have hnorm := poleHeight_eq_norm_eq i (H p) (e (σ (H q))) (e q) hHeight
  obtain ⟨v,hv⟩ := exists_circle_mul_of_norm_eq (e (σ (H q))) (e q) hnorm
  obtain ⟨u,hu⟩ : ∃ u : Circle, u^(poleWeight i) = v := by
    fin_cases i
    · exact ⟨v,by simp [poleWeight]⟩
    · exact ⟨v⁻¹,by simp [poleWeight]⟩
  refine ⟨u,e.injOn ((heSrc u (σ (H q))).mpr hs.1) hq.1 ?_⟩
  rw [heEq u (σ (H q)) hs.1,hu]
  exact hv

variable [IsManifold MI ∞ M] [T2Space M] [PreconnectedSpace M]

/-- RAW ORIGINAL existence of an actual singular interval height section
at every original fixed point. The primitive chart, integer weight,
isolation, half-interval and local full-orbit fibers are all constructed. -/
theorem exists_original_singular_heightSection
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (hEff : ψ.IsEffective) (hη : ψ.IsSymplectic η)
    (H : M → ℝ) (hH : ContMDiff MI RI 1 H)
    (hHam : ∀ (q : M) (v : ℂ), mfderiv MI RI H q v = η.form q ![ψ.fundamental unitPeriodGenerator q,v])
    (p : M) (hp : ∀ u : Circle, ψ.action u p = p) :
    Nonempty (OriginalHeightSectionAt ψ H p) := by
  have hIso := original_effective_fixedPoint_isolated ψ η hEff p hp hη
  obtain ⟨k,hk,e,hep,he0,_heF,_heI,heSrc,heEq,_heForm,heMoment⟩ :=
    exists_original_surface_boundaryNormal ψ η p hp hη H hH hHam hIso
  have hPrimitive := original_effective_weight_primitive ψ hEff p k hk e hep heSrc heEq
  obtain ⟨i,hki⟩ : ∃ i : Fin 2, k = poleWeight i := by
    rcases hPrimitive with hk|hk
    · exact ⟨0,by simp [poleWeight,hk]⟩
    · exact ⟨1,by simp [poleWeight,hk]⟩
  apply original_pole_heightSection_of_constructed_normal ψ H p i e hep he0 heSrc
  · intro u q hq
    have h := heEq u q hq
    rw [hki] at h
    exact h
  · intro q hq
    rw [heMoment q hq,hki]
    fin_cases i <;> simp [poleHeight,poleWeight]

end CannasHarness.Chapter28OriginalSingularHeightSection
