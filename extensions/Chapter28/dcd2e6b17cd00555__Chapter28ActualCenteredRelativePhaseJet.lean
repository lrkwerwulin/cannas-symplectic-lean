import CannasHarness.Chapter28ActualStockPeriodActionJet
import CannasHarness.Chapter28ActualMarkedPhaseCurvature
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualCenteredRelativePhaseJet
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualMarkedPhaseCurvature
open CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative
open CannasHarness.Chapter28RelativeCornerPhaseAngle
open CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative

variable {K : Type} [Fintype K]
local notation "V" => (K→ℝ)

/-- One actual centered simultaneous branch, with both exact
exponential reconstruction and the intrinsic derivative. This
construction works at a corner, not just in the free stratum. -/
theorem exists_actualCenteredRelativePhaseJet (D U : Set V)
    (hU : IsOpen U) (a : V→K→Circle) (ha : ∀ k,ContDiffOn ℝ ∞ (fun y=>(a y k:ℂ)) (D∩U))
    (c : V) (hc : c∈D∩U) :
    ∃ W : Set V,IsOpen W ∧ c∈W ∧ W⊆U ∧ ∃ τ : V→V,
      τ c=0 ∧ ContDiffOn ℝ ∞ τ (D∩W) ∧
      (∀ x∈D∩W,a x=a c*actualStockPeriodExp (τ x)) ∧
      (∀ x∈D∩W,HasFDerivWithinAt τ (actualMarkedPhaseLog D a x) (D∩W) x) := by
  let z := fun (x : V) (k : K)↦(a x k:ℂ)
  have hz : ContDiffOn ℝ ∞ z (D∩U) := contDiffOn_pi.mpr ha
  have hUnit (x : V) (_hx : x∈D∩U) (k : K) : ‖z x k‖=1 := by simp [z]
  obtain ⟨ε,hε,hPos⟩ := cornerPhaseRatio_exists_repositive_relative_ball z (D∩U) c hz hc hUnit
  let W := U∩Metric.ball c ε
  let τ := cornerPeriodOneLift z c
  have hW : IsOpen W := hU.inter Metric.isOpen_ball
  have hSub : D∩W⊆D∩U := fun _ h↦⟨h.1,h.2.1⟩
  have hR (x : V) (hx : x∈D∩W) (k : K) : 0<(cornerPhaseRatio z c x k).re :=
    hPos x ⟨hx.2.2,hSub hx⟩ k
  refine ⟨W,hW,⟨hc.2,Metric.mem_ball_self hε⟩,inter_subset_left,τ,?_,
    cornerPeriodOneLift_smoothOn z (D∩U) c hz (D∩W) hSub hR,?_,?_⟩
  · exact cornerPeriodOneLift_self z c (fun k↦Circle.coe_ne_zero (a c k))
  · intro x hx
    funext k
    apply Circle.ext
    exact (cornerPeriodOneLift_reconstruct z c x k (hUnit c hc k) (hUnit x (hSub hx) k)).symm
  · intro x hx
    apply hasFDerivWithinAt_pi.mpr
    intro k
    have hd := ((((ha k).mono hSub) x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
    rw [fderivWithin_inter (hW.mem_nhds hx.2)] at hd
    exact cornerPeriodOneLift_hasFDerivWithinAt z c x k (D∩W)
      (fderivWithin ℝ (fun y↦(a y k:ℂ)) D x) hd
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hR x hx k)))

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The actual composed derivative into the relative base at a wall
uses the within derivative on D, not an arbitrary normal extension. -/
theorem actualRelativePhaseAngle_moment_derivative
    (μ : M→V) (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ μ)
    (D W : Set V) (hW : IsOpen W) (hMD : ∀ p,μ p∈D)
    (p : M) (hp : μ p∈W) (τ : V→V) (A : V→L[ℝ]V)
    (hτ : HasFDerivWithinAt τ A (D∩W) (μ p)) :
    HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,V) (fun x↦τ (μ x)) p (A ∘L mfderiv 𝓘(ℝ,E) 𝓘(ℝ,V) μ p) := by
  let P := μ ⁻¹' W
  have hN : P∈𝓝 p := (hW.preimage hμ.continuous).mem_nhds hp
  have hM : MapsTo μ P (D∩W) := fun x hx↦⟨hMD x,hx⟩
  have hD : HasMFDerivWithinAt 𝓘(ℝ,V) 𝓘(ℝ,V) τ (D∩W) (μ p) A := hτ.hasMFDerivWithinAt
  exact (hD.comp p ((hμ p).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt hM).hasMFDerivAt hN
end CannasHarness.Chapter28ActualCenteredRelativePhaseJet
