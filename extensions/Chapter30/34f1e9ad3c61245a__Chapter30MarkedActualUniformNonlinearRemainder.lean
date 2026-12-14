import CannasHarness.Chapter30MarkedActualVariationalCoefficient
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The true compact graph of the actual selected solution gives
uniform spatial derivative oscillation, by continuity AT that graph,
not compactness of a Banach ball. A genuine convex slice mean value
argument produces the uniform nonlinear remainder for the same field. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 460000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology Uniformity

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "EndX" => (X →L[ℝ] X)

theorem MarkedSpatialSmallWindow.coefficient_uniform_oscillation_at_path
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ t ∈ I, ∀ q : X, ‖q-markedPicardLimit F p t‖ < d →
      ‖markedSpatialVariation F (q,t)-markedSelectedVariationalCoefficient F p t‖ ≤ ε := by
  let γ := markedPicardLimit F p
  let j : ℝ → X × ℝ := fun t => (γ t,t)
  let A := markedSpatialVariation F
  let K := j '' I
  have hP := W.picard.limit_path hp
  have hj : ContinuousOn j I := hP.1.prodMk continuous_id.continuousOn
  have hJ : MapsTo j I D := W.picard.path_in_domain hP
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hj
  have hA : ContinuousOn A D := marked_spatial_variation_continuousOn W.domainOpen W.fieldSmooth
  have hAt (z : X × ℝ) (hz : z ∈ K) : ContinuousAt A z := by
    obtain ⟨t,ht,rfl⟩ := hz
    exact (hA (j t) (hJ ht)).continuousAt (W.domainOpen.mem_nhds (hJ ht))
  have he : {y : EndX × EndX | dist y.1 y.2 < ε} ∈ 𝓤 EndX :=
    Metric.dist_mem_uniformity hε
  have hU := hK.uniformContinuousAt_of_continuousAt A hAt he
  obtain ⟨d,hd,hδ⟩ := Metric.mem_uniformity_dist.1 hU
  refine ⟨d,hd,?_⟩
  intro t ht q hq
  have hdist : dist (γ t,t) (q,t) < d := by
    rw [dist_prod_same_right,dist_comm,dist_eq_norm]
    exact hq
  have htK : (γ t,t) ∈ K := ⟨t,ht,rfl⟩
  have hAq : dist (A (γ t,t)) (A (q,t)) < ε := hδ hdist htK
  rw [dist_comm,dist_eq_norm] at hAq
  exact hAq.le

/-- Uniform first-order spatial remainder centred on the actual
trajectory. The comparison points stay in the original full ball;
all points used by mean value stay in the same true field domain. -/
theorem MarkedSpatialSmallWindow.spatial_remainder_uniform_at_path
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ t ∈ I, ∀ q ∈ Metric.closedBall c r,
      ‖q-markedPicardLimit F p t‖ < d →
      ‖F (q,t)-F (markedPicardLimit F p t,t)-
        markedSelectedVariationalCoefficient F p t (q-markedPicardLimit F p t)‖ ≤
          ε*‖q-markedPicardLimit F p t‖ := by
  let γ := markedPicardLimit F p
  obtain ⟨d,hd,hOsc⟩ := W.coefficient_uniform_oscillation_at_path hp hε
  refine ⟨d/2,half_pos hd,?_⟩
  intro t ht q hq hNear
  let x := γ t
  let A := markedSelectedVariationalCoefficient F p t
  let B := Metric.closedBall c r ∩ Metric.closedBall x (d/2)
  let u : X → X := fun z => F (z,t)-A z
  have hx : x ∈ Metric.closedBall c r := (W.picard.limit_path hp).2 ht
  have hB : Convex ℝ B := (convex_closedBall c r).inter (convex_closedBall x (d/2))
  have hxB : x ∈ B := ⟨hx,Metric.mem_closedBall_self (by positivity)⟩
  have hqB : q ∈ B := ⟨hq,Metric.mem_closedBall.2 (by
    rw [dist_eq_norm]
    exact hNear.le)⟩
  have hGrad (z : X) (hz : z ∈ B) :
      HasFDerivAt u (markedSpatialVariation F (z,t)-A) z := by
    have hl := marked_spatial_variation_is_actual W.domainOpen W.fieldSmooth
      (W.picard.domain ⟨hz.1,ht⟩)
    have hA : HasFDerivAt A A z := A.hasFDerivAt
    exact hl.sub hA
  have hNorm (z : X) (hz : z ∈ B) : ‖fderiv ℝ u z‖ ≤ ε := by
    have hNear' : ‖z-x‖ < d := by
      have hz' := Metric.mem_closedBall.1 hz.2
      rw [dist_eq_norm] at hz'
      exact hz'.trans_lt (half_lt_self hd)
    rw [(hGrad z hz).fderiv]
    exact hOsc t ht z hNear'
  have hMean := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hGrad z hz).differentiableAt) hNorm hB hxB hqB
  have hEq : u q-u x = F (q,t)-F (x,t)-A (q-x) := by
    dsimp only [u]
    rw [map_sub]
    abel
  rwa [hEq] at hMean

end Cannas.ActualCoisotropicAffine
