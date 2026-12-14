import CannasHarness.Chapter30MarkedEndpointLinearNaturality
import CannasHarness.Chapter30MarkedRelativeCompactClockOscillation

/-! Uniform spatial differentiation of the actual signed clock integral.
The compact time domain here is the original closed interval [0,1];
the parameter needs only a genuine open domain, not a global bound. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 570000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "T(" S ")" => (S ×ˢ I)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem marked_closed_clock_slice_continuousOn {S : Set X} {F : X × ℝ → Y}
    (hF : ContinuousOn F (T(S))) {p : X} (hp : p ∈ S) :
    ContinuousOn (fun t => F (p,t)) I :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hp,ht⟩)

/-- Held-clock Taylor estimate uniform all the way to both clock endpoints. -/
theorem marked_compact_clock_parameter_remainder
    {S : Set X} (hS : IsOpen S) {F : X × ℝ → Y} {A : X × ℝ → X →L[ℝ] Y}
    (hA : ContinuousOn A (T(S)))
    (hD : ∀ p ∈ S, ∀ t ∈ I, HasFDerivAt (fun q => F (q,t)) (A (p,t)) p)
    {p : X} (hp : p ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ S, ‖q-p‖ < δ → ∀ t ∈ I,
      ‖F (q,t)-F (p,t)-A (p,t) (q-p)‖ ≤ ε*‖q-p‖ := by
  obtain ⟨d,hd,hOsc⟩ := marked_relative_product_norm_oscillation hA hp hε
  obtain ⟨a,ha,haS⟩ := Metric.isOpen_iff.1 hS p hp
  let r : ℝ := min (d/2) (a/2)
  have hr : 0 < r := lt_min (half_pos hd) (half_pos ha)
  have hRS : Metric.closedBall p r ⊆ S := by
    intro q hq
    apply haS
    exact Metric.mem_ball.2 ((Metric.mem_closedBall.1 hq).trans_lt
      ((min_le_right (d/2) (a/2)).trans_lt (half_lt_self ha)))
  refine ⟨r,hr,?_⟩
  intro q _ hq t ht
  let L := A (p,t)
  let f : X → Y := fun z => F (z,t)-L z
  have hDer (z : X) (hz : z ∈ Metric.closedBall p r) :
      HasFDerivAt f (A (z,t)-L) z :=
    (hD z (hRS hz) t ht).sub L.hasFDerivAt
  have hN (z : X) (hz : z ∈ Metric.closedBall p r) : ‖fderiv ℝ f z‖ ≤ ε := by
    rw [(hDer z hz).fderiv]
    have hzN : ‖z-p‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    exact (hOsc z (hRS hz) (hzN.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hd))) t ht).le
  have hqB : q ∈ Metric.closedBall p r := Metric.mem_closedBall.2 (by
    rw [dist_eq_norm]
    exact hq.le)
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hDer z hz).differentiableAt) hN (convex_closedBall p r)
    (Metric.mem_closedBall_self hr.le) hqB
  have hEq : f q-f p = F (q,t)-F (p,t)-L (q-p) := by
    dsimp only [f]
    rw [map_sub]
    abel
  rwa [hEq] at hh

variable [CompleteSpace Y]

def markedClockParameterIntegral (F : X × ℝ → Y) (z : X × ℝ) : Y :=
  markedEndpointIntegral (fun u => F (z.1,u)) 0 z.2

theorem marked_compact_clock_integral_spatial_remainder
    {S : Set X} (hS : IsOpen S) {F : X × ℝ → Y} {A : X × ℝ → X →L[ℝ] Y}
    (hF : ContinuousOn F (T(S))) (hA : ContinuousOn A (T(S)))
    (hD : ∀ p ∈ S, ∀ t ∈ I, HasFDerivAt (fun q => F (q,t)) (A (p,t)) p)
    {p : X} (hp : p ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ S, ‖q-p‖ < δ → ∀ t ∈ I,
      ‖markedClockParameterIntegral F (q,t)-markedClockParameterIntegral F (p,t)-
        markedClockParameterIntegral A (p,t) (q-p)‖ ≤ ε*‖q-p‖ := by
  obtain ⟨d,hd,hRem⟩ := marked_compact_clock_parameter_remainder hS hA hD hp hε
  refine ⟨d,hd,?_⟩
  intro q hq hqN t ht
  let u := q-p
  let f := fun s : ℝ => F (q,s)
  let g := fun s : ℝ => F (p,s)
  let C := fun s : ℝ => A (p,s)
  let v := fun s : ℝ => C s u
  have hf : ContinuousOn f I := marked_closed_clock_slice_continuousOn hF hq
  have hg : ContinuousOn g I := marked_closed_clock_slice_continuousOn hF hp
  have hC : ContinuousOn C I := marked_closed_clock_slice_continuousOn hA hp
  have hv : ContinuousOn v I := hC.clm_apply continuousOn_const
  have h0 : (0:ℝ) ∈ I := left_mem_Icc.2 zero_le_one
  have hN : ∀ s ∈ I, ‖f (markedClockBetween 0 t s)-(g (markedClockBetween 0 t s)+
      v (markedClockBetween 0 t s))‖ ≤ ε*‖u‖ := by
    intro s hs
    let w := markedClockBetween 0 t s
    change ‖F (q,w)-(F (p,w)+A (p,w) u)‖ ≤ _
    rw [← sub_sub]
    exact hRem q hq hqN w (markedClockBetween_mapsTo (convex_Icc 0 1) h0 ht hs)
  have H := marked_endpoint_integral_sub_norm_le isCompact_Icc (convex_Icc 0 1)
    hf (hg.add hv) h0 ht hN
  change ‖markedEndpointIntegral f 0 t-markedEndpointIntegral (fun s => g s+v s) 0 t‖ ≤
    |t-0| * (ε*‖u‖) at H
  rw [marked_endpoint_integral_add_integrands isCompact_Icc (convex_Icc 0 1) hg hv h0 ht,
    ← marked_endpoint_integral_eval_clm isCompact_Icc (convex_Icc 0 1) hC h0 ht u,
    ← sub_sub,sub_zero,abs_of_nonneg ht.1] at H
  exact H.trans (mul_le_of_le_one_left (mul_nonneg hε.le (norm_nonneg u)) ht.2)

end Cannas.ActualCoisotropicAffine
