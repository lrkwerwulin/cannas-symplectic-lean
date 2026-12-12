import CannasHarness.Chapter27ActualSmoothRadialHessian
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace RawMorseTaylor
open CannasHarness.Ch27MorseTaylor

theorem raw_native_scalar_identity (U : Set ℝ) (hU : IsOpen U) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (hs : Icc (0 : ℝ) 1 ⊆ U) :
    f 1 = f 0 + deriv f 0 + ∫ t : ℝ in 0..1, (1-t)*deriv (deriv f) t :=
  actual_scalar_quadratic_remainder U hU f hf hs

section Native
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem raw_native_full_hessian_remainder (U : Set E) (hU : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) (z w : E)
    (hs : MapsTo (fun t : ℝ => z+t • w) (Icc (0 : ℝ) 1) U) :
    f (z+w) = f z + fderiv ℝ f z w +
      ∫ t : ℝ in 0..1, (1-t)*fderiv ℝ (fderiv ℝ f) (z+t • w) w w :=
  actual_native_hessian_remainder U hU f hf z w hs

theorem raw_true_segment_domain_open (U : Set E) (hU : IsOpen U) (z : E) (hz : z ∈ U) :
    IsOpen (radialSegmentDomain U) ∧ (z,0) ∈ radialSegmentDomain U :=
  ⟨radialSegmentDomain_open U hU,zero_mem_radialSegmentDomain U z hz⟩

theorem raw_actual_joint_smooth_coefficient (U : Set E) (hU : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun q : E × E =>
      ∫ t : ℝ in 0..1, (1-t) • fderiv ℝ (fderiv ℝ f) (q.1+t • q.2))
        (radialSegmentDomain U) :=
  actualRadialHessian_contDiffOn U hU f hf

theorem raw_actual_critical_representation (U : Set E) (hU : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) (z w : E)
    (hs : (z,w) ∈ radialSegmentDomain U) (hz : fderiv ℝ f z = 0) :
    f (z+w)-f z = actualRadialHessian f (z,w) w w :=
  actualRadialHessian_critical_represents U hU f hf (z,w) hs hz

theorem raw_actual_coefficient_symmetric (U : Set E) (hU : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) (q : E × E)
    (hq : q ∈ radialSegmentDomain U) (u v : E) :
    actualRadialHessian f q u v = actualRadialHessian f q v u :=
  actualRadialHessian_symmetric U hU f hf q hq u v

theorem raw_true_half_hessian (f : E → ℝ) (z : E) :
    actualRadialHessian f (z,0) = (1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) z :=
  actualRadialHessian_zero f z
end Native

theorem raw_actual_numeric_weight : (∫ t : ℝ in 0..1, 1-t) = 1/2 :=
  actual_radial_weight_integral
#print axioms raw_native_scalar_identity
#print axioms raw_native_full_hessian_remainder
#print axioms raw_true_segment_domain_open
#print axioms raw_actual_joint_smooth_coefficient
#print axioms raw_actual_critical_representation
#print axioms raw_actual_coefficient_symmetric
#print axioms raw_true_half_hessian
#print axioms raw_actual_numeric_weight
end RawMorseTaylor
