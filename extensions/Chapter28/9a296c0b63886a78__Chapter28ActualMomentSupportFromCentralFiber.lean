import CannasHarness.Chapter28ActualCompactMomentSaturation
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Order.LocalExtr

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Filter Topology
namespace CannasHarness.Chapter28ActualMomentSupportFromCentralFiber

variable {M V:Type} [TopologicalSpace M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Genuine compact moment saturation plus convexity globalizes a
local supporting inequality if it holds locally at EVERY point of
the attained central vector fiber. It requires neither the scalar
circle profile nor the much stronger signed whole moment germ. -/
theorem actualConvexMoment_globalSupport_of_fiberwise_localMax
    (μ:M→V) (hμ:Continuous μ) (hCv:Convex ℝ (range μ)) (p:M)
    (ℓ:V→L[ℝ]ℝ) (hLocal:∀ q:M,μ q=μ p→IsLocalMax (fun x:M↦ℓ (μ x)) q) :
    ∀ x:M,ℓ (μ x)≤ℓ (μ p) := by
  let W := interior {q:M | ℓ (μ q)≤ℓ (μ p)}
  have hW : IsOpen W := isOpen_interior
  have hF : μ ⁻¹' ({μ p}:Set V)⊆W := by
    intro q hq
    have hEq : μ q=μ p := hq
    have h := hLocal q hEq
    change ∀ᶠ x in 𝓝 q,ℓ (μ x)≤ℓ (μ q) at h
    rw [hEq] at h
    exact mem_interior_iff_mem_nhds.mpr h
  obtain ⟨U,hU,hp,hSub⟩ :=
    CannasHarness.Chapter28ActualCompactMomentSaturation.exists_actualMomentSaturatedOpenNeighborhood μ hμ W hW (μ p) hF
  have hI (z:V) (hz:z∈range μ) (hU:z∈U) : ℓ z≤ℓ (μ p) := by
    obtain ⟨x,rfl⟩ := hz
    have hx : x∈W := hSub hU
    have hx' : x∈{q:M | ℓ (μ q)≤ℓ (μ p)} := interior_subset hx
    exact hx'
  intro x
  let f := fun t:ℝ↦μ p+t • (μ x-μ p)
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hf0 : (0:ℝ)∈f ⁻¹' U := by
    change μ p+(0:ℝ) • (μ x-μ p)∈U
    simpa only [zero_smul,add_zero] using hp
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp (hU.preimage hf) 0 hf0
  let t := min (r/2) (1/2:ℝ)
  have ht : 0<t := lt_min (half_pos hr) (by norm_num)
  have ht1 : t≤1 := (min_le_right _ _).trans (by norm_num)
  have htU : f t∈U := by
    apply hrU
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have htR : f t∈range μ :=
    hCv.add_smul_sub_mem (mem_range_self p) (mem_range_self x) ⟨ht.le,ht1⟩
  have h := hI (f t) htR htU
  change ℓ (μ p+t • (μ x-μ p))≤ℓ (μ p) at h
  rw [map_add,map_smul,map_sub,smul_eq_mul] at h
  have hNeg : t*(ℓ (μ x)-ℓ (μ p))≤0 := by linarith only [h]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hNeg ht)

#print axioms actualConvexMoment_globalSupport_of_fiberwise_localMax
end CannasHarness.Chapter28ActualMomentSupportFromCentralFiber
