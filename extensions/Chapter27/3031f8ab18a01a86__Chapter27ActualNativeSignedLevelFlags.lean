import CannasHarness.Chapter27ActualSignedFiberClosureSides
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5800000
noncomputable section
open Set Function Filter Topology Metric
namespace CannasHarness.Smooth.Ch27CriticalSlices

variable {F N P M : Type*} [TopologicalSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ N] [FiniteDimensional ℝ P]

omit [NormedSpace ℝ F] [NormedSpace ℝ N] [FiniteDimensional ℝ N] in
/-- In the whole ORIGINAL central level portion of the chart, the
possibility of approaching through strictly HIGHER scalar values is
constant and corresponds exactly to a nonzero true plus model.
The closure is in the original ambient space, not just in the chart. -/
theorem actual_native_signed_upper_flag_every_level_point (f : M → ℝ) (c : ℝ)
    (e : OpenPartialHomeomorph M (F × N × P))
    (heq : ∀ q ∈ e.source, f q = c + ‖(e q).2.2‖^2 - ‖(e q).2.1‖^2)
    (q : M) (hq : q∈e.source) (hc : f q = c) :
    q ∈ closure {x : M | c < f x} ↔ 0 < Module.finrank ℝ P := by
  constructor
  · intro h
    by_contra! hz
    have hz' : Module.finrank ℝ P=0 := by omega
    obtain ⟨y,hy,hyval⟩ := mem_closure_iff_nhds.mp h e.source (e.open_source.mem_nhds hq)
    have hpos0 : (e y).2.2=0 := finrank_zero_iff_forall_zero.mp hz' _
    have he := heq y hy
    rw [hpos0,norm_zero] at he
    change c < f y at hyval
    nlinarith [sq_nonneg ‖(e y).2.1‖]
  · intro hp
    have hex : ∃ v : P, v ≠ 0 := by
      by_contra! h
      exact hp.ne' (finrank_zero_iff_forall_zero.mpr h)
    obtain ⟨v,hv⟩ := hex
    have hQ : signedQuadraticValue (e q) = 0 := by
      have h := heq q hq
      change ‖(e q).2.2‖^2-‖(e q).2.1‖^2=0
      linarith
    have hT := e.map_source hq
    have hcl := actual_positive_side_approaches_every_zero_slice_point (e q) hQ e.target e.open_target hT v hv
    have hm : MapsTo e.symm (e.target ∩ {z | 0 < signedQuadraticValue z}) {y : M | c < f y} := by
      intro z hz
      have h := heq (e.symm z) (e.map_target hz.1)
      rw [e.right_inv hz.1] at h
      change c < f (e.symm z)
      have hvz := hz.2
      change 0 < ‖z.2.2‖^2-‖z.2.1‖^2 at hvz
      linarith
    have hh := ((e.continuousOn_symm _ hT).mono inter_subset_left).mem_closure hcl hm
    simpa only [e.left_inv hq] using hh

omit [NormedSpace ℝ F] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The corresponding ambient lower flag at EVERY point of the
original central level portion, determined by actual minus dimension. -/
theorem actual_native_signed_lower_flag_every_level_point (f : M → ℝ) (c : ℝ)
    (e : OpenPartialHomeomorph M (F × N × P))
    (heq : ∀ q ∈ e.source, f q = c + ‖(e q).2.2‖^2 - ‖(e q).2.1‖^2)
    (q : M) (hq : q∈e.source) (hc : f q = c) :
    q ∈ closure {x : M | f x < c} ↔ 0 < Module.finrank ℝ N := by
  constructor
  · intro h
    by_contra! hz
    have hz' : Module.finrank ℝ N=0 := by omega
    obtain ⟨y,hy,hyval⟩ := mem_closure_iff_nhds.mp h e.source (e.open_source.mem_nhds hq)
    have hneg0 : (e y).2.1=0 := finrank_zero_iff_forall_zero.mp hz' _
    have he := heq y hy
    rw [hneg0,norm_zero] at he
    change f y < c at hyval
    nlinarith [sq_nonneg ‖(e y).2.2‖]
  · intro hp
    have hex : ∃ v : N, v ≠ 0 := by
      by_contra! h
      exact hp.ne' (finrank_zero_iff_forall_zero.mpr h)
    obtain ⟨v,hv⟩ := hex
    have hQ : signedQuadraticValue (e q) = 0 := by
      have h := heq q hq
      change ‖(e q).2.2‖^2-‖(e q).2.1‖^2=0
      linarith
    have hT := e.map_source hq
    have hcl := actual_negative_side_approaches_every_zero_slice_point (e q) hQ e.target e.open_target hT v hv
    have hm : MapsTo e.symm (e.target ∩ {z | signedQuadraticValue z < 0}) {y : M | f y < c} := by
      intro z hz
      have h := heq (e.symm z) (e.map_target hz.1)
      rw [e.right_inv hz.1] at h
      change f (e.symm z) < c
      have hvz := hz.2
      change ‖z.2.2‖^2-‖z.2.1‖^2<0 at hvz
      linarith
    have hh := ((e.continuousOn_symm _ hT).mono inter_subset_left).mem_closure hcl hm
    simpa only [e.left_inv hq] using hh

#print axioms actual_native_signed_upper_flag_every_level_point
#print axioms actual_native_signed_lower_flag_every_level_point
end CannasHarness.Smooth.Ch27CriticalSlices
