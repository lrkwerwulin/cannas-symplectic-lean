import CannasHarness.Chapter27ActualSignedQuadraticSliceSidedness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5100000
noncomputable section
open Set Function Filter Topology Metric
namespace CannasHarness.Smooth.Ch27CriticalSlices

variable {F N P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem positive_path_closure {Y : Type*} [TopologicalSpace Y]
    (g : ℝ → Y) (hg : Continuous g) (O S : Set Y) (hO : IsOpen O)
    (h0 : g 0 ∈ O) (hpos : ∀ t : ℝ, 0 < t → g t ∈ S) :
    g 0 ∈ closure (O ∩ S) := by
  have h1 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact self_mem_Ici
  have hc : g 0 ∈ closure S :=
    hg.continuousAt.continuousWithinAt.mem_closure h1 (fun t ht => hpos t ht)
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨q,hq⟩ := mem_closure_iff_nhds.mp hc (U ∩ O) (inter_mem hU (hO.mem_nhds h0))
  exact ⟨q,hq.1.1,hq.1.2,hq.2⟩

omit [NormedSpace ℝ F] [NormedSpace ℝ N] in
/-- At EVERY exact zero-level point of the actual quadratic model,
the positive branch approaches it if the plus space is nonzero.
For nonzero plus coordinate, expand it radially; at a zero coordinate
insert a real small multiple of an actual nonzero vector. -/
theorem actual_positive_side_approaches_every_zero_slice_point
    (z : F × N × P) (hz : signedQuadraticValue z = 0)
    (O : Set (F × N × P)) (hO : IsOpen O) (hzO : z∈O) (v : P) (hv : v ≠ 0) :
    z ∈ closure (O ∩ {y : F × N × P | 0 < signedQuadraticValue y}) := by
  have he := hz
  change ‖z.2.2‖^2 - ‖z.2.1‖^2 = 0 at he
  by_cases hp : z.2.2 = 0
  · let g : ℝ → F × N × P := fun t => (z.1,z.2.1,t • v)
    have hc : Continuous g := continuous_const.prodMk (continuous_const.prodMk
      (continuous_id.smul continuous_const))
    have hg0 : g 0 = z := by
      change (z.1,z.2.1,(0 : ℝ) • v)=z
      rw [zero_smul,← hp]
    rw [← hg0]
    apply positive_path_closure g hc O _ hO
    · rwa [hg0]
    · intro t ht
      have hu : ‖z.2.1‖^2 = 0 := by rw [hp,norm_zero] at he; nlinarith
      change 0 < ‖t • v‖^2 - ‖z.2.1‖^2
      rw [hu,sub_zero,norm_smul_of_nonneg ht.le]
      have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      positivity
  · let g : ℝ → F × N × P := fun t => (z.1,z.2.1,(1+t) • z.2.2)
    have hc : Continuous g := continuous_const.prodMk (continuous_const.prodMk
      ((continuous_const.add continuous_id).smul continuous_const))
    have hg0 : g 0 = z := by
      change (z.1,z.2.1,((1 : ℝ)+0) • z.2.2)=z
      rw [add_zero,one_smul]
    rw [← hg0]
    apply positive_path_closure g hc O _ hO
    · rwa [hg0]
    · intro t ht
      have hppos : 0 < ‖z.2.2‖ := norm_pos_iff.mpr hp
      have htpos : 0 ≤ 1+t := by linarith
      have ha : ‖z.2.2‖ < (1+t)*‖z.2.2‖ := by nlinarith [mul_pos ht hppos]
      have hb := (sq_lt_sq₀ hppos.le (mul_nonneg htpos hppos.le)).mpr ha
      change 0 < ‖(1+t) • z.2.2‖^2 - ‖z.2.1‖^2
      rw [norm_smul_of_nonneg htpos]
      linarith

omit [NormedSpace ℝ F] [NormedSpace ℝ P] in
/-- The corresponding genuine closure result for lower values at
EVERY exact zero-level point, by actual signed coordinate swap. -/
theorem actual_negative_side_approaches_every_zero_slice_point
    (z : F × N × P) (hz : signedQuadraticValue z = 0)
    (O : Set (F × N × P)) (hO : IsOpen O) (hzO : z∈O) (v : N) (hv : v ≠ 0) :
    z ∈ closure (O ∩ {y : F × N × P | signedQuadraticValue y < 0}) := by
  let A : F × N × P → F × P × N := swapSignedSlice
  let B : F × P × N → F × N × P := swapSignedSlice
  have hB : Continuous B := swapSignedSlice_continuous
  have h0 : signedQuadraticValue (A z) = 0 := by
    change ‖z.2.1‖^2-‖z.2.2‖^2=0
    have he := hz
    change ‖z.2.2‖^2-‖z.2.1‖^2=0 at he
    linarith
  have h := actual_positive_side_approaches_every_zero_slice_point (A z) h0
    (B ⁻¹' O) (hB.isOpen_preimage _ hO) (show A z ∈ B ⁻¹' O from hzO) v hv
  have h' : B (A z) ∈ closure (O ∩ {y : F × N × P | signedQuadraticValue y < 0}) := by
    apply hB.continuousAt.continuousWithinAt.mem_closure h
    intro q hq
    refine ⟨hq.1,?_⟩
    have hc := hq.2
    change 0 < ‖q.2.2‖^2-‖q.2.1‖^2 at hc
    change ‖q.2.1‖^2-‖q.2.2‖^2 < 0
    linarith
  exact h'

#print axioms actual_positive_side_approaches_every_zero_slice_point
#print axioms actual_negative_side_approaches_every_zero_slice_point
end CannasHarness.Smooth.Ch27CriticalSlices
