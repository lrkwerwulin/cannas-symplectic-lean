import CannasHarness.Chapter27ActualSignedQuadraticSliceModels
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Function Filter Topology Metric
namespace CannasHarness.Smooth.Ch27CriticalSlices

variable {F N P : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Swap the actual signed vectors, preserving their radii and
negating the literal signed quadratic readout. -/
def swapSignedSlice (z : F × N × P) : F × P × N :=
  (z.1,z.2.2,z.2.1)

omit [NormedSpace ℝ F] [NormedSpace ℝ N] [NormedSpace ℝ P] in
theorem swapSignedSlice_continuous : Continuous (swapSignedSlice (F := F) (N := N) (P := P)) :=
  continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
    (continuous_fst.comp continuous_snd))

omit [NormedSpace ℝ F] [NormedSpace ℝ N] [NormedSpace ℝ P] in
theorem swapSignedSlice_mem_iff (r h : ℝ) (z : F × N × P) :
    swapSignedSlice z ∈ signedCriticalSlice r (-h) ↔ z ∈ signedCriticalSlice r h := by
  constructor
  · rintro ⟨⟨hx,hv,hu⟩,hf⟩
    refine ⟨⟨hx,hu,hv⟩,?_⟩
    change ‖z.2.1‖^2-‖z.2.2‖^2= -h at hf
    change ‖z.2.2‖^2-‖z.2.1‖^2=h
    linarith
  · rintro ⟨⟨hx,hu,hv⟩,hf⟩
    refine ⟨⟨hx,hv,hu⟩,?_⟩
    change ‖z.2.2‖^2-‖z.2.1‖^2=h at hf
    change ‖z.2.1‖^2-‖z.2.2‖^2= -h
    linarith

omit [NormedSpace ℝ F] [NormedSpace ℝ N] [NormedSpace ℝ P] in
theorem signedCriticalSlice_eq_swap_image (r h : ℝ) :
    signedCriticalSlice (F := F) (N := N) (P := P) r h =
      swapSignedSlice '' signedCriticalSlice (F := F) (N := P) (P := N) r (-h) := by
  ext z
  constructor
  · intro hz
    exact ⟨swapSignedSlice z,(swapSignedSlice_mem_iff r h z).mpr hz,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    simpa only [neg_neg] using (swapSignedSlice_mem_iff r (-h) w).mpr hw

/-- Genuine negative small levels are path connected in the true
negative-rank >1 case, by actual signed-coordinate swap of the positive
calculation, not a connectedness hypothesis. -/
theorem signedCriticalSlice_neg_isPathConnected (r h : ℝ) (hr : 0 < r)
    (hh : h < 0) (hs : -h < r^2) (hN : 1 < Module.rank ℝ N) :
    IsPathConnected (signedCriticalSlice (F := F) (N := N) (P := P) r h) := by
  rw [signedCriticalSlice_eq_swap_image]
  exact (signedCriticalSlice_pos_isPathConnected r (-h) hr (neg_pos.mpr hh) hs hN).image
    swapSignedSlice_continuous

omit [NormedSpace ℝ F] [NormedSpace ℝ N] in
theorem signedCriticalSlice_pos_empty_of_finrank_zero [FiniteDimensional ℝ P] (r h : ℝ)
    (hh : 0 < h) (hz : Module.finrank ℝ P = 0) :
    signedCriticalSlice (F := F) (N := N) (P := P) r h = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hmem
  have hv := hmem.2
  change ‖z.2.2‖^2-‖z.2.1‖^2=h at hv
  rw [(finrank_zero_iff_forall_zero.mp hz) z.2.2,norm_zero] at hv
  nlinarith [sq_nonneg ‖z.2.1‖]

omit [NormedSpace ℝ F] [NormedSpace ℝ P] in
theorem signedCriticalSlice_neg_empty_of_finrank_zero [FiniteDimensional ℝ N] (r h : ℝ)
    (hh : h < 0) (hz : Module.finrank ℝ N = 0) :
    signedCriticalSlice (F := F) (N := N) (P := P) r h = ∅ := by
  rw [signedCriticalSlice_eq_swap_image, signedCriticalSlice_pos_empty_of_finrank_zero r (-h)
    (neg_pos.mpr hh) hz,image_empty]

/-- With neither original signed dimension equal to one, every small
local level slice is empty or path connected. The actual inhabited sides
are EXACTLY determined by their corresponding nonzero signed space. -/
theorem signedCriticalSlice_actual_local_topology [FiniteDimensional ℝ N] [FiniteDimensional ℝ P]
    (r h : ℝ) (hr : 0 < r) (hh : |h| < r^2)
    (hN : Module.finrank ℝ N ≠ 1) (hP : Module.finrank ℝ P ≠ 1) :
    (signedCriticalSlice (F := F) (N := N) (P := P) r h = ∅ ∨
      IsPathConnected (signedCriticalSlice (F := F) (N := N) (P := P) r h)) ∧
    ((signedCriticalSlice (F := F) (N := N) (P := P) r h).Nonempty ↔
      h = 0 ∨ (h < 0 ∧ 0 < Module.finrank ℝ N) ∨ (0 < h ∧ 0 < Module.finrank ℝ P)) := by
  rcases lt_trichotomy h 0 with hn | rfl | hp
  · by_cases hz : Module.finrank ℝ N = 0
    · have he := signedCriticalSlice_neg_empty_of_finrank_zero (F := F) (P := P) r h hn hz
      exact ⟨Or.inl he,by simp [he,hn.ne,hz,not_lt.mpr hn.le]⟩
    · have hfn : 1 < Module.finrank ℝ N := by omega
      have hcard : (1 : Cardinal) < (Module.finrank ℝ N : Cardinal) := by exact_mod_cast hfn
      rw [Module.finrank_eq_rank] at hcard
      have hpath := signedCriticalSlice_neg_isPathConnected (F := F) (P := P) r h hr hn
        (by simpa [abs_of_neg hn] using hh) hcard
      exact ⟨Or.inr hpath,iff_of_true hpath.nonempty (Or.inr (Or.inl ⟨hn,by omega⟩))⟩
  · have hpath := signedCriticalSlice_zero_isPathConnected (F := F) (N := N) (P := P) r hr
    exact ⟨Or.inr hpath,iff_of_true hpath.nonempty (Or.inl rfl)⟩
  · by_cases hz : Module.finrank ℝ P = 0
    · have he := signedCriticalSlice_pos_empty_of_finrank_zero (F := F) (N := N) r h hp hz
      exact ⟨Or.inl he,by simp [he,hp.ne',hz,not_lt.mpr hp.le]⟩
    · have hfp : 1 < Module.finrank ℝ P := by omega
      have hcard : (1 : Cardinal) < (Module.finrank ℝ P : Cardinal) := by exact_mod_cast hfp
      rw [Module.finrank_eq_rank] at hcard
      have hpath := signedCriticalSlice_pos_isPathConnected (F := F) (N := N) r h hr hp
        (by simpa [abs_of_pos hp] using hh) hcard
      exact ⟨Or.inr hpath,iff_of_true hpath.nonempty (Or.inr (Or.inr ⟨hp,by omega⟩))⟩

#print axioms swapSignedSlice_continuous
#print axioms swapSignedSlice_mem_iff
#print axioms signedCriticalSlice_eq_swap_image
#print axioms signedCriticalSlice_neg_isPathConnected
#print axioms signedCriticalSlice_pos_empty_of_finrank_zero
#print axioms signedCriticalSlice_neg_empty_of_finrank_zero
#print axioms signedCriticalSlice_actual_local_topology
end CannasHarness.Smooth.Ch27CriticalSlices
