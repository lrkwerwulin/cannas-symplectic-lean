import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Thickening

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Metric
namespace CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual straight radial path in the original relative moment base. -/
def actualMomentRadialPath (p q : E) (t : ℝ) : E := p+t • (q-p)

def actualMomentGridTime (m l : ℕ) : ℝ := (l:ℝ)/(m:ℝ)

theorem actualMomentRadialPath_continuous (p q : E) : Continuous (actualMomentRadialPath p q) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem actualMomentRadialPath_maps_base (S : Set E) (hS : Convex ℝ S) {p q : E}
    (hp : p∈S) (hq : q∈S) : MapsTo (actualMomentRadialPath p q) (Icc (0:ℝ) 1) S := by
  intro t ht
  have h := hS hp hq (sub_nonneg.mpr ht.2) ht.1 (show (1-t)+t=1 by ring)
  have hEq : (1-t) • p+t • q=actualMomentRadialPath p q t := by
    unfold actualMomentRadialPath
    rw [sub_smul,one_smul,smul_sub]
    abel
  rwa [hEq] at h

theorem actualMomentRadialPath_dist_time (p q : E) (t s : ℝ) :
    dist (actualMomentRadialPath p q t) (actualMomentRadialPath p q s)=|t-s| *‖q-p‖ := by
  rw [dist_eq_norm]
  have hEq : actualMomentRadialPath p q t-actualMomentRadialPath p q s=(t-s) • (q-p) := by
    unfold actualMomentRadialPath
    rw [sub_smul]
    abel
  rw [hEq,norm_smul,Real.norm_eq_abs]

theorem actualMomentRadialPath_dist_endpoint (p q r : E) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    dist (actualMomentRadialPath p q t) (actualMomentRadialPath p r t)≤dist q r := by
  rw [dist_eq_norm,dist_eq_norm]
  have hEq : actualMomentRadialPath p q t-actualMomentRadialPath p r t=t • (q-r) := by
    unfold actualMomentRadialPath
    simp only [smul_sub]
    abel
  rw [hEq,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- ONE uniform finite time grid works for every endpoint of the
original compact convex moment base. The chart for each complete
closed piece may depend on the endpoint, not the grid itself. -/
theorem exists_actual_compact_moment_uniform_radial_grid
    (S : Set E) (hS : IsCompact S) (hConv : Convex ℝ S) (p : E) (hp : p∈S)
    (U : I→Set E) (hU : ∀i,IsOpen (U i)) (hCover : S⊆⋃ i,U i) :
    ∃ m : ℕ,0<m ∧ ∀ q∈S,∀ l<m,∃ i,
      MapsTo (actualMomentRadialPath p q)
        (Icc (actualMomentGridTime m l) (actualMomentGridTime m (l+1))) (S∩U i) := by
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric hS hU hCover
  obtain ⟨C,hC⟩ := (hS.image (continuous_id.sub continuous_const :
    Continuous (fun x : E=>x-p))).isBounded.exists_norm_le
  let R := max C 1
  have hR : 0<R := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨m,hm⟩ := exists_nat_gt (R/δ)
  have hmR : (0:ℝ)<(m:ℝ) := (div_pos hR hδ).trans hm
  have hmN : 0<m := by exact_mod_cast hmR
  have hMd : R/(m:ℝ)<δ := (div_lt_iff₀ hmR).mpr (by
    exact mul_comm (m:ℝ) δ ▸ (div_lt_iff₀ hδ).mp hm)
  refine ⟨m,hmN,?_⟩
  intro q hq l hl
  have h0 : 0≤actualMomentGridTime m l := div_nonneg (Nat.cast_nonneg _) hmR.le
  have hM : actualMomentGridTime m l≤actualMomentGridTime m (l+1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ l) hmR.le
  have h1 : actualMomentGridTime m (l+1)≤1 := by
    unfold actualMomentGridTime
    apply (div_le_iff₀ hmR).mpr
    simpa only [one_mul] using (show ((l+1:ℕ):ℝ)≤(m:ℝ) by exact_mod_cast Nat.succ_le_of_lt hl)
  let τ := actualMomentGridTime m l
  have hτ : τ∈Icc (0:ℝ) 1 := ⟨h0,hM.trans h1⟩
  have hγ := actualMomentRadialPath_maps_base S hConv hp hq
  obtain ⟨i,hi⟩ := hLeb (actualMomentRadialPath p q τ) (hγ hτ)
  refine ⟨i,?_⟩
  intro t ht
  have ht01 : t∈Icc (0:ℝ) 1 := ⟨h0.trans ht.1,ht.2.trans h1⟩
  refine ⟨hγ ht01,hi ?_⟩
  have hNorm : ‖q-p‖≤R := (hC _ ⟨q,hq,rfl⟩).trans (le_max_left _ _)
  have hDelta : t-τ≤(m:ℝ)⁻¹ := by
    calc
      t-τ≤actualMomentGridTime m (l+1)-τ := sub_le_sub_right ht.2 _
      _=(m:ℝ)⁻¹ := by
        unfold τ actualMomentGridTime
        rw [Nat.cast_add,Nat.cast_one]
        ring
  change dist (actualMomentRadialPath p q t) (actualMomentRadialPath p q τ)<δ
  rw [actualMomentRadialPath_dist_time,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  calc
    (t-τ)*‖q-p‖≤(m:ℝ)⁻¹*R :=
      mul_le_mul hDelta hNorm (norm_nonneg _) (inv_nonneg.mpr hmR.le)
    _ = R/(m:ℝ) := by rw [div_eq_mul_inv,mul_comm]
    _ < δ := hMd

/-- An actual closed radial piece in one open patch stays in that patch
for all close relative endpoints. The same entire piece is stable,
not just its two boundary points. -/
theorem actualMomentRadialPiece_chart_stable
    (S U : Set E) (hS : Convex ℝ S) (hU : IsOpen U) {p q : E} (hp : p∈S)
    {a b : ℝ} (ha : 0≤a) (hb : b≤1)
    (hγ : MapsTo (actualMomentRadialPath p q) (Icc a b) (S∩U)) :
    ∃ δ>0,∀ r∈S,dist r q<δ → MapsTo (actualMomentRadialPath p r) (Icc a b) (S∩U) := by
  let C := actualMomentRadialPath p q '' Icc a b
  have hC : IsCompact C := isCompact_Icc.image (actualMomentRadialPath_continuous p q)
  have hCU : C⊆U := by rintro _ ⟨t,ht,rfl⟩; exact (hγ ht).2
  obtain ⟨δ,hδ,hD⟩ := hC.exists_thickening_subset_open hU hCU
  refine ⟨δ,hδ,?_⟩
  intro r hr hClose t ht
  have ht01 : t∈Icc (0:ℝ) 1 := ⟨ha.trans ht.1,ht.2.trans hb⟩
  refine ⟨actualMomentRadialPath_maps_base S hS hp hr ht01,hD ?_⟩
  exact Metric.mem_thickening_iff.mpr ⟨actualMomentRadialPath p q t,⟨t,ht,rfl⟩,
    (actualMomentRadialPath_dist_endpoint p r q t ht01).trans_lt hClose⟩

end CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid
