import CannasHarness.Chapter17ActualHopfClockGridMeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Data.Fintype.BigOperators

/-! The actual MVT error is uniform up to the closed collapsed faces.
Each signed sample contributes at most four slot-errors. The exact
zero total of signed differences therefore bounds the true density sum
by a constant times the number of cells; no strict boundary input. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
open Set
open scoped ContDiff BigOperators

namespace CannasHarness.Ch17ActualHopf

theorem hopfClockGrid_sample_difference_uniform
    (B : HopfClockPlane → HopfClockAltThree) (hB : ContDiff ℝ 1 B) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ (n : ℕ), 0<n → 2*(n:ℝ)⁻¹ < δ →
      ∀ x : Fin 4 → Fin n,
        |hopfClockGridOrientedDifference B n x - hopfCubeClockTopDensity B (hopfClockGridBase x)| <
          4*ε := by
  have hu := hopfClockGridBox_compact.uniformContinuousOn_of_continuous
    (hopfClockGridTruePartials_continuous B hB).continuousOn
  obtain ⟨δ,hδ,hc⟩ := (Metric.uniformContinuousOn_iff.mp hu) ε hε
  refine ⟨δ,hδ,?_⟩
  intro n hn hmesh x
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let z := hopfClockGridBase x
  have hz : z ∈ HopfClockGridBox := by
    simpa [z] using hopfClockGridBase_actual_edge_mem (0 : Fin 4) x (s:=0)
      le_rfl (hopfClockGridStep_pos n 0).le
  have herr (q : Fin 4) :
      |hopfClockGridDirectionalDifference B n q x - hopfClockGridTruePartials B z q| < ε := by
    obtain ⟨s,hs,he⟩ := hopfClockGridDirectionalDifference_eq_derivative_some B hB n q x
    have hb := hopfClockGridBase_actual_edge_mem q x hs.1.le hs.2.le
    have hd : dist (z+s • hopfCubeClockBasis q) z < δ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hopfClockGridBasis_norm,mul_one,
        Real.norm_of_nonneg hs.1.le]
      exact (hs.2.trans_le (hopfClockGridStep_le n q)).trans hmesh
    have h := (dist_pi_lt_iff hε).mp (hc _ hb _ hz hd) q
    rw [Real.dist_eq] at h
    rwa [he]
  have h0 := abs_lt.mp (herr 0)
  have h1 := abs_lt.mp (herr 1)
  have h2 := abs_lt.mp (herr 2)
  have h3 := abs_lt.mp (herr 3)
  rw [hopfClockGridTopDensity_actual_partials B hB,abs_lt]
  norm_num [hopfClockGridOrientedDifference,Fin.sum_univ_four]
  constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

theorem hopfClockGrid_true_abs_density_sum_small
    (B : HopfClockPlane → HopfClockAltThree) (hB : ContDiff ℝ 1 B)
    (hFace : HopfClockGridActualFaceConditions B) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ (n : ℕ), 0<n → 2*(n:ℝ)⁻¹<δ →
      |∑ x : Fin 4 → Fin n, hopfCubeClockTopDensity B (hopfClockGridBase x)| ≤
        (4*ε)*(n:ℝ)^4 := by
  obtain ⟨δ,hδ,herr⟩ := hopfClockGrid_sample_difference_uniform B hB ε hε
  refine ⟨δ,hδ,?_⟩
  intro n hn hmesh
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let e : (Fin 4 → Fin n) → ℝ := fun x =>
    hopfClockGridOrientedDifference B n x - hopfCubeClockTopDensity B (hopfClockGridBase x)
  calc
    _ = |∑ x : Fin 4 → Fin n, e x| := by
      unfold e
      rw [Finset.sum_sub_distrib,hopfClockGrid_actual_oriented_sum_zero B hFace n,zero_sub,abs_neg]
    _ ≤ ∑ x : Fin 4 → Fin n, |e x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 4 → Fin n, 4*ε :=
      Finset.sum_le_sum fun x _ => (herr n hn hmesh x).le
    _ = (4*ε)*(n:ℝ)^4 := by simp [mul_comm]

#print axioms hopfClockGrid_sample_difference_uniform
#print axioms hopfClockGrid_true_abs_density_sum_small

end CannasHarness.Ch17ActualHopf
