import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set
open scoped Topology
namespace CannasHarness.Chapter28ActualStockInvariantTransverseBalls

variable {K H Y S:Type} [Fintype K] [Group H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Use the actual readout of the slice representation, retaining
the original free covector component unchanged. -/
def actualMarkedTransverseNormReadout (e:S≃L[ℝ](K→ℂ)) : (Y×S)≃L[ℝ](Y×(K→ℂ)) :=
  (ContinuousLinearEquiv.refl ℝ Y).prodCongr e

theorem actualMarkedTransverseNorm_preserved
    (ρ:H→*(S≃L[ℝ]S)) (χ:H→K→Circle) (e:S≃L[ℝ](K→ℂ))
    (hPhase:∀h:H,∀w:S,∀i:K,e (ρ h w) i=(χ h i:ℂ)*e w i)
    (h:H) (x:Y×S) :
    ‖actualMarkedTransverseNormReadout e (x.1,ρ h x.2)‖=
      ‖actualMarkedTransverseNormReadout e x‖ := by
  have hn (i:K) : ‖e (ρ h x.2) i‖=‖e x.2 i‖ := by
    rw [hPhase,norm_mul,Circle.norm_coe,one_mul]
  have he : ‖e (ρ h x.2)‖=‖e x.2‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i↦by rw [hn]; exact norm_le_pi_norm _ _)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i↦by rw [←hn]; exact norm_le_pi_norm _ _)
  change max ‖x.1‖ ‖e (ρ h x.2)‖=max ‖x.1‖ ‖e x.2‖
  rw [he]

omit [Group H] in
/-- The closed comparison window and its open cross-section are
obtained inside the actual supplied open domain, including in
the dimension-zero slice case. -/
theorem exists_actualMarkedTransverseConvexBalls (e:S≃L[ℝ](K→ℂ)) (U:Set (Y×S))
    (hU:IsOpen U) (h0:(0:Y×S)∈U) :
    ∃r>0,
      let Q := actualMarkedTransverseNormReadout e
      let W := Q ⁻¹' Metric.ball (0:Y×(K→ℂ)) r
      let B := Q ⁻¹' Metric.closedBall (0:Y×(K→ℂ)) r
      IsOpen W ∧ IsClosed B ∧ Convex ℝ W ∧ Convex ℝ B ∧ (0:Y×S)∈W ∧ W⊆interior B ∧ B⊆U := by
  let Q : (Y×S)≃L[ℝ](Y×(K→ℂ)) := actualMarkedTransverseNormReadout e
  have hN : IsOpen (Q.symm ⁻¹' U) := hU.preimage Q.symm.continuous
  have h0N : (0:Y×(K→ℂ))∈Q.symm ⁻¹' U := by change Q.symm 0∈U; rw [map_zero]; exact h0
  obtain ⟨a,ha,hA⟩ := Metric.isOpen_iff.mp hN _ h0N
  let r := a/2
  have hr : 0<r := half_pos ha
  let W := Q ⁻¹' Metric.ball (0:Y×(K→ℂ)) r
  let B := Q ⁻¹' Metric.closedBall (0:Y×(K→ℂ)) r
  have hW : IsOpen W := Metric.isOpen_ball.preimage Q.continuous
  have hB : IsClosed B := Metric.isClosed_closedBall.preimage Q.continuous
  have hV : Convex ℝ W := (convex_ball _ r).linear_preimage Q.toLinearEquiv.toLinearMap
  have hC : Convex ℝ B := (convex_closedBall _ r).linear_preimage Q.toLinearEquiv.toLinearMap
  have hW0 : (0:Y×S)∈W := by change Q 0∈Metric.ball _ r; rw [map_zero]; exact Metric.mem_ball_self hr
  have hWB : W⊆B := preimage_mono Metric.ball_subset_closedBall
  have hBU : B⊆U := by
    intro x hx
    have hz := hA (Metric.closedBall_subset_ball (half_lt_self ha) (show Q x∈Metric.closedBall _ r from hx))
    change Q.symm (Q x)∈U at hz
    rwa [ContinuousLinearEquiv.symm_apply_apply] at hz
  exact ⟨r,hr,hW,hB,hV,hC,hW0,interior_maximal hWB hW,hBU⟩

theorem actualMarkedTransverseConvexBall_mem_iff
    (ρ:H→*(S≃L[ℝ]S)) (χ:H→K→Circle) (e:S≃L[ℝ](K→ℂ))
    (hPhase:∀h:H,∀w:S,∀i:K,e (ρ h w) i=(χ h i:ℂ)*e w i)
    (r:ℝ) (h:H) (x:Y×S) :
    let Q := actualMarkedTransverseNormReadout e
    ((x.1,ρ h x.2)∈Q ⁻¹' Metric.ball (0:Y×(K→ℂ)) r ↔ x∈Q ⁻¹' Metric.ball (0:Y×(K→ℂ)) r) ∧
    ((x.1,ρ h x.2)∈Q ⁻¹' Metric.closedBall (0:Y×(K→ℂ)) r ↔ x∈Q ⁻¹' Metric.closedBall (0:Y×(K→ℂ)) r) := by
  have h := actualMarkedTransverseNorm_preserved ρ χ e hPhase h x
  simp only [Set.mem_preimage,Metric.mem_ball,Metric.mem_closedBall,dist_zero_right,h,and_self,iff_self]

end CannasHarness.Chapter28ActualStockInvariantTransverseBalls
