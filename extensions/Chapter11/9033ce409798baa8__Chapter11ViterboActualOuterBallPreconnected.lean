import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.PathConnected

/-! Connected exterior of a genuine norm ball in ambient dimension
greater than one. It is the continuous image of the product of the
open radial ray and the unit sphere; no separation theorem for the
embedded contact hypersurface is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology Metric

namespace CannasHarness.Smooth.Ch11ViterboActualOuterBallPreconnected
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_viterbo_norm_ball_exterior_preconnected
    (hd : 1<Module.rank ℝ E) (R : ℝ) (hR : 0≤R) :
    IsPreconnected ((closedBall (0:E) R)ᶜ) ∧ ((closedBall (0:E) R)ᶜ).Nonempty := by
  let S := Ioi R×ˢsphere (0:E) 1
  let F : ℝ×E→E := fun z=>z.1•z.2
  have hI : IsPathConnected (Ioi R) :=
    (convex_Ioi R).isPathConnected ⟨R+1,mem_Ioi.mpr (lt_add_of_pos_right R zero_lt_one)⟩
  have hUnit : IsPathConnected (sphere (0:E) 1) := isPathConnected_sphere hd _ zero_le_one
  have hS : IsPreconnected S := hI.isConnected.isPreconnected.prod hUnit.isConnected.isPreconnected
  have hF : Continuous F := continuous_fst.smul continuous_snd
  have he : F '' S=(closedBall (0:E) R)ᶜ := by
    ext x
    constructor
    · rintro ⟨⟨t,v⟩,ht,rfl⟩
      rcases ht with ⟨ht,hv⟩
      change R<t at ht
      rw [mem_sphere,dist_zero_right] at hv
      change ¬(t•v)∈closedBall (0:E) R
      rw [mem_closedBall,dist_zero_right,norm_smul,
        Real.norm_of_nonneg (hR.trans ht.le),hv,mul_one]
      exact not_le_of_gt ht
    · intro hx
      have hn : R<‖x‖ := by
        change ¬x∈closedBall (0:E) R at hx
        rwa [mem_closedBall,dist_zero_right,not_le] at hx
      have h0 : 0<‖x‖ := hR.trans_lt hn
      refine ⟨(‖x‖,‖x‖⁻¹•x),⟨hn,?_⟩,?_⟩
      · rw [mem_sphere,dist_zero_right,norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr h0.le),inv_mul_cancel₀ h0.ne']
      · change ‖x‖•(‖x‖⁻¹•x)=x
        rw [smul_smul,mul_inv_cancel₀ h0.ne',one_smul]
  rw [←he]
  exact ⟨hS.image F hF.continuousOn,
    ((hI.nonempty.prod hUnit.nonempty).image F)⟩

#print axioms actual_viterbo_norm_ball_exterior_preconnected
end CannasHarness.Smooth.Ch11ViterboActualOuterBallPreconnected

