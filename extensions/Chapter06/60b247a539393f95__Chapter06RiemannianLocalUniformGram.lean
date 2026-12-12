import CannasHarness.Chapter06RiemannianActualChartMetric
import Mathlib.Topology.Order.Compact

/-! Positivity of the original continuous metric gives a lower bound by
one Euclidean norm uniformly in a chart neighborhood. The argument
also treats zero-dimensional model spaces. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
open Set Function Filter Topology
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X]

omit [FiniteDimensional ℝ E] [TopologicalSpace X] in
private theorem normalized_mem_unitSphere {v : E} (hv : v ≠ 0) :
    ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- A uniform positive lower metric bound on points near a given point.
This follows from compactness of the model's unit sphere, not a
choice of coordinatewise global lower bounds. -/
theorem exists_positive_gram_uniform_lower (g : X → Gram E)
    {U : Set X} (hU : IsOpen U) (hg : ContinuousOn g U)
    {x : X} (hx : x ∈ U) (hpos : ∀ v ≠ 0, 0 < g x v v) :
    ∃ (V : Set X) (c : ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ 0 < c ∧
      ∀ y ∈ V, ∀ v, c * ‖v‖ ^ 2 ≤ g y v v := by
  let T := Metric.sphere (0 : E) 1
  by_cases hT : T.Nonempty
  · have hTc : IsCompact T := isCompact_sphere _ _
    let e : X × E → ℝ := fun z => g z.1 z.2 z.2
    have he : ContinuousOn e (U ×ˢ (univ : Set E)) :=
      ((hg.comp continuousOn_fst (fun _ hz => hz.1)).clm_apply continuousOn_snd).clm_apply continuousOn_snd
    have he0 : Continuous (fun v : E => g x v v) :=
      (continuous_const.clm_apply continuous_id).clm_apply continuous_id
    obtain ⟨v,hv,hm⟩ := hTc.exists_isMinOn hT he0.continuousOn
    have hv0 : v ≠ 0 := by
      intro heq
      have hn : ‖v‖ = 1 := by
        simpa only [T,Metric.mem_sphere,dist_zero_right] using hv
      rw [heq,norm_zero] at hn
      norm_num at hn
    set c := (g x v v)/2
    have hc : 0 < c := div_pos (hpos v hv0) (by norm_num)
    have hcm : c < g x v v := by dsimp [c]; linarith only [hpos v hv0]
    let W := (U ×ˢ (univ : Set E)) ∩ e ⁻¹' Ioi c
    have hWo : IsOpen W := he.isOpen_inter_preimage (hU.prod isOpen_univ) isOpen_Ioi
    have hxT : ({x} : Set X) ×ˢ T ⊆ W := by
      intro z hz
      have hzx : z.1 = x := hz.1
      exact ⟨⟨hzx.symm ▸ hx,mem_univ _⟩, by
        change c < g z.1 z.2 z.2
        rw [hzx]
        exact hcm.trans_le (hm hz.2)⟩
    obtain ⟨V,Z,hVo,_,hVx,hZT,hVZ⟩ := generalized_tube_lemma isCompact_singleton hTc hWo hxT
    have hVU : V ⊆ U := fun y hy =>
      (hVZ (show (y,v) ∈ V ×ˢ Z from ⟨hy,hZT hv⟩)).1.1
    refine ⟨V,c,hVo,hVx rfl,hVU,hc,?_⟩
    intro y hy w
    by_cases hw : w = 0
    · rw [hw,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,map_zero]
    · let w' : E := ‖w‖⁻¹ • w
      have hw' : w' ∈ T := normalized_mem_unitSphere hw
      have hw'' : ‖w‖ • w' = w := by
        dsimp only [w']
        rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw),one_smul]
      have hunit : c < g y w' w' :=
        (hVZ (show (y,w') ∈ V ×ˢ Z from ⟨hy,hZT hw'⟩)).2
      calc
        c * ‖w‖ ^ 2 = ‖w‖ ^ 2 * c := mul_comm _ _
        _ ≤ ‖w‖ ^ 2 * g y w' w' := mul_le_mul_of_nonneg_left hunit.le (sq_nonneg _)
        _ = g y w w := by
          conv_rhs => rw [← hw'']
          simp only [map_smul,smul_apply,smul_eq_mul]
          ring
  · refine ⟨U,1,hU,hx,Subset.rfl,zero_lt_one,?_⟩
    intro y _ v
    have hv : v = 0 := by
      by_contra hn
      exact hT ⟨_,normalized_mem_unitSphere hn⟩
    simp [hv]

#print axioms exists_positive_gram_uniform_lower
end CannasHarness.Smooth.Ch06RiemannianCoordinates
