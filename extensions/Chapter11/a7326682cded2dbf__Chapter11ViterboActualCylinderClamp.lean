import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.ContinuousMap.Basic

/-! The actual half-cylinder and its continuous clamp. A
boundary-fixed map of this compact cylinder must hit each chosen
interior target as soon as Brouwer's fixed-point property for
the *same cylinder* is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
open Set Function Filter Topology Metric

namespace CannasHarness.Smooth.Ch11ViterboActualCylinderClamp
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

def actualViterboCylinder (R : ℝ) : Set (W×ℝ) :=
  closedBall (0:W) R×ˢIcc (0:ℝ) R

def actualViterboCylinderBoundary (R : ℝ) : Set ↥(actualViterboCylinder (W:=W) R) :=
  {z | ‖z.val.1‖=R ∨ z.val.2=0 ∨ z.val.2=R}

def actualViterboCylinderClamp (R : ℝ) (z : W×ℝ) : W×ℝ :=
  ((R/max R ‖z.1‖)•z.1,min R (max 0 z.2))

theorem actual_viterbo_cylinder_clamp_continuous (R : ℝ) (hR : 0<R) :
    Continuous (actualViterboCylinderClamp (W:=W) R) := by
  unfold actualViterboCylinderClamp
  have hN (x : W×ℝ) : max R ‖x.1‖≠0 := (hR.trans_le (le_max_left _ _)).ne'
  exact (((continuous_const.div (continuous_const.max continuous_fst.norm) hN).smul
    continuous_fst)).prodMk (continuous_const.min (continuous_const.max continuous_snd))

theorem actual_viterbo_cylinder_clamp_mem (R : ℝ) (hR : 0<R) (z : W×ℝ) :
    actualViterboCylinderClamp R z∈actualViterboCylinder R := by
  rcases z with ⟨w,t⟩
  change ((R/max R ‖w‖)•w)∈closedBall (0:W) R ∧ min R (max 0 t)∈Icc (0:ℝ) R
  refine ⟨?_,le_min hR.le (le_max_left _ _),min_le_left _ _⟩
  rw [mem_closedBall_zero_iff,norm_smul,
    Real.norm_of_nonneg (div_nonneg hR.le ((hR.trans_le (le_max_left _ _)).le))]
  calc
    (R/max R ‖w‖)*‖w‖≤(R/max R ‖w‖)*(max R ‖w‖) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hR.le
        ((hR.trans_le (le_max_left _ _)).le))
    _=R := div_mul_cancel₀ _ (hR.trans_le (le_max_left _ _)).ne'

theorem actual_viterbo_cylinder_clamp_eq_of_mem (R : ℝ) (hR : 0<R) (z : W×ℝ)
    (hz : z∈actualViterboCylinder R) : actualViterboCylinderClamp R z=z := by
  rcases z with ⟨w,t⟩
  have hw : ‖w‖≤R := mem_closedBall_zero_iff.mp hz.1
  have ht : t∈Icc (0:ℝ) R := hz.2
  unfold actualViterboCylinderClamp
  change ((R/max R ‖w‖)•w,min R (max 0 t))=(w,t)
  rw [max_eq_left hw,div_self hR.ne',one_smul,max_eq_right ht.1,min_eq_right ht.2]

theorem actual_viterbo_cylinder_clamp_identity_of_strict_image (R : ℝ) (hR : 0<R) (z : W×ℝ)
    (hw : ‖(actualViterboCylinderClamp R z).1‖<R)
    (ht : 0<(actualViterboCylinderClamp R z).2)
    (ht' : (actualViterboCylinderClamp R z).2<R) :
    actualViterboCylinderClamp R z=z := by
  apply actual_viterbo_cylinder_clamp_eq_of_mem R hR
  rcases z with ⟨w,t⟩
  have hW : ‖w‖≤R := by
    by_contra! h
    change ‖(R/max R ‖w‖)•w‖<R at hw
    rw [max_eq_right h.le,norm_smul,Real.norm_of_nonneg (div_nonneg hR.le (norm_nonneg _)),
      div_mul_cancel₀ _ (hR.trans h).ne'] at hw
    exact (lt_irrefl R) hw
  have hT : 0≤t := by
    by_contra! h
    change 0<min R (max 0 t) at ht
    rw [max_eq_left h.le,min_eq_right hR.le] at ht
    exact (lt_irrefl (0:ℝ)) ht
  have hT' : t≤R := by
    by_contra! h
    change min R (max 0 t)<R at ht'
    rw [max_eq_right hT,min_eq_left h.le] at ht'
    exact (lt_irrefl R) ht'
  exact ⟨mem_closedBall_zero_iff.mpr hW,⟨hT,hT'⟩⟩

theorem actual_viterbo_cylinder_hit_of_fixed_point
    (R r : ℝ) (hr : 0<r) (hr' : r<R)
    (hBFP : ∀ F : C(↥(actualViterboCylinder (W:=W) R),↥(actualViterboCylinder (W:=W) R)),
      ∃ q,F q=q)
    (φ : C(↥(actualViterboCylinder (W:=W) R),W×ℝ))
    (hφ : EqOn φ Subtype.val (actualViterboCylinderBoundary (W:=W) R)) :
    ∃ q,φ q=(0,r) := by
  have hR : 0<R := hr.trans hr'
  let z₀ : W×ℝ := (0,r)
  have hZ : z₀∈actualViterboCylinder R :=
    ⟨mem_closedBall_self hR.le,⟨hr.le,hr'.le⟩⟩
  let z : ↥(actualViterboCylinder (W:=W) R)→W×ℝ := fun q=>q.val+(z₀-φ q)
  have hZc : Continuous z := continuous_subtype_val.add (continuous_const.sub φ.continuous)
  let F : C(↥(actualViterboCylinder (W:=W) R),↥(actualViterboCylinder (W:=W) R)) :=
    ⟨fun q=>⟨actualViterboCylinderClamp R (z q),actual_viterbo_cylinder_clamp_mem R hR (z q)⟩,
      ((actual_viterbo_cylinder_clamp_continuous R hR).comp hZc).subtype_mk _⟩
  obtain ⟨q,hq⟩ := hBFP F
  have hqeq : actualViterboCylinderClamp R (z q)=q.val := congrArg Subtype.val hq
  have hInt : q∉actualViterboCylinderBoundary (W:=W) R := by
    intro h
    have hzt : z q=z₀ := by
      change q.val+(z₀-φ q)=z₀
      rw [hφ h]
      abel
    rw [hzt,actual_viterbo_cylinder_clamp_eq_of_mem R hR z₀ hZ] at hqeq
    have h0 : ‖q.val.1‖=0 := by rw [←hqeq]; exact norm_zero
    have ht : q.val.2=r := by rw [←hqeq]
    rcases h with h|h|h
    · exact hR.ne' (h.symm.trans h0)
    · exact hr.ne' (ht.symm.trans h)
    · exact hr'.ne (ht.symm.trans h)
  have hw : ‖q.val.1‖<R := (mem_closedBall_zero_iff.mp q.property.1).lt_of_ne
    (fun h=>hInt (Or.inl h))
  have ht : 0<q.val.2 := q.property.2.1.lt_of_ne (fun h=>hInt (Or.inr (Or.inl h.symm)))
  have ht' : q.val.2<R := q.property.2.2.lt_of_ne (fun h=>hInt (Or.inr (Or.inr h)))
  have hN : actualViterboCylinderClamp R (z q)=z q :=
    actual_viterbo_cylinder_clamp_identity_of_strict_image R hR (z q)
      (by rwa [hqeq]) (by rwa [hqeq]) (by rwa [hqeq])
  refine ⟨q,?_⟩
  have hE : q.val+(z₀-φ q)=q.val := hN.symm.trans hqeq
  exact (sub_eq_zero.mp (add_left_cancel (hE.trans (add_zero _).symm))).symm

#print axioms actual_viterbo_cylinder_hit_of_fixed_point
end CannasHarness.Smooth.Ch11ViterboActualCylinderClamp
