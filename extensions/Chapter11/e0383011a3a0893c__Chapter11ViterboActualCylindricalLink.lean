import CannasHarness.Chapter11ViterboActualCylinderClamp
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The half-cylinder links the complementary radius-r sphere through
the genuine orthogonal projection and its norm coordinate. The exact
remaining topological input is the fixed-point property for the same
compact cylinder, not an assumed intersection of the original maps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 320000
noncomputable section
open Set Function Filter Topology Metric
open scoped RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualCylindricalLink
open Ch11ViterboActualCylinderClamp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualViterboCylinderInclusion (W : Submodule ℝ E) (e : E) (R : ℝ) :
    C(↥(actualViterboCylinder (W:=W) R),E) :=
  ⟨fun z=>(z.val.1:E)+z.val.2•e,
    (W.subtypeL.continuous.comp (continuous_fst.comp continuous_subtype_val)).add
      ((continuous_snd.comp continuous_subtype_val).smul continuous_const)⟩

theorem actual_viterbo_half_cylinder_links_orthogonal_sphere_of_fixed_point
    (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (e : E) (he : e∈Wᗮ) (heN : ‖e‖=1) (R r : ℝ) (hr : 0<r) (hr' : r<R)
    (hBFP : ∀ F : C(↥(actualViterboCylinder (W:=W) R),↥(actualViterboCylinder (W:=W) R)),
      ∃ q,F q=q)
    (g : C(↥(actualViterboCylinder (W:=W) R),E))
    (hg : EqOn g (actualViterboCylinderInclusion W e R)
      (actualViterboCylinderBoundary (W:=W) R)) :
    ∃ z,g z∈Wᗮ ∧ ‖g z‖=r := by
  let P : E→L[ℝ]W := W.orthogonalProjectionOnto
  let Q := ↥(actualViterboCylinder (W:=W) R)
  let ι := actualViterboCylinderInclusion W e R
  let F : C(Q,W×ℝ) :=
    ⟨fun z=>(P (g z),‖g z-((P (g z):W):E)‖),
      (P.continuous.comp g.continuous).prodMk
        (g.continuous.sub (W.subtypeL.continuous.comp (P.continuous.comp g.continuous))).norm⟩
  have hP0 : P e=0 := W.orthogonalProjectionOnto_eq_zero_iff.mpr he
  have hFF : EqOn F Subtype.val (actualViterboCylinderBoundary (W:=W) R) := by
    intro z hz
    change (P (g z),‖g z-((P (g z):W):E)‖)=z.val
    have hh : g z=(z.val.1:E)+z.val.2•e := hg hz
    have hp : P ((z.val.1:E)+z.val.2•e)=z.val.1 := by
      rw [map_add,map_smul,hP0,smul_zero,add_zero]
      exact W.orthogonalProjectionOnto_mem_subspace_eq_self _ 
    rw [hh,hp]
    refine Prod.ext rfl ?_
    change ‖(z.val.1:E)+z.val.2•e-(z.val.1:E)‖=z.val.2
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg z.property.2.1,heN,mul_one]
  obtain ⟨z,hz⟩ := actual_viterbo_cylinder_hit_of_fixed_point R r hr hr' hBFP F hFF
  have hPb : P (g z)=0 := congrArg Prod.fst hz
  have hN : ‖g z-((P (g z):W):E)‖=r := congrArg Prod.snd hz
  rw [hPb,Submodule.coe_zero,sub_zero] at hN
  exact ⟨z,W.orthogonalProjectionOnto_eq_zero_iff.mp hPb,hN⟩

#print axioms actual_viterbo_half_cylinder_links_orthogonal_sphere_of_fixed_point
end CannasHarness.Smooth.Ch11ViterboActualCylindricalLink
