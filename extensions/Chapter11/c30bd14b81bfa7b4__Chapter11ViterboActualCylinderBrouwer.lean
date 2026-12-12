import CannasHarness.Chapter11ViterboActualCylindricalLink
import FixedPointTheorems.brouwer

/-! The genuine finite-dimensional half-cylinder meets the
hypotheses of the independently kernel-checked MIT Brouwer source.
This removes the explicit fixed-point input of the geometric
link, without placing any Brouwer axiom in the Cannas project. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology Metric
open scoped RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualCylinderBrouwer
open Ch11ViterboActualCylinderClamp Ch11ViterboActualCylindricalLink

theorem actual_viterbo_compact_cylinder_brouwer
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (R : ℝ) (hR : 0<R)
    (F : C(↥(actualViterboCylinder (W:=W) R),↥(actualViterboCylinder (W:=W) R))) :
    ∃ q,F q=q := by
  have hC : Convex ℝ (actualViterboCylinder (W:=W) R) :=
    (convex_closedBall (0:W) R).prod (convex_Icc (0:ℝ) R)
  have hK : IsCompact (actualViterboCylinder (W:=W) R) :=
    (isCompact_closedBall (0:W) R).prod isCompact_Icc
  have hN : (actualViterboCylinder (W:=W) R).Nonempty :=
    ⟨(0,0),mem_closedBall_self hR.le,left_mem_Icc.mpr hR.le⟩
  exact brouwer_fixed_point _ hC hK hN F

theorem actual_viterbo_half_cylinder_links_orthogonal_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Submodule ℝ E) [W.HasOrthogonalProjection] [FiniteDimensional ℝ W]
    (e : E) (he : e∈Wᗮ) (hN : ‖e‖=1)
    (R r : ℝ) (hr : 0<r) (hr' : r<R)
    (g : C(↥(actualViterboCylinder (W:=W) R),E))
    (hg : EqOn g (actualViterboCylinderInclusion W e R)
      (actualViterboCylinderBoundary (W:=W) R)) :
    ∃ z,g z∈Wᗮ ∧ ‖g z‖=r :=
  actual_viterbo_half_cylinder_links_orthogonal_sphere_of_fixed_point
    W e he hN R r hr hr' (actual_viterbo_compact_cylinder_brouwer R (hr.trans hr')) g hg

#print axioms actual_viterbo_half_cylinder_links_orthogonal_sphere
end CannasHarness.Smooth.Ch11ViterboActualCylinderBrouwer
