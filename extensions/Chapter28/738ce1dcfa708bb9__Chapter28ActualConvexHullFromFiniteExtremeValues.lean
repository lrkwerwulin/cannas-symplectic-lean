import Mathlib.Analysis.Convex.Topology
import CannasHarness.Chapter28ActualRangeConeVertexFiniteness
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.LinearMap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1350000
noncomputable section

open Set Function Topology InnerProductSpace
namespace CannasHarness.Chapter28ActualConvexHullFromFiniteExtremeValues
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem quad_convex_defect (x y : E) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 1) :
    ‖a • x+b • y‖^2 + a*b*‖x-y‖^2 = a*‖x‖^2+b*‖y‖^2 := by
  have he : b = 1-a := by linarith
  rw [norm_add_sq_real,norm_sub_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    real_inner_smul_left,real_inner_smul_right]
  rw [he]
  ring

/-- Internal supplier only: take a norm-squared maximum in the
literal maximizing support face. The outer inequality and strict
norm-square defect are both evaluated on the same set P. -/
private theorem support_maximizing_extreme {P : Set E} (hP : IsCompact P) (hNe : P.Nonempty)
    (L : E →L[ℝ] ℝ) :
    ∃ v ∈ originalRangeExtremePoints P, ∀ x ∈ P, L x ≤ L v := by
  obtain ⟨u,hu,hU⟩ := hP.exists_isMaxOn hNe L.continuous.continuousOn
  let F : Set E := P ∩ {x | L x = L u}
  have hF : IsCompact F := hP.inter_right (isClosed_eq L.continuous continuous_const)
  have hFNe : F.Nonempty := ⟨u,hu,rfl⟩
  have hQ : Continuous fun x : E => ‖x‖^2 := continuous_norm.pow 2
  obtain ⟨v,hv,hV⟩ := hF.exists_isMaxOn hFNe hQ.continuousOn
  refine ⟨v,⟨hv.1,?_⟩,fun x hx => (hU hx).trans_eq hv.2.symm⟩
  intro x hx y hy hvSeg
  obtain ⟨a,b,ha,hb,hab,hEq⟩ := hvSeg
  have hVal : a * L x + b * L y = L u := by
    have he := congrArg L hEq
    simp only [map_add,map_smul,smul_eq_mul] at he
    exact he.trans hv.2
  have hId : a * L u + b * L u = L u := by rw [← add_mul,hab,one_mul]
  have hxL : L x = L u := by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne (hU hx) hne) ha
    have hle := mul_le_mul_of_nonneg_left (hU hy) hb.le
    linarith
  have hyL : L y = L u := by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne (hU hy) hne) hb
    have hle := mul_le_mul_of_nonneg_left (hU hx) ha.le
    linarith
  have hxB : ‖x‖^2 ≤ ‖v‖^2 := hV ⟨hx,hxL⟩
  have hyB : ‖y‖^2 ≤ ‖v‖^2 := hV ⟨hy,hyL⟩
  by_cases hxy : x = y
  · rwa [← hxy,← add_smul,hab,one_smul] at hEq
  exfalso
  have hp : 0 < a*b*‖x-y‖^2 :=
    mul_pos (mul_pos ha hb) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) 2)
  have hD := quad_convex_defect x y a b ha.le hb.le hab
  rw [hEq] at hD
  have hB : a*‖x‖^2+b*‖y‖^2 ≤ ‖v‖^2 := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hxB ha.le)
      (mul_le_mul_of_nonneg_left hyB hb.le)
    rwa [← add_mul,hab,one_mul] at h
  linarith

/-- The exact same compact convex set is the hull of its actual
finite extreme-point set. No polyhedral H-presentation is supplied. -/
theorem actualCompactConvex_eq_hull_of_finite_extremeValues (P : Set E) (hComp : IsCompact P)
    (hConv : Convex ℝ P) (hFin : (originalRangeExtremePoints P).Finite) :
    P = convexHull ℝ (originalRangeExtremePoints P) := by
  refine Subset.antisymm ?_ (convexHull_min (fun x hx => hx.1) hConv)
  intro p hp
  by_contra hNot
  let V := originalRangeExtremePoints P
  let K := convexHull ℝ V
  have hKComp : IsCompact K := hFin.isCompact_convexHull ℝ
  have hKConv : Convex ℝ K := convex_convexHull ℝ V
  obtain ⟨v,hv,_⟩ := support_maximizing_extreme hComp ⟨p,hp⟩ 0
  have hKNe : K.Nonempty := ⟨v,subset_convexHull ℝ V hv⟩
  obtain ⟨q,hq,hMin⟩ := exists_norm_eq_iInf_of_complete_convex hKNe hKComp.isComplete hKConv p
  have hProj := (norm_eq_iInf_iff_real_inner_le_zero hKConv hq).mp hMin
  let L : E →L[ℝ] ℝ := innerSL ℝ (p-q)
  obtain ⟨x,hx,hMax⟩ := support_maximizing_extreme hComp ⟨p,hp⟩ L
  have hxK : x ∈ K := subset_convexHull ℝ V hx
  have hX := hProj x hxK
  change L (x-q) ≤ 0 at hX
  rw [map_sub,sub_nonpos] at hX
  have hD : p-q ≠ 0 := by
    intro h
    have he : p = q := sub_eq_zero.mp h
    exact hNot (he.symm ▸ hq)
  have hpQ : 0 < L (p-q) := by
    change 0 < inner ℝ (p-q) (p-q)
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hD) 2
  rw [map_sub,sub_pos] at hpQ
  exact hpQ.not_ge ((hMax p hp).trans hX)

#print axioms actualCompactConvex_eq_hull_of_finite_extremeValues
end CannasHarness.Chapter28ActualConvexHullFromFiniteExtremeValues
