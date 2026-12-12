import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Ring

/-! Exact real-affine corner replacement cost, in any real normed
space. This is the actual numerical variation used to rule out a bend
in a constructed globally minimum lifted route. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter28AffineCornerCost
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem corner_left_distance (u v : V) (t : ℝ) (ht : t≤1) :
    dist u (AffineMap.lineMap v u t)=(1-t)*dist u v := by
  rw [dist_eq_norm,AffineMap.lineMap_apply_module]
  have he : u-((1-t)•v+t•u)=(1-t)•(u-v) := by
    simp only [sub_smul,smul_sub,one_smul]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht),dist_eq_norm]

theorem corner_middle_distance (u v w : V) (t : ℝ) (ht : 0≤t) :
    dist (AffineMap.lineMap v u t) (AffineMap.lineMap v w t)=t*dist u w := by
  rw [dist_eq_norm,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module]
  have he : ((1-t)•v+t•u)-((1-t)•v+t•w)=t•(u-w) := by
    simp only [smul_sub]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,dist_eq_norm]

theorem corner_right_distance (v w : V) (t : ℝ) (ht : t≤1) :
    dist (AffineMap.lineMap v w t) w=(1-t)*dist v w := by
  rw [dist_eq_norm,AffineMap.lineMap_apply_module]
  have he : ((1-t)•v+t•w)-w=(1-t)•(v-w) := by
    simp only [sub_smul,smul_sub,one_smul]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht),dist_eq_norm]

theorem corner_replacement_cost (u v w : V) (t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    dist u (AffineMap.lineMap v u t)+
      dist (AffineMap.lineMap v u t) (AffineMap.lineMap v w t)+
      dist (AffineMap.lineMap v w t) w=
      (1-t)*(dist u v+dist v w)+t*dist u w := by
  rw [corner_left_distance u v t ht1,corner_middle_distance u v w t ht0,corner_right_distance v w t ht1]
  ring

end CannasHarness.Chapter28AffineCornerCost
