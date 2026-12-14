import CannasHarness.Chapter18ActualDiscretePeriodIntegralLift
import CannasHarness.Chapter30ActualBookCircleOpenTurn
import CannasHarness.Chapter29StandardCircleProductManifold

/-! Native standard torus product with the usual stock Circle
charts and genuine period-one covering map. Around every point it
has an actual smooth right inverse, including at the usual seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Function Topology ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18NativePeriodLattice

open Ch30BookCircle CannasHarness.Chapter29StandardCircleProductManifold
abbrev NativePeriodTorusProduct (k l : ℕ) := RealPeriodBlock l × (Fin k → Circle)
abbrev nativePeriodTorusModel (k l : ℕ) :=
  (𝓘(ℝ,RealPeriodBlock l)).prod (𝓘(ℝ,CircleProductModel (Fin k)))
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem bookCircle_exp_fibres_integer (s t : ℝ) :
    actualBookCircleExp s = actualBookCircleExp t ↔ ∃ m : ℤ, s-t=(m:ℝ) := by
  have h : actualBookCircleExp (s-t) * actualBookCircleExp t = actualBookCircleExp s := by
    rw [←actual_book_circle_exp_add,sub_add_cancel]
  rw [←actual_book_circle_exp_eq_one_iff,←h]
  constructor
  · intro hEq
    exact mul_right_cancel (hEq.trans (one_mul (actualBookCircleExp t)).symm)
  · intro hEq
    rw [hEq,one_mul]

/-- Use the literal punctured-circle angle at non-seam points.
At 1, evaluate that same native angle after multiplying by -1
and correct by exactly half a period. Either choice is a global
right inverse, but smoothness is only asserted at the given point. -/
theorem bookCircle_rightInverse_smooth_at (z : Circle) :
    ∃ a : Circle → ℝ, ContMDiffAt IC IR ∞ a z ∧ RightInverse a actualBookCircleExp := by
  by_cases hz : z = 1
  · subst z
    let b : Circle → Circle := fun w => (-1:Circle) * w
    let a : Circle → ℝ := fun w => actualBookCutAngle (b w) - 1/2
    have hb : ContMDiff IC IC ∞ b := contMDiff_const.mul contMDiff_id
    have h1 : b 1 ≠ 1 := by
      change (-1:Circle)*1 ≠ 1
      intro h
      have h' := congrArg (fun w : Circle => (w:ℂ)) h
      norm_num at h'
    have hHalf : actualBookCircleExp (1/2) = (-1:Circle) := by
      unfold actualBookCircleExp
      rw [show (2:ℝ)*Real.pi*(1/2) = Real.pi by ring,actual_circle_exp_pi_is_neg_one]
    refine ⟨a,((actual_book_cut_angle_smooth_at (b 1) h1).comp 1 hb.contMDiffAt).sub
       contMDiffAt_const,?_⟩
    intro w
    apply mul_right_cancel (b := (-1:Circle))
    have hEq : actualBookCircleExp (a w) * actualBookCircleExp (1/2) = b w := by
      rw [←actual_book_circle_exp_add]
      change actualBookCircleExp (actualBookCutAngle (b w) - 1/2 + 1/2) = b w
      rw [sub_add_cancel,actual_book_exp_cut_angle]
    rw [hHalf] at hEq
    rw [hEq]
    exact mul_comm _ _
  · exact ⟨actualBookCutAngle,actual_book_cut_angle_smooth_at z hz,actual_book_exp_cut_angle⟩

def nativePeriodTorusParameter {k l : ℕ} (x : box k l) : NativePeriodTorusProduct k l :=
  (x.2,fun i => actualBookCircleExp (x.1 i))

theorem nativePeriodTorusParameter_fibres {k l : ℕ} (s t : box k l) :
    nativePeriodTorusParameter s = nativePeriodTorusParameter t ↔ IsIntegerBlock (s-t) := by
  classical
  constructor
  · intro h
    have he (i : Fin k) : actualBookCircleExp (s.1 i) = actualBookCircleExp (t.1 i) :=
      congrFun (congrArg Prod.snd h) i
    choose v hv using (fun i => (bookCircle_exp_fibres_integer (s.1 i) (t.1 i)).mp (he i))
    have h2 : s.2=t.2 := congrArg Prod.fst h
    exact ⟨v,Prod.ext (funext hv) (sub_eq_zero.mpr h2)⟩
  · rintro ⟨v,hv⟩
    have h2 : s.2-t.2=0 := congrArg Prod.snd hv
    apply Prod.ext (sub_eq_zero.mp h2)
    funext i
    exact (bookCircle_exp_fibres_integer (s.1 i) (t.1 i)).mpr
      ⟨v i,congrFun (congrArg Prod.fst hv) i⟩

theorem nativePeriodTorusParameter_contMDiff {k l : ℕ} :
    letI := standardCircleProductChartedSpace (Fin k)
    ContMDiff 𝓘(ℝ,box k l) (nativePeriodTorusModel k l) ∞
      (nativePeriodTorusParameter : box k l → NativePeriodTorusProduct k l) := by
  letI := standardCircleProductChartedSpace (Fin k)
  let e := (ContinuousLinearMap.fst ℝ (RealPeriodBlock k) (RealPeriodBlock l))
  let f := (ContinuousLinearMap.snd ℝ (RealPeriodBlock k) (RealPeriodBlock l))
  have hP (i : Fin k) : ContMDiff 𝓘(ℝ,box k l) IC ∞
      (fun x : box k l => actualBookCircleExp (x.1 i)) :=
    actual_book_circle_exp_smooth.comp ((contDiff_apply ℝ ℝ (n := ∞) i).contMDiff.comp
      e.contDiff.contMDiff)
  exact f.contDiff.contMDiff.prodMk (standardCircleProduct_contMDiff_of_coords
    (Fin k) 𝓘(ℝ,box k l) (fun (x : box k l) i => actualBookCircleExp (x.1 i)) hP)

/-- For each point of the actual standard product, assemble
independent smooth native angle branches with the real coordinates
left unchanged. No choice of global smooth inverse is asserted. -/
theorem nativePeriodTorusParameter_smooth_rightInverseAt {k l : ℕ}
    (z : NativePeriodTorusProduct k l) :
    letI := standardCircleProductChartedSpace (Fin k)
    ∃ s : NativePeriodTorusProduct k l → box k l,
      ContMDiffAt (nativePeriodTorusModel k l) 𝓘(ℝ,box k l) ∞ s z ∧
      RightInverse s nativePeriodTorusParameter := by
  classical
  letI := standardCircleProductChartedSpace (Fin k)
  choose a ha using (fun i : Fin k => bookCircle_rightInverse_smooth_at (z.2 i))
  let s : NativePeriodTorusProduct k l → box k l := fun y => (fun i => a i (y.2 i),y.1)
  have hs : ContMDiffAt (nativePeriodTorusModel k l) 𝓘(ℝ,RealPeriodBlock k) ∞ (fun y => (s y).1) z := by
    apply contMDiffAt_pi_space.mpr
    intro i
    exact (ha i).1.comp z (((standardCircleProduct_eval_contMDiff (Fin k) i).comp
      contMDiff_snd).contMDiffAt)
  refine ⟨s,hs.prodMk_space contMDiff_fst.contMDiffAt,?_⟩
  intro y
  exact Prod.ext rfl (funext (fun i => (ha i).2 (y.2 i)))

#print axioms bookCircle_exp_fibres_integer
#print axioms bookCircle_rightInverse_smooth_at
#print axioms nativePeriodTorusParameter_fibres
#print axioms nativePeriodTorusParameter_contMDiff
#print axioms nativePeriodTorusParameter_smooth_rightInverseAt
end CannasHarness.Smooth.Ch18NativePeriodLattice
