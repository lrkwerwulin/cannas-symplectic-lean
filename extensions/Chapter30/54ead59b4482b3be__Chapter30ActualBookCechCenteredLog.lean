import CannasHarness.Chapter30ActualBookCircleOpenTurn

/-! The actual smoothness of each given continuous period-one
lift. Moving the already-verified cut by half a turn avoids
any need to assume a smooth branch through the seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B]
local notation "IB" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem book_continuous_period_one_lift_smoothOn
    (u : B→Circle) (f : B→ℝ) (U : Set B) (hU : IsOpen U)
    (hu : ContMDiffOn IB IC ∞ u U) (hf : ContinuousOn f U)
    (h : ∀ x∈U,actualBookCircleExp (f x)=u x) :
    ContMDiffOn IB IR ∞ f U := by
  intro x hx
  let a : ℝ := f x-1/2
  let v : B→Circle := fun y => u y*(actualBookCircleExp a)⁻¹
  have hShift (y : B) (hy : y∈U) : v y=actualBookCircleExp (f y-a) := by
    symm
    apply eq_mul_inv_iff_mul_eq.mpr
    rw [←actual_book_circle_exp_add,sub_add_cancel,h y hy]
  have hax : f x-a=1/2 := by dsimp [a]; ring
  have hvx : v x≠1 := by
    rw [hShift x hx,hax]
    exact actual_book_circle_exp_on_turn_ne_one _ (by change 0<(1:ℝ)/2 ∧ (1:ℝ)/2<1; norm_num)
  have hv : ContMDiffAt IB IC ∞ v x :=
    (hu.contMDiffAt (hU.mem_nhds hx)).mul contMDiffAt_const
  have hg : ContMDiffAt IB IR ∞ (fun y => a+actualBookCutAngle (v y)) x :=
    contMDiffAt_const.add ((actual_book_cut_angle_smooth_at (v x) hvx).comp x hv)
  have hA : ContinuousAt (fun y => f y-a) x :=
    (hf.continuousAt (hU.mem_nhds hx)).sub continuousAt_const
  have hT : ∀ᶠ y in 𝓝 x,f y-a∈actualBookOpenTurn := by
    apply hA.preimage_mem_nhds
    apply isOpen_Ioo.mem_nhds
    rw [hax]
    exact ⟨by norm_num,by norm_num⟩
  have hEq : f =ᶠ[𝓝 x] fun y => a+actualBookCutAngle (v y) := by
    filter_upwards [hU.mem_nhds hx,hT] with y hy hyt
    rw [hShift y hy,actual_book_cut_angle_exp _ hyt]
    ring
  exact (hg.congr_of_eventuallyEq hEq).contMDiffWithinAt

#print axioms book_continuous_period_one_lift_smoothOn
end CannasHarness.Smooth.Ch30NativeChern
