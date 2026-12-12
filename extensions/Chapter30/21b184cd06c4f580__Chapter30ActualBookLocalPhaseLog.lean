import CannasHarness.Chapter30ActualNativeCircleChernComparison

/-! Every actual continuous phase admits a continuous real
lift on an actual smaller neighborhood of each point. A
continuous real exponent in the exact period kernel gives
a genuine locally constant integer correction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle
variable {B : Type*} [TopologicalSpace B]

theorem book_native_phase_exists_local_log
    (U : Set B) (hU : IsOpen U) (q : B→Circle) (hq : ContinuousOn q U)
    (x : B) (hx : x∈U) :
    ∃ (V : Set B),IsOpen V ∧ x∈V ∧ V⊆U ∧
      ∃ ℓ : B→ℝ,ContinuousOn ℓ V ∧ ∀ y∈V,actualBookCircleExp (ℓ y)=q y := by
  obtain ⟨b,hb⟩ := actual_book_circle_exp_surjective (q x)
  let a := b-1/2
  let q' : B→Circle := fun y => q y*(actualBookCircleExp a)⁻¹
  have ha : actualBookCircleExp (b-a)=q' x := by
    apply eq_mul_inv_iff_mul_eq.mpr
    rw [←actual_book_circle_exp_add,sub_add_cancel,hb]
  have hap : b-a=1/2 := by dsimp [a]; ring
  have hN : q' x≠1 := by
    rw [←ha,hap]
    exact actual_book_circle_exp_on_turn_ne_one _ (by change 0<(1:ℝ)/2 ∧ (1:ℝ)/2<1; norm_num)
  have hq' : ContinuousOn q' U := hq.mul continuousOn_const
  have hVn : U∩q' ⁻¹' ({1} : Set Circle)ᶜ ∈𝓝 x :=
    inter_mem (hU.mem_nhds hx) ((hq'.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hN)))
  obtain ⟨V,hVV,hV,hxV⟩ := mem_nhds_iff.mp hVn
  let ℓ : B→ℝ := fun y => a+actualBookCutAngle (q' y)
  refine ⟨V,hV,hxV,fun y hy => (hVV hy).1,ℓ,?_,?_⟩
  · intro y hy
    have hyU : y∈U := (hVV hy).1
    have hyN : q' y≠1 := by simpa using (hVV hy).2
    exact (continuousAt_const.add (((actual_book_cut_angle_smooth_at (q' y) hyN).continuousAt).comp
      (hq'.continuousAt (hU.mem_nhds hyU)))).continuousWithinAt
  · intro y _
    change actualBookCircleExp (a+actualBookCutAngle (q' y))=q y
    rw [actual_book_circle_exp_add,actual_book_exp_cut_angle]
    change actualBookCircleExp a*(q y*(actualBookCircleExp a)⁻¹)=q y
    rw [mul_left_comm,mul_inv_cancel,mul_one]

/-- The selected integer is locally constant because the real
values cannot move by a nonzero integer in a strict unit ball.
Its values away from the actual patch are irrelevant. -/
theorem book_native_period_kernel_locally_constant_integer
    (U : Set B) (hU : IsOpen U) (f : B→ℝ) (hf : ContinuousOn f U)
    (hk : ∀ y∈U,actualBookCircleExp (f y)=1) :
    ∃ n : B→ℤ,(∀ y∈U,(n y:ℝ)=f y) ∧
      ∀ y∈U,n =ᶠ[𝓝 y] fun _ => n y := by
  classical
  let n : B→ℤ := fun y => if hy : y∈U then
    Classical.choose ((actual_book_circle_exp_eq_one_iff (f y)).mp (hk y hy)) else 0
  have hc (y : B) (hy : y∈U) : (n y:ℝ)=f y := by
    dsimp only [n]
    rw [dif_pos hy]
    exact (Classical.choose_spec ((actual_book_circle_exp_eq_one_iff (f y)).mp (hk y hy))).symm
  refine ⟨n,hc,?_⟩
  intro x hx
  have ha : ContinuousAt (fun y => |f y-f x|) x :=
    ((hf.continuousAt (hU.mem_nhds hx)).sub continuousAt_const).abs
  have hi : |f x-f x|∈Iio (1:ℝ) := by
    change |f x-f x|<1
    simp
  have hN : ∀ᶠ y in 𝓝 x,|f y-f x|<1 :=
    ha.preimage_mem_nhds (isOpen_Iio.mem_nhds hi)
  filter_upwards [hN,hU.mem_nhds hx] with y hy hyU
  rw [←hc y hyU,←hc x hx] at hy
  have hL : -1<n y-n x := by exact_mod_cast (abs_lt.mp hy).1
  have hR : n y-n x<1 := by exact_mod_cast (abs_lt.mp hy).2
  change n y=n x
  omega

#print axioms book_native_phase_exists_local_log
#print axioms book_native_period_kernel_locally_constant_integer
end CannasHarness.Smooth.Ch30NativeChern
