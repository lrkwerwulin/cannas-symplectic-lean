import CannasHarness.Chapter11HoferNativeBishopSameBoundedCayleyInteriorC1

/-! The same actual finite positive-depth selected points survive
as nonzero first jets of the already chosen Cayley limit. There is
no extraction of another subsequence or extension across the seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 900000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel

theorem native_bishop_true_uniform_limit_at_moving_points
    {Y : Type*} [MetricSpace Y] {D : Set P} {x : P}
    (f : ℕ→P→Y) (g : P→Y) (z : ℕ→P) (hx : D∈𝓝 x)
    (hLim : TendstoUniformlyOn f g atTop D) (hg : ContinuousAt g x)
    (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n=>f n (z n)) atTop (𝓝 (g x)) := by
  apply (hg.tendsto.comp hz).congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hz.eventually hx,Metric.tendstoUniformlyOn_iff.mp hLim ε hε] with n hn hv
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact hv (z n) hn

def nativeBishopCayleyDoubleScale : P→L[ℝ]P := (2:ℝ) • ContinuousLinearMap.id ℝ P

theorem native_bishop_cayley_double_scale_open_left {z : P} (hz : z∈nativeHoferCROpenLeft) :
    nativeBishopCayleyDoubleScale z∈nativeHoferCROpenLeft := by
  change z.1<0 at hz
  change 2*z.1<0
  exact mul_neg_of_pos_of_neg (by norm_num) hz

theorem native_bishop_cayley_double_scale_center (d : ℝ) :
    nativeBishopCayleyDoubleScale ((-d,0):P)=((-(2*d),0):P) := by
  apply Prod.ext
  · change 2*(-d)=-(2*d)
    ring
  · change 2*(0:ℝ)=0
    ring

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {a₀ : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

omit [FiniteDimensional ℝ E] [Nontrivial E] [FiniteDimensional ℝ V] in
theorem half_moving_center_tends_to_same_depth
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ) :
    Tendsto L.halfMovingCenter atTop (𝓝 ((-(2*L.d),0):P)) := by
  have ht := nativeBishopCayleyDoubleScale.continuous.continuousAt.tendsto.comp L.center_tend
  rwa [native_bishop_cayley_double_scale_center] at ht

theorem actual_positive_depth_same_original_limit_nonconstant
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hd : 0<L.d) :
    let x : P := ((-L.d,0):P)
    let y : P := ((-(2*L.d),0):P)
    Tendsto (fun n=>fderiv ℝ (fun z=>(L.halfHeight n z,j (L.halfProjection n z))) (L.halfMovingCenter n))
      atTop (𝓝 (fderiv ℝ L.clampedHalfObservation y)) ∧
    (1/32:ℝ)≤‖fderiv ℝ L.clampedHalfObservation y‖ ∧
    ContDiffAt ℝ 1 L.g x ∧ (1/16:ℝ)≤‖fderiv ℝ L.g x‖ ∧
    ∃ z∈nativeHoferCROpenLeft,L.g z≠L.g x := by
  let x : P := (-L.d,0)
  let y : P := (-(2*L.d),0)
  let g := L.clampedHalfObservation
  let f := fun n z=>(L.halfHeight n z,j (L.halfProjection n z))
  have hy : y∈nativeHoferCROpenLeft := show -(2*L.d)<0 from neg_neg_of_pos (mul_pos (by norm_num) hd)
  have hx : x∈nativeHoferCROpenLeft := show -L.d<0 from neg_neg_of_pos hd
  obtain ⟨γ,hγ,_,hg,_,hD⟩ := L.actual_same_strict_left_half_local_C1_operator
    hr hj hEmb hInj hα hX hJ hJJ hJs y hy
  have hC1 : ContDiffAt ℝ 1 g y :=
    (hg y (mem_ball_self hγ)).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hγ))
  have hC : ContinuousAt (fderiv ℝ g) y := by
    have hCD := hg.continuousOn_fderiv_of_isOpen isOpen_ball (by rfl)
    exact (hCD y (mem_ball_self hγ)).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hγ))
  have hMove : Tendsto (fun n=>fderiv ℝ (f n) (L.halfMovingCenter n)) atTop (𝓝 (fderiv ℝ g y)) :=
    native_bishop_true_uniform_limit_at_moving_points (fun n=>fderiv ℝ (f n)) (fderiv ℝ g)
      L.halfMovingCenter (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (half_pos hγ))) ball_subset_closedBall)
      (hD (γ/2) (half_lt_self hγ)) hC L.half_moving_center_tends_to_same_depth
  have hHalf : (1/32:ℝ)≤‖fderiv ℝ g y‖ :=
    ge_of_tendsto' hMove.norm (L.half_moving_center_observation_jet_lower hr hj)
  let s := nativeBishopCayleyDoubleScale
  have hsy : s x=y := native_bishop_cayley_double_scale_center L.d
  have hFull : L.g=ᶠ[𝓝 x] g∘s := by
    filter_upwards [native_hofer_CR_open_left_isOpen.mem_nhds hx] with z hz
    have hsz : s z∈nativeBishopClosedCayleyLeft :=
      (show (s z).1<0 from native_bishop_cayley_double_scale_open_left hz).le
    change L.g z=L.clampedHalfObservation (s z)
    rw [L.half_observation_eq_g_on_true_left hsz]
    exact congrArg L.g (native_bishop_cayley_half_scale_twice z).symm
  have hsCont : ContDiffAt ℝ 1 s x := s.contDiff.contDiffAt
  have hComp : ContDiffAt ℝ 1 L.g x :=
    ((hsy.symm ▸ hC1).comp x hsCont).congr_of_eventuallyEq hFull
  have hDiff : HasFDerivAt L.g ((fderiv ℝ g y).comp s) x := by
    have hDg : HasFDerivAt g (fderiv ℝ g y) (s x) :=
      hsy.symm ▸ (hC1.differentiableAt one_ne_zero).hasFDerivAt
    exact (hDg.comp x s.hasFDerivAt).congr_of_eventuallyEq hFull
  have he : (fderiv ℝ g y).comp s=(2:ℝ) • fderiv ℝ g y := by
    apply ContinuousLinearMap.ext
    intro z
    change (fderiv ℝ g y) ((2:ℝ) • z)=((2:ℝ) • fderiv ℝ g y) z
    rw [map_smul,smul_apply]
  have hNorm : (1/16:ℝ)≤‖fderiv ℝ L.g x‖ := by
    rw [hDiff.fderiv,he,norm_smul]
    norm_num
    linarith only [hHalf]
  refine ⟨hMove,hHalf,hComp,hNorm,?_⟩
  by_contra! hCon
  have hGerm : L.g=ᶠ[𝓝 x] fun _ : P=>L.g x := by
    filter_upwards [native_hofer_CR_open_left_isOpen.mem_nhds hx] with z hz
    exact hCon z hz
  have hDzero : fderiv ℝ L.g x=0 :=
    hGerm.fderiv_eq.trans (fderiv_const_apply _ )
  rw [hDzero,norm_zero] at hNorm
  norm_num at hNorm

end NativeBishopActualBoundedDepthCayleyC0

#print axioms native_bishop_true_uniform_limit_at_moving_points
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_positive_depth_same_original_limit_nonconstant
end CannasHarness.Smooth.Ch11HoferNativeBubble

