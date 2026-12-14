import CannasHarness.Chapter11HoferNativeBishopSameOriginalCayleySmoothSigned
import CannasHarness.Chapter11HoferNativeBishopCoordinateFirstJetsFromObservation
import CannasHarness.Chapter11HoferNativeBishopInverseTargetActualTangentLimit

/-! Actual height and tangent-bundle jets converge at each genuine
interior point of the same chosen Cayley rows. Do not extend this
claim across their characteristic seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1100000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IF" => 𝓘(ℝ,ℝ×E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {a₀ : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

theorem actual_bounded_Cayley_same_half_native_first_jets_on_left
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (z : P) (hz : z∈nativeHoferCROpenLeft) :
    let v := fun x=>L.v (nativeBishopCayleyHalfScale x)
    let b := fun x=>(L.clampedHalfObservation x).1
    Tendsto (fun n=>L.halfHeight n z) atTop (𝓝 (b z)) ∧
    ∀ e : P,
      Tendsto (fun n=>fderiv ℝ (L.halfHeight n) z e) atTop (𝓝 (fderiv ℝ b z e)) ∧
      Tendsto (fun n=>nativeBubbleDirection (E:=E) (L.halfProjection n) z e)
        atTop (𝓝 (nativeBubbleDirection (E:=E) v z e)) := by
  obtain ⟨W,⟨B⟩,hWU,hWV⟩ := L.actual_same_left_elliptic_window_frozen_threshold
    hr hj hEmb hInj hα hX hJ hJJ hJs z hz
  let v := fun x=>L.v (nativeBishopCayleyHalfScale x)
  let g := L.clampedHalfObservation
  let b := fun x=>(g x).1
  let u := L.halfProjection
  let a := L.halfHeight
  let f := fun n x=>W.chart (a n x,u n x)
  let f₀ := fun x=>W.chart ((g x).1,W.v x)
  let u₀ := fun t=>(W.chart.symm t).2
  let a₁ := fun t=>(W.chart.symm t).1
  let γ := B.domainRadius/32
  have hγ : 0<γ := div_pos B.domain_pos (by norm_num)
  have hObs := B.same_full_window_c1_and_observed_derivatives hj le_rfl
  have hg := ((hObs.1 z (mem_ball_self hγ)).contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_self hγ))).differentiableAt (by norm_num)
  have hD := (hObs.2.2 (γ/2) (half_lt_self hγ)).tendsto_at (mem_closedBall_self (half_pos hγ).le)
  have hd := W.actual_coordinate_first_jets_at_center hg 4
    (fun n x hx=>L.true_half_observed_derivative_cap hr hj n x hx) hD
  have hS : nativeBishopCayleyHalfScale z∈nativeBishopClosedCayleyLeft :=
    (show (nativeBishopCayleyHalfScale z).1<0 from native_bishop_cayley_half_scale_open_left hz).le
  have hVal : Tendsto (fun n=>a n z) atTop (𝓝 (b z)) := by
    change Tendsto (fun n=>L.halfHeight n z) atTop (𝓝 ((L.clampedHalfObservation z).1))
    rw [L.half_observation_eq_g_on_true_left (show z.1≤0 from (show z.1<0 from hz).le)]
    exact continuous_fst.continuousAt.tendsto.comp
      ((L.value_tend ‖nativeBishopCayleyHalfScale z‖).tendsto_at
        ⟨mem_closedBall_zero_iff.mpr le_rfl,hS⟩)
  have hu₀ : ContMDiffOn IF IE ∞ u₀ W.chart.target :=
    contMDiff_snd.comp_contMDiffOn W.smooth_inverse
  have ha₁ : ContDiffOn ℝ ∞ a₁ W.chart.target :=
    (contMDiff_fst.comp_contMDiffOn W.smooth_inverse).contDiffOn
  have hN : ∀ᶠ x in 𝓝 z,x∈ball z W.radius := isOpen_ball.mem_nhds (mem_ball_self W.radius_pos)
  have hU₀ : v=ᶠ[𝓝 z] u₀∘f₀ := by
    filter_upwards [hN] with x hx
    have hLeft : x∈nativeBishopClosedCayleyLeft :=
      (show x.1<0 from hWU (ball_subset_closedBall hx)).le
    have h := W.chart.left_inv (W.limit_true_window x (ball_subset_closedBall hx)).1
    exact (hWV x hLeft).symm.trans (congrArg (fun p : ℝ×M=>p.2) h).symm
  have hA₀ : b=ᶠ[𝓝 z] a₁∘f₀ := by
    filter_upwards [hN] with x hx
    have h := W.chart.left_inv (W.limit_true_window x (ball_subset_closedBall hx)).1
    exact (congrArg (fun p : ℝ×M=>p.1) h).symm
  have hLate : ∀ᶠ n in atTop, f n z∈W.chart.target ∧ DifferentiableAt ℝ (f n) z ∧
      u n=ᶠ[𝓝 z] u₀∘f n ∧ a n=ᶠ[𝓝 z] a₁∘f n := by
    filter_upwards [hd.2.2.1,W.same_true_windows] with n hn hw
    refine ⟨hn.1,hn.2,?_,?_⟩
    · filter_upwards [hN] with x hx
      exact (congrArg (fun p : ℝ×M=>p.2)
        (W.chart.left_inv (hw.2 x (ball_subset_closedBall hx)).1)).symm
    · filter_upwards [hN] with x hx
      exact (congrArg (fun p : ℝ×M=>p.1)
        (W.chart.left_inv (hw.2 x (ball_subset_closedBall hx)).1)).symm
  exact ⟨hVal,fun e=>native_bishop_actual_chart_inverse_true_first_jets W.chart.open_target u₀ a₁ hu₀ ha₁
    f f₀ u a v b z e hd.1 hd.2.1 hU₀ hA₀ hLate hd.2.2.2.1 hd.2.2.2.2⟩

end NativeBishopActualBoundedDepthCayleyC0

#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_bounded_Cayley_same_half_native_first_jets_on_left
end CannasHarness.Smooth.Ch11HoferNativeBubble

