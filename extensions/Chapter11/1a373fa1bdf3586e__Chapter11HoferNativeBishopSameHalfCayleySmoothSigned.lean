import CannasHarness.Chapter11HoferNativeBishopSamePositiveDepthOriginalJet
import CannasHarness.Chapter11HoferNativeBishopTrueInverseChartSmoothAt

/-! The actual already fixed bounded Cayley limit is smoothly
pseudoholomorphic on each true strict-left half-speed germ. No
claim on the seam or on a global common target chart is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 1150000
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
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {a₀ : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

theorem actual_bounded_Cayley_same_half_native_smooth_signed_at
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (x : P) (hx : x∈nativeHoferCROpenLeft) :
    let u := fun z=>L.v (nativeBishopCayleyHalfScale z)
    let a := fun z=>(L.clampedHalfObservation z).1
    ContDiffAt ℝ ∞ L.clampedHalfObservation x ∧
    ContMDiffAt IP IC ∞ (fun z=>(a z,u z)) x ∧
    CylindricalCRAt α X (J (u x)) u a x := by
  obtain ⟨W,⟨B⟩,_,hWV⟩ := L.actual_same_left_elliptic_window_frozen_threshold
    hr hj hEmb hInj hα hX hJ hJJ hJs x hx
  let g := L.clampedHalfObservation
  let a := fun z=>(g z).1
  let u := fun z=>L.v (nativeBishopCayleyHalfScale z)
  let t := fun z=>W.chart (a z,u z)
  let t₀ := fun z=>W.chart (a z,W.v z)
  let A := nativeBishopActualChartCylindricalJ α X J W.chart
  have hU : u=ᶠ[𝓝 x] W.v := by
    filter_upwards [native_hofer_CR_open_left_isOpen.mem_nhds hx] with z hz
    exact (hWV z (show z.1≤0 from (show z.1<0 from hz).le)).symm
  have hP : (fun z=>(a z,u z))=ᶠ[𝓝 x] (fun z=>(a z,W.v z)) := hU.mono fun z hz=>
    congrArg (fun p=>(a z,p)) hz
  have hT : t=ᶠ[𝓝 x] t₀ := hP.mono fun _ hz=>congrArg W.chart hz
  obtain ⟨hG,hN₀⟩ := B.true_observation_native_smooth_at_same_center hj le_rfl
  have hN : ContMDiffAt IP IC ∞ (fun z=>(a z,u z)) x := hN₀.congr_of_eventuallyEq hP
  have hDa : DifferentiableAt ℝ a x := (contDiff_fst.contDiffAt.comp x hG).differentiableAt (by simp)
  have hDu : MDifferentiableAt IP IE u x :=
    (contMDiff_snd.contMDiffAt.comp x hN).mdifferentiableAt (by simp)
  have hSrc : (a x,u x)∈W.chart.source := by
    rw [hU.eq_of_nhds]
    exact W.anchor_source
  obtain ⟨_,_,_,_,hC⟩ := B.same_real_chart_local_C1_limit le_rfl
  have hδ : 0<B.domainRadius/32 := div_pos B.domain_pos (by norm_num)
  have hc : fderiv ℝ t x domainT=A (t x) (fderiv ℝ t x domainS) := by
    rw [hT.fderiv_eq,hT.eq_of_nhds]
    exact hC x (mem_ball_self hδ)
  exact ⟨hG,hN,(actual_native_bishop_signed_CR_in_actual_projected_target
    α X hX J hJ W.chart W.smooth_forward W.smooth_inverse u a x hDu hDa hSrc).2.2.mpr hc⟩

theorem actual_bounded_Cayley_same_half_native_smooth_signed
    (L : NativeBishopActualBoundedDepthCayleyC0 F j a₀ S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target) :
    let u := fun z=>L.v (nativeBishopCayleyHalfScale z)
    let a := fun z=>(L.clampedHalfObservation z).1
    ContDiffOn ℝ ∞ L.clampedHalfObservation nativeHoferCROpenLeft ∧
    ContMDiffOn IP IC ∞ (fun z=>(a z,u z)) nativeHoferCROpenLeft ∧
    ∀ z∈nativeHoferCROpenLeft,CylindricalCRAt α X (J (u z)) u a z := by
  have h z hz := L.actual_bounded_Cayley_same_half_native_smooth_signed_at
    hr hj hEmb hInj hα hX hJ hJJ hJs z hz
  exact ⟨fun z hz=>(h z hz).1.contDiffWithinAt,
    fun z hz=>(h z hz).2.1.contMDiffWithinAt,fun z hz=>(h z hz).2.2⟩

end NativeBishopActualBoundedDepthCayleyC0

#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_bounded_Cayley_same_half_native_smooth_signed_at
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_bounded_Cayley_same_half_native_smooth_signed
end CannasHarness.Smooth.Ch11HoferNativeBubble

