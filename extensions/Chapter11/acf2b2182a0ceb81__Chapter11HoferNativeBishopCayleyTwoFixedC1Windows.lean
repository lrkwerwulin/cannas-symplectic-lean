import CannasHarness.Chapter11HoferNativeBishopCayleyActualGradientTransfer
import CannasHarness.Chapter11HoferNativeSmoothAlignedChartCRBridge

/-! The two windows are restrictions of the same actual Bishop disks
in their true Cayley source coordinates and one fixed actual aligned
target chart. Eventual scaled pre-Cayley gradients suffice for one
real common subsequence; the uniform trace/chart locality remains
explicit. No free choice of a substitute curve or limiting jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Metric Filter Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "O" => W→L[ℝ]W
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

def nativeHoferBishopBeforeCayleyInChart
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (height : ℝ) (Q : (ℝ×M)→W)
    (n : ℕ) (x : P) : W := Q (F.height n x-(F.boundaryHeight n-height),F.projection n x)

def nativeHoferBishopActualCayleyInChart
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (height : ℝ) (Q : (ℝ×M)→W)
    (b : ℕ→P) (ρ : ℕ→ℝ) (n : ℕ) : P→W :=
  nativeHoferBishopBeforeCayleyInChart F height Q n∘nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))

theorem actual_native_bishop_Cayley_two_real_windows_common_C1
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hX : IsReebVectorField α X)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (anchor : M) (height : ℝ) (center : P) {u a : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height center)
      (nativeHoferChartAdaptedMatrix α X J anchor ι height center) u a)
    (p₁ p₂ : P) (hp₁ : p₁.1=0) (hp₂ : p₂.1=0)
    (R₁ R₂ : ℝ) (hR₁ : 0<R₁) (hR₂ : 0<R₂) (compactRadius : ℝ) (hBuffer : compactRadius<u)
    (B M₁ D₂ : NNReal)
    (hSize₁ : (M₁:ℝ)*((2*B:NNReal):ℝ)*R₁≤(1/4:ℝ))
    (hSize₂ : (M₁:ℝ)*((2*B:NNReal):ℝ)*R₂≤(1/4:ℝ))
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
              let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
              Q.source=ball (0:W) u ∧ ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target ∧
              ContDiffOn ℝ ∞ C Q.source ∧ (∀ z∈Q.source,∀ w : W,C z (C z w)=-w) ∧
              (∀ z∈Q.source,z.2=0→C z=nativeHoferBoundaryStandardJ))
    (hTarget : let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
      ∀ (side : Bool) y,y∈ball (0:W) u→
      ‖fderiv ℝ (nativeHoferCRTargetSide C side) y‖≤(M₁:ℝ) ∧
      ∀ w : W,‖fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide C side)) y w‖≤(D₂:ℝ)*‖w‖)
    (hIm : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let U := ball p₁ R₁∪ball p₂ R₂
      ∀ n z,z∈U∩nativeHoferCRClosedLeft→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height n z,nativeHoferBishopCayleyProjection F b ρ n z)
      y∈Q.target ∧ ‖Q.symm y‖≤compactRadius)
    (hSlice : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ n z,z∈ball p₁ R₁∪ball p₂ R₂→z.1=0→
      ∃ s : P,(s,0)∈Q.source ∧ Q (s,0)=(height,ι (F.filling n
        (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z))))
    (hGradTail : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ᶠ n in atTop,∀ z∈(ball p₁ R₁∪ball p₂ R₂)∩nativeHoferCRClosedLeft,
        ρ n*‖fderiv ℝ (nativeHoferBishopBeforeCayleyInChart F height Q.symm n)
          (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z)‖≤(B:ℝ)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
    let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
    let f := fun n=>nativeHoferEvenOddExtension (v n)
    ∃ (σ : ℕ→ℕ) (g : P→W) (D : P→L),
      NativeHoferCRTwoWindowC1Limit p₁ p₂ (R₁/128) (R₂/128) (closedBall (0:W) compactRadius) (2*B) f σ g D ∧
      EqOn (nativeHoferEvenOddExtension g) g (closedBall p₁ (R₁/128)∪closedBall p₂ (R₂/128)) ∧
      (∀ z∈closedBall p₁ (R₁/128)∪closedBall p₂ (R₂/128),z.1=0→(g z).2=0) ∧
      (∀ z∈ball p₁ (R₁/128)∪ball p₂ (R₂/128),
        fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient C g z (fderiv ℝ g z domainS)) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
  let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  let w := nativeHoferBishopBeforeCayleyInChart F height Q.symm
  let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
  let f := fun n=>nativeHoferEvenOddExtension (v n)
  let U := ball p₁ R₁∪ball p₂ R₂
  let A := U∩nativeHoferCRClosedLeft
  let K' := closedBall (0:W) compactRadius
  let N := (2*B:NNReal)
  have hU : IsOpen U := isOpen_ball.union isOpen_ball
  have hMir : MapsTo nativeHoferSourceMirror U U := by
    intro z hz
    exact hz.elim (fun h=>Or.inl (native_hofer_CR_source_mirror_in_fixed_open_window p₁ hp₁ R₁ h))
      (fun h=>Or.inr (native_hofer_CR_source_mirror_in_fixed_open_window p₂ hp₂ R₂ h))
  obtain ⟨hQs,hFor,hBack,hC,hSq,hStd⟩ := hChart
  have hTrace (n : ℕ) (z : P) (hz : z∈U) (hz₀ : z.1=0) : (v n z).2=0 := by
    obtain ⟨s,hs,hEq⟩ := hSlice n z hz hz₀
    have hEdge := actual_native_cayley_boundary_trace hr (hρ n) (nativeCayleyRadialDir (b n))
      (native_cayley_radial_dir_unit (b n)) (F.projection n) ι (F.filling n) (F.height n)
      (F.boundaryHeight n) (F.boundaryHeight n-height) K (F.filling_image n)
      (F.disk_constant_height n) (F.boundary_filling n) z hz₀
    have ha : F.height n (T n z)-(F.boundaryHeight n-height)=height := hEdge.2.1.trans (by ring)
    have hMap : v n z=Q.symm (Q (s,0)) := by
      change Q.symm (F.height n (T n z)-(F.boundaryHeight n-height),F.projection n (T n z))=_
      rw [ha,show F.projection n (T n z)=ι (F.filling n (T n z)) from hEdge.2.2.1,←hEq]
    rw [hMap,Q.left_inv hs]
  have hF (n : ℕ) : ContDiffOn ℝ 1 (f n) U ∧ MapsTo (f n) U (ball (0:W) u) ∧
      ∀ z∈U,fderiv ℝ (f n) z domainT=nativeHoferCRSharedReflectedCoefficient C (v n) z (fderiv ℝ (f n) z domainS) := by
    obtain ⟨hu,ha⟩ := actual_native_bishop_Cayley_smooth_fixed_height_closed_left F hr b ρ height hρ n
    have hLocal := actual_native_cayley_chart_interior_CR α X hX J hJ₂ (F.projection n) (F.height n)
      (F.isOpen_neighborhood n) (F.projection_smooth n) (F.height_smooth n) hr (hρ n)
      (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit (b n)) (F.boundaryHeight n-height)
      (F.roundClosed_subset n) (F.disk_CR n)
    obtain ⟨hF,hI,_,_,_,hCR⟩ := actual_native_hofer_smooth_aligned_chart_reflects_native_curve
      α X hX J hJ₀ anchor ι height center q ⟨hQs,hFor,hBack,hC.continuousOn,hSq,hStd⟩
      (nativeHoferBishopCayleyProjection F b ρ n) (nativeHoferBishopCayleyFixedHeight F b ρ height n)
      hU hMir ((ha.of_le (by simp)).mono inter_subset_right) ((hu.of_le (by simp)).mono inter_subset_right)
      (fun z hz=>(hIm n z hz).1) (hTrace n) (fun z hz=>hLocal z hz.2)
    exact ⟨hF,hQs ▸ hI,hCR⟩
  have hK' (n : ℕ) : MapsTo (f n) U K' := by
    intro z hz
    apply mem_closedBall_zero_iff.mpr
    by_cases hn : z.1≤0
    · rw [show f n z=v n z from native_hofer_even_odd_left _ hn]
      exact (hIm n z ⟨hz,hn⟩).2
    · rw [show f n z=nativeHoferTargetConjugation (v n (nativeHoferSourceMirror z)) from if_neg hn,
        native_hofer_target_conjugation_norm_apply]
      exact (hIm n (nativeHoferSourceMirror z) ⟨hMir hz,neg_nonpos.mpr (le_of_not_ge hn)⟩).2
  have hW (n : ℕ) (z : P) (hz : z∈A) : DifferentiableAt ℝ (w n) (T n z) := by
    let G := nativeHoferTargetExit (E:=E) anchor
    let x := T n z
    let A₀ := fun y=>F.height n y-(F.boundaryHeight n-height)
    let y := (A₀ x,F.projection n x)
    have hx : x∈F.neighborhood n := F.roundClosed_subset n
      (actual_native_bishop_Cayley_closed_left_maps_true_disk hr (ρ n) (hρ n) (b n) hz.2)
    have hy : y∈Q.target := (hIm n z hz).1
    have hy' : G.symm y∈q.chart.target := hy.2
    have hUd := ((F.projection_smooth n x hx).contMDiffAt ((F.isOpen_neighborhood n).mem_nhds hx)).mdifferentiableAt (by simp)
    have hAd := (((F.height_smooth n x hx).contDiffAt ((F.isOpen_neighborhood n).mem_nhds hx)).differentiableAt
      (by simp)).sub_const (F.boundaryHeight n-height)
    have hD := actual_native_hofer_exit_inverse_lift_hasFDerivAt anchor (F.projection n) A₀ x hUd hAd hy.1.2
    have hQ := ((q.smooth_inverse _ hy').contDiffAt (q.chart.open_target.mem_nhds hy')).differentiableAt (by simp)
    change DifferentiableAt ℝ ((q.chart.symm : (ℝ×E)→W) ∘ fun t=>G.symm (A₀ t,F.projection n t)) x
    exact hQ.comp x hD.differentiableAt
  obtain ⟨n₀,hn₀⟩ := Filter.eventually_atTop.mp hGradTail
  have hG (n : ℕ) (hn : n₀≤n) : ∀ z∈U,‖fderiv ℝ (f n) z‖≤(N:ℝ) := by
    apply actual_native_hofer_Cayley_gradient_cap_survives_true_reflection (v n) hU hMir (hF n).1 (N:ℝ)
    intro z hz
    simpa only [N,v,w,nativeHoferBishopActualCayleyInChart,NNReal.coe_mul,NNReal.coe_ofNat] using
      actual_native_hofer_Cayley_pullback_true_gradient_cap hr (hρ n) (nativeCayleyRadialDir (b n))
        (native_cayley_radial_dir_unit (b n)) (w n) z hz.2 B (hW n z hz) (hn₀ n hn z hz)
  let f' := fun n=>f (n+n₀)
  have hClose (p : P) (R : ℝ) (hR : 0<R) (hB : ball p R⊆U) : closedBall p (R/128)⊆U :=
    (closedBall_subset_ball (by linarith)).trans hB
  have hStd' : ∀ y∈ball (0:W) u,y.2=0→C y=nativeHoferBoundaryStandardJ := fun y hy=>hStd y (hQs.symm ▸ hy)
  have hE (p : P) (hp : p.1=0) (R : ℝ) (hR : 0<R) (hB : ball p R⊆U)
      (hS : (M₁:ℝ)*(N:ℝ)*R≤(1/4:ℝ)) (τ : ℕ→ℕ) :
      ∃ (φ : ℕ→ℕ) (g : P→W) (D : P→L),NativeHoferCRFixedWindowC1Limit p (R/128) K' N (f'∘τ) φ g D := by
    exact actual_native_hofer_CR_pointwise_family_fixed_window_C1_extraction p hp R hR
      (fun _=>C) (fun k=>v (τ k+n₀)) hU hB u (fun _=>hQs ▸ hC) (fun _=>hStd')
      (fun k=>hTrace (τ k+n₀)) (fun k=>(hF (τ k+n₀)).1) (fun k=>(hF (τ k+n₀)).2.1)
      M₁ N D₂ hS (fun k z hz=>hG (τ k+n₀) (Nat.le_add_left _ _) z (hB hz)) (fun _=>hTarget)
      (fun k z hz=>(hF (τ k+n₀)).2.2 z (hB hz)) K' (isCompact_closedBall (0:W) compactRadius)
      (fun k=>(hK' (τ k+n₀)).mono_left (hClose p R hR hB))
  obtain ⟨τ,g,D,h⟩ := native_hofer_CR_one_strict_subsequence_compatible_two_windows
    p₁ p₂ (R₁/128) (R₂/128) K' N f'
    (hE p₁ hp₁ R₁ hR₁ subset_union_left hSize₁ id)
    (fun φ _=>hE p₂ hp₂ R₂ hR₂ subset_union_right hSize₂ φ)
  let σ := fun n=>τ n+n₀
  have hσ : StrictMono σ := fun _ _ ht=>Nat.add_lt_add_right (h.first.strict_subsequence ht) _
  have hRebase (p : P) (γ : ℝ)
      (hL : NativeHoferCRFixedWindowC1Limit p γ K' N f' τ g D) :
      NativeHoferCRFixedWindowC1Limit p γ K' N f σ g D :=
    ⟨hσ,hL.values_continuous,hL.derivatives_continuous,hL.values_in_range,hL.derivatives_bounded,
      hL.values_uniform,hL.derivatives_uniform,hL.has_derivative,hL.c1⟩
  have hL := hRebase p₁ (R₁/128) h.first
  have hRight := hRebase p₂ (R₂/128) h.second
  have hC₁ := hClose p₁ R₁ hR₁ subset_union_left
  have hC₂ := hClose p₂ R₂ hR₂ subset_union_right
  obtain ⟨hTL,hRL⟩ := hL.actual_reflection_and_real_trace hp₁ (fun k z hz=>hTrace k z (hC₁ hz))
  obtain ⟨hTR,hRR⟩ := hRight.actual_reflection_and_real_trace hp₂ (fun k z hz=>hTrace k z (hC₂ hz))
  have hCL := hL.original_CR_of_fixed_target_coefficient hp₁ (fun n=>(hK' n).mono_left hC₁)
    C isOpen_ball (closedBall_subset_ball hBuffer) (hQs ▸ hC.continuousOn)
    (fun k z hz=>(hF k).2.2 z (hC₁ (ball_subset_closedBall hz)))
  have hCR := hRight.original_CR_of_fixed_target_coefficient hp₂ (fun n=>(hK' n).mono_left hC₂)
    C isOpen_ball (closedBall_subset_ball hBuffer) (hQs ▸ hC.continuousOn)
    (fun k z hz=>(hF k).2.2 z (hC₂ (ball_subset_closedBall hz)))
  exact ⟨σ,g,D,⟨hL,hRight,h.one_value_limit,h.one_derivative_limit,h.actual_union_derivative,h.actual_union_c1⟩,
    fun _ hz=>hz.elim (fun hy=>hRL hy) (fun hy=>hRR hy),fun z hz=>hz.elim (hTL z) (hTR z),
    fun z hz=>hz.elim (hCL z) (hCR z)⟩

#print axioms actual_native_bishop_Cayley_two_real_windows_common_C1
end CannasHarness.Smooth.Ch11HoferNativeBoundary
