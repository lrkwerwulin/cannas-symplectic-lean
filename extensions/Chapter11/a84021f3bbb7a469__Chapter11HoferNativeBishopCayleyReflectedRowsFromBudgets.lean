import CannasHarness.Chapter11HoferNativeCRActualPointwiseHalfHolder

/-! Original smooth disks, an actual aligned chart, actual filling
coordinates inside that chart slice, and literal scaled pre-Cayley
first derivatives give the genuine reflected rows on each seam ball.
There is no input of independent reflected rows or their CR equations. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1350000
noncomputable section
open Set Metric Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_Cayley_reflected_rows_from_native_budgets
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hX : IsReebVectorField α X)
    (hJ₀ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (anchor : M) (height : ℝ) (center : P) {s a : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height center)
      (nativeHoferChartAdaptedMatrix α X J anchor ι height center) s a)
    (p : P) (hp : p.1=0) (R d₀ : ℝ)
    (N : NNReal)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
              let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
              Q.source=ball (0:W) s ∧ ContMDiffOn IW IC ∞ Q Q.source ∧ ContMDiffOn IC IW ∞ Q.symm Q.target ∧
              ContinuousOn C Q.source ∧ (∀ z∈Q.source,∀ w : W,C z (C z w)=-w) ∧
              (∀ z∈Q.source,z.2=0→C z=nativeHoferBoundaryStandardJ) ∧
              (∀ y∈ball (0:P) s,Q (y,0)=(height,ι (center+y))))
    (hIm : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ n z,z∈ball p R→z.1≤0→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height n z,nativeHoferBishopCayleyProjection F b ρ n z)
      y∈Q.target ∧ ‖Q.symm y‖≤d₀)
    (hFill : ∀ n z,z∈ball p R→z.1=0→
      F.filling n (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z)-center∈ball (0:P) s)
    (hGrad : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ n z,z∈ball p R→z.1≤0→
        ρ n*‖fderiv ℝ (nativeHoferBishopBeforeCayleyInChart F height Q.symm n)
          (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z)‖≤(N:ℝ)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
    let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
    let f := fun n=>nativeHoferEvenOddExtension (v n)
    (∀ n z,z∈ball p R→z.1=0→(v n z).2=0) ∧
    (∀ n,ContDiffOn ℝ 1 (f n) (ball p R)) ∧
    (∀ n,MapsTo (f n) (ball p R) (closedBall (0:W) d₀)) ∧
    (∀ n z,z∈ball p R→‖fderiv ℝ (f n) z‖≤((2*N:NNReal):ℝ)) ∧
    (∀ n z,z∈ball p R→
      fderiv ℝ (f n) z domainT=nativeHoferCRSharedReflectedCoefficient C (v n) z (fderiv ℝ (f n) z domainS)) := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α X J anchor)
  let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  let w := nativeHoferBishopBeforeCayleyInChart F height Q.symm
  let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
  let f := fun n=>nativeHoferEvenOddExtension (v n)
  let U := ball p R
  have hU : IsOpen U := isOpen_ball
  have hMir : MapsTo nativeHoferSourceMirror U U := fun _ hz=>
    native_hofer_CR_source_mirror_in_fixed_open_window p hp R hz
  obtain ⟨hQs,hFor,hBack,hC,hSq,hStd,hSlice⟩ := hChart
  have hTrace (n : ℕ) (z : P) (hz : z∈U) (hz₀ : z.1=0) : (v n z).2=0 := by
    let y := F.filling n (T n z)-center
    have hy := hFill n z hz hz₀
    have hyQ : (y,0)∈Q.source := by
      rw [hQs,mem_ball_zero_iff,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
      exact mem_ball_zero_iff.mp hy
    have hEq : Q (y,0)=(height,ι (F.filling n (T n z))) := by
      refine (hSlice y hy).trans (congrArg (fun x=>(height,ι x)) ?_)
      dsimp [y]
      abel
    have hEdge := actual_native_cayley_boundary_trace hr (hρ n) (nativeCayleyRadialDir (b n))
      (native_cayley_radial_dir_unit (b n)) (F.projection n) ι (F.filling n) (F.height n)
      (F.boundaryHeight n) (F.boundaryHeight n-height) K (F.filling_image n)
      (F.disk_constant_height n) (F.boundary_filling n) z hz₀
    have ha : F.height n (T n z)-(F.boundaryHeight n-height)=height := hEdge.2.1.trans (by ring)
    have hMap : v n z=Q.symm (Q (y,0)) := by
      change Q.symm (F.height n (T n z)-(F.boundaryHeight n-height),F.projection n (T n z))=_
      rw [ha,show F.projection n (T n z)=ι (F.filling n (T n z)) from hEdge.2.2.1,←hEq]
    rw [hMap,Q.left_inv hyQ]
  have hF (n : ℕ) : ContDiffOn ℝ 1 (f n) U ∧
      ∀ z∈U,fderiv ℝ (f n) z domainT=nativeHoferCRSharedReflectedCoefficient C (v n) z (fderiv ℝ (f n) z domainS) := by
    obtain ⟨hu,ha⟩ := actual_native_bishop_Cayley_smooth_fixed_height_closed_left F hr b ρ height hρ n
    have hLocal := actual_native_cayley_chart_interior_CR α X hX J hJ₂ (F.projection n) (F.height n)
      (F.isOpen_neighborhood n) (F.projection_smooth n) (F.height_smooth n) hr (hρ n)
      (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit (b n)) (F.boundaryHeight n-height)
      (F.roundClosed_subset n) (F.disk_CR n)
    obtain ⟨hF,_,_,_,_,hCR⟩ := actual_native_hofer_smooth_aligned_chart_reflects_native_curve
      α X hX J hJ₀ anchor ι height center q ⟨hQs,hFor,hBack,hC,hSq,hStd⟩
      (nativeHoferBishopCayleyProjection F b ρ n) (nativeHoferBishopCayleyFixedHeight F b ρ height n)
      hU hMir ((ha.of_le (by simp)).mono inter_subset_right) ((hu.of_le (by simp)).mono inter_subset_right)
      (fun z hz=>(hIm n z hz.1 hz.2).1) (hTrace n) (fun z hz=>hLocal z hz.2)
    exact ⟨hF,hCR⟩
  have hK' (n : ℕ) : MapsTo (f n) U (closedBall (0:W) d₀) := by
    intro z hz
    apply mem_closedBall_zero_iff.mpr
    by_cases hn : z.1≤0
    · rw [show f n z=v n z from native_hofer_even_odd_left _ hn]
      exact (hIm n z hz hn).2
    · rw [show f n z=nativeHoferTargetConjugation (v n (nativeHoferSourceMirror z)) from if_neg hn,
        native_hofer_target_conjugation_norm_apply]
      exact (hIm n (nativeHoferSourceMirror z) (hMir hz) (neg_nonpos.mpr (le_of_not_ge hn))).2
  have hW (n : ℕ) (z : P) (hz : z∈U) (hzL : z.1≤0) : DifferentiableAt ℝ (w n) (T n z) := by
    let G := nativeHoferTargetExit (E:=E) anchor
    let x := T n z
    let A₀ := fun y=>F.height n y-(F.boundaryHeight n-height)
    let y := (A₀ x,F.projection n x)
    have hx : x∈F.neighborhood n := F.roundClosed_subset n
      (actual_native_bishop_Cayley_closed_left_maps_true_disk hr (ρ n) (hρ n) (b n) hzL)
    have hy : y∈Q.target := (hIm n z hz hzL).1
    have hy' : G.symm y∈q.chart.target := hy.2
    have hUd := ((F.projection_smooth n x hx).contMDiffAt ((F.isOpen_neighborhood n).mem_nhds hx)).mdifferentiableAt (by simp)
    have hAd := (((F.height_smooth n x hx).contDiffAt ((F.isOpen_neighborhood n).mem_nhds hx)).differentiableAt
      (by simp)).sub_const (F.boundaryHeight n-height)
    have hD := actual_native_hofer_exit_inverse_lift_hasFDerivAt anchor (F.projection n) A₀ x hUd hAd hy.1.2
    have hQ := ((q.smooth_inverse _ hy').contDiffAt (q.chart.open_target.mem_nhds hy')).differentiableAt (by simp)
    change DifferentiableAt ℝ ((q.chart.symm : (ℝ×E)→W) ∘ fun t=>G.symm (A₀ t,F.projection n t)) x
    exact hQ.comp x hD.differentiableAt
  have hG (n : ℕ) : ∀ z∈U,‖fderiv ℝ (f n) z‖≤((2*N:NNReal):ℝ) := by
    apply actual_native_hofer_Cayley_gradient_cap_survives_true_reflection (v n) hU hMir (hF n).1 ((2*N:NNReal):ℝ)
    intro z hz
    simpa only [v,w,nativeHoferBishopActualCayleyInChart,NNReal.coe_mul,NNReal.coe_ofNat] using
      actual_native_hofer_Cayley_pullback_true_gradient_cap hr (hρ n) (nativeCayleyRadialDir (b n))
        (native_cayley_radial_dir_unit (b n)) (w n) z hz.2 N (hW n z hz.1 hz.2) (hGrad n z hz.1 hz.2)
  exact ⟨hTrace, fun n=>(hF n).1,hK',hG,fun n=>(hF n).2⟩

#print axioms actual_native_bishop_Cayley_reflected_rows_from_native_budgets
end CannasHarness.Smooth.Ch11HoferNativeBoundary
