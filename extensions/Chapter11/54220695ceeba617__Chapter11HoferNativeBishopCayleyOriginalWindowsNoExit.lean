import CannasHarness.Chapter11HoferNativeClosedLeftChartStayRadius

/-! For the actual original disks, conditional pre-Cayley first-jet
bounds transfer to the actual chart inverse only where it exists.
One real seam seed per window plus a strict common target buffer
therefore supplies the chart range on the whole smaller closed left
window, and discharges the speed domain condition there. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24500000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set Metric Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_Cayley_closed_left_windows_from_actual_seam_seeds
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (anchor : M) (height : ℝ) (center : P) {s a : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α X J anchor ι height center)
      (nativeHoferChartAdaptedMatrix α X J anchor ι height center) s a)
    (δ : ℝ) (hδ : δ<s)
    (hSource : (q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source=ball (0:W) s)
    (p : ℕ→P) (hp : ∀ i,(p i).1=0) (R m : ℕ→ℝ)
    (hR : ∀ i,0<R i) (hm : ∀ i,m i<δ) (N : ℕ→NNReal)
    (hSeed : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ i n,let z := p i
        let y := (nativeHoferBishopCayleyFixedHeight F b ρ height n z,nativeHoferBishopCayleyProjection F b ρ n z)
        y∈Q.target ∧ ‖Q.symm y‖≤m i)
    (hConditional : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ∀ i n z,z∈closedBall (p i) (R i)→z.1≤0→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height n z,nativeHoferBishopCayleyProjection F b ρ n z)
      y∈Q.target→
        ρ n*‖fderiv ℝ (nativeHoferBishopBeforeCayleyInChart F height Q.symm n)
          (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z)‖≤(N i:ℝ)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let ε := fun i=>nativeHoferChartStayRadius (R i) (m i) δ (2*(N i:ℝ))
    (∀ i,0<ε i ∧ ε i≤R i) ∧
    (∀ i n z,z∈closedBall (p i) (ε i)→z.1≤0→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height n z,nativeHoferBishopCayleyProjection F b ρ n z)
      y∈Q.target ∧ ‖Q.symm y‖≤m i+2*(N i:ℝ)*dist z (p i) ∧ ‖Q.symm y‖<δ ∧
        ρ n*‖fderiv ℝ (nativeHoferBishopBeforeCayleyInChart F height Q.symm n)
          (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z)‖≤(N i:ℝ)) := by
  let G := nativeHoferTargetExit (E:=E) anchor
  let Q := q.chart.trans G
  let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  let w := nativeHoferBishopBeforeCayleyInChart F height Q.symm
  let y := fun n z=>(nativeHoferBishopCayleyFixedHeight F b ρ height n z,nativeHoferBishopCayleyProjection F b ρ n z)
  let ε := fun i=>nativeHoferChartStayRadius (R i) (m i) δ (2*(N i:ℝ))
  have hClosed : closedBall (0:W) δ⊆Q.source := hSource.symm ▸ closedBall_subset_ball hδ
  have hCont (n : ℕ) : ContinuousOn (y n) {z : P|z.1≤0} := by
    obtain ⟨hu,ha⟩ := actual_native_bishop_Cayley_smooth_fixed_height_closed_left F hr b ρ height hρ n
    exact ha.continuousOn.prodMk hu.continuousOn
  have hBefore (n : ℕ) (z : P) (hz : z.1≤0) (hTrue : y n z∈Q.target) :
      DifferentiableAt ℝ (w n) (T n z) := by
    let x := T n z
    let A₀ := fun y=>F.height n y-(F.boundaryHeight n-height)
    let v := (A₀ x,F.projection n x)
    have hx : x∈F.neighborhood n := F.roundClosed_subset n
      (actual_native_bishop_Cayley_closed_left_maps_true_disk hr (ρ n) (hρ n) (b n) hz)
    have hv : v∈Q.target := hTrue
    have hv' : G.symm v∈q.chart.target := hv.2
    have hUd := ((F.projection_smooth n x hx).contMDiffAt ((F.isOpen_neighborhood n).mem_nhds hx)).mdifferentiableAt (by simp)
    have hAd := (((F.height_smooth n x hx).contDiffAt ((F.isOpen_neighborhood n).mem_nhds hx)).differentiableAt
      (by simp)).sub_const (F.boundaryHeight n-height)
    have hD := actual_native_hofer_exit_inverse_lift_hasFDerivAt anchor (F.projection n) A₀ x hUd hAd hv.1.2
    have hQ := ((q.smooth_inverse _ hv').contDiffAt (q.chart.open_target.mem_nhds hv')).differentiableAt (by simp)
    change DifferentiableAt ℝ ((q.chart.symm : (ℝ×E)→W) ∘ fun t=>G.symm (A₀ t,F.projection n t)) x
    exact hQ.comp x hD.differentiableAt
  have hDif (i n : ℕ) (z : P) (hz : z∈closedBall (p i) (R i)) (hL : z.1≤0) (hTrue : y n z∈Q.target) :
      DifferentiableAt ℝ (Q.symm∘y n) z ∧ ‖fderiv ℝ (Q.symm∘y n) z‖≤2*(N i:ℝ) :=
    actual_native_hofer_Cayley_pullback_true_gradient_cap hr (hρ n) (nativeCayleyRadialDir (b n))
      (native_cayley_radial_dir_unit (b n)) (w n) z hL (N i) (hBefore n z hL hTrue)
      (hConditional i n z hz hL hTrue)
  have hLocal (i n : ℕ) :=
    actual_native_hofer_true_closed_left_chart_stay Q (y n) (hCont n) (p i) (hp i) (R i) (m i) δ (2*(N i:ℝ))
      (hR i) (hm i) (by positivity) hClosed (hSeed i n).1 (hSeed i n).2 (hDif i n)
  refine ⟨fun i=>⟨(hLocal i 0).1,(hLocal i 0).2.1⟩,?_⟩
  intro i n z hz hL
  obtain ⟨hy,hGrad,hSmall⟩ := (hLocal i n).2.2 z hz hL
  exact ⟨hy,hGrad,hSmall,
    hConditional i n z (closedBall_subset_closedBall (show ε i≤R i from (hLocal i n).2.1) hz) hL hy⟩

#print axioms actual_native_bishop_Cayley_closed_left_windows_from_actual_seam_seeds
end CannasHarness.Smooth.Ch11HoferNativeBoundary
