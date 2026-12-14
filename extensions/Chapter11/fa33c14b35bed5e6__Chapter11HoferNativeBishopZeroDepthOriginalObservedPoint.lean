import CannasHarness.Chapter11HoferNativeBishopActualRegularOriginWindow
import CannasHarness.Chapter11HoferNativeBishopPositiveDepthActualMovingInterior

/-! Keep the exact original observation which chose the moving center.
The observation lower bound itself has no positive-depth premise. At
zero scaled depth the actual moving centers are strictly left in each
row but converge to the seam, and their actual heights converge to
the fixed boundary value rather than exhibiting an interior deficit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 1050000
noncomputable section
open Set Filter Function Manifold Bundle Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

def actualMovingOriginalCayleyPoint (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ) (n : ℕ) : P :=
  let k := σ (L.τ n)
  nativeCayleyOriginalCenterPoint r (S.scale k) (S.center k)

def actualMovingOriginalCayleyObservation
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ) (n : ℕ) (z : P) : ℝ×V :=
  ((L.trueOriginCayleyRows n z).1,j (L.trueOriginCayleyRows n z).2)

theorem actual_unscaled_moving_center_observation_jet_lower
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (n : ℕ) :
    L.actualMovingOriginalCayleyPoint n∈nativeHoferCROpenLeft ∧
      (1/16:ℝ)≤‖fderiv ℝ (L.actualMovingOriginalCayleyObservation n) (L.actualMovingOriginalCayleyPoint n)‖ := by
  let k := σ (L.τ n)
  let z := L.actualMovingOriginalCayleyPoint n
  let o := L.actualMovingOriginalCayleyObservation n
  let s := nativeBishopCayleyHalfScale
  let x := L.halfMovingCenter n
  have hz : z.1<0 := (L.selected_points_strict_and_exact n).1
  have hs : s x=z := native_bishop_cayley_half_scale_twice z
  have hObs : DifferentiableAt ℝ o z :=
    ((actual_native_bishop_selected_cayley_observation_closes_left_row F hr j hj A S k).2.1 z hz.le).1
  have hH : (1/32:ℝ)≤‖fderiv ℝ (o∘s) x‖ :=
    L.half_moving_center_observation_jet_lower hr hj n
  have hChain : fderiv ℝ (o∘s) x=((1/2:ℝ) • fderiv ℝ o z) := by
    have hD : DifferentiableAt ℝ o (s x) := by rwa [hs]
    rw [(hD.hasFDerivAt.comp x s.hasFDerivAt).fderiv,hs]
    apply ContinuousLinearMap.ext
    intro y
    change (fderiv ℝ o z) ((1/2:ℝ) • y)=(1/2:ℝ) • (fderiv ℝ o z) y
    exact map_smul _ _ _
  rw [hChain,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0<(1/2:ℝ))] at hH
  exact ⟨hz,by linarith only [hH]⟩

theorem actual_zero_depth_moving_original_center_converges_to_seam_and_height
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ) (hd : L.d=0) :
    Tendsto L.actualMovingOriginalCayleyPoint atTop (𝓝 (0:P)) ∧
    Tendsto (fun n=>
      let k := σ (L.τ n)
      F.boundaryHeight (k+S.tail)-F.height (k+S.tail) (S.center k)) atTop (𝓝 0) := by
  have hZ := L.center_tend
  rw [hd,neg_zero,Prod.mk_zero_zero] at hZ
  refine ⟨hZ,?_⟩
  have hA : (L.g 0).1=A := (L.same_seam 0 rfl).1
  have hVal := L.actual_selected_values_tend
  rw [hd,neg_zero,Prod.mk_zero_zero] at hVal
  have hD : Tendsto (fun p : ℝ×V=>A-p.1) (𝓝 (L.g 0)) (𝓝 0) := by
    simpa only [hA,sub_self] using
      (continuous_const.sub continuous_fst : Continuous (fun p : ℝ×V=>A-p.1)).tendsto (L.g 0)
  apply (hD.comp hVal).congr
  intro n
  let k := σ (L.τ n)
  change A-(F.height (k+S.tail) (S.center k)-(F.boundaryHeight (k+S.tail)-A))=
    F.boundaryHeight (k+S.tail)-F.height (k+S.tail) (S.center k)
  ring

end NativeBishopActualBoundedDepthCayleyC0

#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_unscaled_moving_center_observation_jet_lower
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_zero_depth_moving_original_center_converges_to_seam_and_height
end CannasHarness.Smooth.Ch11HoferNativeBubble
