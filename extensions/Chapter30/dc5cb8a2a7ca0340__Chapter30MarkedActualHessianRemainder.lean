import CannasHarness.Chapter30MarkedActualSecondVariationalOperator

/-! Uniform Hessian estimates for the actual spatial coefficient, from
the compact graph of one selected nonlinear path. There is no
compactness assumption on the ambient Banach ball. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 350000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology Uniformity

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "EndX" => (X →L[ℝ] X)
local notation "VarX" => (X →L[ℝ] EndX)

def markedSelectedFieldHessian (F : X × ℝ → X) (p : X) (t : ℝ) : VarX :=
  markedSpatialVariationDerivative F (markedPicardLimit F p t,t)

theorem MarkedSpatialSmallWindow.selected_field_hessian_continuousOn
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2)) :
    ContinuousOn (markedSelectedFieldHessian F p) I := by
  let γ : ℝ → X := markedPicardLimit F p
  let j : ℝ → X × ℝ := fun t => (γ t,t)
  have hP : MarkedPicardBallPath c r γ := W.picard.limit_path hp
  have hj : ContinuousOn j I := hP.1.prodMk continuous_id.continuousOn
  have hJ : MapsTo j I D := W.picard.path_in_domain hP
  have hB : ContinuousOn (markedSpatialVariationDerivative F) D :=
    marked_spatial_variation_derivative_continuousOn W.domainOpen W.fieldSmooth
  exact hB.comp hj hJ

theorem MarkedSpatialSmallWindow.selected_field_hessian_bounded
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2)) :
    ∃ M ≥ 0, ∀ t ∈ I, ‖markedSelectedFieldHessian F p t‖ ≤ M := by
  let B := markedSelectedFieldHessian F p
  have hB : ContinuousOn (fun t => ‖B t‖) I :=
    (continuous_norm (E := VarX)).comp_continuousOn (W.selected_field_hessian_continuousOn hp)
  have h0 : (0:ℝ) ∈ I := by norm_num
  obtain ⟨t,_,hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ hB
  exact ⟨‖B t‖,norm_nonneg (B t),(isMaxOn_iff.mp hMax)⟩

theorem MarkedSpatialSmallWindow.field_hessian_uniform_oscillation_at_path
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ t ∈ I, ∀ y : X, ‖y-markedPicardLimit F p t‖ < d →
      ‖markedSpatialVariationDerivative F (y,t)-markedSelectedFieldHessian F p t‖ ≤ ε := by
  let γ : ℝ → X := markedPicardLimit F p
  let j : ℝ → X × ℝ := fun t => (γ t,t)
  let B : X × ℝ → VarX := markedSpatialVariationDerivative F
  let K := j '' I
  have hP : MarkedPicardBallPath c r γ := W.picard.limit_path hp
  have hj : ContinuousOn j I := hP.1.prodMk continuous_id.continuousOn
  have hJ : MapsTo j I D := W.picard.path_in_domain hP
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hj
  have hB : ContinuousOn B D := marked_spatial_variation_derivative_continuousOn W.domainOpen W.fieldSmooth
  have hBt (z : X × ℝ) (hz : z ∈ K) : ContinuousAt B z := by
    obtain ⟨t,ht,rfl⟩ := hz
    exact (hB (j t) (hJ ht)).continuousAt (W.domainOpen.mem_nhds (hJ ht))
  have hOpen : IsOpen {v : VarX | ‖v‖ < ε} :=
    isOpen_lt (continuous_norm (E := VarX)) continuous_const
  have hZero : (0:VarX) ∈ {v : VarX | ‖v‖ < ε} := by
    change ‖(0:VarX)‖ < ε
    have hN : ‖(0:VarX)‖ = 0 := ContinuousLinearMap.opNorm_zero
    exact hN.symm ▸ hε
  have he : {v : VarX × VarX | ‖v.2-v.1‖ < ε} ∈ 𝓤 VarX := by
    rw [uniformity_eq_comap_nhds_zero VarX]
    exact Filter.preimage_mem_comap (m := fun v : VarX × VarX => v.2-v.1)
      (hOpen.mem_nhds hZero)
  obtain ⟨d,hd,hδ⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt B hBt he)
  refine ⟨d,hd,?_⟩
  intro t ht y hy
  have hDist : dist (γ t,t) (y,t) < d := by
    rw [dist_prod_same_right,dist_comm,dist_eq_norm]
    exact hy
  have htK : (γ t,t) ∈ K := ⟨t,ht,rfl⟩
  have hy' : ‖B (y,t)-B (γ t,t)‖ < ε := hδ hDist htK
  exact hy'.le

theorem MarkedSpatialSmallWindow.coefficient_field_remainder_uniform_at_path
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ t ∈ I, ∀ y ∈ Metric.closedBall c r,
      ‖y-markedPicardLimit F p t‖ < d →
      ‖markedSpatialVariation F (y,t)-markedSelectedVariationalCoefficient F p t-
        markedSelectedFieldHessian F p t (y-markedPicardLimit F p t)‖ ≤
        ε*‖y-markedPicardLimit F p t‖ := by
  let γ : ℝ → X := markedPicardLimit F p
  obtain ⟨d,hd,hOsc⟩ := W.field_hessian_uniform_oscillation_at_path hp hε
  refine ⟨d/2,half_pos hd,?_⟩
  intro t ht y hy hNear
  let x := γ t
  let A : X × ℝ → EndX := markedSpatialVariation F
  let C : VarX := markedSelectedFieldHessian F p t
  let U := Metric.closedBall c r ∩ Metric.closedBall x (d/2)
  let f : X → EndX := fun z => A (z,t)-C z
  have hx : x ∈ Metric.closedBall c r := (W.picard.limit_path hp).2 ht
  have hU : Convex ℝ U := (convex_closedBall c r).inter (convex_closedBall x (d/2))
  have hxU : x ∈ U := ⟨hx,Metric.mem_closedBall_self (half_pos hd).le⟩
  have hyU : y ∈ U := ⟨hy,Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact hNear.le)⟩
  have hf (z : X) (hz : z ∈ U) :
      HasFDerivAt f (markedSpatialVariationDerivative F (z,t)-C) z := by
    have hA := marked_spatial_variation_derivative_is_actual W.domainOpen W.fieldSmooth
      (W.picard.domain ⟨hz.1,ht⟩)
    have hC : HasFDerivAt C C z := C.hasFDerivAt
    exact hA.sub hC
  have hN (z : X) (hz : z ∈ U) : ‖fderiv ℝ f z‖ ≤ ε := by
    have hz' : ‖z-x‖ ≤ d/2 := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hz.2
    rw [(hf z hz).fderiv]
    exact hOsc t ht z (hz'.trans_lt (half_lt_self hd))
  have hMean := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hf z hz).differentiableAt) hN hU hxU hyU
  have hEq : f y-f x = A (y,t)-A (x,t)-C (y-x) := by
    dsimp only [f]
    rw [map_sub]
    abel
  rw [hEq] at hMean
  exact hMean

end Cannas.ActualCoisotropicAffine
