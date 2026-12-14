import CannasHarness.Chapter11HoferNativeInwardLineHessian

/-! The original unweighted disk choice has an exact Cayley inverse
depth and a genuine observed first-jet lower bound. Select a norm-one
inward real direction in each actual row and apply the true two-step
calculus law to its entire strictly left segment. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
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

def actualOriginalCayleyAxisDepth (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (n : ℕ) : ℝ :=
  -(L.actualMovingOriginalCayleyPoint n).1

theorem actual_original_Cayley_axis_depth_eq_and_comparable
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (n : ℕ) :
    let k := σ (L.τ n)
    let b := S.center k
    let ρ := S.scale k
    let d := nativeCayleyCenterDepth r ρ b
    let ℓ := L.actualOriginalCayleyAxisDepth n
    L.actualMovingOriginalCayleyPoint n=(-ℓ,0) ∧
      0<d ∧ 0<ℓ ∧ ℓ=d/nativeCayleyCenterEndFactor r ρ b ∧ d≤ℓ ∧ ℓ≤2*d := by
  let k := σ (L.τ n)
  let b := S.center k
  let ρ := S.scale k
  let d := nativeCayleyCenterDepth r ρ b
  let p := nativeCayleyCenterEndFactor r ρ b
  let ℓ := L.actualOriginalCayleyAxisDepth n
  obtain ⟨hd,_,hp₀,hp₁⟩ := native_Cayley_original_center_factors hr (S.scale_pos k) b (S.center_inside k)
  change 0<d at hd
  change (1/2:ℝ)≤p at hp₀
  change p≤1 at hp₁
  have hp : 0<p := (by norm_num : 0<(1/2:ℝ)).trans_le hp₀
  have hℓ : ℓ=d/p := by
    change -((-d)/p)=d/p
    rw [neg_div,neg_neg]
  have hZ : L.actualMovingOriginalCayleyPoint n=(-ℓ,0) := by
    change ((-d)/p,0)=(-ℓ,0)
    rw [hℓ,neg_div]
  have hℓ₀ : 0<ℓ := by rw [hℓ]; exact div_pos hd hp
  refine ⟨hZ,hd,hℓ₀,hℓ,?_,?_⟩
  · change d≤ℓ
    rw [hℓ]
    exact (le_div_iff₀ hp).mpr (by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hp₁)])
  · change ℓ≤2*d
    rw [hℓ]
    exact (div_le_iff₀ hp).mpr (by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hp₀)])

theorem actual_original_observed_row_smooth_at_every_closed_left_point
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j)
    (n : ℕ) (z : P) (hz : z∈nativeBishopClosedCayleyLeft) :
    ContDiffAt ℝ ∞ (L.actualMovingOriginalCayleyObservation n) z := by
  have hU := L.trueOriginCayleyRows_smoothAt_of_closed_left hr n z hz
  exact hU.fst.contDiffAt.prodMk ((hj.contMDiffAt.comp z hU.snd).contDiffAt)

theorem actual_original_sliding_observation_gain_or_true_Hessian_inward
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (n : ℕ) :
    let o := L.actualMovingOriginalCayleyObservation n
    let z := L.actualMovingOriginalCayleyPoint n
    let ℓ := L.actualOriginalCayleyAxisDepth n
    ∃ v : P,‖v‖=1 ∧ v.1≤0 ∧ ∀ h>0,
      (∀ t∈Icc (0:ℝ) h,(z+t • v)∈nativeHoferCROpenLeft ∧
        ℓ≤ -(z+t • v).1 ∧ -(z+t • v).1≤ℓ+h ∧ dist (z+t • v) z=t) ∧
      ((1/64:ℝ)*h<‖o (z+h • v)-o z‖ ∨
        ∃ t∈Ico (0:ℝ) h,(1/64:ℝ)/h<‖iteratedFDeriv ℝ 2 o (z+t • v)‖) := by
  let o := L.actualMovingOriginalCayleyObservation n
  let z := L.actualMovingOriginalCayleyPoint n
  let ℓ := L.actualOriginalCayleyAxisDepth n
  obtain ⟨hz,hD⟩ := L.actual_unscaled_moving_center_observation_jet_lower hr hj n
  have hℓ : 0<ℓ := neg_pos.mpr (show z.1<0 from hz)
  obtain ⟨v,hv,hSide,hJet⟩ := native_hofer_inward_unit_direction_for_actual_operator (fderiv ℝ o z)
    (show 0<(1/32:ℝ) by norm_num) ((by norm_num : (1/32:ℝ)<1/16).trans_le hD)
  refine ⟨v,hv,hSide,fun h hh=>?_⟩
  have hGeom (t : ℝ) (ht : t∈Icc (0:ℝ) h) :
      (z+t • v)∈nativeHoferCROpenLeft ∧ ℓ≤ -(z+t • v).1 ∧
        -(z+t • v).1≤ℓ+h ∧ dist (z+t • v) z=t := by
    obtain ⟨hLo,hHi,hDist⟩ := native_hofer_inward_unit_line_true_depth_bounds z v hv hSide ht
    have hp : 0< -(z+t • v).1 := hℓ.trans_le hLo
    exact ⟨neg_pos.mp hp,hLo,hHi,hDist⟩
  refine ⟨hGeom,native_hofer_observation_value_or_true_Hessian_along_segment o z v hh
    (show 0<(1/64:ℝ) by norm_num) hv ?_ ?_⟩
  · intro t ht
    have hC : (z+t • v)∈nativeBishopClosedCayleyLeft :=
      (show (z+t • v).1<0 from (hGeom t ht).1).le
    exact (L.actual_original_observed_row_smooth_at_every_closed_left_point hr hj n _ hC).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
  · simpa only [show (2:ℝ)*(1/64)=1/32 by norm_num] using hJet

theorem actual_original_depth_scale_Hessian_or_linear_observation_gain
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (n : ℕ) :
    let d := nativeCayleyCenterDepth r (S.scale (σ (L.τ n))) (S.center (σ (L.τ n)))
    let z := L.actualMovingOriginalCayleyPoint n
    let ℓ := L.actualOriginalCayleyAxisDepth n
    let o := L.actualMovingOriginalCayleyObservation n
    (∃ w∈closedBall z ℓ∩nativeHoferCROpenLeft,
      ℓ≤ -w.1 ∧ -w.1≤2*ℓ ∧ (1/64:ℝ)*ℓ<‖o w-o z‖) ∨
    (∃ w∈ball z ℓ∩nativeHoferCROpenLeft,
      ℓ≤ -w.1 ∧ -w.1≤2*ℓ ∧ (1/128:ℝ)/d<‖iteratedFDeriv ℝ 2 o w‖) := by
  let d := nativeCayleyCenterDepth r (S.scale (σ (L.τ n))) (S.center (σ (L.τ n)))
  let z := L.actualMovingOriginalCayleyPoint n
  let ℓ := L.actualOriginalCayleyAxisDepth n
  let o := L.actualMovingOriginalCayleyObservation n
  obtain ⟨_,hd,hℓ,_,_,hℓd⟩ := L.actual_original_Cayley_axis_depth_eq_and_comparable hr n
  obtain ⟨v,_,_,hV⟩ := L.actual_original_sliding_observation_gain_or_true_Hessian_inward hr hj n
  obtain ⟨hGeo,hAlt⟩ := hV ℓ hℓ
  rcases hAlt with hAmp|⟨t,ht,hHeavy⟩
  · left
    obtain ⟨hl,hL,hR,hDist⟩ := hGeo ℓ (right_mem_Icc.mpr hℓ.le)
    exact ⟨z+ℓ • v,⟨mem_closedBall.mpr hDist.le,hl⟩,hL,by linarith only [hR],hAmp⟩
  · right
    obtain ⟨hl,hL,hR,hDist⟩ := hGeo t (Ico_subset_Icc_self ht)
    have hThreshold : (1/128:ℝ)/d≤(1/64:ℝ)/ℓ := by
      apply (div_le_div_iff₀ hd hℓ).mpr
      linarith only [hℓd]
    exact ⟨z+t • v,⟨mem_ball.mpr (hDist.trans_lt ht.2),hl⟩,hL,by linarith only [hR],
      hThreshold.trans_lt hHeavy⟩

#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_original_Cayley_axis_depth_eq_and_comparable
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_original_observed_row_smooth_at_every_closed_left_point
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_original_sliding_observation_gain_or_true_Hessian_inward
#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_original_depth_scale_Hessian_or_linear_observation_gain
end NativeBishopActualBoundedDepthCayleyC0
end CannasHarness.Smooth.Ch11HoferNativeBubble
