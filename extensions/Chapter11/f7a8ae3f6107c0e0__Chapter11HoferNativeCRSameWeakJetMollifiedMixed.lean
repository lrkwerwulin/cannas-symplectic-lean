import CannasHarness.Chapter11HoferNativeCRSmoothRectangleEnergyModulus

/-! One authentic smoothed first jet and its actual mixed derivative.
Both identifications take place strictly inside the true outer ball;
there is no weak derivative assertion for its zero extension. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17800000
set_option synthInstance.maxHeartbeats 970000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_same_weak_jet_actual_mixed_mollification
    (η : NativeHoferCRMollifierSequence) (p : P) (ε γ : ℝ) (hγε : γ<ε)
    (q : P→W) (H : Fin 2→P→W) (M : P→W)
    (hq : MemLp q 2 (Measure.restrict ν (ball p ε)))
    (hH : ∀ j,MemLp (H j) 2 (Measure.restrict ν (ball p ε)))
    (hM : MemLp M 2 (Measure.restrict ν (ball p ε)))
    (hW : ∀ (j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) q (H j) φ (nativeHoferCRWeakAxis j))
    (hWM : ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) (H 0) M φ domainT) :
    let g := fun n=>nativeHoferCRLocalSmoothKernel p ε q (η.kernel n)
    NativeHoferCRLocalStrongL2 (ball p γ) (fun n=>nativeHoferCRClassicalSecond (g n) 0 1) M := by
  let g := fun n=>nativeHoferCRLocalSmoothKernel p ε q (η.kernel n)
  let K := fun n=>nativeHoferCRClassicalSecond (g n) 0 1
  have hPrep := native_hofer_CR_weak_pair_actual_mollified_jets η p ε γ hγε q H hq hH hW
  have hS (n : ℕ) : tsupport (η.kernel n)⊆closedBall (0:P) (η.radius n) :=
    (η.support_bound n).trans ball_subset_closedBall
  have hSub := Measure.restrict_mono_set ν (ball_subset_ball (x:=p) hγε.le)
  have hK (n : ℕ) : Continuous (K n) :=
    (native_hofer_CR_smooth_actual_partial (nativeHoferCRWeakFirst (g n) 0)
      (native_hofer_CR_smooth_actual_partial (g n) (hPrep.smooth n) 0) 1).continuous
  refine native_hofer_CR_local_strong_L2_eventual_congr (ball p γ) measurableSet_ball _ K M
    (native_hofer_CR_restricted_kernel_strong_L2_on_subball η p ε γ hγε.le M hM)
    (fun n=>(native_hofer_CR_continuous_map_memLp_two_on_ball (K n) (hK n) p γ).sub
      (hM.mono_measure hSub)) ?_
  filter_upwards [(tendsto_order.mp η.radius_decay).2 _ (sub_pos.mpr hγε)] with n hn
  have hMargin (z : P) (hz : z∈ball p γ) : dist z p+η.radius n<ε := by linarith [mem_ball.mp hz]
  have hP : EqOn (nativeHoferCRWeakFirst (g n) 0)
      (nativeHoferCRLocalSmoothKernel p ε (H 0) (η.kernel n)) (ball p γ) :=
    fun z hz=>native_hofer_CR_interior_weak_kernel_derivative p ε q (H 0) hq domainS
      (hW 0) (η.kernel n) ((η.smooth n).of_le (by simp)) (η.radius n) (hS n) z (hMargin z hz)
  intro z hz
  have hNear : ∀ᶠ y in 𝓝 z,y∈ball p γ := isOpen_ball.mem_nhds hz
  have hLocal : nativeHoferCRWeakFirst (g n) 0=ᶠ[𝓝 z]
      nativeHoferCRLocalSmoothKernel p ε (H 0) (η.kernel n) :=
    hNear.mono (fun _ hw=>hP hw)
  have hD : fderiv ℝ (nativeHoferCRWeakFirst (g n) 0) z=
      fderiv ℝ (nativeHoferCRLocalSmoothKernel p ε (H 0) (η.kernel n)) z := hLocal.fderiv_eq
  change fderiv ℝ (nativeHoferCRWeakFirst (g n) 0) z domainT=_
  rw [hD]
  exact native_hofer_CR_interior_weak_kernel_derivative p ε (H 0) M (hH 0) domainT
    hWM (η.kernel n) ((η.smooth n).of_le (by simp)) (η.radius n) (hS n) z (hMargin z hz)

theorem native_hofer_CR_true_weak_jet_rectangle_energy_modulus
    (p : P) (ε γ : ℝ) (hγ : 0<γ) (hγε : γ<ε)
    (q : P→W) (H : Fin 2→P→W) (M : P→W)
    (hq : ContinuousOn q (closedBall p ε))
    (hH : ∀ j,MemLp (H j) 2 (Measure.restrict ν (ball p ε)))
    (hM : MemLp M 2 (Measure.restrict ν (ball p ε)))
    (hW : ∀ (j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) q (H j) φ (nativeHoferCRWeakAxis j))
    (hWM : ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) (H 0) M φ domainT) :
    NativeHoferCRJetCoordinateModulus p γ q
      (nativeHoferCRJetEnergyBudget γ (nativeHoferCRJetEnergy p γ (H 0)) (nativeHoferCRJetEnergy p γ M))
      (nativeHoferCRJetEnergyBudget γ (nativeHoferCRJetEnergy p γ (H 1)) (nativeHoferCRJetEnergy p γ M)) := by
  obtain ⟨η⟩ := native_hofer_CR_exists_actual_concentrating_unit_kernels
  let g := fun n=>nativeHoferCRLocalSmoothKernel p ε q (η.kernel n)
  let J := fun (n : ℕ) (j : Fin 2)=>nativeHoferCRWeakFirst (g n) j
  let K := fun n=>nativeHoferCRClassicalSecond (g n) 0 1
  have hqL := native_hofer_CR_closed_ball_continuous_memLp_two p ε q hq
  have hApp := native_hofer_CR_weak_pair_actual_mollified_jets η p ε γ hγε q H hqL hH hW
  have hm := native_hofer_CR_same_weak_jet_actual_mixed_mollification η p ε γ hγε q H M hqL hH hM hW hWM
  obtain ⟨d,_hd₀,hd,hClose⟩ := native_hofer_CR_true_interior_mollification_uniform η p ε γ hγ hγε q hq
  have hPt (z : P) (hz : z∈closedBall p γ) :
      Tendsto (fun n=>g n z) atTop (𝓝 (q z)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _=>dist_nonneg)
      (fun n=>by simpa only [dist_eq_norm] using hClose n z hz) hd
  have hSub := Measure.restrict_mono_set ν (ball_subset_ball (x:=p) hγε.le)
  have hHJ (j : Fin 2) : Tendsto (fun n=>nativeHoferCRJetEnergy p γ (J n j)) atTop
      (𝓝 (nativeHoferCRJetEnergy p γ (H j))) :=
    native_hofer_CR_strong_L2_squared_norm_integral_tendsto _ _ _ (hApp.derivatives j)
      ((hH j).mono_measure hSub)
  have hMK : Tendsto (fun n=>nativeHoferCRJetEnergy p γ (K n)) atTop
      (𝓝 (nativeHoferCRJetEnergy p γ M)) :=
    native_hofer_CR_strong_L2_squared_norm_integral_tendsto _ _ _ hm (hM.mono_measure hSub)
  have hBudget (j : Fin 2) :
      Tendsto (fun n=>nativeHoferCRJetEnergyBudget γ (nativeHoferCRJetEnergy p γ (J n j)) (nativeHoferCRJetEnergy p γ (K n)))
        atTop (𝓝 (nativeHoferCRJetEnergyBudget γ (nativeHoferCRJetEnergy p γ (H j)) (nativeHoferCRJetEnergy p γ M))) :=
    ((hHJ j).const_mul (2/(2*γ))).add (hMK.const_mul (2*(2*γ)))
  have hIn (s t : ℝ) (hs : s∈Icc (p.1-γ) (p.1+γ)) (ht : t∈Icc (p.2-γ) (p.2+γ)) :
      (s,t)∈closedBall p γ :=
    (native_hofer_CR_closed_centered_rectangle_eq p γ) ▸ show (s,t)∈_ from ⟨hs,ht⟩
  have hSmooth (n : ℕ) := native_hofer_CR_smooth_square_two_coordinate_moduli (g n) (hApp.smooth n) p γ hγ
  constructor
  · intro s s' t hs hs' ht
    exact le_of_tendsto_of_tendsto
      ((((hPt (s,t) (hIn s t hs ht)).sub (hPt (s',t) (hIn s' t hs' ht))).norm).pow 2)
      ((hBudget 0).const_mul |s-s'|)
      (Eventually.of_forall (fun n=>(hSmooth n).normal s s' t hs hs' ht))
  · intro s t t' hs ht ht'
    exact le_of_tendsto_of_tendsto
      ((((hPt (s,t) (hIn s t hs ht)).sub (hPt (s,t') (hIn s t' hs ht'))).norm).pow 2)
      ((hBudget 1).const_mul |t-t'|)
      (Eventually.of_forall (fun n=>(hSmooth n).tangent s t t' hs ht ht'))

#print axioms native_hofer_CR_same_weak_jet_actual_mixed_mollification
#print axioms native_hofer_CR_true_weak_jet_rectangle_energy_modulus
end CannasHarness.Smooth.Ch11HoferNativeBoundary
