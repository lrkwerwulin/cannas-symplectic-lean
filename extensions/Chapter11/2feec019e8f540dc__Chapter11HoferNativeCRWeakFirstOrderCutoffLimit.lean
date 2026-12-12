import CannasHarness.Chapter11HoferNativeCRWeakPairMollifiedJets

/-! Genuine weak inhomogeneous cutoff inequality. The classical
residual of a single mollified map converges strongly to the
true weak forcing by bounded multiplication on the rectangle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1110000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_strong_L2_same_operator_residual
    (a b c d : ℝ) (A : P→O) (hA : ContinuousOn A (nativeHoferCRClosedRectangle a b c d))
    (g : ℕ→P→W) (Hs Ht F : P→W)
    (hs : NativeHoferCRLocalStrongL2 (nativeHoferCRTestRectangle a b c d)
      (fun n=>nativeHoferCRWeakFirst (g n) 0) Hs)
    (ht : NativeHoferCRLocalStrongL2 (nativeHoferCRTestRectangle a b c d)
      (fun n=>nativeHoferCRWeakFirst (g n) 1) Ht)
    (he : ∀ᵐ z ∂nativeHoferCRRectMeasure a b c d,Ht z-A z (Hs z)=F z) :
    NativeHoferCRLocalStrongL2 (nativeHoferCRTestRectangle a b c d)
      (fun n=>nativeHoferCRTestResidual A (g n)) F := by
  let R := nativeHoferCRTestRectangle a b c d
  let D := fun n=>nativeHoferCRTestResidual A (g n)
  let G := fun (n : ℕ) (i : Fin 2)=>nativeHoferCRWeakFirst (g n) i
  let m := fun z=> -A z
  let Z := fun n z=>m z (G n 0 z)
  let Z₀ := fun z=>m z (Hs z)
  have hZ : NativeHoferCRLocalStrongL2 R Z Z₀ :=
    native_hofer_CR_rect_strong_L2_apply_continuousOn a b c d m hA.neg _ _ hs
  have hDn (n : ℕ) : G n 1+Z n=D n := by
    funext z
    change G n 1 z+(-A z) (G n 0 z)=G n 1 z-A z (G n 0 z)
    simp [sub_eq_add_neg]
  have hE : (Ht+Z₀)=ᵐ[Measure.restrict ν R]F := by
    filter_upwards [he] with z hz
    change Ht z+(-A z) (Hs z)=F z
    simpa [sub_eq_add_neg] using hz
  have h0 := native_hofer_CR_strong_L2_add R (fun n=>G n 1) Z Ht Z₀ ht hZ
  simp only [hDn] at h0
  exact native_hofer_CR_strong_L2_limit_of_ae_eq R D _ F h0 hE

theorem native_hofer_CR_actual_weak_first_order_cutoff_limit
    (p : P) (ε δ : ℝ) (hδε : δ<ε)
    (A : P→O) (q : P→W) (H : Fin 2→P→W) (F : P→W)
    (a b c d : ℝ) (hRect : nativeHoferCRClosedRectangle a b c d⊆ball p δ)
    (hAc : ContinuousOn A (nativeHoferCRClosedRectangle a b c d))
    (hNear : ∀ z∈nativeHoferCRClosedRectangle a b c d,‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ))
    (χ : P→ℝ) (hχ : ContDiff ℝ 1 χ) (hχS : tsupport χ⊆Ioo a b×ˢIoo c d)
    (hq : MemLp q 2 (Measure.restrict ν (ball p ε)))
    (hH : ∀ j,MemLp (H j) 2 (Measure.restrict ν (ball p ε)))
    (hF : MemLp F 2 (Measure.restrict ν (ball p ε)))
    (hW : ∀ (j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) q (H j) φ (nativeHoferCRWeakAxis j))
    (hAE : ∀ᵐ z ∂(Measure.restrict ν (ball p ε)),H 1 z-A z (H 0 z)=F z) :
    NativeHoferCRTrueWeakHessianCutoffEnergy a b c d A χ q (H 0) (H 1) F := by
  obtain ⟨η⟩ := native_hofer_CR_exists_actual_concentrating_unit_kernels
  let S := nativeHoferCRTestRectangle a b c d
  let T := nativeHoferCRClosedRectangle a b c d
  let μ := nativeHoferCRRectMeasure a b c d
  let g := fun n=>nativeHoferCRLocalSmoothKernel p ε q (η.kernel n)
  let G := fun (n : ℕ) (j : Fin 2)=>nativeHoferCRWeakFirst (g n) j
  let D := fun n=>nativeHoferCRTestResidual A (g n)
  let Pₙ := fun n j=>nativeHoferCRWeakCutoffJet χ (g n) (G n j) (nativeHoferCRWeakAxis j)
  let P₀ := fun j=>nativeHoferCRWeakCutoffJet χ q (H j) (nativeHoferCRWeakAxis j)
  let Zₙ := fun n=>nativeHoferCRWeakCutoffForce A χ (g n) (D n)
  let Z₀ := nativeHoferCRWeakCutoffForce A χ q F
  let E (w : P→W) := nativeHoferCRRectIntegral a b c d (fun z=>nativeHoferCRCoordSquare (w z))
  let hApp := native_hofer_CR_weak_pair_actual_mollified_jets η p ε δ hδε q H hq hH hW
  have hST : S⊆T := native_hofer_CR_rectangle_subset_closed a b c d
  have hSB := hST.trans hRect
  have hμ := Measure.restrict_mono_set ν (hSB.trans (ball_subset_ball hδε.le))
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := hApp.smooth n
  have hG (n : ℕ) (j : Fin 2) : Continuous (G n j) :=
    (native_hofer_CR_smooth_actual_partial (g n) (hg n) j).continuous
  have hD (n : ℕ) : ContinuousOn (D n) T := (hG n 1).continuousOn.sub (hAc.clm_apply (hG n 0).continuousOn)
  have hQstrong : NativeHoferCRLocalStrongL2 S g q :=
    native_hofer_CR_strong_L2_restrict hSB g q hApp.value
  have hHstrong (j : Fin 2) : NativeHoferCRLocalStrongL2 S (fun n=>G n j) (H j) :=
    native_hofer_CR_strong_L2_restrict hSB _ _ (hApp.derivatives j)
  have hDstrong : NativeHoferCRLocalStrongL2 S D F :=
    native_hofer_CR_strong_L2_same_operator_residual a b c d A hAc g _ _ _
      (hHstrong 0) (hHstrong 1) (hAE.filter_mono (ae_mono hμ))
  have hPstrong (j : Fin 2) : NativeHoferCRLocalStrongL2 S (fun n=>Pₙ n j) (P₀ j) :=
    native_hofer_CR_strong_L2_add S _ _ _ _
      (native_hofer_CR_rect_strong_L2_real_multiplier a b c d χ hχ.continuous.continuousOn
        _ _ (hHstrong j))
      (native_hofer_CR_rect_strong_L2_real_multiplier a b c d _
        (native_hofer_CR_C1_partial_continuous χ hχ (nativeHoferCRWeakAxis j)).continuousOn g q hQstrong)
  let B := nativeHoferCRCutoffErrorOperator A χ
  have hBC : ContinuousOn B T := native_hofer_CR_cutoff_error_operator_continuousOn A χ hχ hAc
  have hZstrong : NativeHoferCRLocalStrongL2 S Zₙ Z₀ :=
    native_hofer_CR_strong_L2_add S _ _ _ _
      (native_hofer_CR_rect_strong_L2_real_multiplier a b c d χ hχ.continuous.continuousOn D F hDstrong)
      (native_hofer_CR_rect_strong_L2_apply_continuousOn a b c d B hBC g q hQstrong)
  have hp (n : ℕ) (j : Fin 2) : MemLp (Pₙ n j) 2 μ := by
    apply native_hofer_CR_rectangle_vector_memLp_two
    exact ((hχ.continuous.smul (hG n j)).add
      ((native_hofer_CR_C1_partial_continuous χ hχ _).smul (hg n).continuous)).continuousOn
  have hz (n : ℕ) : MemLp (Zₙ n) 2 μ :=
    native_hofer_CR_rectangle_vector_memLp_two a b c d _ ((hχ.continuous.continuousOn.smul (hD n)).add
      (hBC.clm_apply (hg n).continuous.continuousOn))
  have hPm (j : Fin 2) : MemLp (P₀ j) 2 μ :=
    native_hofer_CR_local_L2_limit_memLp S _ _ (hPstrong j) 0 (hp 0 j)
  have hZm : MemLp Z₀ 2 μ :=
    native_hofer_CR_local_L2_limit_memLp S _ _ hZstrong 0 (hz 0)
  have hPartial (n : ℕ) (j : Fin 2) (z : P) :
      fderiv ℝ (fun x=>χ x • g n x) z (nativeHoferCRWeakAxis j)=Pₙ n j z := by
    rw [fderiv_fun_smul (hχ.differentiable one_ne_zero z) ((hg n).differentiable (by simp) z)]
    simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
    change _=χ z • fderiv ℝ (g n) z (nativeHoferCRWeakAxis j)+fderiv ℝ χ z (nativeHoferCRWeakAxis j) • g n z
    abel
  have hLeft (n : ℕ) : nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare (fun z=>χ z • g n z))=
      E (Pₙ n 0)+E (Pₙ n 1) := by
    have he : nativeHoferCRTestGradientSquare (fun z=>χ z • g n z)=
        (fun z=>nativeHoferCRCoordSquare (Pₙ n 0 z)+nativeHoferCRCoordSquare (Pₙ n 1 z)) := by
      funext z
      change nativeHoferCRCoordSquare (fderiv ℝ (fun x=>χ x • g n x) z (nativeHoferCRWeakAxis 0))+
        nativeHoferCRCoordSquare (fderiv ℝ (fun x=>χ x • g n x) z (nativeHoferCRWeakAxis 1))=_
      rw [hPartial n 0 z,hPartial n 1 z]
    rw [he]
    exact integral_add (native_hofer_CR_coordSquare_integrable_of_memLp μ _ (hp n 0))
      (native_hofer_CR_coordSquare_integrable_of_memLp μ _ (hp n 1))
  have hBound (n : ℕ) : E (Pₙ n 0)+E (Pₙ n 1)≤4*E (Zₙ n) := by
    have hc := native_hofer_CR_actual_inhomogeneous_cutoff_L2 A (g n) (D n) χ a b c d
      hχ ((hg n).of_le (by simp)) hχS hAc hNear (fun _ _=>rfl)
    change nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare (fun z=>χ z • g n z))≤4*E (Zₙ n) at hc
    rwa [hLeft n] at hc
  have hPw (j : Fin 2) : Tendsto (fun n=>E (Pₙ n j)) atTop (𝓝 (E (P₀ j))) :=
    native_hofer_CR_strong_L2_coordSquare_integral_tendsto S _ _ (hPstrong j) (hPm j)
  have hZw : Tendsto (fun n=>E (Zₙ n)) atTop (𝓝 (E Z₀)) :=
    native_hofer_CR_strong_L2_coordSquare_integral_tendsto S _ _ hZstrong hZm
  exact ⟨hq.mono_measure hμ,(hH 0).mono_measure hμ,(hH 1).mono_measure hμ,hF.mono_measure hμ,
    hPm 0,hPm 1,hZm,le_of_tendsto_of_tendsto ((hPw 0).add (hPw 1)) (hZw.const_mul 4)
      (Eventually.of_forall hBound)⟩

#print axioms native_hofer_CR_strong_L2_same_operator_residual
#print axioms native_hofer_CR_actual_weak_first_order_cutoff_limit
end CannasHarness.Smooth.Ch11HoferNativeBoundary
