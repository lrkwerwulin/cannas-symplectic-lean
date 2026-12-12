import CannasHarness.Chapter11HoferNativeCRStrongL2CoordinateEnergy

/-! Pass the exact inhomogeneous cutoff energy of the original
same-map sequence to its true weak Hessian. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26300000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRWeakCutoffJet (χ : P→ℝ) (q H : P→W) (e : P) (z : P) : W :=
  χ z • H z+fderiv ℝ χ z e • q z

def nativeHoferCRWeakCutoffForce (A : P→O) (χ : P→ℝ) (q F : P→W) (z : P) : W :=
  χ z • F z+nativeHoferCRTestCutoffError A χ q z

structure NativeHoferCRTrueWeakHessianCutoffEnergy (a b c d : ℝ)
    (A : P→O) (χ : P→ℝ) (q Hs Ht F : P→W) : Prop where
  value_mem : MemLp q 2 (nativeHoferCRRectMeasure a b c d)
  hessian_s_mem : MemLp Hs 2 (nativeHoferCRRectMeasure a b c d)
  hessian_t_mem : MemLp Ht 2 (nativeHoferCRRectMeasure a b c d)
  force_mem : MemLp F 2 (nativeHoferCRRectMeasure a b c d)
  cutoff_s_mem : MemLp (nativeHoferCRWeakCutoffJet χ q Hs domainS) 2 (nativeHoferCRRectMeasure a b c d)
  cutoff_t_mem : MemLp (nativeHoferCRWeakCutoffJet χ q Ht domainT) 2 (nativeHoferCRRectMeasure a b c d)
  cutoff_force_mem : MemLp (nativeHoferCRWeakCutoffForce A χ q F) 2 (nativeHoferCRRectMeasure a b c d)
  energy :
    nativeHoferCRRectIntegral a b c d (fun z=>nativeHoferCRCoordSquare (nativeHoferCRWeakCutoffJet χ q Hs domainS z))+
    nativeHoferCRRectIntegral a b c d (fun z=>nativeHoferCRCoordSquare (nativeHoferCRWeakCutoffJet χ q Ht domainT z))≤
      4*nativeHoferCRRectIntegral a b c d (fun z=>nativeHoferCRCoordSquare (nativeHoferCRWeakCutoffForce A χ q F z))

theorem native_hofer_CR_true_Hessian_cutoff_energy_limit
    (M : NativeHoferCRMollifierSequence) (p : P) (ε : ℝ) (hε : 0<ε)
    (A : P→O) (f : P→W) (H : Fin 2→Fin 2→P→W) (F : Fin 2→P→W) (K : NNReal)
    (h : NativeHoferCRReflectedSameMapL2Control M p ε A f H F K)
    (a b c d : ℝ) (hRect : nativeHoferCRClosedRectangle a b c d⊆ball p (ε/2))
    (χ : P→ℝ) (hχ : ContDiff ℝ 1 χ) (hχS : tsupport χ⊆Ioo a b×ˢIoo c d)
    (i : Fin 2) :
    NativeHoferCRTrueWeakHessianCutoffEnergy a b c d A χ (nativeHoferCRWeakFirst f i) (H i 0) (H i 1) (F i) := by
  let S := nativeHoferCRTestRectangle a b c d
  let T := nativeHoferCRClosedRectangle a b c d
  let Ω := ball p (ε/2)
  let μ := nativeHoferCRRectMeasure a b c d
  let u := fun n=>nativeHoferCRLocalSmoothKernel p ε f (M.kernel n)
  let g := fun n=>nativeHoferCRWeakFirst (u n) i
  let G := fun (n : ℕ) (j : Fin 2)=>nativeHoferCRClassicalSecond (u n) i j
  let q := nativeHoferCRWeakFirst f i
  let D := fun n=>nativeHoferCRTestResidual A (g n)
  let Fₙ := fun n=>nativeHoferCRLocalSmoothKernel p ε (F i) (M.kernel n)
  let R := fun n=>D n-Fₙ n
  let Pₙ := fun n j=>nativeHoferCRWeakCutoffJet χ (g n) (G n j) (nativeHoferCRWeakAxis j)
  let P₀ := fun j=>nativeHoferCRWeakCutoffJet χ q (H i j) (nativeHoferCRWeakAxis j)
  let Zₙ := fun n=>nativeHoferCRWeakCutoffForce A χ (g n) (D n)
  let Z₀ := nativeHoferCRWeakCutoffForce A χ q (F i)
  let E (w : P→W) := nativeHoferCRRectIntegral a b c d (fun z=>nativeHoferCRCoordSquare (w z))
  have hST : S⊆T := native_hofer_CR_rectangle_subset_closed a b c d
  have hSΩ := hST.trans hRect
  have hA : ContinuousOn A T := h.lip.continuousOn.mono
    (hRect.trans (ball_subset_ball (by linarith)))
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := native_hofer_CR_smooth_actual_partial (u n) (h.approximation.smooth n) i
  have hG (n : ℕ) (j : Fin 2) : Continuous (G n j) :=
    (native_hofer_CR_smooth_actual_partial (g n) (hg n) j).continuous
  have hD (n : ℕ) : ContinuousOn (D n) T := (hG n 1).continuousOn.sub (hA.clm_apply (hG n 0).continuousOn)
  have hQstrong : NativeHoferCRLocalStrongL2 S g q :=
    native_hofer_CR_strong_L2_restrict hSΩ g q (h.approximation.first_strong i)
  have hHstrong (j : Fin 2) : NativeHoferCRLocalStrongL2 S (fun n=>G n j) (H i j) :=
    native_hofer_CR_strong_L2_restrict hSΩ _ _ (h.approximation.second_strong i j)
  have hFstrong : NativeHoferCRLocalStrongL2 S Fₙ (F i) :=
    native_hofer_CR_strong_L2_restrict hSΩ _ _ (h.source_strong i)
  have hFmem (n : ℕ) : MemLp (Fₙ n) 2 μ :=
    ((h.source_bound n i).1).mono_measure (Measure.restrict_mono_set ν hSΩ)
  have hRmem (n : ℕ) : MemLp (R n) 2 μ :=
    (native_hofer_CR_rectangle_vector_memLp_two a b c d (D n) (hD n)).sub (hFmem n)
  have hRstrong : NativeHoferCRLocalStrongL2 S R (0:P→W) := by
    refine ⟨(fun n=>by
      change MemLp (R n-(0:P→W)) 2 μ
      rw [sub_zero]
      exact hRmem n),?_⟩
    have hRate : Tendsto (fun n=>((K:ℝ)*M.radius n)^2*(∫ y in ball p ε,‖H i 0 y‖^2 ∂ν))
        atTop (𝓝 0) := by
      simpa only [mul_zero,zero_pow (show (2:ℕ)≠0 by decide),zero_mul] using
        ((M.radius_decay.const_mul (K:ℝ)).pow 2).mul_const (∫ y in ball p ε,‖H i 0 y‖^2 ∂ν)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRate
      (Eventually.of_forall (fun _=>integral_nonneg (fun _=>sq_nonneg _))) ?_
    filter_upwards [h.tail] with n hn
    have hMass : (∫ y,‖M.kernel n y‖ ∂ν)=1 := by
      simp_rw [Real.norm_of_nonneg (M.nonneg n _)]
      exact M.unit_integral n
    have hh := native_hofer_CR_local_square_bound_restrict_congr
      (native_hofer_CR_rectangle_measurable a b c d) hSΩ
      (nativeHoferCRSameMapJetDefect p ε A f F (M.kernel n) i) (R n) (fun _ _=>rfl) _ (hn.1.jet_bound i)
    have hb := hh.2
    rw [hMass,one_pow,mul_one] at hb
    simpa only [Pi.zero_apply,sub_zero] using hb
  have hDstrong : NativeHoferCRLocalStrongL2 S D (F i) := by
    have hEq (n : ℕ) : Fₙ n+R n=D n := by dsimp [R]; abel
    have hh := native_hofer_CR_strong_L2_add S Fₙ R (F i) 0 hFstrong hRstrong
    simpa only [hEq,add_zero] using hh
  have hPstrong (j : Fin 2) : NativeHoferCRLocalStrongL2 S (fun n=>Pₙ n j) (P₀ j) :=
    native_hofer_CR_strong_L2_add S _ _ _ _
      (native_hofer_CR_rect_strong_L2_real_multiplier a b c d χ hχ.continuous.continuousOn
        _ _ (hHstrong j))
      (native_hofer_CR_rect_strong_L2_real_multiplier a b c d _
        (native_hofer_CR_C1_partial_continuous χ hχ (nativeHoferCRWeakAxis j)).continuousOn g q hQstrong)
  let B := nativeHoferCRCutoffErrorOperator A χ
  have hBC : ContinuousOn B T := native_hofer_CR_cutoff_error_operator_continuousOn A χ hχ hA
  have hZstrong : NativeHoferCRLocalStrongL2 S Zₙ Z₀ :=
    native_hofer_CR_strong_L2_add S _ _ _ _
      (native_hofer_CR_rect_strong_L2_real_multiplier a b c d χ hχ.continuous.continuousOn D (F i) hDstrong)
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
  have hZm : MemLp Z₀ 2 μ := native_hofer_CR_local_L2_limit_memLp S _ _ hZstrong 0 (hz 0)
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
  have hTail : ∀ᶠ n in atTop,E (Pₙ n 0)+E (Pₙ n 1)≤4*E (Zₙ n) := by
    filter_upwards [h.tail] with n hn
    let Fn := fun z=>Fₙ n z+nativeHoferCRLocalKernelCommutator p ε A (H i 0) (M.kernel n) z
    have hCut := (hn.2 a b c d hRect χ hχ hχS).2 i
    change nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare (fun z=>χ z • g n z))≤
      4*E (nativeHoferCRWeakCutoffForce A χ (g n) Fn) at hCut
    have hRight : E (nativeHoferCRWeakCutoffForce A χ (g n) Fn)=E (Zₙ n) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=ν) (native_hofer_CR_rectangle_measurable a b c d)] with z hz
      have hh := hn.1.jet_eq i (hSΩ hz)
      change D n z-Fₙ n z=nativeHoferCRLocalKernelCommutator p ε A (H i 0) (M.kernel n) z at hh
      have he : Fn z=D n z := (add_comm _ _).trans (sub_eq_iff_eq_add.mp hh).symm
      change nativeHoferCRCoordSquare (χ z • Fn z+nativeHoferCRTestCutoffError A χ (g n) z)=
        nativeHoferCRCoordSquare (χ z • D n z+nativeHoferCRTestCutoffError A χ (g n) z)
      rw [he]
    rwa [hLeft n,hRight] at hCut
  have hPw (j : Fin 2) : Tendsto (fun n=>E (Pₙ n j)) atTop (𝓝 (E (P₀ j))) :=
    native_hofer_CR_strong_L2_coordSquare_integral_tendsto S _ _ (hPstrong j) (hPm j)
  have hZw : Tendsto (fun n=>E (Zₙ n)) atTop (𝓝 (E Z₀)) :=
    native_hofer_CR_strong_L2_coordSquare_integral_tendsto S _ _ hZstrong hZm
  refine ⟨native_hofer_CR_local_L2_limit_memLp S _ _ hQstrong 0
      (native_hofer_CR_rectangle_vector_memLp_two a b c d _ (hg 0).continuous.continuousOn),
    native_hofer_CR_local_L2_limit_memLp S _ _ (hHstrong 0) 0
      (native_hofer_CR_rectangle_vector_memLp_two a b c d _ (hG 0 0).continuousOn),
    native_hofer_CR_local_L2_limit_memLp S _ _ (hHstrong 1) 0
      (native_hofer_CR_rectangle_vector_memLp_two a b c d _ (hG 0 1).continuousOn),
    native_hofer_CR_local_L2_limit_memLp S _ _ hFstrong 0 (hFmem 0),
    hPm 0,hPm 1,hZm,le_of_tendsto_of_tendsto ((hPw 0).add (hPw 1)) (hZw.const_mul 4) hTail⟩

#print axioms native_hofer_CR_true_Hessian_cutoff_energy_limit
end CannasHarness.Smooth.Ch11HoferNativeBoundary
