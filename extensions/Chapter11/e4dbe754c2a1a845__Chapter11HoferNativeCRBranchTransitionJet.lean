import CannasHarness.Chapter11HoferNativeReflectedCoefficientWeakJet

/-! One-sided smoothing of two genuine C¹ operator branches. Outside
a thin strip the actual functions and their derivatives agree with
the respective branch, not just their values at a selected point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W

def nativeHoferCRBranchArgument (n : ℕ) : P→L[ℝ]ℝ :=
  ((n:ℝ)+1) • ContinuousLinearMap.fst ℝ ℝ ℝ

def nativeHoferCRBranchRamp (n : ℕ) (z : P) : ℝ :=
  Real.smoothTransition (nativeHoferCRBranchArgument n z)

def nativeHoferCRSmoothBranchMix (L R : P→O) (n : ℕ) (z : P) : O :=
  L z+nativeHoferCRBranchRamp n z • (R z-L z)

theorem native_hofer_CR_smooth_branch_mix_C1
    (L R : P→O) {U : Set P} (hL : ContDiffOn ℝ 1 L U) (hR : ContDiffOn ℝ 1 R U) (n : ℕ) :
    ContDiffOn ℝ 1 (nativeHoferCRSmoothBranchMix L R n) U := by
  have h : ContDiff ℝ 1 (nativeHoferCRBranchRamp n) :=
    Real.smoothTransition.contDiff.comp (nativeHoferCRBranchArgument n).contDiff
  exact hL.add (h.contDiffOn.smul (hR.sub hL))

theorem native_hofer_CR_branch_ramp_jet (n : ℕ) (z e : P) :
    fderiv ℝ (nativeHoferCRBranchRamp n) z e=
      deriv Real.smoothTransition (nativeHoferCRBranchArgument n z)*(((n:ℝ)+1)*e.1) := by
  have hd := (Real.smoothTransition.contDiff (n:=1)).differentiable one_ne_zero
  have h := (hd _).hasDerivAt.hasFDerivAt.comp z (nativeHoferCRBranchArgument n).hasFDerivAt
  have hF : HasFDerivAt (nativeHoferCRBranchRamp n) _ z := h
  rw [hF.fderiv]
  change (((n:ℝ)+1)*e.1) • deriv Real.smoothTransition (nativeHoferCRBranchArgument n z)=_
  exact mul_comm _ _

theorem native_hofer_CR_smooth_branch_mix_jet
    (L R : P→O) (z e : P) (hL : DifferentiableAt ℝ L z) (hR : DifferentiableAt ℝ R z) (n : ℕ) :
    fderiv ℝ (nativeHoferCRSmoothBranchMix L R n) z e=
    fderiv ℝ L z e+nativeHoferCRBranchRamp n z • ((fderiv ℝ R z-fderiv ℝ L z) e)+
      (fderiv ℝ (nativeHoferCRBranchRamp n) z e) • (R z-L z) := by
  have h : ContDiff ℝ 1 (nativeHoferCRBranchRamp n) :=
    Real.smoothTransition.contDiff.comp (nativeHoferCRBranchArgument n).contDiff
  have hF : HasFDerivAt (nativeHoferCRSmoothBranchMix L R n) _ z :=
    hL.hasFDerivAt.add ((h.differentiable one_ne_zero z).hasFDerivAt.smul
      (hR.hasFDerivAt.sub hL.hasFDerivAt))
  rw [hF.fderiv]
  exact (add_assoc _ _ _).symm

theorem native_hofer_CR_smooth_transition_deriv_zero_outside
    (a : ℝ) (ha : a∉Icc (0:ℝ) 1) : deriv Real.smoothTransition a=0 := by
  have h : a<0∨1<a := by
    by_contra! hn
    exact ha ⟨hn.1,hn.2⟩
  have hEq : ∃ c : ℝ,Real.smoothTransition=ᶠ[𝓝 a](fun _ : ℝ=>c) := by
    rcases h with h|h
    · refine ⟨0,?_⟩
      filter_upwards [Iio_mem_nhds h] with x hx
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
    · refine ⟨1,?_⟩
      filter_upwards [Ioi_mem_nhds h] with x hx
      exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
  obtain ⟨c,hEq⟩ := hEq
  rw [hEq.deriv_eq,deriv_const]

theorem native_hofer_CR_transition_deriv_uniform :
    ∃ M≥0,∀ a : ℝ,‖deriv Real.smoothTransition a‖≤M := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n:=1)).continuous_deriv le_rfl).continuousOn
  refine ⟨max C 0,le_max_right _ _,fun a=>?_⟩
  by_cases ha : a∈Icc (0:ℝ) 1
  · exact (hC a ha).trans (le_max_left _ _)
  · rw [native_hofer_CR_smooth_transition_deriv_zero_outside a ha,norm_zero]
    exact le_max_right _ _

theorem native_hofer_CR_smooth_mix_eventually_branch
    (L R : P→O) (z : P) (hz : z.1≠0) :
    ∀ᶠ n : ℕ in atTop, nativeHoferCRSmoothBranchMix L R n =ᶠ[𝓝 z]
      (if z.1≤0 then L else R) := by
  by_cases h : z.1≤0
  · rw [if_pos h]
    refine Eventually.of_forall fun n=>?_ 
    have hh : ∀ᶠ w : P in 𝓝 z,w.1<0 :=
      ((continuous_fst : Continuous (fun z : P=>z.1)).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (lt_of_le_of_ne h hz)))
    filter_upwards [hh] with y hy
    have hScale : ((n:ℝ)+1)*y.1≤0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hy.le
    have hr : nativeHoferCRBranchRamp n y=0 := Real.smoothTransition.zero_of_nonpos hScale
    simp [nativeHoferCRSmoothBranchMix,hr]
  · rw [if_neg h]
    have hzP := lt_of_not_ge h
    obtain ⟨N,hN⟩ := exists_nat_gt (1/z.1)
    refine eventually_atTop.mpr ⟨N,fun n hn=>?_⟩
    have hCast : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    have hArg : 1<nativeHoferCRBranchArgument n z := by
      change 1<((n:ℝ)+1)*z.1
      exact (div_lt_iff₀ hzP).mp (hN.trans_le (by linarith))
    have hNear : ∀ᶠ y : P in 𝓝 z,1<nativeHoferCRBranchArgument n y :=
      (nativeHoferCRBranchArgument n).continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hArg)
    filter_upwards [hNear] with y hy
    have hr : nativeHoferCRBranchRamp n y=1 := Real.smoothTransition.one_of_one_le hy.le
    simp [nativeHoferCRSmoothBranchMix,hr,add_sub_cancel]

#print axioms native_hofer_CR_smooth_branch_mix_jet
#print axioms native_hofer_CR_transition_deriv_uniform
#print axioms native_hofer_CR_smooth_mix_eventually_branch
end CannasHarness.Smooth.Ch11HoferNativeBoundary
