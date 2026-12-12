import CannasHarness.Chapter11HoferNativeCRInteriorWeakKernelDerivative

/-! The actual local mollifier has a true same-coefficient residual.
Its commutator is bounded by the Lipschitz bound times the
kernel radius times the local kernel-weighted derivative norm.
This is not an absolute uniform pointwise bound on an L² jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 760000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRLocalKernelCommutator
    (p : P) (ε : ℝ) (A : P→O) (V : P→W) (η : P→ℝ) (x : P) : W :=
  ∫ y,η (x-y) • (A y-A x) (V y) ∂(Measure.restrict ν (ball p ε))

theorem native_hofer_CR_kernel_commutator_integrable_and_radius_bound
    (p : P) (ε : ℝ) (A : P→O) {K : NNReal} (hA : LipschitzOnWith K A (ball p ε))
    (V : P→W) (hV : MemLp V 2 (Measure.restrict ν (ball p ε)))
    (η : P→ℝ) (hη : ContDiff ℝ 1 η) (ρ : ℝ) (hρ : 0≤ρ)
    (hηS : tsupport η⊆closedBall (0:P) ρ) (x : P) (hx : dist x p+ρ<ε) :
    let μ := Measure.restrict ν (ball p ε)
    Integrable (fun y=>η (x-y) • (A y-A x) (V y)) μ ∧
    ‖nativeHoferCRLocalKernelCommutator p ε A V η x‖≤
      ((K:ℝ)*ρ)*(∫ y,‖η (x-y)‖*‖V y‖ ∂μ) := by
  dsimp only
  let μ := Measure.restrict ν (ball p ε)
  let ψ := nativeHoferCRTranslatedKernelTest η x
  let B : P→O := fun y=>A y-A x
  have hxB : x∈ball p ε := mem_ball.mpr (by linarith)
  haveI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  have hψS : tsupport ψ⊆ball p ε := native_hofer_CR_translated_kernel_test_support p x ε ρ hx η hηS
  have hψC : Continuous ψ := (native_hofer_CR_translated_kernel_test_C1 η hη x).continuous
  have hψK : HasCompactSupport ψ :=
    (isCompact_closedBall p ε).of_isClosed_subset (isClosed_tsupport ψ) (hψS.trans ball_subset_closedBall)
  have hWI : Integrable (fun y=>ψ y • V y) μ :=
    native_hofer_CR_compact_test_memLp_two_integrable μ ψ hψC hψK V hV
  have hMaj : Integrable (fun y=>((K:ℝ)*ρ)*(‖ψ y‖*‖V y‖)) μ := by
    simpa only [norm_smul] using hWI.norm.const_mul ((K:ℝ)*ρ)
  have hBC : ContinuousOn B (ball p ε) := hA.continuousOn.sub continuousOn_const
  have hBM : AEStronglyMeasurable B μ := hBC.aestronglyMeasurable measurableSet_ball
  have hEval : Continuous (fun u : O×W=>u.1 u.2) := continuous_fst.clm_apply continuous_snd
  have hMeas : AEStronglyMeasurable (fun y=>ψ y • B y (V y)) μ :=
    hψC.aestronglyMeasurable.smul (hEval.comp_aestronglyMeasurable (hBM.prodMk hV.aestronglyMeasurable))
  have hBound : ∀ᵐ y ∂μ,‖ψ y • B y (V y)‖≤((K:ℝ)*ρ)*(‖ψ y‖*‖V y‖) := by
    filter_upwards [ae_restrict_mem (μ:=ν) measurableSet_ball] with y hy
    by_cases hy0 : ψ y=0
    · simp [hy0]
    · have hen : x-y∈tsupport η := subset_tsupport η hy0
      have hDist := native_hofer_CR_kernel_support_controls_distance η ρ hηS x y hen
      have hBnd : ‖B y‖≤(K:ℝ)*ρ := by
        change ‖A y-A x‖≤_
        rw [←dist_eq_norm]
        exact (hA.dist_le_mul y hy x hxB).trans (mul_le_mul_of_nonneg_left hDist K.coe_nonneg)
      rw [norm_smul]
      calc
        _≤‖ψ y‖*((K:ℝ)*ρ*‖V y‖) := mul_le_mul_of_nonneg_left
          (((B y).le_opNorm (V y)).trans (mul_le_mul_of_nonneg_right hBnd (norm_nonneg _))) (norm_nonneg _)
        _=_ := by ring
  refine ⟨hMaj.mono' hMeas hBound,?_⟩
  have hN := norm_integral_le_of_norm_le hMaj hBound
  rwa [integral_const_mul] at hN

theorem native_hofer_CR_interior_same_coefficient_kernel_residual
    (p : P) (ε : ℝ) (A : P→O) {K : NNReal} (hA : LipschitzOnWith K A (ball p ε))
    (q Hs Ht F : P→W) :
    let μ := Measure.restrict ν (ball p ε)
    MemLp q 2 μ→MemLp Hs 2 μ→MemLp Ht 2 μ→MemLp F 2 μ→
    (∀ ψ : P→ℝ,ContDiff ℝ 1 ψ→tsupport ψ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ q Hs ψ domainS)→
    (∀ ψ : P→ℝ,ContDiff ℝ 1 ψ→tsupport ψ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ q Ht ψ domainT)→
    (∀ᵐ y ∂μ,Ht y-A y (Hs y)=F y)→
    ∀ (η : P→ℝ),ContDiff ℝ 1 η→∀ ρ≥0,tsupport η⊆closedBall (0:P) ρ→
    ∀ x,dist x p+ρ<ε→
      let D := fderiv ℝ (nativeHoferCRLocalSmoothKernel p ε q η) x
      let R := D domainT-A x (D domainS)
      R=nativeHoferCRLocalSmoothKernel p ε F η x+nativeHoferCRLocalKernelCommutator p ε A Hs η x ∧
      ‖R-nativeHoferCRLocalSmoothKernel p ε F η x‖≤
        ((K:ℝ)*ρ)*(∫ y,‖η (x-y)‖*‖Hs y‖ ∂μ) := by
  dsimp only
  intro hq hHs hHt hF hS hT hEq η hη ρ hρ hηS x hx
  let μ := Measure.restrict ν (ball p ε)
  let ψ := nativeHoferCRTranslatedKernelTest η x
  let I := nativeHoferCRLocalKernelCommutator p ε A Hs η x
  let D := fderiv ℝ (nativeHoferCRLocalSmoothKernel p ε q η) x
  have hWs : D domainS=nativeHoferCRLocalSmoothKernel p ε Hs η x :=
    native_hofer_CR_interior_weak_kernel_derivative p ε q Hs hq domainS hS η hη ρ hηS x hx
  have hWt : D domainT=nativeHoferCRLocalSmoothKernel p ε Ht η x :=
    native_hofer_CR_interior_weak_kernel_derivative p ε q Ht hq domainT hT η hη ρ hηS x hx
  have hBound := native_hofer_CR_kernel_commutator_integrable_and_radius_bound p ε A hA
    Hs hHs η hη ρ hρ hηS x hx
  haveI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  have hψS : tsupport ψ⊆ball p ε := native_hofer_CR_translated_kernel_test_support p x ε ρ hx η hηS
  have hψC : Continuous ψ := (native_hofer_CR_translated_kernel_test_C1 η hη x).continuous
  have hψK : HasCompactSupport ψ :=
    (isCompact_closedBall p ε).of_isClosed_subset (isClosed_tsupport ψ) (hψS.trans ball_subset_closedBall)
  have iS := native_hofer_CR_compact_test_memLp_two_integrable μ ψ hψC hψK Hs hHs
  have iT := native_hofer_CR_compact_test_memLp_two_integrable μ ψ hψC hψK Ht hHt
  have iF := native_hofer_CR_compact_test_memLp_two_integrable μ ψ hψC hψK F hF
  have iAS : Integrable (fun y=>ψ y • A x (Hs y)) μ := by
    simpa only [map_smul] using (A x).integrable_comp iS
  have hComm : (∫ y,ψ y • A x (Hs y) ∂μ)=A x (∫ y,ψ y • Hs y ∂μ) := by
    simpa only [map_smul] using (A x).integral_comp_comm iS
  have hIdent : D domainT-A x (D domainS)=nativeHoferCRLocalSmoothKernel p ε F η x+I := by
    rw [hWs,hWt,native_hofer_CR_kernel_eq_actual_restricted_integral p ε Hs η x,
      native_hofer_CR_kernel_eq_actual_restricted_integral p ε Ht η x,
      native_hofer_CR_kernel_eq_actual_restricted_integral p ε F η x]
    change (∫ y,ψ y • Ht y ∂μ)-A x (∫ y,ψ y • Hs y ∂μ)=(∫ y,ψ y • F y ∂μ)+I
    rw [←hComm,←integral_sub iT iAS]
    calc
      _=(∫ y,ψ y • F y + ψ y • (A y-A x) (Hs y) ∂μ) := by
        apply integral_congr_ae
        filter_upwards [hEq] with y hy
        rw [←hy,sub_apply,←smul_add,←smul_sub]
        congr 1
        abel
      _=_ := integral_add iF hBound.1
  change _ ∧ ‖(D domainT-A x (D domainS))-nativeHoferCRLocalSmoothKernel p ε F η x‖≤_
  exact ⟨hIdent,by rw [hIdent,add_sub_cancel_left]; exact hBound.2⟩

#print axioms native_hofer_CR_kernel_commutator_integrable_and_radius_bound
#print axioms native_hofer_CR_interior_same_coefficient_kernel_residual
end CannasHarness.Smooth.Ch11HoferNativeBoundary
