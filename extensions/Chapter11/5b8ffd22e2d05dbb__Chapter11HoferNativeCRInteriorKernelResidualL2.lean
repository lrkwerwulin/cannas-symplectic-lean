import CannasHarness.Chapter11HoferNativeCRKernelWeightedSquareMass

/-! The actual same-coefficient interior residual has a genuine
L² radius bound on the buffered ball. The proof goes through an
integrable weighted squared jet, not a uniform pointwise bound
on a merely L² input. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15800000
set_option synthInstance.maxHeartbeats 820000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

private theorem native_hofer_CR_local_L2_of_norm_sq
    (μ : Measure P) (q : P→W) (hq : AEStronglyMeasurable q μ)
    (hSq : Integrable (fun x=>‖q x‖^2) μ) : MemLp q 2 μ := by
  have hh : MemLp (fun x=>‖q x‖^((2:ℝ≥0∞).toReal)) ((2:ℝ≥0∞)/2) μ := by
    have hReal : (2:ℝ≥0∞).toReal=2 := by norm_num
    have hDiv : ((2:ℝ≥0∞)/2)=1 := ENNReal.div_self (by norm_num) (by simp)
    rw [hReal,hDiv]
    simpa only [Real.rpow_two] using memLp_one_iff_integrable.mpr hSq
  exact (memLp_norm_rpow_iff hq (p:=(2:ℝ≥0∞)) (q:=(2:ℝ≥0∞)) (by norm_num) (by simp)).mp hh

theorem native_hofer_CR_interior_same_coefficient_commutator_L2
    (p : P) (ε : ℝ) (A : P→O) {K : NNReal} (hA : LipschitzOnWith K A (ball p ε))
    (q Hs Ht F : P→W) :
    let μ := Measure.restrict ν (ball p ε)
    MemLp q 2 μ→MemLp Hs 2 μ→MemLp Ht 2 μ→MemLp F 2 μ→
    (∀ ψ : P→ℝ,ContDiff ℝ 1 ψ→tsupport ψ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ q Hs ψ domainS)→
    (∀ ψ : P→ℝ,ContDiff ℝ 1 ψ→tsupport ψ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ q Ht ψ domainT)→
    (∀ᵐ y ∂μ,Ht y-A y (Hs y)=F y)→
    ∀ (η : P→ℝ),ContDiff ℝ ∞ η→∀ ρ≥0,tsupport η⊆closedBall (0:P) ρ→
      let R := nativeHoferCRKernelResidualError p ε A q F η
      let Ω := ball p (ε-ρ)
      let M := ∫ y,‖η y‖ ∂ν
      MemLp R 2 (Measure.restrict ν Ω) ∧
      (∫ x in Ω,‖R x‖^2 ∂ν)≤((K:ℝ)*ρ)^2*M^2*(∫ y,‖Hs y‖^2 ∂μ) ∧
      Real.sqrt (∫ x in Ω,‖R x‖^2 ∂ν)≤((K:ℝ)*ρ)*M*Real.sqrt (∫ y,‖Hs y‖^2 ∂μ) := by
  dsimp only
  intro hq hHs hHt hF hS hT hEq η hη ρ hρ hηS
  let μ := Measure.restrict ν (ball p ε)
  let Ω := ball p (ε-ρ)
  let μΩ := Measure.restrict ν Ω
  let R := nativeHoferCRKernelResidualError p ε A q F η
  let C := (K:ℝ)*ρ
  let M := ∫ y,‖η y‖ ∂ν
  let U := ∫ y,‖Hs y‖^2 ∂μ
  let w := nativeHoferCRKernelWeightedNorm p ε Hs η
  let w₂ := nativeHoferCRKernelWeightedScalar p ε (fun y=>‖Hs y‖^2) η
  have hC₀ : 0≤C := mul_nonneg K.coe_nonneg hρ
  have hM₀ : 0≤M := integral_nonneg (fun _=>norm_nonneg _)
  have hηc : HasCompactSupport η :=
    (isCompact_closedBall (0:P) ρ).of_isClosed_subset (isClosed_tsupport η) hηS
  have h₁ : ContDiff ℝ 1 η :=
    hη.of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))
  obtain ⟨hw₂₀,hw₂I,hw₂mass⟩ := native_hofer_CR_kernel_squared_jet_mass p ε Hs hHs η hη.continuous hηc
  have hJ : Integrable R μΩ :=
    (native_hofer_CR_interior_same_coefficient_commutator_L1 p ε A hA q Hs Ht F
      hq hHs hHt hF hS hT hEq η hη ρ hρ hηS).1
  have hBound : ∀ᵐ x ∂μΩ,‖R x‖^2≤(C^2*M)*w₂ x := by
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=ε-ρ))] with x hx
    have hxc : dist x p+ρ<ε := by have hh := mem_ball.mp hx; linarith
    have hPt : ‖R x‖≤C*w x :=
      (native_hofer_CR_interior_same_coefficient_kernel_residual p ε A hA q Hs Ht F
        hq hHs hHt hF hS hT hEq η h₁ ρ hρ hηS x hxc).2
    have hSq : (w x)^2≤M*w₂ x :=
      native_hofer_CR_kernel_weighted_norm_sq_le_mass p x ε Hs hHs η hη.continuous hηc
    calc
      _≤(C*w x)^2 := pow_le_pow_left₀ (norm_nonneg _) hPt 2
      _=C^2*(w x)^2 := by ring
      _≤C^2*(M*w₂ x) := mul_le_mul_of_nonneg_left hSq (sq_nonneg _)
      _=_ := by ring
  have hMajor : Integrable (fun x=>(C^2*M)*w₂ x) ν := hw₂I.const_mul _
  have hMajorΩ := hMajor.mono_measure (Measure.restrict_le_self (μ:=ν) (s:=Ω))
  have hSqI : Integrable (fun x=>‖R x‖^2) μΩ := by
    apply hMajorΩ.mono' (hJ.aestronglyMeasurable.norm.pow 2)
    filter_upwards [hBound] with x hx
    change ‖(‖R x‖^2)‖≤_
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hSquare : (∫ x,‖R x‖^2 ∂μΩ)≤C^2*M^2*U := by
    calc
      _≤∫ x in Ω,(C^2*M)*w₂ x ∂ν := integral_mono_ae hSqI hMajorΩ hBound
      _≤∫ x,(C^2*M)*w₂ x ∂ν :=
        setIntegral_le_integral hMajor (ae_of_all _ (fun x=>mul_nonneg
          (mul_nonneg (sq_nonneg _) hM₀) (hw₂₀ x)))
      _=_ := by
        change (∫ x,(C^2*M)*nativeHoferCRKernelWeightedScalar p ε (fun y=>‖Hs y‖^2) η x ∂ν)=_
        rw [integral_const_mul,hw₂mass]
        change C^2*M*(U*M)=C^2*M^2*U
        ring
  have hNorm : Real.sqrt (∫ x,‖R x‖^2 ∂μΩ)≤C*M*Real.sqrt U := by
    calc
      _≤Real.sqrt (C^2*M^2*U) := Real.sqrt_le_sqrt hSquare
      _=_ := by
        rw [show C^2*M^2*U=(C*M)^2*U by ring,
          Real.sqrt_mul (sq_nonneg (C*M)),Real.sqrt_sq_eq_abs,abs_of_nonneg (mul_nonneg hC₀ hM₀)]
  exact ⟨native_hofer_CR_local_L2_of_norm_sq μΩ R hJ.aestronglyMeasurable hSqI,hSquare,hNorm⟩

#print axioms native_hofer_CR_interior_same_coefficient_commutator_L2
end CannasHarness.Smooth.Ch11HoferNativeBoundary
