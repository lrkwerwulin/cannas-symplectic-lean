import CannasHarness.Chapter11HoferNativeCRDirectionalDistributionLpTesting
import CannasHarness.Chapter11HoferNativeHahnBanachOnTestImage

/-! An actual local real L² representative of the directional
distribution derivative, derived from genuine uniform
difference-quotient bounds on the same window. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1150000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal InnerProductSpace
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
local instance : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩

theorem native_hofer_CR_scalar_weak_directional_pairing_bounded
    (p : P) (ε γ : ℝ) (hγε : γ≤ε) (u : P→W) (hu : MemLp u 2 (Measure.restrict ν (ball p ε)))
    (e : P) (h : ℕ→ℝ) (hlim : Tendsto h atTop (𝓝 0)) (hNe : ∀ n,h n≠0)
    (hshift : ∀ n,(fun z : P=>z+h n • e) '' ball p γ⊆ball p ε)
    (B : ℝ) (hD : ∀ n,MemLp (nativeHoferCRVectorDifference u e (h n)) 2 (Measure.restrict ν (ball p γ)))
    (hB : ∀ n,(∫ z in ball p γ,‖nativeHoferCRVectorDifference u e (h n) z‖^2 ∂ν)≤B)
    (ℓ : W→L[ℝ]ℝ) (hℓ : ‖ℓ‖≤1) (φ : nativeHoferCRLocalScalarTests (ball p γ)) :
    ‖nativeHoferCRDirectionalDistributionLinear p γ u
      (hu.mono_measure (Measure.restrict_mono_set ν (ball_subset_ball hγε))) ℓ e φ‖≤
      Real.sqrt B*‖nativeHoferCRBallTestToRealLp p γ φ‖ := by
  let S := ball p γ
  let μ := Measure.restrict ν S
  let uh := nativeHoferCRVectorDifference u e
  let hu' := hu.mono_measure (Measure.restrict_mono_set ν (ball_subset_ball hγε))
  let J := nativeHoferCRDirectionalDistributionLinear p γ u hu' ℓ e
  let T := nativeHoferCRBallTestToRealLp p γ
  let V := fun n=>∫ z, (φ : P→ℝ) z • uh (h n) z ∂μ
  have hφ : ContDiff ℝ 1 (φ : P→ℝ) ∧ tsupport (φ : P→ℝ)⊆ball p γ := φ.property
  have hM := native_hofer_CR_ball_test_memLp_two p γ φ
  have hi (n : ℕ) : Integrable (fun z=>(φ : P→ℝ) z • uh (h n) z) μ :=
    native_hofer_CR_ball_test_smul_L2_field_integrable p γ φ hφ.1.continuous hφ.2 _ (hD n)
  have hI : Integrable (fun z=>fderiv ℝ (φ : P→ℝ) z e • u z) μ :=
    native_hofer_CR_ball_directional_test_field_integrable p γ φ hφ.1 hφ.2 u hu' e
  have hV := native_hofer_CR_adjoint_weak_tangential_pairing_limit p ε (ball_subset_ball hγε)
    φ hφ.1 hφ.2 u hu e h hlim hNe hshift
  have hT : Tendsto (fun n=>ℓ (V n)) atTop (𝓝 (J φ)) := by
    have he : ℓ (-(∫ z,fderiv ℝ (φ : P→ℝ) z e • u z ∂μ))=J φ := by
      rw [map_neg,←ℓ.integral_comp_comm hI]
      simp [J,μ,S,nativeHoferCRDirectionalDistributionLinear,map_smul,smul_eq_mul,mul_comm]
    exact ((ℓ.continuous.tendsto _).comp hV).congr' (Eventually.of_forall fun _=>rfl) |>.trans_eq (congrArg nhds he)
  have hBound (n : ℕ) : ‖ℓ (V n)‖≤Real.sqrt B*‖T φ‖ := by
    let x := fun z=>ℓ (uh (h n) z)
    have hx : MemLp x 2 μ := ℓ.comp_memLp' (hD n)
    have iX : Integrable (fun z=>x z^2) μ := by
      simpa only [Real.norm_eq_abs,sq_abs] using (MemLp.integrable_norm_pow (p:=2) hx (by decide))
    have hsq : (∫ z,x z^2 ∂μ)≤B := by
      refine (integral_mono iX (MemLp.integrable_norm_pow (p:=2) (hD n) (by decide)) (fun z=>?_)).trans (hB n)
      have hl : ‖x z‖≤‖uh (h n) z‖ := ((ℓ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hℓ (norm_nonneg _))).trans_eq (one_mul _)
      simpa only [Real.norm_eq_abs,sq_abs] using (pow_le_pow_left₀ (norm_nonneg _) hl 2)
    have hNx : ‖hx.toLp x‖≤Real.sqrt B := by
      rw [native_hofer_real_Lp_two_norm_toLp]
      exact Real.sqrt_le_sqrt hsq
    have he : ℓ (V n)=∫ z,x z*(φ : P→ℝ) z ∂μ := by
      change ℓ (∫ z,(φ : P→ℝ) z • uh (h n) z ∂μ)=_
      rw [←ℓ.integral_comp_comm (hi n)]
      simp [x,map_smul,smul_eq_mul,mul_comm]
    rw [he]
    exact (native_hofer_CR_real_L2_product_pairing_bound μ x φ hx hM).trans
      (mul_le_mul_of_nonneg_right hNx (norm_nonneg _))
  exact le_of_tendsto_of_tendsto hT.norm tendsto_const_nhds (Eventually.of_forall hBound)

theorem native_hofer_CR_scalar_directional_Riesz_of_uniform_weak_differences
    (p : P) (ε γ : ℝ) (hγε : γ≤ε) (u : P→W) (hu : MemLp u 2 (Measure.restrict ν (ball p ε)))
    (e : P) (h : ℕ→ℝ) (hlim : Tendsto h atTop (𝓝 0)) (hNe : ∀ n,h n≠0)
    (hshift : ∀ n,(fun z : P=>z+h n • e) '' ball p γ⊆ball p ε)
    (B : ℝ) (hD : ∀ n,MemLp (nativeHoferCRVectorDifference u e (h n)) 2 (Measure.restrict ν (ball p γ)))
    (hB : ∀ n,(∫ z in ball p γ,‖nativeHoferCRVectorDifference u e (h n) z‖^2 ∂ν)≤B)
    (ℓ : W→L[ℝ]ℝ) (hℓ : ‖ℓ‖≤1) :
    let μ := Measure.restrict ν (ball p γ)
    ∃ g : NativeHoferCRRealLpTwo μ,‖g‖≤Real.sqrt B ∧
      ∀ φ : nativeHoferCRLocalScalarTests (ball p γ),
        Integrable (fun z=>g z*(φ : P→ℝ) z) μ ∧
        (∫ z,g z*(φ : P→ℝ) z ∂μ)= -(∫ z,ℓ (u z)*fderiv ℝ (φ : P→ℝ) z e ∂μ) := by
  let μ := Measure.restrict ν (ball p γ)
  let T := nativeHoferCRBallTestToRealLp p γ
  let J := nativeHoferCRDirectionalDistributionLinear p γ u
    (hu.mono_measure (Measure.restrict_mono_set ν (ball_subset_ball hγε))) ℓ e
  have hJ (φ : nativeHoferCRLocalScalarTests (ball p γ)) : ‖J φ‖≤Real.sqrt B*‖T φ‖ :=
    native_hofer_CR_scalar_weak_directional_pairing_bounded p ε γ hγε u hu e h hlim hNe hshift B hD hB ℓ hℓ φ
  obtain ⟨_K,F,hK,hNorm,_hRestr,hVal⟩ :=
    native_hofer_CR_pairing_hahn_banach_from_test_image T J (Real.sqrt_nonneg B) hJ
  obtain ⟨g,hG,hRep⟩ := native_hofer_real_Lp_two_literal_Riesz μ F
  refine ⟨g,hG.trans_le (hNorm.trans_le hK),?_⟩
  intro φ
  have hm := native_hofer_CR_ball_test_memLp_two p γ φ
  have hae : (T φ : P→ℝ)=ᵐ[μ](φ : P→ℝ) := hm.coeFn_toLp
  refine ⟨(native_hofer_real_Lp_two_product_integrable μ g (T φ)).congr
    (hae.mono fun z hz=>congrArg (fun s=>g z*s) hz),?_⟩
  calc
    (∫ z,g z*(φ : P→ℝ) z ∂μ)=∫ z,(T φ) z*g z ∂μ := by
      apply integral_congr_ae
      filter_upwards [hae] with z hz
      rw [hz,mul_comm]
    _=F (T φ) := (hRep (T φ)).symm
    _=J φ := hVal φ

#print axioms native_hofer_CR_scalar_weak_directional_pairing_bounded
#print axioms native_hofer_CR_scalar_directional_Riesz_of_uniform_weak_differences
end CannasHarness.Smooth.Ch11HoferNativeBoundary
