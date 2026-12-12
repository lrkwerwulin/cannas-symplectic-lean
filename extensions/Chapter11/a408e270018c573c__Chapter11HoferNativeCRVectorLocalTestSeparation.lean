import CannasHarness.Chapter11HoferNativeCRScalarLocalTestSeparation

/-! Recover the actual vector representative from its four real
coordinate tests on exactly the same restricted measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12400000
set_option synthInstance.maxHeartbeats 690000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_same_ball_L2_vector_smooth_tests_detect_ae_zero
    (p : P) (ε : ℝ) (g : P→W) :
    let μ := Measure.restrict ν (ball p ε)
    MemLp g 2 μ→
    (∀ φ : P→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆ball p ε→(∫ z,φ z • g z ∂μ)=0)→
    g=ᵐ[μ] (fun _=>0) := by
  dsimp only
  intro hg hT
  let μ := Measure.restrict ν (ball p ε)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  have hCoord (k : Fin 4) : ∀ᵐ z ∂μ,nativeHoferCRWeakTargetCoordinate k (g z)=0 := by
    let ℓ := nativeHoferCRWeakTargetCoordinate k
    apply native_hofer_CR_same_ball_scalar_smooth_tests_detect_ae_zero p ε (fun z=>ℓ (g z))
      (ℓ.integrable_comp (hg.integrable (by norm_num)))
    intro φ hφ hS
    have hK : HasCompactSupport φ :=
      (isCompact_closedBall p ε).of_isClosed_subset (isClosed_tsupport φ) (hS.trans ball_subset_closedBall)
    have hI := native_hofer_CR_compact_test_memLp_two_integrable μ φ hφ.continuous hK g hg
    calc
      (∫ z,φ z*ℓ (g z) ∂μ)=(∫ z,ℓ (φ z • g z) ∂μ) := by
        apply integral_congr_ae (ae_of_all _ (fun z=>?_))
        exact (map_smul ℓ (φ z) (g z)).symm
      _=ℓ (∫ z,φ z • g z ∂μ) := ℓ.integral_comp_comm hI
      _=0 := by rw [hT φ hφ hS,map_zero]
  filter_upwards [ae_all_iff.mpr hCoord] with z hz
  apply native_hofer_CR_weak_target_projection_ext
  intro k
  rw [map_zero]
  exact hz k

/-- The two actual L² vectors agree a.e. if their genuine tested
Bochner pairings against all compact C² scalar tests agree. -/
theorem native_hofer_CR_same_ball_L2_vector_C2_tests_detect_ae_eq
    (p : P) (ε : ℝ) (g f : P→W) :
    let μ := Measure.restrict ν (ball p ε)
    MemLp g 2 μ→MemLp f 2 μ→
    (∀ φ : P→ℝ,ContDiff ℝ 2 φ→tsupport φ⊆ball p ε→
      (∫ z,φ z • g z ∂μ)=∫ z,φ z • f z ∂μ)→g=ᵐ[μ] f := by
  dsimp only
  intro hg hf hT
  let μ := Measure.restrict ν (ball p ε)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  have hSmoothness : (2:ℕ∞ω)≤(∞:ℕ∞ω) := WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top)
  have h :
      (fun z=>g z-f z)=ᵐ[μ](fun _=>0) := by
    apply native_hofer_CR_same_ball_L2_vector_smooth_tests_detect_ae_zero p ε _ (hg.sub hf)
    intro φ hφ hS
    have hK : HasCompactSupport φ :=
      (isCompact_closedBall p ε).of_isClosed_subset (isClosed_tsupport φ) (hS.trans ball_subset_closedBall)
    have h₁ := native_hofer_CR_compact_test_memLp_two_integrable μ φ hφ.continuous hK g hg
    have h₂ := native_hofer_CR_compact_test_memLp_two_integrable μ φ hφ.continuous hK f hf
    change (∫ z,φ z • (g z-f z) ∂μ)=0
    rw [show (fun z=>φ z • (g z-f z))=(fun z=>φ z • g z-φ z • f z) from
      funext (fun _=>smul_sub _ _ _),integral_sub h₁ h₂,hT φ (hφ.of_le hSmoothness) hS,sub_self]
  exact h.mono (fun _ hz=>sub_eq_zero.mp hz)

#print axioms native_hofer_CR_same_ball_L2_vector_smooth_tests_detect_ae_zero
#print axioms native_hofer_CR_same_ball_L2_vector_C2_tests_detect_ae_eq
end CannasHarness.Smooth.Ch11HoferNativeBoundary
