import CannasHarness.Chapter11HoferNative61ActualCartesianMobiusJets

/-! For the same actual lifted map, at the literal inverse image of
one fixed noncritical interior point, its lifted gradient has the
exact conformal scaling and hence a coercive lower bound. No
attainment of a global infimum or full group parametrization. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
noncomputable section
open Set Complex Function Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem native_hofer_61_same_lifted_gradient_scales_exactly
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (u : P→M) (a : P→ℝ) (φ : P→P) {q z : P} {d : ℂ}
    (hq : φ z=q) (hφ : HasFDerivAt φ (nativeCayleyProdMultiplier d) z)
    (hu : MDifferentiableAt IP IE u q) (ha : DifferentiableAt ℝ a q) :
    nativeHofer61ActualLiftedGradient α R J (u∘φ) (a∘φ) z=
      ‖d‖*nativeHofer61ActualLiftedGradient α R J u a q := by
  obtain ⟨hS,hT⟩ := native_hofer_61_original_lift_both_actual_columns_after_complex_multiplier (E:=E) u a φ hq hφ hu ha
  have hBase : (u∘φ) z=u q := congrArg u hq
  have hD : ‖d‖^2=d.re^2+d.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have hSq : nativeHofer61ActualLiftedGradientSq α R J (u∘φ) (a∘φ) z=
      ‖d‖^2*nativeHofer61ActualLiftedGradientSq α R J u a q := by
    unfold nativeHofer61ActualLiftedGradientSq
    rw [hBase,hS,hT,native_hofer_61_lifted_metric_sq_rotated_columns,hD]
  unfold nativeHofer61ActualLiftedGradient
  rw [hSq,Real.sqrt_mul (sq_nonneg ‖d‖),Real.sqrt_sq (norm_nonneg d)]

theorem actual_native_hofer_61_fixed_noncritical_interior_jet_coercivity
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E)
    (hPos : ∀ p w,Form.eval₁ α p w=0→w≠0→
       0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (u : P→M) (a : P→ℝ) {q : P} (hq : q∈nativeHoferRoundDisk 1)
    (hu : MDifferentiableAt IP IE u q) (ha : DifferentiableAt ℝ a q) (hDu : mfderiv IP IE u q≠0) :
    let c := (1-‖Complex.equivRealProdCLM.symm q‖)^2*nativeHofer61ActualLiftedGradient α R J u a q
    0<c ∧ ∀ b phase : ℂ, ‖b‖<1→‖phase‖=1→
      let φ := nativeHofer61CartesianMobius b phase
      let z := nativeHofer61CartesianMobiusPreimage b phase q
      let d := nativeHofer61CartesianMobiusMultiplier b phase z
      z∈nativeHoferRoundDisk 1 ∧ φ z=q ∧
      HasFDerivAt φ (nativeCayleyProdMultiplier d) z ∧
      nativeHofer61ActualLiftedGradient α R J (u∘φ) (a∘φ) z=
        ‖d‖*nativeHofer61ActualLiftedGradient α R J u a q ∧
      c/nativeHofer61CenterGap b≤nativeHofer61ActualLiftedGradient α R J (u∘φ) (a∘φ) z := by
  have hG := native_hofer_61_actual_lifted_gradient_pos_of_noncritical_projection α R hR J hPos u a q hDu
  have hQ := (native_hofer_61_actual_round_interior_iff q).mp hq
  refine ⟨mul_pos (pow_pos (sub_pos.mpr hQ) _) hG,?_⟩
  intro b phase hb hPhase
  obtain ⟨hz,hq',hD,_,hLower⟩ := native_hofer_61_preimage_of_actual_cartesian_interior_point hb hPhase hq
  have hEq := native_hofer_61_same_lifted_gradient_scales_exactly α R J u a _ hq' hD hu ha
  refine ⟨hz,hq',hD,hEq,?_⟩
  rw [hEq]
  have h := mul_le_mul_of_nonneg_right hLower hG.le
  rwa [div_mul_eq_mul_div] at h

#print axioms native_hofer_61_same_lifted_gradient_scales_exactly
#print axioms actual_native_hofer_61_fixed_noncritical_interior_jet_coercivity
end CannasHarness.Smooth.Ch11HoferNativeBubble
