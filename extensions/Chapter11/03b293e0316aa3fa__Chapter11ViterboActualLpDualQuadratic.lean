import CannasHarness.Chapter11ViterboActualLpCompactSymmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Bounded real L² integral pairing and the actual quadratic part of
Viterbo's dual action, with its exact Fréchet derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualLpDualQuadratic
open Ch11ViterboActualLpEndomorphism Ch11ViterboActualLpCompactSymmetric
open Ch11ViterboActualFullLpIntegralSymmetry Ch11ViterboActualPeriodicLpRepresentative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem actual_viterbo_Lp_norm_eq_sqrt_energy (T : ℝ) (f : ActualViterboLpForcing E T) :
    ‖f‖=Real.sqrt (∫ t,‖f t‖^2 ∂(actualViterboPeriodMeasure T)) := by
  rw [Lp.norm_def,(Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.sqrt_eq_rpow,one_div]
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg
    (integral_nonneg fun t=>sq_nonneg ‖f t‖) _)

omit [InnerProductSpace ℝ E] in
theorem actual_viterbo_Lp_sq_norm_eq_energy (T : ℝ) (f : ActualViterboLpForcing E T) :
    ‖f‖^2=∫ t,‖f t‖^2 ∂(actualViterboPeriodMeasure T) := by
  rw [actual_viterbo_Lp_norm_eq_sqrt_energy T f,Real.sq_sqrt
    (integral_nonneg fun t=>sq_nonneg ‖f t‖)]

theorem actual_viterbo_Lp_pairing_norm_le (T : ℝ) (f g : ActualViterboLpForcing E T) :
    ‖actualViterboLpPairing T f g‖≤‖f‖*‖g‖ := by
  let μ := actualViterboPeriodMeasure T
  have hf : MemLp (fun t=>‖f t‖) (ENNReal.ofReal (2:ℝ)) μ := by simpa using (Lp.memLp f).norm
  have hg : MemLp (fun t=>‖g t‖) (ENNReal.ofReal (2:ℝ)) μ := by simpa using (Lp.memLp g).norm
  have hi : Integrable (fun t=>‖f t‖*‖g t‖) μ := (Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm
  have hInner := actual_viterbo_memLp_inner_integrable T f g (Lp.memLp f) (Lp.memLp g)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun t=>norm_nonneg (f t))
    (Eventually.of_forall fun t=>norm_nonneg (g t)) hf hg
  simp only [Real.rpow_two] at hh
  rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow,
    ←actual_viterbo_Lp_norm_eq_sqrt_energy T f,←actual_viterbo_Lp_norm_eq_sqrt_energy T g] at hh
  calc
    _≤∫ t,‖⟪f t,g t⟫‖ ∂μ := norm_integral_le_integral_norm _
    _≤∫ t,‖f t‖*‖g t‖ ∂μ := integral_mono hInner.norm hi fun _=>norm_inner_le_norm _ _
    _≤_ := hh

theorem actual_viterbo_Lp_pairing_comm (T : ℝ) (f g : ActualViterboLpForcing E T) :
    actualViterboLpPairing T f g=actualViterboLpPairing T g f := by
  unfold actualViterboLpPairing
  exact integral_congr_ae (Eventually.of_forall fun t=>real_inner_comm _ _)

theorem actual_viterbo_Lp_pairing_add_right (T : ℝ) (f g h : ActualViterboLpForcing E T) :
    actualViterboLpPairing T f (g+h)=actualViterboLpPairing T f g+actualViterboLpPairing T f h := by
  unfold actualViterboLpPairing
  rw [←integral_add (actual_viterbo_memLp_inner_integrable T f g (Lp.memLp f) (Lp.memLp g))
    (actual_viterbo_memLp_inner_integrable T f h (Lp.memLp f) (Lp.memLp h))]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add g h] with t ht
  rw [ht]
  simp only [Pi.add_apply,inner_add_right]

theorem actual_viterbo_Lp_pairing_smul_right (T : ℝ) (f g : ActualViterboLpForcing E T)
    (r : ℝ) :
    actualViterboLpPairing T f (r•g)=r•actualViterboLpPairing T f g := by
  unfold actualViterboLpPairing
  rw [←integral_smul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul r g] with t ht
  rw [ht]
  simp only [Pi.smul_apply,real_inner_smul_right,smul_eq_mul]

def actualViterboLpPairingBilinear (T : ℝ) :
    ActualViterboLpForcing E T→ₗ[ℝ]ActualViterboLpForcing E T→ₗ[ℝ]ℝ where
  toFun f :=
    { toFun := actualViterboLpPairing T f
      map_add' := actual_viterbo_Lp_pairing_add_right T f
      map_smul' r g := actual_viterbo_Lp_pairing_smul_right T f g r }
  map_add' f g := LinearMap.ext fun h=>by
    change actualViterboLpPairing T (f+g) h=actualViterboLpPairing T f h+actualViterboLpPairing T g h
    rw [actual_viterbo_Lp_pairing_comm T (f+g) h,actual_viterbo_Lp_pairing_add_right,
      actual_viterbo_Lp_pairing_comm T h f,actual_viterbo_Lp_pairing_comm T h g]
  map_smul' r f := LinearMap.ext fun g=>by
    change actualViterboLpPairing T (r•f) g=r•actualViterboLpPairing T f g
    rw [actual_viterbo_Lp_pairing_comm T (r•f) g,actual_viterbo_Lp_pairing_smul_right,
      actual_viterbo_Lp_pairing_comm T g f]

def actualViterboLpPairingCLM (T : ℝ) :
    ActualViterboLpForcing E T→L[ℝ]ActualViterboLpForcing E T→L[ℝ]ℝ :=
  (actualViterboLpPairingBilinear T).mkContinuous₂ 1 fun f g=>by
    change ‖actualViterboLpPairing T f g‖≤_
    simpa only [one_mul] using actual_viterbo_Lp_pairing_norm_le T f g

@[simp] theorem actual_viterbo_Lp_pairing_CLM_eval (T : ℝ) (f g : ActualViterboLpForcing E T) :
    actualViterboLpPairingCLM T f g=actualViterboLpPairing T f g := rfl

def actualViterboDualQuadratic (T : ℝ)
    (K : ActualViterboLpForcing E T→L[ℝ]ActualViterboLpForcing E T)
    (u : ActualViterboLpForcing E T) : ℝ :=
  -(1/2:ℝ)*actualViterboLpPairing T (K u) u

theorem actual_viterbo_dual_quadratic_hasFDerivAt (T : ℝ)
    (K : ActualViterboLpForcing E T→L[ℝ]ActualViterboLpForcing E T)
    (hS : ∀u v,actualViterboLpPairing T (K u) v=actualViterboLpPairing T u (K v))
    (u : ActualViterboLpForcing E T) :
    HasFDerivAt (actualViterboDualQuadratic T K)
      (-actualViterboLpPairingCLM T (K u)) u := by
  let B := (actualViterboLpPairingCLM T).comp K
  have hSym (w : ActualViterboLpForcing E T) : B w u=B u w := by
    change actualViterboLpPairing T (K w) u=actualViterboLpPairing T (K u) w
    rw [hS,actual_viterbo_Lp_pairing_comm T w (K u)]
  have h := (B.hasFDerivAt.clm_apply (hasFDerivAt_id u)).const_mul (-(1/2:ℝ))
  have hEq : (-(1/2:ℝ)) • ((B u).comp (ContinuousLinearMap.id ℝ (ActualViterboLpForcing E T))+B.flip u) =
      -actualViterboLpPairingCLM T (K u) := by
    apply ContinuousLinearMap.ext
    intro w
    change -(1/2:ℝ)*(B u w+B w u)= -B u w
    rw [hSym]
    ring
  change HasFDerivAt (actualViterboDualQuadratic T K)
    ((-(1/2:ℝ)) • ((B u).comp (ContinuousLinearMap.id ℝ (ActualViterboLpForcing E T))+B.flip u)) u at h
  rwa [hEq] at h

variable [CompleteSpace E]

theorem actual_viterbo_original_quadratic_hasFDerivAt (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJiso : ∀v,‖J v‖=‖v‖)
    (k T : ℝ) (hT : 0≤T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (u : ActualViterboLpForcing E T) :
    let K := actualViterboLpEndomorphism J k T hT
    HasFDerivAt (actualViterboDualQuadratic T K) (-actualViterboLpPairingCLM T (K u)) u :=
  actual_viterbo_dual_quadratic_hasFDerivAt T _
    (actual_viterbo_Lp_compact_endomorphism_pairing_symmetric J hJ hJiso k T hT hn) u

#print axioms actual_viterbo_Lp_pairing_norm_le
#print axioms actual_viterbo_dual_quadratic_hasFDerivAt
#print axioms actual_viterbo_original_quadratic_hasFDerivAt
end CannasHarness.Smooth.Ch11ViterboActualLpDualQuadratic

