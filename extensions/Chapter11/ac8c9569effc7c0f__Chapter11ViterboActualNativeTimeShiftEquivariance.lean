import CannasHarness.Chapter11ViterboActualCyclicIntegratedTimeShift
import CannasHarness.Chapter11ViterboActualFenchelHamiltonianCorrespondence
import CannasHarness.Chapter11ViterboActualNativePositiveSpectralSplit

/-! Commutation of genuine time rotation with the actual native compact
period inverse and symmetry of the full Fenchel action; both are
deduced from the integrated ODE and true measure-preserving map. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualNativeTimeShiftEquivariance
open Ch11ViterboActualNativePeriodicTimeShift Ch11ViterboActualCyclicIntegratedTimeShift
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpIntegratedUnique
open Ch11ViterboActualSmoothPeriodicInverse Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualLpCompactSymmetric Ch11ViterboActualLpDualQuadratic
open Ch11ViterboActualFullLpIntegralSymmetry Ch11ViterboActualLpIntegralPotential
open Ch11ViterboActualNativeDualAction Ch11ViterboPositiveSpectralSplit
open Ch11ViterboActualNativePositiveSpectralSplit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem actual_viterbo_period_inverse_time_shift_ae (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) (a : AddCircle T)
    (f : ActualViterboLpForcing E T) :
    actualViterboPeriodicInverse J k T (actualViterboNativeTimeShift T hT a f)
      =ᵐ[actualViterboPeriodMeasure T]
        (fun t=>actualViterboPeriodicInverse J k T f (actualViterboPeriodRotate T hT a t)) := by
  letI : Fact (0<T) := ⟨hT⟩
  let r : ℝ := AddCircle.equivIco T 0 a
  have hr : r∈Ico 0 T := by
    change (AddCircle.equivIco T 0 a:ℝ)∈Ico 0 T
    simpa only [zero_add] using (AddCircle.equivIco T 0 a).property
  have har : (r:AddCircle T)=a := AddCircle.coe_equivIco
  rw [←har]
  let x := actualViterboPeriodicInverse J k T f
  let y := actualViterboFoldedTrace T r x
  let sf := actualViterboNativeTimeShift T hT (r:AddCircle T) f
  have hx := (actual_viterbo_Lp_integrated_ode_exists_unique J hJ k T hT.le hn f).1
  have hy : ActualViterboCyclicIntegralSolution J k T sf y :=
    actual_viterbo_cyclic_integral_solution_translate J k T hT hr f x hx
  have hEq := (actual_viterbo_Lp_integrated_ode_exists_unique J hJ k T hT.le hn sf).2.2 y hy
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ))
    (measurableSet_Ioc (a:=(0:ℝ)) (b:=T))] with t ht
  exact (hEq (Ioc_subset_Icc_self ht)).symm.trans (actual_viterbo_foldedTrace_eq_rotate T hT hr x ht)

theorem actual_viterbo_native_period_endomorphism_time_shift (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) (a : AddCircle T)
    (f : ActualViterboLpForcing E T) :
    actualViterboLpEndomorphism J k T hT.le (actualViterboNativeTimeShift T hT a f)=
      actualViterboNativeTimeShift T hT a (actualViterboLpEndomorphism J k T hT.le f) := by
  let S := actualViterboNativeTimeShift (E:=E) T hT a
  let K := actualViterboLpEndomorphism J k T hT.le
  apply Lp.ext
  have h₁ := actual_viterbo_Lp_endomorphism_formula_ae J k T hT.le (S f)
  have h₂ := actual_viterbo_period_inverse_time_shift_ae J hJ k T hT hn a f
  have h₃ := actual_viterbo_native_time_shift_ae T hT a (K f)
  have h₄ := (actual_viterbo_Lp_endomorphism_formula_ae J k T hT.le f).comp_tendsto
    (actual_viterbo_period_rotate_measurePreserving T hT a).quasiMeasurePreserving.tendsto_ae
  exact h₁.trans (h₂.trans (h₃.trans h₄).symm)

omit [CompleteSpace E] in
theorem actual_viterbo_period_rotate_integral_invariant (T : ℝ) (hT : 0<T)
    (a : AddCircle T) (g : ℝ→E) (hg : AEStronglyMeasurable g (actualViterboPeriodMeasure T)) :
    (∫ t,g (actualViterboPeriodRotate T hT a t) ∂actualViterboPeriodMeasure T)=
      ∫ t,g t ∂actualViterboPeriodMeasure T := by
  have hm := actual_viterbo_period_rotate_measurePreserving T hT a
  have hg' : AEStronglyMeasurable g
      (Measure.map (actualViterboPeriodRotate T hT a) (actualViterboPeriodMeasure T)) := by
    rwa [hm.map_eq]
  have h := integral_map hm.measurable.aemeasurable hg'
  rw [hm.map_eq] at h
  exact h.symm

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

theorem actual_viterbo_native_time_shift_pairing (T : ℝ) (hT : 0<T) (a : AddCircle T)
    (u v : ActualViterboLpForcing U T) :
    actualViterboLpPairing T (actualViterboNativeTimeShift T hT a u) (actualViterboNativeTimeShift T hT a v)=
      actualViterboLpPairing T u v := by
  let S := actualViterboNativeTimeShift (E:=U) T hT a
  let r := actualViterboPeriodRotate T hT a
  let μ := actualViterboPeriodMeasure T
  have hm := actual_viterbo_memLp_inner_integrable T u v (Lp.memLp u) (Lp.memLp v)
  change (∫ t,⟪S u t,S v t⟫ ∂μ)=(∫ t,⟪u t,v t⟫ ∂μ)
  calc
    _=(∫ t,⟪u (r t),v (r t)⟫ ∂μ) := by
      apply integral_congr_ae
      filter_upwards [actual_viterbo_native_time_shift_ae T hT a u,
        actual_viterbo_native_time_shift_ae T hT a v] with t hu hv
      rw [hu,hv]
    _=_ := actual_viterbo_period_rotate_integral_invariant T hT a _ hm.aestronglyMeasurable

theorem actual_viterbo_native_time_shift_integral_potential (T : ℝ) (hT : 0<T) (a : AddCircle T)
    (G : U→ℝ) (hG : Continuous G) (u : ActualViterboLpForcing U T) :
    actualViterboIntegralPotential T G (actualViterboNativeTimeShift T hT a u)=
      actualViterboIntegralPotential T G u := by
  let S := actualViterboNativeTimeShift (E:=U) T hT a
  let r := actualViterboPeriodRotate T hT a
  let μ := actualViterboPeriodMeasure T
  change (∫ t,G (S u t) ∂μ)=(∫ t,G (u t) ∂μ)
  calc
    _=(∫ t,G (u (r t)) ∂μ) := by
      apply integral_congr_ae
      filter_upwards [actual_viterbo_native_time_shift_ae T hT a u] with t ht
      rw [ht]
    _=_ := actual_viterbo_period_rotate_integral_invariant T hT a _
      (hG.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))

variable [CompleteSpace U]

theorem actual_viterbo_native_time_shift_preserves_action (J : U→L[ℝ]U)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) (a : AddCircle T)
    (G : U→ℝ) (hG : Continuous G) (u : ActualViterboLpForcing U T) :
    actualViterboNativeDualAction J k T hT.le G (actualViterboNativeTimeShift T hT a u)=
      actualViterboNativeDualAction J k T hT.le G u := by
  unfold actualViterboNativeDualAction actualViterboDualQuadratic
  rw [actual_viterbo_native_period_endomorphism_time_shift J hJ k T hT hn,
    actual_viterbo_native_time_shift_pairing,actual_viterbo_native_time_shift_integral_potential T hT a G hG]

theorem actual_viterbo_native_time_shift_preserves_spectral_summands (J : U→L[ℝ]U)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) (a : AddCircle T) (ε : ℝ) :
    let K := actualViterboLpEndomorphism J k T hT.le
    let G := viterboPositiveSpectralSpace K ε
    let W := actualViterboLpSpectralComplement T G
    let S := actualViterboNativeTimeShift (E:=U) T hT a
    (∀u∈G,S u∈G) ∧ (∀u∈W,S u∈W) := by
  let K := actualViterboLpEndomorphism J k T hT.le
  let G := viterboPositiveSpectralSpace K ε
  let W := actualViterboLpSpectralComplement T G
  let S := actualViterboNativeTimeShift (E:=U) T hT
  letI := actualViterboNativeLpInnerProductSpace (E:=U) T
  have hG (b : AddCircle T) (u : ActualViterboLpForcing U T) (hu : u∈G) : S b u∈G := by
    have hCom (v : ActualViterboLpForcing U T) :
        (S b).toLinearMap (K v)=K ((S b).toLinearMap v) := by
      change S b (K v)=K (S b v)
      exact (actual_viterbo_native_period_endomorphism_time_shift J hJ k T hT hn b v).symm
    exact viterbo_positive_spectral_space_le_of_commute (X:=ActualViterboLpForcing U T)
      K ε (S b).toLinearMap hCom hu
  refine ⟨hG a,?_⟩
  intro u hu
  apply (actual_viterbo_lp_spectral_complement_mem T G (S a u)).mpr
  intro v hv
  have hInv : S a (S (-a) v)=v := by
    dsimp [S]
    rw [←actual_viterbo_native_time_shift_add,add_neg_cancel,actual_viterbo_native_time_shift_zero]
  have hz := (actual_viterbo_lp_spectral_complement_mem T G u).mp hu (S (-a) v) (hG (-a) v hv)
  rw [←hInv,actual_viterbo_native_time_shift_pairing]
  exact hz

#print axioms actual_viterbo_native_period_endomorphism_time_shift
#print axioms actual_viterbo_native_time_shift_preserves_action
#print axioms actual_viterbo_native_time_shift_preserves_spectral_summands
end CannasHarness.Smooth.Ch11ViterboActualNativeTimeShiftEquivariance
