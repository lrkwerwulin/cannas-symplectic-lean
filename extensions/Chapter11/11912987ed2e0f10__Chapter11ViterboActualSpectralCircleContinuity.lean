import CannasHarness.Chapter11ViterboActualNativeTimeShiftEquivariance
import Mathlib.Analysis.Normed.Group.AddCircle

/-! The genuine time-circle action is continuous on the finite
positive spectral space. Every vector in this space lies in the
range of the compact periodic inverse, and therefore admits a
continuous periodic representative; no density or continuity
assumption about rotations on all of L² is needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped NNReal ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualSpectralCircleContinuity
open Ch11ViterboPositiveSpectralSplit Ch11ViterboActualNativePositiveSpectralSplit
open Ch11ViterboActualNativePeriodicTimeShift Ch11ViterboActualNativeTimeShiftEquivariance
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpIntegratedUnique
open Ch11ViterboActualSmoothPeriodicInverse Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualLpDualQuadratic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem actual_viterbo_positive_spectral_space_le_range (K : E→L[ℝ]E) {ε : ℝ}
    (he : 0<ε) : viterboPositiveSpectralSpace K ε≤LinearMap.range K.toLinearMap := by
  apply iSup_le
  intro a u hu
  refine ⟨a.val⁻¹•u,?_⟩
  have hEq : K u=a.val•u := mem_eigenspace_iff.mp hu
  change K (a.val⁻¹•u)=u
  rw [map_smul,hEq,smul_smul,inv_mul_cancel₀ (he.trans a.property.1).ne',one_smul]

theorem actual_viterbo_positive_spectral_vector_has_continuous_circle_rep (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) {ε : ℝ} (he : 0<ε)
    (u : ActualViterboLpForcing E T)
    (hu : u∈viterboPositiveSpectralSpace (actualViterboLpEndomorphism J k T hT.le) ε) :
    ∃ f : AddCircle T→E, Continuous f ∧
      (u:ℝ→E)=ᵐ[actualViterboPeriodMeasure T] (fun t=>f (t:AddCircle T)) := by
  letI : Fact (0<T) := ⟨hT⟩
  let K := actualViterboLpEndomorphism J k T hT.le
  obtain ⟨w,hw⟩ := actual_viterbo_positive_spectral_space_le_range K he hu
  change K w=u at hw
  let y := actualViterboPeriodicInverse J k T w
  let f := AddCircle.liftIoc T 0 y
  have hY := (actual_viterbo_Lp_integrated_ode_exists_unique J hJ k T hT.le hn w).1
  refine ⟨f,AddCircle.liftIoc_zero_continuous hY.2.1.symm hY.1,?_⟩
  have hRep : (K w:ℝ→E)=ᵐ[actualViterboPeriodMeasure T] y :=
    actual_viterbo_Lp_endomorphism_formula_ae J k T hT.le w
  rw [hw] at hRep
  filter_upwards [hRep,ae_restrict_mem (μ:=(volume : Measure ℝ))
    (measurableSet_Ioc (a:=(0:ℝ)) (b:=T))] with t ht hmem
  exact ht.trans (AddCircle.liftIoc_zero_coe_apply hmem).symm

omit [CompleteSpace E] in
theorem actual_viterbo_time_shift_orbit_continuous_of_circle_rep
    (T : ℝ) (hT : 0<T) (u : ActualViterboLpForcing E T)
    (f : AddCircle T→E) (hF : Continuous f)
    (hRep : (u:ℝ→E)=ᵐ[actualViterboPeriodMeasure T] (fun t=>f (t:AddCircle T))) :
    Continuous (fun a : AddCircle T=>actualViterboNativeTimeShift T hT a u) := by
  letI : Fact (0<T) := ⟨hT⟩
  let μ := actualViterboPeriodMeasure T
  let S := actualViterboNativeTimeShift (E:=E) T hT
  have hμ : μ.real univ=T := by
    simp [μ,actualViterboPeriodMeasure,Measure.real,Measure.restrict_apply,
      Real.volume_Ioc,ENNReal.toReal_ofReal hT.le]
  have hUF := CompactSpace.uniformContinuous_of_continuous hF
  have hRot (a : AddCircle T) :
      (S a u:ℝ→E)=ᵐ[μ] (fun t=>f (a+(t:AddCircle T))) := by
    have hu := actual_viterbo_native_time_shift_ae T hT a u
    have hh := hRep.comp_tendsto (actual_viterbo_period_rotate_measurePreserving T hT a).quasiMeasurePreserving.tendsto_ae
    filter_upwards [hu,hh] with t ht hht
    change u (actualViterboPeriodRotate T hT a t)=f (actualViterboPeriodRotate T hT a t:AddCircle T) at hht
    rw [ht,hht,actual_viterbo_period_rotate_coe]
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [Metric.continuousAt_iff]
  intro ε hε
  let c := ε/(Real.sqrt T+1)
  have hc : 0<c := div_pos hε (by positivity)
  obtain ⟨r,hr,hU⟩ := Metric.uniformContinuous_iff.mp hUF c hc
  refine ⟨r,hr,fun b hb=>?_⟩
  change dist (S b u) (S a u)<ε
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  have hQ : ‖S b u-S a u‖^2≤c^2*T := by
    rw [actual_viterbo_Lp_sq_norm_eq_energy]
    have hi := actual_viterbo_Lp_forcing_square_integrable T (S b u-S a u)
    have hI : (∫ _t : ℝ,c^2 ∂μ)=c^2*T := by
      rw [integral_const,hμ,smul_eq_mul,mul_comm]
    rw [←hI]
    apply integral_mono_ae hi (integrable_const _)
    filter_upwards [Lp.coeFn_sub (S b u) (S a u),hRot b,hRot a] with t ht hbt hat
    rw [ht,Pi.sub_apply,hbt,hat]
    apply (sq_le_sq₀ (norm_nonneg _) hc.le).mpr
    rw [←dist_eq_norm]
    refine (hU ?_).le
    have he : dist (b+(t:AddCircle T)) (a+(t:AddCircle T))=dist b a := by
      rw [dist_eq_norm,dist_eq_norm]; congr 1; abel
    rwa [he]
  refine hQ.trans_lt ?_
  have hroot : c*Real.sqrt T<ε := by
    have heq : c*(Real.sqrt T+1)=ε := div_mul_cancel₀ _ (by positivity)
    linarith only [heq,hc]
  rw [←Real.sq_sqrt hT.le,←mul_pow]
  exact (sq_lt_sq₀ (mul_nonneg hc.le (Real.sqrt_nonneg T)) hε.le).mpr hroot

theorem actual_viterbo_positive_spectral_rotation_joint_continuous
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) {ε : ℝ} (he : 0<ε) :
    let G := viterboPositiveSpectralSpace (actualViterboLpEndomorphism J k T hT.le) ε
    Continuous (fun z : AddCircle T×G=>actualViterboNativeTimeShift T hT z.1 z.2.val) := by
  let K := actualViterboLpEndomorphism J k T hT.le
  let G := viterboPositiveSpectralSpace K ε
  let S := actualViterboNativeTimeShift (E:=E) T hT
  change Continuous (fun z : AddCircle T×G=>S z.1 z.2.val)
  apply continuous_iff_continuousAt.mpr
  intro z
  have hOne : Continuous (fun a : AddCircle T=>S a z.2.val) := by
    obtain ⟨f,hf,hRep⟩ := actual_viterbo_positive_spectral_vector_has_continuous_circle_rep
      J hJ k T hT hn he z.2.val z.2.property
    exact actual_viterbo_time_shift_orbit_continuous_of_circle_rep T hT _ f hf hRep
  rw [Metric.continuousAt_iff]
  intro δ hδ
  obtain ⟨r,hr,hclose⟩ := Metric.continuousAt_iff.mp hOne.continuousAt (δ/2) (half_pos hδ)
  refine ⟨min r (δ/2),lt_min hr (half_pos hδ),fun w hw=>?_⟩
  have hFst : dist w.1 z.1<r := (le_max_left _ _).trans_lt (hw.trans_le (min_le_left _ _))
  have hSnd : dist w.2 z.2<δ/2 := (le_max_right _ _).trans_lt (hw.trans_le (min_le_right _ _))
  have hOrb := hclose hFst
  calc
    _≤dist (S w.1 w.2.val) (S w.1 z.2.val)+dist (S w.1 z.2.val) (S z.1 z.2.val) :=
      dist_triangle _ _ _
    _=dist w.2 z.2+dist (S w.1 z.2.val) (S z.1 z.2.val) := by
      rw [(S w.1).isometry.dist_eq]
      rfl
    _<_ := by linarith only [hSnd,hOrb]

#print axioms actual_viterbo_positive_spectral_vector_has_continuous_circle_rep
#print axioms actual_viterbo_time_shift_orbit_continuous_of_circle_rep
#print axioms actual_viterbo_positive_spectral_rotation_joint_continuous
end CannasHarness.Smooth.Ch11ViterboActualSpectralCircleContinuity
