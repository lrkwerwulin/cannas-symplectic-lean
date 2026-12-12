import CannasHarness.Chapter11ViterboActualNativePositiveSpectralSplit

/-! Uniform, continuous representatives on the actual finite spectral
subspace of the periodic operator. A continuous linear right lift
through the operator gives the required pointwise sup-norm control;
a Hilbert L² estimate alone would not suffice. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
open Set Function Filter MeasureTheory Module End
open scoped NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualSpectralContinuousTrace
open Ch11ViterboPositiveSpectralSplit Ch11ViterboActualNativePositiveSpectralSplit
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualPeriodicLpBounded

theorem viterbo_positive_spectral_space_le_operator_range
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : X→L[ℝ]X) {ε : ℝ} (he : 0<ε) :
    viterboPositiveSpectralSpace K ε≤LinearMap.range K.toLinearMap := by
  refine iSup_le fun a x hx=>?_
  have hK : K x=a.val•x := mem_eigenspace_iff.mp hx
  have ha : a.val≠0 := (he.trans a.property.1).ne'
  refine ⟨(a.val⁻¹)•x,?_⟩
  change K ((a.val⁻¹)•x)=x
  rw [map_smul,hK,smul_smul,inv_mul_cancel₀ ha,one_smul]

theorem actual_viterbo_native_spectral_continuous_trace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (k T : ℝ) (hT : 0≤T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    {ε : ℝ} (he : 0<ε) :
    let G := viterboPositiveSpectralSpace (actualViterboLpEndomorphism J k T hT) ε
    ∃ U : G→L[ℝ]C(↥(Icc (0:ℝ) T),E),
      (∀ g : G, actualViterboTraceToLp T hT (U g)=(g:ActualViterboLpForcing E T)) ∧
      ∀ g : G, ∀ᵐ t ∂(actualViterboPeriodMeasure T), ‖(g:ActualViterboLpForcing E T) t‖≤‖U‖*‖g‖ := by
  let X := ActualViterboLpForcing E T
  let K := actualViterboLpEndomorphism J k T hT
  let G := viterboPositiveSpectralSpace K ε
  let F : X→ₗ[ℝ]X := K.toLinearMap
  letI : FiniteDimensional ℝ G := (actual_viterbo_native_positive_spectral_split J hJ hJi k T hT hn he).1
  have hR : G≤LinearMap.range F := viterbo_positive_spectral_space_le_operator_range K he
  obtain ⟨A,hA⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let V : G→L[ℝ]X := (A.comp (Submodule.inclusion hR)).toContinuousLinearMap
  have hKV (g : G) : K (V g)=(g:X) := by
    exact congrArg Subtype.val (LinearMap.congr_fun hA (Submodule.inclusion hR g))
  let W := actualViterboLpBoundedContinuousInverse J k T hT
  let U := W.comp V
  have hU (g : G) : actualViterboTraceToLp T hT (U g)=(g:X) := hKV g
  refine ⟨U,hU,?_⟩
  intro g
  have hAe := actual_viterbo_trace_toLp_ae T hT (U g)
  rw [hU g] at hAe
  filter_upwards [hAe] with t ht
  rw [ht]
  exact (ContinuousMap.norm_coe_le_norm (f:=U g) (projIcc 0 T hT t)).trans (U.le_opNorm g)

#print axioms viterbo_positive_spectral_space_le_operator_range
#print axioms actual_viterbo_native_spectral_continuous_trace
end CannasHarness.Smooth.Ch11ViterboActualSpectralContinuousTrace

