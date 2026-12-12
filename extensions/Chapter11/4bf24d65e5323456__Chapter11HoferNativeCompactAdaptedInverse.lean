import CannasHarness.Chapter11HoferNativeCompactCharacteristicMargin

/-! Uniform bounds for the inverses of a compact continuous family
of genuinely invertible finite-dimensional matrices, without
postulating continuity or boundedness of the inverses. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
noncomputable section
open Set Function Metric
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
variable {X V W : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Uniform positive lower norm on a compact base, by the actual
compact unit direction sphere. Empty base or trivial source is allowed. -/
theorem native_compact_continuous_injective_family_coercive {K : Set X} (hK : IsCompact K)
    (A : X→V→L[ℝ]W) (hA : ContinuousOn A K) (hInj : ∀ p∈K,Injective (A p)) :
    ∃ c : ℝ,0<c ∧ ∀ p∈K,∀ v : V,c*‖v‖≤‖A p v‖ := by
  classical
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  let S := sphere (0:V) 1
  let B := K×ˢ S
  let g (q : X×V) := ‖A q.1 q.2‖
  have hB : IsCompact B := hK.prod (isCompact_sphere _ _)
  have hg : ContinuousOn g B :=
    ((hA.comp continuous_fst.continuousOn (fun _ hz=>hz.1)).clm_apply continuous_snd.continuousOn).norm
  have hPos (q : X×V) (hq : q∈B) : 0<g q := by
    have hN := mem_sphere_zero_iff_norm.mp hq.2
    have h0 : q.2≠0 := fun h=>by simp [h] at hN
    exact norm_pos_iff.mpr (fun h=>h0 (hInj _ hq.1 (h.trans (A q.1).map_zero.symm)))
  obtain ⟨c,hc,hl⟩ : ∃ c : ℝ,0<c ∧ ∀ q∈B,c≤g q := by
    by_cases hN : B.Nonempty
    · obtain ⟨q,hq,hm⟩ := hB.exists_isMinOn hN hg
      exact ⟨g q,hPos q hq,fun _ hz=>hm hz⟩
    · exact ⟨1,zero_lt_one,fun q hq=>(hN ⟨q,hq⟩).elim⟩
  refine ⟨c,hc,fun p hp v=>?_⟩
  by_cases hv : v=0
  · simp [hv]
  · let a := ‖v‖
    have ha : 0<a := norm_pos_iff.mpr hv
    have hUnit : a⁻¹ • v∈S := by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
      exact inv_mul_cancel₀ ha.ne'
    have h : c≤‖A p (a⁻¹ • v)‖ := hl (p,a⁻¹ • v) ⟨hp,hUnit⟩
    have h' := mul_le_mul_of_nonneg_left h ha.le
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
      ←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,mul_comm a c] at h'
    exact h'

omit [FiniteDimensional ℝ V] in
theorem native_inverse_operator_norm_le_of_coercivity
    (e : V≃L[ℝ]W) {c : ℝ} (hc : 0<c) (h : ∀ v : V,c*‖v‖≤‖e v‖) :
    ‖e.symm.toContinuousLinearMap‖≤c⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
  intro w
  have h' := h (e.symm w)
  rw [e.apply_symm_apply] at h'
  change ‖e.symm w‖≤c⁻¹*‖w‖
  rw [mul_comm c⁻¹,←div_eq_mul_inv]
  exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using h')


theorem native_compact_continuous_actual_inverse_family_bound {K : Set X} (hK : IsCompact K)
    (A : X→V→L[ℝ]W) (hA : ContinuousOn A K) (hBij : ∀ p∈K,Bijective (A p)) :
    ∃ c : ℝ,0<c ∧ ∀ p∈K,
      (∀ v : V,c*‖v‖≤‖A p v‖) ∧
      ∃ e : V≃L[ℝ]W,e.toContinuousLinearMap=A p ∧ ‖e.symm.toContinuousLinearMap‖≤c⁻¹ := by
  obtain ⟨c,hc,hLower⟩ := native_compact_continuous_injective_family_coercive hK A hA (fun p hp=>(hBij p hp).1)
  refine ⟨c,hc,fun p hp=>⟨hLower p hp,?_⟩⟩
  let e := (LinearEquiv.ofBijective (A p).toLinearMap (hBij p hp)).toContinuousLinearEquiv
  have he : e.toContinuousLinearMap=A p := rfl
  exact ⟨e,he,native_inverse_operator_norm_le_of_coercivity e hc (hLower p hp)⟩

#print axioms native_compact_continuous_injective_family_coercive
#print axioms native_inverse_operator_norm_le_of_coercivity
#print axioms native_compact_continuous_actual_inverse_family_bound
end CannasHarness.Smooth.Ch11HoferNativeBoundary
