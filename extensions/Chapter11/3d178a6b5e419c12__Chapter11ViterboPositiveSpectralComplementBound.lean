import CannasHarness.Chapter11ViterboPositiveSpectralSplit

/-! On the orthogonal complement of the genuine large-positive
spectral space, the operator's quadratic form is bounded above by
the cutoff. Negative eigenvalues are not artificially removed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 70000000
set_option synthInstance.maxHeartbeats 350000

noncomputable section
open Set Function Filter Topology Module End
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboPositiveSpectralComplementBound
open Ch11ViterboPositiveSpectralSplit

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

theorem viterbo_compact_symmetric_quadratic_le_of_no_large_positive_eigenvalues
    (K : X→L[ℝ]X) (hK : IsCompactOperator K) (hS : K.IsSymmetric)
    {ε : ℝ} (he : 0<ε) (hne : ∀ a : ℝ,ε<a→ ¬HasEigenvalue K.toLinearMap a)
    (x : X) : ⟪K x,x⟫≤ε*‖x‖^2 := by
  let c : ℝ := ‖K‖
  let A : X→L[ℝ]X := algebraMap ℝ (X→L[ℝ]X) c+K
  have hAs : A.IsSymmetric := by
    intro u v
    change ⟪c•u+K u,v⟫=⟪u,c•v+K v⟫
    rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hS.apply_clm]
  let B : ℝ≥0 := ⟨c+ε,add_nonneg (norm_nonneg K) he.le⟩
  have hR : spectralRadius ℝ A≤(B:ℝ≥0∞) := by
    unfold spectralRadius
    refine iSup_le fun a=>iSup_le fun ha=>?_
    have haK : a-c∈spectrum ℝ K :=
      (spectrum.add_mem_add_iff (a:=K) (r:=a-c) (s:=c)).mp
        (by simpa only [sub_add_cancel] using ha)
    have hlo : -c≤a-c := by
      have hr : (‖a-c‖₊ : ℝ≥0∞)≤spectralRadius ℝ K :=
        le_iSup_of_le (a-c) (le_iSup_of_le haK le_rfl)
      rw [K.spectralRadius_eq_nnnorm hS.isSelfAdjoint] at hr
      have hn : ‖a-c‖≤c := NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hr)
      rw [Real.norm_eq_abs] at hn
      exact (abs_le.mp hn).1
    have hhi : a-c≤ε := by
      by_contra! h
      have hE := (hK.hasEigenvalue_iff_mem_spectrum (he.trans h).ne').mpr haK
      exact hne (a-c) h hE
    have hAn : ‖a‖≤(B:ℝ) := by
      change ‖a‖≤c+ε
      rw [Real.norm_of_nonneg (by linarith only [hlo])]
      linarith only [hhi]
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hAn)
  rw [A.spectralRadius_eq_nnnorm hAs.isSelfAdjoint] at hR
  have hA : ‖A‖≤c+ε := NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hR)
  have hQ : ⟪A x,x⟫≤(c+ε)*‖x‖^2 := by
    calc
      _≤‖⟪A x,x⟫‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _≤‖A x‖*‖x‖ := norm_inner_le_norm _ _
      _≤(‖A‖*‖x‖)*‖x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _)
      _=(‖A‖*‖x‖^2) := by ring
      _≤_ := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
  change ⟪c•x+K x,x⟫≤(c+ε)*‖x‖^2 at hQ
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hQ
  linarith only [hQ]

theorem viterbo_positive_spectral_complement_quadratic_bound (K : X→L[ℝ]X)
    (hK : IsCompactOperator K) (hS : K.IsSymmetric) {ε : ℝ} (he : 0<ε)
    {x : X} (hx : x∈(viterboPositiveSpectralSpace K ε)ᗮ) :
    ⟪K x,x⟫≤ε*‖x‖^2 := by
  let G := viterboPositiveSpectralSpace K ε
  have hIn (w : X) (hw : w∈Gᗮ) : K w∈Gᗮ :=
    viterbo_positive_spectral_complement_invariant K hS ε hw
  let S := K.restrict hIn
  have hSc : IsCompactOperator S := hK.restrict' hIn
  have hSs : S.IsSymmetric := hS.restrict_invariant hIn
  have hNo (a : ℝ) (ha : ε<a) : ¬HasEigenvalue S.toLinearMap a := by
    intro hEig
    obtain ⟨w,hw,hw0⟩ := hEig.exists_hasEigenvector
    have hEq : S w=a•w := mem_eigenspace_iff.mp hw
    have hW : (w:X)∈eigenspace K.toLinearMap a := by
      apply mem_eigenspace_iff.mpr
      exact congrArg (fun w : Gᗮ=>(w:X)) hEq
    have hEx : HasEigenvalue K.toLinearMap a :=
      hasEigenvalue_of_hasEigenvector ⟨hW,fun hz=>hw0 (Subtype.ext hz)⟩
    have hwG : (w:X)∈G :=
      le_iSup (fun b : ViterboPositiveEigenvalue K ε=>eigenspace K.toLinearMap b.val)
        ⟨a,ha,hEx⟩ hW
    have hInner : ⟪(w:X),(w:X)⟫=0 :=
      Submodule.inner_right_of_mem_orthogonal hwG w.property
    exact hw0 (Subtype.ext (inner_self_eq_zero.mp hInner))
  exact viterbo_compact_symmetric_quadratic_le_of_no_large_positive_eigenvalues
    S hSc hSs he hNo (⟨x,hx⟩:Gᗮ)

#print axioms viterbo_compact_symmetric_quadratic_le_of_no_large_positive_eigenvalues
#print axioms viterbo_positive_spectral_complement_quadratic_bound
end CannasHarness.Smooth.Ch11ViterboPositiveSpectralComplementBound
