import CannasHarness.CodexAIGCChapter29NativeHirzebruchFSAffineDifferential

/-! Actual real curvature coefficients of the normalized Hopf
section. Finite projective pivots are all treated by the same
insertNth/erase-pivot identity. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

open Set Topology
open scoped ContDiff BigOperators Matrix
open CannasHarness.Smooth CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

private def hirzFSPivotCLM (n : ℕ) (i : Fin (n+1)) : HopfAffine n →L[ℝ] HopfCoords n :=
  ContinuousLinearMap.pi fun k ↦ i.succAboveCases
    (0 : HopfAffine n →L[ℝ] ℂ)
    (fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j) k

private theorem hirzFSPivotCLM_zero (n : ℕ) (i : Fin (n+1)) (u : HopfAffine n) :
    hirzFSPivotCLM n i u i = 0 := by
  simp [hirzFSPivotCLM]

private theorem hirzFSPivotCLM_succAbove (n : ℕ) (i : Fin (n+1)) (u : HopfAffine n) (j : Fin n) :
    hirzFSPivotCLM n i u (i.succAbove j) = u j := by
  simp [hirzFSPivotCLM]

private theorem hirzFSAffineHom_hasFDeriv (n : ℕ) (i : Fin (n+1)) (z : HopfAffine n) :
    HasFDerivAt (hopfAffineHom n i) (hirzFSPivotCLM n i) z := by
  apply hasFDerivAt_pi''
  intro k
  refine i.succAboveCases ?_ (fun j ↦ ?_) k
  · have he : (fun v : HopfAffine n ↦ hopfAffineHom n i v i) = fun _ ↦ 1 :=
      funext (hopfAffineHom_pivot n i)
    have hd : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) ↦ ℂ) i).comp
        (hirzFSPivotCLM n i) = 0 := by
      ext v
      exact hirzFSPivotCLM_zero n i v
    rw [he,hd]
    exact hasFDerivAt_const 1 z
  · have he : (fun v : HopfAffine n ↦ hopfAffineHom n i v (i.succAbove j)) = fun v ↦ v j :=
      funext (fun v ↦ hopfAffineHom_succAbove n i v j)
    have hd : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) ↦ ℂ) (i.succAbove j)).comp
        (hirzFSPivotCLM n i) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j := by
      ext v
      exact hirzFSPivotCLM_succAbove n i v j
    rw [he,hd]
    exact hasFDerivAt_apply j z

private theorem hirzFSRawSection_fderiv_real (n : ℕ) (i : Fin (n+1)) (z u : HopfAffine n) :
    fderiv ℝ (hirzHopfRawAffineSection n i) z u =
      (hirzFSCoeff n i z) • (hirzFSPivotCLM n i u) +
      (fderiv ℝ (hirzFSCoeff n i) z u) • hopfAffineHom n i z := by
  have he : hirzHopfRawAffineSection n i =
      (hirzFSCoeff n i) • (hopfAffineHom n i) := by
    funext v k
    have hh := congrFun (hirzFSAffine_section_scaling n i v) k
    change hirzHopfRawAffineSection n i v k = (hirzFSCoeff n i v:ℂ)*hopfAffineHom n i v k at hh
    change hirzHopfRawAffineSection n i v k = hirzFSCoeff n i v • hopfAffineHom n i v k
    exact hh.trans Complex.real_smul.symm
  have hD := ((hirzFSCoeff_contDiff n i).differentiable (by simp) z).hasFDerivAt.smul
    (hirzFSAffineHom_hasFDeriv n i z)
  rw [he,hD.fderiv]
  rfl

theorem hirzFSRawSection_fderiv_pivot (n : ℕ) (i : Fin (n+1)) (z u : HopfAffine n) :
    fderiv ℝ (hirzHopfRawAffineSection n i) z u i = (fderiv ℝ (hirzFSCoeff n i) z u : ℂ) := by
  rw [hirzFSRawSection_fderiv_real]
  change hirzFSCoeff n i z • (hirzFSPivotCLM n i u i) +
    fderiv ℝ (hirzFSCoeff n i) z u • (hopfAffineHom n i z i) = _
  rw [hirzFSPivotCLM_zero,hopfAffineHom_pivot,smul_zero,zero_add,Complex.real_smul,mul_one]

theorem hirzFSRawSection_fderiv_succAbove (n : ℕ) (i : Fin (n+1)) (z u : HopfAffine n) (j : Fin n) :
    fderiv ℝ (hirzHopfRawAffineSection n i) z u (i.succAbove j) =
      (hirzFSCoeff n i z:ℂ)*u j + (fderiv ℝ (hirzFSCoeff n i) z u:ℂ)*z j := by
  rw [hirzFSRawSection_fderiv_real]
  change hirzFSCoeff n i z • (hirzFSPivotCLM n i u (i.succAbove j)) +
    fderiv ℝ (hirzFSCoeff n i) z u • (hopfAffineHom n i z (i.succAbove j)) = _
  rw [hirzFSPivotCLM_succAbove,hopfAffineHom_succAbove,Complex.real_smul,Complex.real_smul]

def hirzFSSymplecticPair (n : ℕ) (u v : HopfAffine n) : ℝ :=
  ∑ j, hirzComplexPairing (u j) (v j)

theorem hirzFSSymplecticPair_skew (n : ℕ) (u v : HopfAffine n) :
    hirzFSSymplecticPair n u v = -hirzFSSymplecticPair n v u := by
  unfold hirzFSSymplecticPair
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold hirzComplexPairing
  ring

private theorem hirzFSComplexPairing_real_real (a b : ℝ) :
    hirzComplexPairing (a:ℂ) (b:ℂ) = 0 := by simp [hirzComplexPairing]

private theorem hirzFSComplexPairing_realMix (a b c : ℝ) (z u v : ℂ) :
    hirzComplexPairing ((a:ℂ)*u+(b:ℂ)*z) ((a:ℂ)*v+(c:ℂ)*z) =
      a^2 * hirzComplexPairing u v + (a*c)*hirzComplexPairing u z +
        (b*a)*hirzComplexPairing z v := by
  simp only [hirzComplexPairing,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- Pointwise actual affine coefficients of the already verified
projective curvature, expressed by its normalized homogeneous
section. There is no sign or factor of two ambiguity. -/
theorem hirzFSAffineCurvature_real_kernel (n : ℕ) (i : Fin (n+1)) (z u v : HopfAffine n) :
    Form.eval₂ (Form.pullback (E := HopfAffine n) (hirzHopfRawAffineSection n i)
      (hirzComplexCurvature n)) z u v =
      hirzFSSymplecticPair n u v / hirzFSNormDen n z -
      (hirzFSMetric n z u * hirzFSSymplecticPair n z v -
        hirzFSSymplecticPair n z u * hirzFSMetric n z v) / (hirzFSNormDen n z)^2 := by
  let a := hirzFSCoeff n i z
  let b := fderiv ℝ (hirzFSCoeff n i) z u
  let c := fderiv ℝ (hirzFSCoeff n i) z v
  let d := hirzFSNormDen n z
  rw [hirzComplexCurvature_pullback_eval,Fin.sum_univ_succAbove _ i,
    hirzFSRawSection_fderiv_pivot,hirzFSRawSection_fderiv_pivot,
    hirzFSComplexPairing_real_real,zero_add]
  simp only [hirzFSRawSection_fderiv_succAbove,hirzFSComplexPairing_realMix]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  change a^2*hirzFSSymplecticPair n u v+(a*c)*hirzFSSymplecticPair n u z+
    (b*a)*hirzFSSymplecticPair n z v = _
  rw [hirzFSSymplecticPair_skew n u z]
  have h₀ : a^2 = d⁻¹ := hirzFSCoeff_sq n i z
  have h₁ : b = -a*hirzFSMetric n z u/d := hirzFSCoeff_fderiv n i z u
  have h₂ : c = -a*hirzFSMetric n z v/d := hirzFSCoeff_fderiv n i z v
  have hd : d ≠ 0 := (hirzFSNormDen_pos n z).ne'
  change _ = hirzFSSymplecticPair n u v/d -
    (hirzFSMetric n z u*hirzFSSymplecticPair n z v -
      hirzFSSymplecticPair n z u*hirzFSMetric n z v)/d^2
  rw [h₁,h₂]
  linear_combination
    (hirzFSSymplecticPair n u v + hirzFSMetric n z v*hirzFSSymplecticPair n z u/d -
      hirzFSMetric n z u*hirzFSSymplecticPair n z v/d)*h₀

end CannasHarness.Delzant.Ch29Hirzebruch
