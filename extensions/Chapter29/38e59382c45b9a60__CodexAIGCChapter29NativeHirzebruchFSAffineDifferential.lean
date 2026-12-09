import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneHopfDescent

/-! Exact differential of the genuine normalized affine Hopf
section. The factor is determined from its literal unit norm;
both proof and evaluation use the actual Mathlib derivative. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

open Set Topology
open scoped ContDiff BigOperators
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

def hirzFSNormDen (n : ℕ) (z : HopfAffine n) : ℝ :=
  1 + ∑ k, Complex.normSq (z k)

def hirzFSCoeff (n : ℕ) (i : Fin (n+1)) (z : HopfAffine n) : ℝ :=
  ‖realifyHopfCoords n (hopfAffineHom n i z)‖⁻¹

theorem hirzFSNormDen_pos (n : ℕ) (z : HopfAffine n) : 0 < hirzFSNormDen n z := by
  unfold hirzFSNormDen
  have h : 0 ≤ ∑ k, Complex.normSq (z k) :=
    Finset.sum_nonneg (fun k _ ↦ Complex.normSq_nonneg _)
  linarith

theorem hirzFSCoeff_pos (n : ℕ) (i : Fin (n+1)) (z : HopfAffine n) :
    0 < hirzFSCoeff n i z :=
  inv_pos.mpr (norm_pos_iff.mpr (realifyHopfCoords_ne_zero n (hopfAffineRaw n i z)))

theorem hirzFSCoeff_contDiff (n : ℕ) (i : Fin (n+1)) : ContDiff ℝ ∞ (hirzFSCoeff n i) := by
  let f (z : HopfAffine n) := realifyHopfCoords n (hopfAffineHom n i z)
  have hf : ContDiff ℝ ∞ f :=
    (realifyHopfCoordsCLM n).contDiff.comp (hopfAffineHom_contDiff n i)
  have hn (z : HopfAffine n) : f z ≠ 0 := realifyHopfCoords_ne_zero n (hopfAffineRaw n i z)
  apply contDiff_iff_contDiffAt.2
  intro z
  exact ((contDiffAt_norm ℝ (hn z)).comp z hf.contDiffAt).inv (norm_ne_zero_iff.mpr (hn z))

theorem hirzFSAffine_section_scaling (n : ℕ) (i : Fin (n+1)) (z : HopfAffine n) :
    hirzHopfRawAffineSection n i z = (hirzFSCoeff n i z:ℂ) • hopfAffineHom n i z :=
  normalizeHopfRaw_complexCoords n (hopfAffineRaw n i z)

theorem hirzFSAffineHom_energy (n : ℕ) (i : Fin (n+1)) (z : HopfAffine n) :
    (∑ j, Complex.normSq (hopfAffineHom n i z j)) = hirzFSNormDen n z := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [hirzFSNormDen,hopfAffineHom_pivot,hopfAffineHom_succAbove,Complex.normSq_one]

theorem hirzFSCoeff_unit_equation (n : ℕ) (i : Fin (n+1)) (z : HopfAffine n) :
    (hirzFSCoeff n i z)^2 * hirzFSNormDen n z = 1 := by
  let p := hopfAffineSection n i z
  have H : (∑ j, Complex.normSq (hirzHopfRawAffineSection n i z j)) = 1 :=
    hirzHopfSphereComplex_unit n p
  rw [hirzFSAffine_section_scaling] at H
  have hh (j : Fin (n+1)) : Complex.normSq
      (((hirzFSCoeff n i z:ℂ) • hopfAffineHom n i z) j) =
      (hirzFSCoeff n i z)^2 * Complex.normSq (hopfAffineHom n i z j) := by
    change Complex.normSq ((hirzFSCoeff n i z:ℂ)*hopfAffineHom n i z j) = _
    rw [Complex.normSq_mul,Complex.normSq_ofReal,pow_two]
  simpa only [hh,← Finset.mul_sum,hirzFSAffineHom_energy] using H

theorem hirzFSCoeff_sq (n : ℕ) (i : Fin (n+1)) (z : HopfAffine n) :
    (hirzFSCoeff n i z)^2 = (hirzFSNormDen n z)⁻¹ := by
  have H := hirzFSCoeff_unit_equation n i z
  simpa only [one_div] using (eq_div_iff (hirzFSNormDen_pos n z).ne').2 H

def hirzFSMetric (n : ℕ) (z u : HopfAffine n) : ℝ :=
  ∑ l, hirzComplexMetricPairing (z l) (u l)

private theorem hirzFSNorm_term_derivative (n : ℕ) (j : Fin n) (z u : HopfAffine n) :
    fderiv ℝ (fun x : HopfAffine n ↦ Complex.normSq (x j)) z u =
      2 * hirzComplexMetricPairing (z j) (u j) := by
  let P : HopfAffine n →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j
  have hd : DifferentiableAt ℝ (P : HopfAffine n → ℂ) z := P.differentiableAt
  have h := hirzNormSq_fderiv_eval hd u
  rw [P.fderiv] at h
  exact h

theorem hirzFSNormDen_differentiable (n : ℕ) : Differentiable ℝ (hirzFSNormDen n) := by
  have h (j : Fin n) : Differentiable ℝ (fun z : HopfAffine n ↦ Complex.normSq (z j)) := by
    intro z
    have r : DifferentiableAt ℝ (fun z : HopfAffine n ↦ (z j).re) z :=
      (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j)).differentiableAt
    have i : DifferentiableAt ℝ (fun z : HopfAffine n ↦ (z j).im) z :=
      (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j)).differentiableAt
    have he : (fun z : HopfAffine n ↦ Complex.normSq (z j)) =
        (fun z ↦ (z j).re*(z j).re+(z j).im*(z j).im) :=
      funext fun z ↦ Complex.normSq_apply (z j)
    rw [he]
    exact (r.mul r).add (i.mul i)
  intro z
  exact (differentiableAt_const (c := (1:ℝ))).add
    (DifferentiableAt.fun_sum (fun j _ ↦ h j z))

theorem hirzFSNormDen_fderiv (n : ℕ) (z u : HopfAffine n) :
    fderiv ℝ (hirzFSNormDen n) z u = 2 * hirzFSMetric n z u := by
  let f (j : Fin n) (v : HopfAffine n) := Complex.normSq (v j)
  have h (j : Fin n) : DifferentiableAt ℝ (f j) z := by
    have r : DifferentiableAt ℝ (fun v : HopfAffine n ↦ (v j).re) z :=
      (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j)).differentiableAt
    have i : DifferentiableAt ℝ (fun v : HopfAffine n ↦ (v j).im) z :=
      (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j)).differentiableAt
    have he : f j = fun v ↦ (v j).re*(v j).re+(v j).im*(v j).im :=
      funext fun v ↦ Complex.normSq_apply (v j)
    rw [he]
    exact (r.mul r).add (i.mul i)
  change fderiv ℝ (fun v : HopfAffine n ↦ 1 + ∑ j, f j v) z u = _
  rw [fderiv_const_add,fderiv_fun_sum (fun j _ ↦ h j),sum_apply]
  simp only [f,hirzFSNorm_term_derivative,hirzFSMetric,Finset.mul_sum]

/-- Exactly dλ(u)=−λ Re⟨z,u⟩/den. -/
theorem hirzFSCoeff_fderiv (n : ℕ) (i : Fin (n+1)) (z u : HopfAffine n) :
    fderiv ℝ (hirzFSCoeff n i) z u =
      -(hirzFSCoeff n i z)*hirzFSMetric n z u / hirzFSNormDen n z := by
  let a := hirzFSCoeff n i
  let d := hirzFSNormDen n
  have ha := (hirzFSCoeff_contDiff n i).differentiable (by simp) z
  have hd := hirzFSNormDen_differentiable n z
  have heq : (a*a)*d = fun _ ↦ (1:ℝ) := by
    funext p
    change a p*a p*d p = 1
    exact (by simpa only [pow_two] using hirzFSCoeff_unit_equation n i p)
  have H := congrArg (fun L : HopfAffine n →L[ℝ] ℝ ↦ L u)
    (((ha.hasFDerivAt.mul ha.hasFDerivAt).mul hd.hasFDerivAt).fderiv)
  rw [heq,fderiv_const_apply] at H
  change (0:ℝ) = (a z*a z)*fderiv ℝ d z u +
    d z*(a z*fderiv ℝ a z u + a z*fderiv ℝ a z u) at H
  have hh : fderiv ℝ d z u = 2*hirzFSMetric n z u := hirzFSNormDen_fderiv n z u
  rw [hh] at H
  have hn := (hirzFSCoeff_pos n i z).ne'
  have hnd := (hirzFSNormDen_pos n z).ne'
  change fderiv ℝ a z u = -a z*hirzFSMetric n z u / d z
  apply (eq_div_iff hnd).2
  apply mul_left_cancel₀ hn
  linear_combination -(1/2:ℝ)*H

end CannasHarness.Delzant.Ch29Hirzebruch
