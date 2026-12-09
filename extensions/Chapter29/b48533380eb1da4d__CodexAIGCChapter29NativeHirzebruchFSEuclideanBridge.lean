import CannasHarness.CodexAIGCChapter29NativeHirzebruchFSAffineKernel

/-! Exact normalization in the Euclidean affine chart model of
Homework 12. The independently descended Hopf form has exactly
the listed Hermitian kernel on every actual affine chart of CPⁿ.
This does not import the separately defined V421 global FS form. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

open Set Topology
open scoped Manifold ContDiff BigOperators Matrix InnerProductSpace ComplexConjugate
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth
local notation "Iₕ" n => 𝓘(ℝ,HopfAffine n)
local notation "Iₑ" n => 𝓘(ℝ,(EuclideanSpace ℂ (Fin n)))

/-- Actual change of normed models: the identity on each complex
coordinate, with the finite Euclidean norm on the target. -/
def hirzFSPiEuclidean (n : ℕ) : HopfAffine n ≃L[ℝ] (EuclideanSpace ℂ (Fin n)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℂ)).symm

theorem hirzFSPiEuclidean_apply (n : ℕ) (z : HopfAffine n) (j : Fin n) :
    hirzFSPiEuclidean n z j = z j := rfl

theorem hirzFSPiEuclidean_representative (n : ℕ) (i : Fin (n+1)) (z : (EuclideanSpace ℂ (Fin n))) :
    hopfAffineHom n i ((hirzFSPiEuclidean n).symm z) =
      i.insertNth (1:ℂ) (fun j ↦ z j) := rfl

theorem hirzFSPiEuclidean_read_mk (n : ℕ) (i : Fin (n+1)) (v : HopfRaw n) :
    hirzFSPiEuclidean n (hopfAffineCoordinates n i (Projectivization.mk' ℂ v)) =
      WithLp.toLp 2 (fun j : Fin n ↦ v.val (i.succAbove j) / v.val i) := rfl

theorem hirzFSPiEuclidean_normDen (n : ℕ) (z : HopfAffine n) :
    ‖hirzFSPiEuclidean n z‖^2+1 = hirzFSNormDen n z := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [hirzFSPiEuclidean_apply,Complex.sq_norm,hirzFSNormDen,add_comm]

theorem hirzFSPiEuclidean_inner_re (n : ℕ) (u v : HopfAffine n) :
    (inner ℂ (hirzFSPiEuclidean n u) (hirzFSPiEuclidean n v)).re = hirzFSMetric n u v := by
  rw [PiLp.inner_apply,Complex.re_sum,hirzFSMetric]
  apply Finset.sum_congr rfl
  intro j _
  change (v j * conj (u j)).re = _
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,hirzComplexMetricPairing]
  ring

theorem hirzFSPiEuclidean_inner_im (n : ℕ) (u v : HopfAffine n) :
    (inner ℂ (hirzFSPiEuclidean n u) (hirzFSPiEuclidean n v)).im = hirzFSSymplecticPair n u v := by
  rw [PiLp.inner_apply,Complex.im_sum,hirzFSSymplecticPair]
  apply Finset.sum_congr rfl
  intro j _
  change (v j * conj (u j)).im = _
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,hirzComplexPairing]
  ring

theorem hirzFSMetric_symm (n : ℕ) (u v : HopfAffine n) :
    hirzFSMetric n u v = hirzFSMetric n v u := by
  unfold hirzFSMetric
  apply Finset.sum_congr rfl
  intro j _
  unfold hirzComplexMetricPairing
  ring

/-- The exact Hermitian coefficient expression from Homework 12,
on the actual Euclidean model used there. -/
def hirzFSEuclideanKernel (n : ℕ) (z u v : (EuclideanSpace ℂ (Fin n))) : ℂ :=
  let d : ℝ := ‖z‖^2+1
  inner ℂ u v / (d:ℂ) - inner ℂ u z * inner ℂ z v / (d:ℂ)^2

theorem hirzFSAffineCurvature_hermitian_kernel (n : ℕ) (i : Fin (n+1))
    (z u v : HopfAffine n) :
    Form.eval₂ (Form.pullback (E := HopfAffine n) (hirzHopfRawAffineSection n i)
      (hirzComplexCurvature n)) z u v =
      (hirzFSEuclideanKernel n (hirzFSPiEuclidean n z)
        (hirzFSPiEuclidean n u) (hirzFSPiEuclidean n v)).im := by
  rw [hirzFSAffineCurvature_real_kernel]
  unfold hirzFSEuclideanKernel
  rw [hirzFSPiEuclidean_normDen]
  simp only [Complex.sub_im,← Complex.ofReal_pow,Complex.div_ofReal_im,Complex.mul_im,
    hirzFSPiEuclidean_inner_im,hirzFSPiEuclidean_inner_re,hirzFSMetric_symm n u z,
    hirzFSSymplecticPair_skew n u z]
  ring

private theorem hirzFSProjective_fromAffine_contMDiff (n : ℕ) (i : Fin (n+1)) :
    ContMDiff (Iₕ n) (Iₕ n) ∞ (hopfFromAffine n i) := by
  have hm : hopfProjectivePartialChart n i ∈ atlas (HopfAffine n) (HopfProjective n) := ⟨i,rfl⟩
  have h := contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := Iₕ n) (n := ∞) hm)
  change ContMDiffOn (Iₕ n) (Iₕ n) ∞ (hopfFromAffine n i) univ at h
  exact contMDiffOn_univ.mp h

theorem hirzFSNative_fromAffine_pullback (n : ℕ) (i : Fin (n+1)) :
    Form.pullback (E := HopfAffine n) (hopfFromAffine n i) (hirzHopfProjectiveCurvature n) =
      Form.pullback (E := HopfAffine n) (hirzHopfRawAffineSection n i) (hirzComplexCurvature n) := by
  funext z
  let q := hirzHopfRawAffineSection n i
  have hn (x : HopfAffine n) : q x ≠ 0 := by
    obtain ⟨j,hj⟩ := exists_hopfPivot n (hopfAffineSection n i x)
    exact fun h ↦ hj (congrFun h j)
  have hu (x : HopfAffine n) : (∑ j, Complex.normSq (q x j)) = 1 :=
    hirzHopfSphereComplex_unit n (hopfAffineSection n i x)
  have hπ (x : HopfAffine n) : Projectivization.mk ℂ (q x) (hn x) = hopfFromAffine n i x :=
    hopfAffineSection_projects n i x
  exact hirzHopfProjectiveCurvature_pullback_lift n (hopfFromAffine n i) q z
    (hirzFSProjective_fromAffine_contMDiff n i z)
    ((hirzHopfRawAffineSection_contDiff n i).differentiable (by simp) z) hn hu hπ

def hirzFSEuclideanProjectiveChart (n : ℕ) (i : Fin (n+1)) : (EuclideanSpace ℂ (Fin n)) → HopfProjective n :=
  (hopfFromAffine n i) ∘ (hirzFSPiEuclidean n).symm

/-- Actual pullback of the native global CPⁿ Hopf curvature through
each genuine Euclidean affine chart. This matches the separately
audited older Hermitian kernel with scalar +1. -/
theorem hirzFSEuclideanProjectiveChart_kernel (n : ℕ) (i : Fin (n+1))
    (z u v : (EuclideanSpace ℂ (Fin n))) :
    Form.eval₂ (Form.pullback (E := (EuclideanSpace ℂ (Fin n))) (hirzFSEuclideanProjectiveChart n i)
      (hirzHopfProjectiveCurvature n)) z u v = (hirzFSEuclideanKernel n z u v).im := by
  let L := (hirzFSPiEuclidean n).symm
  let Q := Form.pullback (E := HopfAffine n) (hirzHopfRawAffineSection n i) (hirzComplexCurvature n)
  have hL : ContMDiff (Iₑ n) (Iₕ n) ∞ L := L.contDiff.contMDiff
  have h := hopfForm_pullback_comp (L : (EuclideanSpace ℂ (Fin n)) → HopfAffine n) (hopfFromAffine n i)
    (hirzHopfProjectiveCurvature n) (hL.mdifferentiable (by simp))
      ((hirzFSProjective_fromAffine_contMDiff n i).mdifferentiable (by simp))
  change Form.eval₂ (Form.pullback (E := (EuclideanSpace ℂ (Fin n))) ((hopfFromAffine n i) ∘ (L : (EuclideanSpace ℂ (Fin n)) → HopfAffine n))
    (hirzHopfProjectiveCurvature n)) z u v = _
  rw [h,hirzFSNative_fromAffine_pullback]
  change hirzFlatCoeff (Form.pullback (E := (EuclideanSpace ℂ (Fin n))) (L : (EuclideanSpace ℂ (Fin n)) → HopfAffine n) Q) z ![u,v] = _
  rw [hirzFlat_pullbackValue]
  have hD : fderiv ℝ (L : (EuclideanSpace ℂ (Fin n)) → HopfAffine n) z = L.toContinuousLinearMap := L.toContinuousLinearMap.fderiv
  rw [hD]
  change hirzFlatCoeff Q (L z) ((L : (EuclideanSpace ℂ (Fin n)) → HopfAffine n) ∘ ![u,v]) = _
  have hvec : (L : (EuclideanSpace ℂ (Fin n)) → HopfAffine n) ∘ ![u,v] = ![L u,L v] := by
    funext j
    fin_cases j <;> rfl
  rw [hvec]
  change Form.eval₂ Q (L z) (L u) (L v) = _
  rw [hirzFSAffineCurvature_hermitian_kernel]
  rw [show L = (hirzFSPiEuclidean n).symm from rfl]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

end CannasHarness.Delzant.Ch29Hirzebruch
