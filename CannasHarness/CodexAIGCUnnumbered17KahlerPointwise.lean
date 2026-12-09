import CannasHarness.CodexAIGCUnnumbered15SmoothDolbeaultPair
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! Cannas da Silva §17.1, PDF106:b003 (printed 98).
The exact pointwise algebra of the Kähler compatibility and type condition. -/

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff ComplexConjugate

namespace CannasHarness.Smooth.Ch17KahlerPointwise

open Ch15CoordinateExtDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scalar extension of a real form to complex coefficients, represented
on real tangent vectors as in the existing Dolbeault complex. -/
def realComplexify {k : ℕ} (wform : E [⋀^Fin k]→L[ℝ] ℝ) : E [⋀^Fin k]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap wform

private theorem update_zero {A : Type*} (u v z : A) : Function.update ![u,v] (0 : Fin 2) z = ![z,v] := by
  funext i
  fin_cases i <;> simp

private theorem update_one {A : Type*} (u v z : A) : Function.update ![u,v] (1 : Fin 2) z = ![u,z] := by
  funext i
  fin_cases i <;> simp

private theorem eval_add_left (wform : E [⋀^Fin 2]→L[ℝ] ℝ) (u v w : E) :
    wform ![u+v,w] = wform ![u,w] + wform ![v,w] := by
  simpa only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap, update_zero] using (wform.toContinuousMultilinearMap.map_update_add ![u,w] 0 u v)

private theorem eval_add_right (wform : E [⋀^Fin 2]→L[ℝ] ℝ) (u v w : E) :
    wform ![u,v+w] = wform ![u,v] + wform ![u,w] := by
  simpa only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap, update_one] using (wform.toContinuousMultilinearMap.map_update_add ![u,v] 1 v w)

private theorem eval_smul_left (wform : E [⋀^Fin 2]→L[ℝ] ℝ) (a : ℝ) (u v : E) :
    wform ![a • u,v] = a * wform ![u,v] := by
  simpa only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap, update_zero, smul_eq_mul] using
    (wform.toContinuousMultilinearMap.map_update_smul ![u,v] 0 a u)

private theorem eval_smul_right (wform : E [⋀^Fin 2]→L[ℝ] ℝ) (a : ℝ) (u v : E) :
    wform ![u,a • v] = a * wform ![u,v] := by
  simpa only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap, update_one, smul_eq_mul] using
    (wform.toContinuousMultilinearMap.map_update_smul ![u,v] 1 a v)

private theorem eval_neg_right (wform : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    wform ![u,-v] = -wform ![u,v] := by
  simpa using eval_smul_right wform (-1) u v

private theorem eval_swap (wform : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    wform ![v,u] = -wform ![u,v] := by
  have h := wform.toAlternatingMap.map_swap ![u,v] (show (0 : Fin 2) ≠ 1 from by decide)
  have he : ![u,v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v,u] := by
    funext i
    fin_cases i <;> rfl
  rwa [he] at h

/-- The real bilinear expression g(u,v) = wform(u,Jv) on the actual tangent fiber. -/
def compatibleBilinear (J : E →L[ℝ] E) (wform : E [⋀^Fin 2]→L[ℝ] ℝ) :
    LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun u v => wform ![u,J v])
    (by intro u v w; rw [eval_add_left])
    (by intro a u v; rw [eval_smul_left]; rfl)
    (by intro u v w; rw [map_add, eval_add_right])
    (by intro a u v; rw [map_smul, eval_smul_right]; rfl)

theorem compatibleBilinear_apply (J : E →L[ℝ] E) (wform : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    compatibleBilinear J wform u v = wform ![u,J v] := rfl

theorem complexify_bidegree_iff_insertion (J : E →L[ℝ] E) (wform : E [⋀^Fin 2]→L[ℝ] ℝ) :
    PointwiseBidegree J 1 1 (realComplexify wform) ↔
      ∀ u v : E, wform ![J u,v] + wform ![u,J v] = 0 := by
  have hpair (u v : E) :
      slotAction J (realComplexify wform) ![u,v] =
        ((wform ![J u,v] + wform ![u,J v] : ℝ) : ℂ) := by
    unfold slotAction
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, update_zero, update_one]
    change (wform ![J u,v] : ℂ) + (wform ![u,J v] : ℂ) = _
    exact (Complex.ofReal_add _ _).symm
  constructor
  · intro h u v
    have hh := h.2 ![u,v]
    rw [hpair] at hh
    simp only [Nat.cast_one, sub_self, mul_zero, zero_mul] at hh
    exact_mod_cast hh
  · intro h
    refine ⟨rfl, fun a => ?_⟩
    have ha : a = ![a 0,a 1] := by funext i; fin_cases i <;> rfl
    rw [ha, hpair, h]
    simp

/-- On a complex tangent fiber, the slot type (1,1) is precisely real
J-invariance, wform(Ju,Jv)=wform(u,v). -/
theorem complexify_bidegree_iff_invariant (J : E →L[ℝ] E) (hJ : ∀ v : E, J (J v) = -v)
    (wform : E [⋀^Fin 2]→L[ℝ] ℝ) :
    PointwiseBidegree J 1 1 (realComplexify wform) ↔
      ∀ u v : E, wform ![J u,J v] = wform ![u,v] := by
  rw [complexify_bidegree_iff_insertion]
  constructor
  · intro h u v
    have hh := h u (J v)
    rw [hJ, eval_neg_right] at hh
    linarith
  · intro h u v
    have hh := h u (J v)
    rw [hJ, eval_neg_right] at hh
    linarith

theorem compatibleBilinear_symmetric_iff_bidegree (J : E →L[ℝ] E)
    (wform : E [⋀^Fin 2]→L[ℝ] ℝ) :
    (∀ u v, compatibleBilinear J wform u v = compatibleBilinear J wform v u) ↔
      PointwiseBidegree J 1 1 (realComplexify wform) := by
  rw [complexify_bidegree_iff_insertion]
  constructor
  · intro h u v
    have hh := h u v
    rw [compatibleBilinear_apply, compatibleBilinear_apply, eval_swap wform (J u) v] at hh
    linarith
  · intro h u v
    rw [compatibleBilinear_apply, compatibleBilinear_apply, eval_swap wform (J u) v]
    have hh := h u v
    linarith

/-- Compatibility on a single actual real tangent fiber is exactly
type (1,1) of the complexification and positive diagonal wform(v,Jv). -/
theorem exists_positiveInnerProduct_iff_bidegree_positive (J : E →L[ℝ] E)
    (wform : E [⋀^Fin 2]→L[ℝ] ℝ) :
    (∃ g : PositiveInnerProduct E, ∀ u v, g.bilinear u v = wform ![u,J v]) ↔
      PointwiseBidegree J 1 1 (realComplexify wform) ∧
        ∀ v : E, v ≠ 0 → 0 < wform ![v,J v] := by
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨(compatibleBilinear_symmetric_iff_bidegree J wform).mp ?_, ?_⟩
    · intro u v
      rw [compatibleBilinear_apply, compatibleBilinear_apply, ← hg, ← hg]
      exact g.symmetric u v
    · intro v hv
      rw [← hg]
      exact g.positive v hv
  · rintro ⟨ht,hp⟩
    refine ⟨⟨compatibleBilinear J wform,
      (compatibleBilinear_symmetric_iff_bidegree J wform).mpr ht, hp⟩, ?_⟩
    exact compatibleBilinear_apply J wform

#print axioms complexify_bidegree_iff_invariant
#print axioms compatibleBilinear_symmetric_iff_bidegree
#print axioms exists_positiveInnerProduct_iff_bidegree_positive


section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]

/-- The actual complex-valued field underlying a real two-form. -/
def complexifyForm {k : ℕ} (wform : Form E M k) : ComplexForm E M k :=
  fun p => realComplexify (E := E) (show E [⋀^Fin k]→L[ℝ] ℝ from wform p)

omit [FiniteDimensional ℝ E] in
theorem complexifyForm_bidegree_iff (J : AlmostComplexStructure E M) (wform : Form E M 2) :
    ComplexForm.HasBidegree J 1 1 (complexifyForm wform) ↔
      ∀ (p : M) (u v : TangentSpace 𝓘(ℝ, E) p),
        wform p ![J.endomorphism p u,J.endomorphism p v] = wform p ![u,v] := by
  rw [hasBidegree_iff_pointwise]
  constructor
  · intro h p
    exact (complexify_bidegree_iff_invariant (E := E) (J.endomorphism p)
      (J.square_neg p) (wform p)).mp (h.2 p)
  · intro h
    exact ⟨rfl, fun p => (complexify_bidegree_iff_invariant (E := E) (J.endomorphism p)
      (J.square_neg p) (wform p)).mpr (h p)⟩

/-- Compatibility of an actual smooth Kähler metric forces pure type (1,1)
and positive diagonal on the actual tangent form. -/
theorem isKahler_bidegree_positive (J : AlmostComplexStructure E M) (wform : SymplecticForm E M)
    (h : IsKahler J wform) :
    ComplexForm.HasBidegree J 1 1 (complexifyForm wform.form) ∧
    ∀ (p : M) (v : TangentSpace 𝓘(ℝ, E) p), v ≠ 0 → 0 <
      Form.eval₂ wform.form p v (J.endomorphism p v) := by
  obtain ⟨g,hg⟩ := h.compatible
  have hp (p : M) :=
    (exists_positiveInnerProduct_iff_bidegree_positive
      (show E →L[ℝ] E from J.endomorphism p)
      (show E [⋀^Fin 2]→L[ℝ] ℝ from wform.form p)).mp
        ⟨(show PositiveInnerProduct E from g.metric p),hg p⟩
  exact ⟨(hasBidegree_iff_pointwise J 1 1 (complexifyForm wform.form)).mpr
    ⟨rfl, fun p => (hp p).1⟩, fun p => (hp p).2⟩
end Manifold

section HermitianChart
open Ch15Wirtinger
variable {n : ℕ}
local notation "C" => Ch15Chart n

/-- Canonically associated Hermitian form, linear in its second slot. -/
def hermitianValue (wform : C [⋀^Fin 2]→L[ℝ] ℝ) (u v : C) : ℂ :=
  ⟨wform ![u,mulI v], wform ![u,v]⟩

private theorem mulI_sq (v : C) : mulI (mulI v) = -v := by
  change Complex.I • (Complex.I • v) = -v
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private theorem hermitian_add_right (wform : C [⋀^Fin 2]→L[ℝ] ℝ) (u v w : C) :
    hermitianValue wform u (v+w) = hermitianValue wform u v + hermitianValue wform u w := by
  apply Complex.ext <;> simp [hermitianValue, eval_add_right]

private theorem hermitian_real_right (wform : C [⋀^Fin 2]→L[ℝ] ℝ) (a : ℝ) (u v : C) :
    hermitianValue wform u (a • v) = (a : ℂ) * hermitianValue wform u v := by
  apply Complex.ext <;> simp [hermitianValue, eval_smul_right, Complex.mul_re, Complex.mul_im]

private theorem hermitian_I_right (wform : C [⋀^Fin 2]→L[ℝ] ℝ) (u v : C) :
    hermitianValue wform u (mulI v) = Complex.I * hermitianValue wform u v := by
  apply Complex.ext <;> simp [hermitianValue, mulI_sq, eval_neg_right, Complex.mul_re, Complex.mul_im]

private theorem complex_smul_decompose (a : ℂ) (v : C) :
    a • v = a.re • v + a.im • mulI v := by
  calc
    _ = ((a.re : ℂ) + (a.im : ℂ) * Complex.I) • v := by rw [Complex.re_add_im]
    _ = _ := by rw [add_smul, mul_smul]; rfl

private theorem hermitian_complex_right (wform : C [⋀^Fin 2]→L[ℝ] ℝ) (a : ℂ) (u v : C) :
    hermitianValue wform u (a • v) = a * hermitianValue wform u v := by
  rw [complex_smul_decompose, hermitian_add_right, hermitian_real_right, hermitian_real_right,
    hermitian_I_right, ← mul_assoc, ← add_mul, Complex.re_add_im]

private def hermitianRight (wform : C [⋀^Fin 2]→L[ℝ] ℝ) (u : C) : C →ₗ[ℂ] ℂ where
  toFun := hermitianValue wform u
  map_add' := hermitian_add_right wform u
  map_smul' a v := hermitian_complex_right wform a u v

theorem hermitian_conj_symm (wform : C [⋀^Fin 2]→L[ℝ] ℝ)
    (ht : PointwiseBidegree mulI 1 1 (realComplexify wform)) (u v : C) :
    conj (hermitianValue wform u v) = hermitianValue wform v u := by
  have h := (compatibleBilinear_symmetric_iff_bidegree mulI wform).mpr ht u v
  apply Complex.ext
  · exact h
  · exact (eval_swap wform u v).symm

private def basisVector (j : Fin n) : C := EuclideanSpace.basisFun (Fin n) ℂ j

/-- The order of indices is chosen to match the book's dz_j ∧ dbar(z_k). -/
def hermitianCoefficients (wform : C [⋀^Fin 2]→L[ℝ] ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun j k => hermitianValue wform (basisVector k) (basisVector j)

private theorem hermitian_right_sum (wform : C [⋀^Fin 2]→L[ℝ] ℝ) (u v : C) :
    hermitianValue wform u v = ∑ j : Fin n, v j * hermitianValue wform u (basisVector j) := by
  have h := congrArg (hermitianRight wform u) ((EuclideanSpace.basisFun (Fin n) ℂ).sum_repr v).symm
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, smul_eq_mul] at h
  exact h

/-- Genuine expansion of the associated Hermitian form in the coordinate frame. -/
theorem hermitianValue_eq_sum (wform : C [⋀^Fin 2]→L[ℝ] ℝ)
    (ht : PointwiseBidegree mulI 1 1 (realComplexify wform)) (u v : C) :
    hermitianValue wform u v =
      ∑ j : Fin n, ∑ k : Fin n, hermitianCoefficients wform j k * (v j * conj (u k)) := by
  rw [hermitian_right_sum wform u v]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hermitian_conj_symm wform ht (basisVector j) u,
    hermitian_right_sum wform (basisVector j) u, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, hermitian_conj_symm wform ht]
  unfold hermitianCoefficients
  ring

theorem hermitianCoefficients_conj (wform : C [⋀^Fin 2]→L[ℝ] ℝ)
    (ht : PointwiseBidegree mulI 1 1 (realComplexify wform)) (j k : Fin n) :
    conj (hermitianCoefficients wform j k) = hermitianCoefficients wform k j :=
  hermitian_conj_symm wform ht _ _

theorem hermitianCoefficients_positive (wform : C [⋀^Fin 2]→L[ℝ] ℝ)
    (ht : PointwiseBidegree mulI 1 1 (realComplexify wform))
    (hp : ∀ v : C, v ≠ 0 → 0 < wform ![v,mulI v]) (v : C) (hv : v ≠ 0) :
    0 < (∑ j : Fin n, ∑ k : Fin n, hermitianCoefficients wform j k * (v j * conj (v k))).re := by
  rw [← hermitianValue_eq_sum wform ht]
  exact hp v hv

/-- Exact ordered coordinate expression from the book, using the actual dz
and dbar(z), their determinant-normalized wedge, and i/2. -/
def chartKahlerExpression (wform : C [⋀^Fin 2]→L[ℝ] ℝ) : C [⋀^Fin 2]→L[ℝ] ℂ :=
  (Complex.I / 2 : ℂ) •
    ∑ j : Fin n, ∑ k : Fin n, hermitianCoefficients wform j k •
      orderedWedge 2 ![dz j,dzbar k]

theorem chartKahlerExpression_eq_complexify (wform : C [⋀^Fin 2]→L[ℝ] ℝ)
    (ht : PointwiseBidegree mulI 1 1 (realComplexify wform)) :
    chartKahlerExpression wform = realComplexify wform := by
  ext a
  have ha : a = ![a 0,a 1] := by funext i; fin_cases i <;> rfl
  rw [ha]
  let u := a 0
  let v := a 1
  change chartKahlerExpression wform ![u,v] = _
  unfold chartKahlerExpression
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    orderedWedge_apply_det, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, dz_apply, dzbar_apply, smul_eq_mul]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  change (Complex.I / 2) *
    ((∑ j : Fin n, ∑ k : Fin n, hermitianCoefficients wform j k * (u j * conj (v k))) -
     (∑ j : Fin n, ∑ k : Fin n, hermitianCoefficients wform j k * (conj (u k) * v j))) = _
  simp_rw [mul_comm (conj (u _)) (v _)]
  rw [← hermitianValue_eq_sum wform ht v u, ← hermitianValue_eq_sum wform ht u v]
  have h := hermitian_conj_symm wform ht u v
  rw [← h]
  change Complex.I / 2 * (conj (hermitianValue wform u v) - hermitianValue wform u v) =
    (wform ![u,v] : ℂ)
  apply Complex.ext <;> simp [hermitianValue, Complex.mul_re, Complex.mul_im]; ring
end HermitianChart

#print axioms complexifyForm_bidegree_iff
#print axioms isKahler_bidegree_positive
#print axioms hermitianValue_eq_sum
#print axioms hermitianCoefficients_positive
#print axioms chartKahlerExpression_eq_complexify


section ActualCharts
open Ch15GlobalPointwise Ch15Wirtinger
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Ch15Chart n) M]
  [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]
local notation "C" => Ch15Chart n

omit [IsManifold 𝓘(ℝ, C) ∞ M] in
theorem complexifyForm_inChart {k : ℕ} (wform : Form C M k)
    (p : M) (z : C) :
    ComplexForm.inChart (complexifyForm wform) p z = realComplexify (Form.inChart wform p z) := by
  ext a
  rfl

/-- The Hermitian coefficient expression is valid in each actual complex chart.
The matrix is Hermitian and positive on all nonzero complex chart vectors. -/
theorem isKahler_inChart_hermitian (J : AlmostComplexStructure C M)
    (hJ : SameAtlasCompatible J) (wform : SymplecticForm C M) (hw : IsKahler J wform)
    (p : M) (z : C) (hz : z ∈ (chartAt C p).target) :
    let W := Form.inChart wform.form p z
    chartKahlerExpression W = ComplexForm.inChart (complexifyForm wform.form) p z ∧
    (∀ j k : Fin n, conj (hermitianCoefficients W j k) = hermitianCoefficients W k j) ∧
    ∀ v : C, v ≠ 0 →
      0 < (∑ j : Fin n, ∑ k : Fin n, hermitianCoefficients W j k * (v j * conj (v k))).re := by
  let e := chartAt C p
  let D : C →L[ℝ] C := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e.symm z
  let W := Form.inChart wform.form p z
  have h := isKahler_bidegree_positive J wform hw
  have hinv := Ch15WirtingerBasis.inverseChartDifferential_intertwines J p (hJ p)
  have ht : PointwiseBidegree mulI 1 1 (realComplexify W) := by
    rw [← complexifyForm_inChart]
    exact Ch15WirtingerBasis.inChart_pointwiseBidegree_of_inverseCompatibility
      J (complexifyForm wform.form) p (1 : Fin 3) h.1 hinv z hz
  have hAtlas : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, C) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have he : e.MDifferentiable 𝓘(ℝ, C) 𝓘(ℝ, C) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hAtlas).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hAtlas).mdifferentiableOn (by simp)⟩
  have hD : Function.Injective D :=
    (show Function.LeftInverse (mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e (e.symm z) : C →L[ℝ] C) D
      from fun v => DFunLike.congr_fun (he.comp_symm_deriv hz) v).injective
  have hp (v : C) (hv : v ≠ 0) : 0 < W ![v,mulI v] := by
    change 0 < ((wform.form (e.symm z)).compContinuousLinearMap D) ![v,mulI v]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    change 0 < (show C [⋀^Fin 2]→L[ℝ] ℝ from wform.form (e.symm z)) (D ∘ ![v,mulI v])
    rw [show D ∘ ![v,mulI v] = ![D v,D (mulI v)] by funext i; fin_cases i <;> rfl]
    have hInt : D (mulI v) = J.endomorphism (e.symm z) (D v) := hinv z hz v
    rw [hInt]
    exact h.2 (e.symm z) (D v) (fun h0 => hv (hD (h0.trans (map_zero D).symm)))
  exact ⟨(chartKahlerExpression_eq_complexify W ht).trans
      (complexifyForm_inChart wform.form p z).symm,
    hermitianCoefficients_conj W ht, hermitianCoefficients_positive W ht hp⟩

private theorem extDerivWithin_complexify {k : ℕ} (A : C → C [⋀^Fin k]→L[ℝ] ℝ)
    (s : Set C) (z : C) (hA : DifferentiableWithinAt ℝ A s z)
    (hs : UniqueDiffWithinAt ℝ s z) :
    extDerivWithin (fun y => realComplexify (A y)) s z =
      realComplexify (extDerivWithin A s z) := by
  let L := Complex.ofRealCLM
  let Q : (C [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (C [⋀^Fin k]→L[ℝ] ℂ) :=
    ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ C ℝ ℂ (Fin k) L
  have h := Q.hasFDerivAt.comp_hasFDerivWithinAt z hA.hasFDerivWithinAt
  change extDerivWithin (Q ∘ A) s z = _
  rw [extDerivWithin, extDerivWithin, h.fderivWithin hs]
  ext v
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply, realComplexify,
    map_sum, map_zsmul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, Q, L, ContinuousLinearMap.compContinuousAlternatingMapCLM_apply_apply]

omit [IsManifold 𝓘(ℝ, C) ∞ M] in
/-- The actual exterior derivative vanishes on the complexification of a
closed smooth real form. No projected-operator axiom is used. -/
theorem complexifyForm_exteriorDerivative_eq_zero {k : ℕ} (wform : Form C M k)
    (hs : Form.IsSmooth wform) (hc : Form.IsClosed wform) :
    ComplexForm.exteriorDerivative (complexifyForm wform) = 0 := by
  funext p
  let e := chartAt C p
  have hp : e p ∈ e.target := e.map_source (mem_chart_source C p)
  have hd : DifferentiableWithinAt ℝ (Form.inChart wform p) e.target (e p) :=
    (hs p (e p) hp).differentiableWithinAt (by simp)
  have he : (ComplexForm.inChart (complexifyForm wform) p) =
      (fun y => realComplexify (Form.inChart wform p y)) := funext (complexifyForm_inChart wform p)
  have h0 : extDerivWithin (ComplexForm.inChart (complexifyForm wform) p) e.target (e p) = 0 := by
    rw [he, extDerivWithin_complexify _ _ _ hd (e.open_target.uniqueDiffWithinAt hp),
      hc p (e p) hp]
    ext a
    simp [realComplexify]
  let D : C →L[ℝ] C := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e p
  change ContinuousAlternatingMap.compContinuousLinearMap
    (extDerivWithin (ComplexForm.inChart (complexifyForm wform) p) e.target (e p))
    D = (0 : C [⋀^Fin (k+1)]→L[ℝ] ℂ)
  rw [h0]
  rfl

/-- The literal existing projected ∂ and ∂bar relations both yield zero for
the real Kähler form regarded as a complex (1,1)-form. -/
theorem isKahler_del_delBar_zero (J : AlmostComplexStructure C M)
    (wform : SymplecticForm C M) (_ : IsKahler J wform) :
    IsDel (r := 1) (s := 1) J (complexifyForm wform.form) 0 ∧
    IsDelBar (r := 1) (s := 1) J (complexifyForm wform.form) 0 := by
  have hd := complexifyForm_exteriorDerivative_eq_zero wform.form
    wform.isSymplectic.1 wform.isSymplectic.2.1
  have hz (i : Fin 4) : ComplexForm.IsComponent J (0 : ComplexForm C M 3) i 0 := by
    refine ⟨fun _ => 0, fun j => ⟨by omega, ?_⟩, by simp, rfl⟩
    intro p v
    simp
  constructor
  · unfold IsDel
    rw [hd]
    exact hz _
  · unfold IsDelBar
    rw [hd]
    exact hz _
end ActualCharts

#print axioms isKahler_inChart_hermitian
#print axioms complexifyForm_exteriorDerivative_eq_zero
#print axioms isKahler_del_delBar_zero


section Converse
open Ch15GlobalPointwise Ch15Wirtinger
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Ch15Chart n) M]
  [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]
local notation "C" => Ch15Chart n
local notation "IM" => 𝓘(ℝ, C)

/-- Pointwise compatible positive inner products assemble using the
actual field of 2-forms and the given almost complex endomorphism. -/
def metricOfPositiveType (J : AlmostComplexStructure C M) (wform : Form C M 2)
    (ht : ComplexForm.HasBidegree J 1 1 (complexifyForm wform))
    (hp : ∀ (p : M) (v : C), v ≠ 0 → 0 < wform p ![v,J.endomorphism p v]) :
    RiemannianMetric C M := fun p =>
  let W : C [⋀^Fin 2]→L[ℝ] ℝ := wform p
  let K : C →L[ℝ] C := J.endomorphism p
  { bilinear := compatibleBilinear K W
    symmetric := (compatibleBilinear_symmetric_iff_bidegree K W).mpr
      (((hasBidegree_iff_pointwise J 1 1 (complexifyForm wform)).mp ht).2 p)
    positive := hp p }

theorem metricOfPositiveType_compat (J : AlmostComplexStructure C M) (wform : Form C M 2)
    (ht : ComplexForm.HasBidegree J 1 1 (complexifyForm wform))
    (hp : ∀ (p : M) (v : C), v ≠ 0 → 0 < wform p ![v,J.endomorphism p v]) (p : M)
    (u v : C) :
    ((metricOfPositiveType J wform ht hp p).bilinear u v) =
      wform p ![u,J.endomorphism p v] := rfl

omit [IsManifold IM ∞ M] in
private theorem evalTwo_smoothOn (U : Set M)
    (a : M → C [⋀^Fin 2]→L[ℝ] ℝ) (u v : M → C)
    (ha : ContMDiffOn IM 𝓘(ℝ, C [⋀^Fin 2]→L[ℝ] ℝ) ∞ a U)
    (hu : ContMDiffOn IM IM ∞ u U) (hv : ContMDiffOn IM IM ∞ v U) :
    ContMDiffOn IM 𝓘(ℝ, ℝ) ∞ (fun x => a x ![u x,v x]) U := by
  let L1 : (C [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (C →L[ℝ] C [⋀^Fin 1]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  let L2 : (C [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (C →L[ℝ] C [⋀^Fin 0]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  let L0 : (C [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (E := C) (ι := Fin 0) (F := ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 := (L1.contDiff.contMDiff.comp_contMDiffOn ha).clm_apply hu
  have h2 := (L2.contDiff.contMDiff.comp_contMDiffOn h1).clm_apply hv
  have h3 := L0.contDiff.contMDiff.comp_contMDiffOn h2
  apply h3.congr
  intro x _
  change a x ![u x,v x] =
    a x (Matrix.vecCons (u x) (Matrix.vecCons (v x) (0 : Fin 0 → C)))
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem smoothChartVector (p : M) (V : SmoothVectorField C M) :
    let e := chartAt C p
    ContMDiffOn IM IM ∞ (fun q : M =>
      (mfderiv IM IM e q : C →L[ℝ] C) (V.atPoint q)) e.source := by
  dsimp only
  let e := chartAt C p
  have hA : ContMDiffOn IM IM ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
  have hT := hA.contMDiffOn_tangentMapWithin (m := ∞)
    (by exact le_rfl) e.open_source.uniqueMDiffOn
  have hS : ContMDiffOn IM (IM).tangent ∞ (fun q : M => (⟨q,V.atPoint q⟩ : TangentBundle IM M))
      e.source := V.smooth.contMDiffOn
  have hTS := hT.comp hS (fun _ hq => hq)
  have hπ : ContMDiff (IM).tangent IM ∞ (fun y : TangentBundle IM C => y.2) :=
    contMDiff_snd_tangentBundle_modelSpace C IM
  have h := hπ.comp_contMDiffOn hTS
  apply h.congr
  intro q hq
  change (mfderiv IM IM e q : C →L[ℝ] C) (V.atPoint q) =
    mfderivWithin IM IM e e.source q (V.atPoint q)
  rw [mfderivWithin_of_mem_nhds (e.open_source.mem_nhds hq)]

/-- The pointwise metric associated to a smooth positive (1,1) form is
genuinely smooth on the actual manifold, not merely fiberwise positive. -/
def smoothMetricOfPositiveType (J : AlmostComplexStructure C M) (hJ : SameAtlasCompatible J)
    (wform : Form C M 2) (hw : Form.IsSmooth wform)
    (ht : ComplexForm.HasBidegree J 1 1 (complexifyForm wform))
    (hp : ∀ (p : M) (v : C), v ≠ 0 → 0 < wform p ![v,J.endomorphism p v]) :
    SmoothRiemannianMetric C M where
  metric := metricOfPositiveType J wform ht hp
  smooth := by
    intro V p
    let e := chartAt C p
    let A (q : M) : C →L[ℝ] C := mfderiv IM IM e q
    let u (q : M) : C := A q (V.atPoint q)
    let W (q : M) := Form.inChart wform p (e q)
    have he : ContMDiffOn IM IM ∞ e e.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
    have hw' : ContMDiffOn IM 𝓘(ℝ, C [⋀^Fin 2]→L[ℝ] ℝ) ∞ W e.source :=
      (hw p).contMDiffOn.comp he e.mapsTo
    have hu : ContMDiffOn IM IM ∞ u e.source := smoothChartVector p V
    have hJu : ContMDiffOn IM IM ∞ (fun q => mulI (u q)) e.source :=
      mulI.contDiff.contMDiff.comp_contMDiffOn hu
    have hEval := evalTwo_smoothOn e.source W u (fun q => mulI (u q)) hw' hu hJu
    have heSymm : ContMDiffOn IM IM ∞ e.symm e.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
    have he' : e.MDifferentiable IM IM :=
      ⟨he.mdifferentiableOn (by simp),heSymm.mdifferentiableOn (by simp)⟩
    have h := hEval.congr (fun q hq => by
      let D : C →L[ℝ] C := mfderiv IM IM e.symm (e q)
      have hDA (x : C) : D (A q x) = x := DFunLike.congr_fun (he'.symm_comp_deriv hq) x
      have hq' : e.symm (e q) = q := e.left_inv hq
      have hK : A q (J.endomorphism q (V.atPoint q)) = mulI (u q) :=
        hJ p q hq (V.atPoint q)
      change wform q ![V.atPoint q,J.endomorphism q (V.atPoint q)] = _
      change (show C [⋀^Fin 2]→L[ℝ] ℝ from wform q)
        ![V.atPoint q,J.endomorphism q (V.atPoint q)] =
        ((show C [⋀^Fin 2]→L[ℝ] ℝ from wform (e.symm (e q))).compContinuousLinearMap D)
          ![u q,mulI (u q)]
      rw [hq', ← hK, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rw [show D ∘ ![u q,A q (J.endomorphism q (V.atPoint q))] =
          ![V.atPoint q,J.endomorphism q (V.atPoint q)] by
        funext i
        fin_cases i
        · exact hDA _
        · exact hDA _]
      rfl)
    exact h.contMDiffAt (e.open_source.mem_nhds (mem_chart_source C p))

theorem sameAtlasCompatible_isIntegrable (J : AlmostComplexStructure C M)
    (hJ : SameAtlasCompatible J) : J.IsIntegrable := by
  intro p
  let e := chartAt C p
  have hA : e ∈ IsManifold.maximalAtlas IM ∞ M := IsManifold.chart_mem_maximalAtlas p
  exact ⟨n,e,mem_chart_source C p,contMDiffOn_of_mem_maximalAtlas hA,
    contMDiffOn_symm_of_mem_maximalAtlas hA,hJ p⟩

/-- Under actual same-atlas compatibility, the book's positive type test
is equivalent to the pre-existing native Kähler compatibility for a real
symplectic form; smoothness of the compatible metric is proved. -/
theorem isKahler_iff_bidegree_positive (J : AlmostComplexStructure C M)
    (hJ : SameAtlasCompatible J) (wform : SymplecticForm C M) :
    IsKahler J wform ↔
      ComplexForm.HasBidegree J 1 1 (complexifyForm wform.form) ∧
      ∀ (p : M) (v : C), v ≠ 0 → 0 < wform.form p ![v,J.endomorphism p v] := by
  refine ⟨isKahler_bidegree_positive J wform, ?_⟩
  rintro ⟨ht,hp⟩
  exact ⟨sameAtlasCompatible_isIntegrable J hJ,
    ⟨smoothMetricOfPositiveType J hJ wform.form wform.isSymplectic.1 ht hp,
      metricOfPositiveType_compat J wform.form ht hp⟩⟩

/-- The closed positive-type characterization for a real form without
presupposing its nondegeneracy. Positivity itself supplies nondegeneracy. -/
theorem exists_kahler_iff_closed_bidegree_positive (J : AlmostComplexStructure C M)
    (hJ : SameAtlasCompatible J) (wform : Form C M 2) :
    (∃ w : SymplecticForm C M, w.form = wform ∧ IsKahler J w) ↔
      Form.IsSmooth wform ∧ Form.IsClosed wform ∧
      ComplexForm.HasBidegree J 1 1 (complexifyForm wform) ∧
      ∀ (p : M) (v : C), v ≠ 0 → 0 < wform p ![v,J.endomorphism p v] := by
  constructor
  · rintro ⟨w,rfl,hw⟩
    exact ⟨w.isSymplectic.1,w.isSymplectic.2.1,
      (isKahler_iff_bidegree_positive J hJ w).mp hw⟩
  · rintro ⟨hs,hc,ht,hp⟩
    have hnd : Form.IsNondegenerate wform := by
      intro p v h
      by_contra hv
      exact (ne_of_gt (hp p v hv)) (h (J.endomorphism p v))
    let w : SymplecticForm C M := ⟨wform,⟨hs,hc,hnd⟩⟩
    exact ⟨w,rfl,(isKahler_iff_bidegree_positive J hJ w).mpr ⟨ht,hp⟩⟩


end Converse

#print axioms smoothMetricOfPositiveType
#print axioms isKahler_iff_bidegree_positive
#print axioms exists_kahler_iff_closed_bidegree_positive


section ClosureConverse
open Ch15GlobalPointwise
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Ch15Chart n) M]
  [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]
local notation "C" => Ch15Chart n

omit [IsManifold 𝓘(ℝ, C) ∞ M] in
theorem complexifyForm_isSmooth {k : ℕ} (wform : Form C M k)
    (hs : Form.IsSmooth wform) : ComplexForm.IsSmooth (complexifyForm wform) := by
  intro p
  let Q : (C [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (C [⋀^Fin k]→L[ℝ] ℂ) :=
    ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ C ℝ ℂ (Fin k) Complex.ofRealCLM
  exact (Q.contDiff.comp_contDiffOn (hs p)).congr (fun z _ => complexifyForm_inChart wform p z)

/-- The actual complex exterior derivative detects real closedness in all
charts, using the genuine change-of-chart result rather than only a value at
the preferred point. -/
theorem complexifyForm_exteriorDerivative_eq_zero_iff {k : ℕ} (wform : Form C M k)
    (hs : Form.IsSmooth wform) :
    ComplexForm.exteriorDerivative (complexifyForm wform) = 0 ↔ Form.IsClosed wform := by
  constructor
  · intro hd p z hz
    let e := chartAt C p
    have h := Ch15ChartNaturality.inChart_exteriorDerivative_eqOn (complexifyForm wform)
      (complexifyForm_isSmooth wform hs) p hz
    rw [hd] at h
    have h0 : ComplexForm.inChart (0 : ComplexForm C M (k+1)) p z = 0 := by
      ext a
      rfl
    rw [h0] at h
    have he : (ComplexForm.inChart (complexifyForm wform) p) =
        (fun y => realComplexify (Form.inChart wform p y)) := funext (complexifyForm_inChart wform p)
    have hdiff : DifferentiableWithinAt ℝ (Form.inChart wform p) e.target z :=
      (hs p z hz).differentiableWithinAt (by simp)
    rw [he, extDerivWithin_complexify _ _ _ hdiff (e.open_target.uniqueDiffWithinAt hz)] at h
    ext a
    have hv := congrArg (fun f : C [⋀^Fin (k+1)]→L[ℝ] ℂ => (f a).re) h.symm
    exact hv
  · exact complexifyForm_exteriorDerivative_eq_zero wform hs

/-- For the smooth (1,1) form in the book, both actual projected operators
vanish exactly when the underlying smooth real form is closed. -/
theorem closed_iff_del_delBar_zero (J : AlmostComplexStructure C M) (hJ : SameAtlasCompatible J)
    (wform : Form C M 2) (hs : Form.IsSmooth wform)
    (hType : ComplexForm.HasBidegree J 1 1 (complexifyForm wform)) :
    Form.IsClosed wform ↔
    IsDel (r := 1) (s := 1) J (complexifyForm wform) 0 ∧
    IsDelBar (r := 1) (s := 1) J (complexifyForm wform) 0 := by
  rw [← complexifyForm_exteriorDerivative_eq_zero_iff wform hs]
  constructor
  · intro hd
    have hz (i : Fin 4) : ComplexForm.IsComponent J (0 : ComplexForm C M 3) i 0 := by
      refine ⟨fun _ => 0, fun j => ⟨by omega, ?_⟩, by simp, rfl⟩
      intro p v
      simp
    constructor
    · unfold IsDel
      rw [hd]
      exact hz _
    · unfold IsDelBar
      rw [hd]
      exact hz _
  · intro hz
    let A : FormsOfBidegree J 1 1 :=
      ⟨complexifyForm wform, complexifyForm_isSmooth wform hs,hType⟩
    obtain ⟨B,D,hB,hD,hSum⟩ := exteriorDerivativeSplits_of_sameAtlasCompatible J hJ 1 1 A
    have hB0 : B = 0 := complexForm_isComponent_unique J hB hz.1
    have hD0 : D = 0 := complexForm_isComponent_unique J hD hz.2
    rw [hB0,hD0,add_zero] at hSum
    exact hSum

/-- The closed positive-(1,1) test in the actual projected Dolbeault
operators, equivalent to native Kähler compatibility. -/
theorem exists_kahler_iff_dolbeaultClosed_bidegree_positive
    (J : AlmostComplexStructure C M) (hJ : SameAtlasCompatible J) (wform : Form C M 2) :
    (∃ w : SymplecticForm C M, w.form = wform ∧ IsKahler J w) ↔
      Form.IsSmooth wform ∧ ComplexForm.HasBidegree J 1 1 (complexifyForm wform) ∧
      (IsDel (r := 1) (s := 1) J (complexifyForm wform) 0 ∧
       IsDelBar (r := 1) (s := 1) J (complexifyForm wform) 0) ∧
      ∀ (p : M) (v : C), v ≠ 0 → 0 < wform p ![v,J.endomorphism p v] := by
  rw [exists_kahler_iff_closed_bidegree_positive J hJ wform]
  constructor
  · rintro ⟨hs,hc,ht,hp⟩
    exact ⟨hs,ht,(closed_iff_del_delBar_zero J hJ wform hs ht).mp hc,hp⟩
  · rintro ⟨hs,ht,hc,hp⟩
    exact ⟨hs,(closed_iff_del_delBar_zero J hJ wform hs ht).mpr hc,ht,hp⟩
end ClosureConverse

#print axioms complexifyForm_exteriorDerivative_eq_zero_iff
#print axioms closed_iff_del_delBar_zero
#print axioms exists_kahler_iff_dolbeaultClosed_bidegree_positive

end CannasHarness.Smooth.Ch17KahlerPointwise
