import CannasHarness.Chapter26ActualHW20ProjectiveTorusJet

/-! The original projective torus has the negative normalized squared-radius
moment in book radians. The full torus's center pairs by a constant; the
centered shift gives an effective torus covector and the same actual local
Hamilton equation in every original pivot chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex ContinuousLinearMap
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix ComplexConjugate
open scoped CannasHarness.Smooth.Ch25HW19Weights
namespace CannasHarness.Smooth.Ch26HW20Hopf
open Ch25HW19Weights CannasHarness.Chapter29StandardCircleProductManifold

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "E" => EuclideanSpace ℂ N
local notation "T" => (N → Circle)
local notation "B" => CircleProductModel N
local notation "IP" => inner ℂ

theorem bookSquareNorm_eq_coordinate_normSq (z : E) :
    bookSquareNorm z = ∑ j : N, Complex.normSq (z j) := by
  simp only [bookSquareNorm, EuclideanSpace.norm_sq_eq, Complex.normSq_eq_norm_sq]

/-- Literal full-torus vector component on a homogeneous ray. -/
def bookProjectiveTorusMomentEntry (z : E) (j : N) : ℝ :=
  -(1/2 : ℝ) * Complex.normSq (z j) / bookSquareNorm z

theorem bookProjectiveTorusMomentEntry_scale (z : E) (j : N) (c : ℂ)
    (hc : c ≠ 0) (hz : z ≠ 0) :
    bookProjectiveTorusMomentEntry (c • z) j = bookProjectiveTorusMomentEntry z j := by
  rw [bookProjectiveTorusMomentEntry,bookProjectiveTorusMomentEntry,bookSquareNorm_smul_complex]
  change -(1/2 : ℝ) * Complex.normSq (c * z j) / (‖c‖^2 * bookSquareNorm z) = _
  rw [Complex.normSq_mul,Complex.normSq_eq_norm_sq c]
  field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hc),bookSquareNorm_ne hz]

theorem bookProjectiveTorusMomentEntry_sum (z : E) (hz : z ≠ 0) :
    (∑ j : N, bookProjectiveTorusMomentEntry z j) = -(1/2 : ℝ) := by
  simp only [bookProjectiveTorusMomentEntry,← Finset.sum_div,← Finset.mul_sum,
    ← bookSquareNorm_eq_coordinate_normSq]
  exact mul_div_cancel_right₀ _ (bookSquareNorm_ne hz)

theorem bookProjectiveTorusMomentPair_eq_ray (a : N → ℝ) (z : E) :
    (∑ j : N, bookProjectiveTorusMomentEntry z j * a j) =
      rayHamiltonian (bookProjectiveTorusRayGenerator a) z := by
  have h (j : N) :
      (bookProjectiveTorusRayGenerator a z j * conj (z j)).im =
        Complex.normSq (z j) * a j := by
    rw [bookProjectiveTorusRayGenerator_apply]
    simp only [Complex.conj_re,Complex.conj_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  rw [rayHamiltonian,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  simp only [Pi.star_apply,Complex.star_def]
  change _ = -(1/2 : ℝ) * Complex.imCLM
    (∑ j : N, bookProjectiveTorusRayGenerator a z j * conj (z j)) / bookSquareNorm z
  simp only [map_sum,Complex.imCLM_apply,h,bookProjectiveTorusMomentEntry]
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv]
  ring

/-- The native dual of the full torus, paired using exact radian
coordinates of its actual identity tangent rather than a fake angle group. -/
def bookProjectiveTorusMoment (i : N) (w : A) : B →L[ℝ] ℝ :=
  ∑ j : N, bookProjectiveTorusMomentEntry (bookChartRep i w) j •
    (ContinuousLinearMap.proj j).comp (actualBookRadianCoords N)

theorem bookProjectiveTorusMoment_apply (i : N) (w : A) (X : B) :
    bookProjectiveTorusMoment i w X = ∑ j : N,
      bookProjectiveTorusMomentEntry (bookChartRep i w) j * actualBookRadianCoords N X j := by
  simp only [bookProjectiveTorusMoment,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]

theorem bookProjectiveTorusMoment_value_on_ray (i : N) (z : E) (hi : z i ≠ 0) (X : B) :
    bookProjectiveTorusMoment i (bookDehomog i z) X =
        ∑ j : N, bookProjectiveTorusMomentEntry z j * actualBookRadianCoords N X j := by
  rw [bookProjectiveTorusMoment_apply,bookChartRep_normalization i z hi,bookPivotNormalize]
  apply Finset.sum_congr rfl
  intro j _
  rw [bookProjectiveTorusMomentEntry_scale z j _ (inv_ne_zero hi) (pivot_ne_zero_ambient i z hi)]

theorem bookProjectiveTorusMomentEntry_chart_smooth (i j : N) :
    ContDiff ℝ ∞ (fun w : A => bookProjectiveTorusMomentEntry (bookChartRep i w) j) := by
  have hc : ContDiff ℝ ∞ (bookChartRep i) :=
    contDiff_const.add ((bookChartInsert i).restrictScalars ℝ).contDiff
  have hnum (k : N) : ContDiff ℝ ∞ (fun w : A => Complex.normSq (bookChartRep i w k)) := by
    have hq := ((EuclideanSpace.proj (𝕜:=ℂ) k).restrictScalars ℝ).contDiff.comp hc
    have hr := Complex.reCLM.contDiff.comp hq
    have hm := Complex.imCLM.contDiff.comp hq
    simp only [Complex.normSq_apply]
    exact (hr.mul hr).add (hm.mul hm)
  have hd : ContDiff ℝ ∞ (fun w : A => bookSquareNorm (bookChartRep i w)) := by
    simp only [bookSquareNorm_eq_coordinate_normSq]
    exact ContDiff.sum (s := Finset.univ) (fun k _ => hnum k)
  exact (contDiff_const.mul (hnum j)).div hd
    (fun w => bookSquareNorm_ne (pivot_ne_zero_ambient i _ (bookChartRep_pivot_ne i w)))

theorem bookProjectiveTorusMoment_smooth (i : N) : ContDiff ℝ ∞ (bookProjectiveTorusMoment i) := by
  exact ContDiff.sum (s := Finset.univ) fun j _ =>
    (bookProjectiveTorusMomentEntry_chart_smooth i j).smul
      (contDiff_const : ContDiff ℝ ∞ (fun _ : A =>
        (ContinuousLinearMap.proj j).comp (actualBookRadianCoords N)))

theorem bookProjectiveTorusMoment_equivariant (i : N) (g : T) (w : A) (X : B) :
    bookProjectiveTorusMoment i ((bookProjectiveTorusAction i).action g w) X =
      bookProjectiveTorusMoment i w (adjointAtOne (D := B) g⁻¹ X) := by
  rw [actualWeightedTorusAdjoint_id,bookProjectiveTorusMoment_apply,bookProjectiveTorusMoment_apply]
  let F := bookProjectiveTorusLinear i g
  have hn : bookSquareNorm (F w) = bookSquareNorm w := by
    have h := congrArg Complex.re (bookProjectiveTorusLinear_preserves_inner i g w w)
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (F w)).symm.trans
      (h.trans (inner_self_eq_norm_sq (𝕜 := ℂ) w))
  have hd (v : A) : bookSquareNorm (bookChartRep i v) = bookSquareNorm v + 1 := by
    rw [bookPivotBookFSDen i _ (bookChartRep_pivot i v),bookChartRep_drop]
    rfl
  apply Finset.sum_congr rfl
  intro j _
  change bookProjectiveTorusMomentEntry (bookChartRep i (F w)) j * _ =
    bookProjectiveTorusMomentEntry (bookChartRep i w) j * _
  rw [bookProjectiveTorusMomentEntry,bookProjectiveTorusMomentEntry,hd,hd,hn]
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
  · rw [bookChartRep_pivot,bookChartRep_pivot]
  · rw [bookChartRep_read,bookChartRep_read]
    change -(1/2 : ℝ) * Complex.normSq (bookProjectiveTorusLinear i g w k) /
        (bookSquareNorm w + 1) * _ = _
    rw [bookProjectiveTorusLinear_apply,Complex.normSq_mul,Circle.normSq_coe,one_mul]

/-- Native full-torus Hamilton equation in every exact original affine
chart, with all real tangent directions and no assumed projective global
symplectic comparison. -/
theorem homework20_3_torus_affine_hamiltonian_equation (i : N) (X : B) (w u : A) :
    fderiv ℝ (fun p => bookProjectiveTorusMoment i p X) w u =
      (bookAffineFSKernel w ((bookProjectiveTorusAction i).fundamental X w) u).im := by
  let z := bookChartRep i w
  let a := actualBookRadianCoords N X
  let D := bookProjectiveTorusRayGenerator a
  have hi : z i ≠ 0 := bookChartRep_pivot_ne i w
  have he : (fun p => bookProjectiveTorusMoment i p X) = rayHamiltonian D ∘ bookChartRep i := by
    funext p
    exact (bookProjectiveTorusMoment_apply i p X).trans (bookProjectiveTorusMomentPair_eq_ray a _)
  rw [he]
  have h := ((rayHamiltonian_differentiableAt D z (pivot_ne_zero_ambient i z hi)).hasFDerivAt.comp w
    (bookChartRep_hasFDerivAt_real i w))
  rw [h.fderiv]
  change fderiv ℝ (rayHamiltonian D) z (bookChartInsert i u) = _
  rw [rayHamiltonian_actual_chart_FS i D z (bookChartInsert i u) hi (bookProjectiveTorusRayGenerator_skew a),
    bookProjectiveTorus_fundamental]
  change (bookAffineFSKernel (bookDehomog i (bookChartRep i w))
    (fderiv ℝ (bookDehomog i) (bookChartRep i w) (bookProjectiveTorusRayGenerator a (bookChartRep i w)))
    (fderiv ℝ (bookDehomog i) (bookChartRep i w) (bookChartInsert i u))).im =
      (bookAffineFSKernel w (bookProjectiveTorusAngleJet i a w) u).im
  rw [bookProjectiveTorusRayGenerator_actual_projection i a _ hi,bookDehomog_chartRep,
    bookDehomog_chartRep_right_jet]

/-- Center directions in the full torus pair with the constant -c/2. -/
theorem bookProjectiveTorusMoment_center (i : N) (w : A) (c : ℝ) :
    bookProjectiveTorusMoment i w (actualNativeRadianTangent (fun _ => c)) = -(1/2 : ℝ) * c := by
  rw [bookProjectiveTorusMoment_apply,actualBookRadianCoords_radianTangent,← Finset.sum_mul,
    bookProjectiveTorusMomentEntry_sum _ (pivot_ne_zero_ambient i _ (bookChartRep_pivot_ne i w))]

def bookProjectiveTorusMomentShift (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) + 1))

/-- The characteristic hyperplane of the scalar center has codimension
one in the full dual coordinate model, including the zero-dimensional
effective torus when n=0. -/
def bookProjectiveTorusMomentSum (n : ℕ) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j : Fin (n+1), LinearMap.proj j

theorem bookProjectiveTorusMomentSum_apply (b : N → ℝ) :
    bookProjectiveTorusMomentSum n b = ∑ j : N, b j := by
  simp only [bookProjectiveTorusMomentSum,LinearMap.sum_apply,LinearMap.proj_apply]

theorem bookProjectiveTorusMomentCenterAnnihilator_finrank (n : ℕ) :
    Module.finrank ℝ (bookProjectiveTorusMomentSum n).ker = n := by
  have hS : Function.Surjective (bookProjectiveTorusMomentSum n) := by
    intro x
    refine ⟨Pi.single (0 : Fin (n+1)) x, ?_⟩
    rw [bookProjectiveTorusMomentSum_apply]
    simp
  have h := LinearMap.finrank_range_add_finrank_ker (bookProjectiveTorusMomentSum n)
  rw [LinearMap.range_eq_top.mpr hS,finrank_top,Module.finrank_self,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  omega

def bookProjectiveTorusEffectiveMomentEntry (z : E) (j : N) : ℝ :=
  bookProjectiveTorusMomentEntry z j + bookProjectiveTorusMomentShift n

theorem bookProjectiveTorusEffectiveMomentEntry_sum (z : E) (hz : z ≠ 0) :
    (∑ j : N, bookProjectiveTorusEffectiveMomentEntry z j) = 0 := by
  simp only [bookProjectiveTorusEffectiveMomentEntry,Finset.sum_add_distrib,
    bookProjectiveTorusMomentEntry_sum z hz,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,bookProjectiveTorusMomentShift]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn]
  ring

def bookProjectiveTorusMomentShiftDual (n : ℕ) : CircleProductModel (Fin (n+1)) →L[ℝ] ℝ :=
  ∑ j : Fin (n+1), bookProjectiveTorusMomentShift n •
    (ContinuousLinearMap.proj j).comp (actualBookRadianCoords (Fin (n+1)))

def bookProjectiveTorusNormalizedMoment (i : N) (w : A) : B →L[ℝ] ℝ :=
  bookProjectiveTorusMoment i w + bookProjectiveTorusMomentShiftDual n

theorem bookProjectiveTorusNormalizedMoment_apply (i : N) (w : A) (X : B) :
    bookProjectiveTorusNormalizedMoment i w X =
      ∑ j : N, bookProjectiveTorusEffectiveMomentEntry (bookChartRep i w) j *
        actualBookRadianCoords N X j := by
  simp only [bookProjectiveTorusNormalizedMoment,bookProjectiveTorusMomentShiftDual,
    _root_.add_apply,bookProjectiveTorusMoment_apply,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    bookProjectiveTorusEffectiveMomentEntry,add_mul,Finset.sum_add_distrib]

theorem bookProjectiveTorusNormalizedMoment_center_zero (i : N) (w : A) (c : ℝ) :
    bookProjectiveTorusNormalizedMoment i w (actualNativeRadianTangent (fun _ => c)) = 0 := by
  rw [bookProjectiveTorusNormalizedMoment_apply,actualBookRadianCoords_radianTangent,← Finset.sum_mul,
    bookProjectiveTorusEffectiveMomentEntry_sum _ (pivot_ne_zero_ambient i _ (bookChartRep_pivot_ne i w)),
    zero_mul]

/-- The normalized covector factors exactly through the effective
angle differences of the group quotient, with no affine constant hidden
in the Hamilton equation. -/
theorem bookProjectiveTorusNormalizedMoment_effective (i : N) (w : A) (X : B) :
    bookProjectiveTorusNormalizedMoment i w X = ∑ j : Fin n,
      bookProjectiveTorusEffectiveMomentEntry (bookChartRep i w) (i.succAbove j) *
        (actualBookRadianCoords N X (i.succAbove j) - actualBookRadianCoords N X i) := by
  let C := bookProjectiveTorusEffectiveMomentEntry (bookChartRep i w)
  let a := actualBookRadianCoords N X
  have h : (∑ j : N, C j) = 0 :=
    bookProjectiveTorusEffectiveMomentEntry_sum _ (pivot_ne_zero_ambient i _ (bookChartRep_pivot_ne i w))
  rw [Fin.sum_univ_succAbove _ i] at h
  have hh : (∑ j : Fin n, C (i.succAbove j)) = -C i := by linarith
  rw [bookProjectiveTorusNormalizedMoment_apply,Fin.sum_univ_succAbove _ i]
  change C i * a i + (∑ j : Fin n, C (i.succAbove j) * a (i.succAbove j)) =
    ∑ j : Fin n, C (i.succAbove j) * (a (i.succAbove j)-a i)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hh]
  ring

theorem homework20_3_effective_torus_affine_hamiltonian_equation (i : N) (X : B) (w u : A) :
    fderiv ℝ (fun p => bookProjectiveTorusNormalizedMoment i p X) w u =
      (bookAffineFSKernel w ((bookProjectiveTorusAction i).fundamental X w) u).im := by
  let ℓ : (B →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hS : ContDiff ℝ ∞ (fun p => bookProjectiveTorusMoment i p X) :=
    ℓ.contDiff.comp (bookProjectiveTorusMoment_smooth i)
  have h : DifferentiableAt ℝ (fun p => bookProjectiveTorusMoment i p X) w :=
    (hS.differentiable (by simp)).differentiableAt
  have hd := h.hasFDerivAt.add_const (bookProjectiveTorusMomentShiftDual n X)
  change fderiv ℝ (fun p => bookProjectiveTorusMoment i p X + bookProjectiveTorusMomentShiftDual n X)
    w u = _
  rw [hd.fderiv,homework20_3_torus_affine_hamiltonian_equation]

#print axioms bookProjectiveTorusMomentEntry_sum
#print axioms bookProjectiveTorusMoment_value_on_ray
#print axioms bookProjectiveTorusMoment_smooth
#print axioms bookProjectiveTorusMoment_equivariant
#print axioms homework20_3_torus_affine_hamiltonian_equation
#print axioms bookProjectiveTorusMoment_center
#print axioms bookProjectiveTorusMomentCenterAnnihilator_finrank
#print axioms bookProjectiveTorusNormalizedMoment_center_zero
#print axioms bookProjectiveTorusNormalizedMoment_effective
#print axioms homework20_3_effective_torus_affine_hamiltonian_equation
end CannasHarness.Smooth.Ch26HW20Hopf
