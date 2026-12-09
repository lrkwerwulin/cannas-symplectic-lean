import NativeRelativeFormLocal
import NativeCoisotropicMoserPencil
import CannasHarness.NativeSmoothMoser

/-! Actual horizontal relative Moser field for the moment-normal cylinder
of Cannas da Silva Lemma 30.6, p.193/PDF 201 b005. Both two-forms may vary
in space. The pencil must be nondegenerate on the chosen strip; the
accepted coisotropic tube gives the corresponding local shrinking step.
This module does not assume a primitive or a horizontal vector field,
and does not claim that an ambient collar or a global flow yet exists. -/
set_option autoImplicit false
set_option maxHeartbeats 510000
noncomputable section
open Set ContinuousLinearMap
open NativeRelativeFormHomotopy NativeCoisotropicMoserPencil
open CannasHarness.NativeMoserInverse (dualInverse dualInverse_identities)
open CannasHarness.NativeSmoothMoser (contDiffOn_dualInverse)
namespace NativeDHRelativeMoserField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  BilinearForm (E × ℝ)
abbrev Strip (U : Set E) (ε : ℝ) := U ×ˢ Ioo (-ε) ε
abbrev Time := Icc (0 : ℝ) 1

/-- The actual real coordinate of the moment in the model. -/
def momentDifferential : (E × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ E ℝ

/-- Native differential closedness in a genuine coordinate chart. -/
def ClosedTensorOn (B : (E × ℝ) → Form E) (S : Set (E × ℝ)) : Prop :=
  ∀ x ∈ S, ∀ a b c, fderiv ℝ B x a b c + fderiv ℝ B x b c a +
    fderiv ℝ B x c a b = 0

/-- Genuine form tensor data and the common infinitesimal circle generator,
tangent to the base and independent of the moment coordinate. -/
structure CylinderForms (U : Set E) (ε : ℝ) where
  left : (E × ℝ) → Form E
  right : (E × ℝ) → Form E
  generator : E → E
  leftC1 : ContDiffOn ℝ 1 left (Strip U ε)
  rightC1 : ContDiffOn ℝ 1 right (Strip U ε)
  leftAlt : ∀ x ∈ Strip U ε, ∀ a b, left x a b = -left x b a
  rightAlt : ∀ x ∈ Strip U ε, ∀ a b, right x a b = -right x b a
  leftClosed : ClosedTensorOn left (Strip U ε)
  rightClosed : ClosedTensorOn right (Strip U ε)
  leftMoment : ∀ x ∈ Strip U ε, left x (generator x.1,0) = momentDifferential
  rightMoment : ∀ x ∈ Strip U ε, right x (generator x.1,0) = momentDifferential
  sameZero : ∀ x ∈ U, ∀ a b : E, right (x,0) (a,0) (b,0) = left (x,0) (a,0) (b,0)

variable {U : Set E} {ε : ℝ}

def difference (D : CylinderForms U ε) : (E × ℝ) → Form E := D.right - D.left

def primitive (D : CylinderForms U ε) (x : E × ℝ) :
    (E × ℝ) →L[ℝ] ℝ := oneForm (difference D) zeroLevelProjection x

def family (D : CylinderForms U ε) (q : ℝ × (E × ℝ)) : Form E :=
  pencil (D.left q.2) (D.right q.2) q.1

omit [NormedSpace ℝ E] in
private theorem stripped_open (hU : IsOpen U) : IsOpen (Strip U ε) :=
  hU.prod isOpen_Ioo

theorem difference_closed (D : CylinderForms U ε) (hU : IsOpen U) :
    ClosedTensorOn (difference D) (Strip U ε) := by
  intro x hx a b c
  have hn := (stripped_open (ε := ε) hU).mem_nhds hx
  have h₀ := (D.leftC1.differentiableOn one_ne_zero x hx).differentiableAt hn
  have h₁ := (D.rightC1.differentiableOn one_ne_zero x hx).differentiableAt hn
  have h := (h₁.hasFDerivAt.sub h₀.hasFDerivAt).fderiv
  have hval (u v w : E × ℝ) :
      fderiv ℝ (difference D) x u v w =
        fderiv ℝ D.right x u v w - fderiv ℝ D.left x u v w :=
    congrArg (fun T : (E × ℝ) →L[ℝ] Form E ↦ T u v w) h
  rw [hval a b c,hval b c a,hval c a b]
  linarith only [D.leftClosed x hx a b c, D.rightClosed x hx a b c]

theorem primitive_C1 (D : CylinderForms U ε) (hU : IsOpen U) :
    ContDiffOn ℝ 1 (primitive D) (Strip U ε) :=
  contDiffOn_oneForm (difference D) zeroLevelProjection (stripped_open hU)
    (realCylinder_homotopyStable U ε) (D.rightC1.sub D.leftC1)

theorem primitive_ext_exact (D : CylinderForms U ε) (hU : IsOpen U)
    (x : E × ℝ) (hx : x ∈ Strip U ε) (a b : E × ℝ) :
    fderiv ℝ (primitive D) x a b - fderiv ℝ (primitive D) x b a = difference D x a b := by
  have hskew (z : E × ℝ) (hz : z ∈ Strip U ε) (v w : E × ℝ) :
      difference D z v w = -difference D z w v := by
    simp only [difference,Pi.sub_apply,sub_apply]
    linarith only [D.leftAlt z hz v w,D.rightAlt z hz v w]
  have h := fderiv_oneForm_alternationOn (difference D) zeroLevelProjection (stripped_open hU)
    (realCylinder_homotopyStable U ε) (D.rightC1.sub D.leftC1) hskew
    (difference_closed D hU) x hx a b
  have hz : difference D (x.1,0) (a.1,0) (b.1,0) = 0 := by
    simp only [difference,Pi.sub_apply,sub_apply]
    exact sub_eq_zero.mpr (D.sameZero x.1 hx.1 a.1 b.1)
  change fderiv ℝ (oneForm (difference D) zeroLevelProjection) x a b -
    fderiv ℝ (oneForm (difference D) zeroLevelProjection) x b a = difference D x a b
  simpa only [zeroLevelProjection_apply,hz,sub_zero] using h

theorem primitive_zeroSection (D : CylinderForms U ε) (x : E) :
    primitive D (x,0) = 0 :=
  oneForm_eq_zero_of_fixed (difference D) zeroLevelProjection (x,0) rfl

theorem primitive_horizontal (D : CylinderForms U ε) (x : E × ℝ) (hx : x ∈ Strip U ε) :
    primitive D x (D.generator x.1,0) = 0 := by
  letI : SeminormedAddCommGroup (Form E) := ContinuousLinearMap.toSeminormedAddCommGroup
  letI : IsTopologicalAddGroup (Form E) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  refine oneForm_horizontalOn (difference D) zeroLevelProjection
    (realCylinder_homotopyStable U ε) (D.rightC1.continuousOn.sub D.leftC1.continuousOn)
    x hx (D.generator x.1,0) rfl (fun t ht ↦ ?_)
  let z := pathMap zeroLevelProjection t x
  have hz : z ∈ Strip U ε := realCylinder_homotopyStable U ε x hx t ht
  have hz₁ : z.1 = x.1 := by simp [z,pathMap,move]
  have hL (a : E × ℝ) : D.left z a (D.generator x.1,0) = -momentDifferential a := by
    rw [D.leftAlt z hz a,← hz₁,D.leftMoment z hz]
  have hR (a : E × ℝ) : D.right z a (D.generator x.1,0) = -momentDifferential a := by
    rw [D.rightAlt z hz a,← hz₁,D.rightMoment z hz]
  simp only [difference,Pi.sub_apply,sub_apply]
  rw [hR,hL,sub_self]

variable [CompleteSpace E]

/-- Actual inverse of the moving symplectic duality applied to the actual
integral primitive, rather than an abstract solution predicate. -/
def vectorField (D : CylinderForms U ε) (e : (E × ℝ) ≃L[ℝ] ((E × ℝ) →L[ℝ] ℝ))
    (q : ℝ × (E × ℝ)) : E × ℝ := dualInverse e (family D q) (-primitive D q.2)

theorem vectorField_equation (D : CylinderForms U ε)
    (e : (E × ℝ) ≃L[ℝ] ((E × ℝ) →L[ℝ] ℝ)) (q : ℝ × (E × ℝ))
    (hreg : Function.Bijective (family D q)) :
    family D q (vectorField D e q) = -primitive D q.2 :=
  (dualInverse_identities e (family D q) hreg).2 _

theorem vectorField_C1 (D : CylinderForms U ε) (hU : IsOpen U)
    (e : (E × ℝ) ≃L[ℝ] ((E × ℝ) →L[ℝ] ℝ))
    (hreg : ∀ q ∈ Time ×ˢ Strip U ε, Function.Bijective (family D q)) :
    ContDiffOn ℝ 1 (vectorField D e) (Time ×ˢ Strip U ε) := by
  let S := Time ×ˢ Strip U ε
  letI : IsBoundedSMul ℝ (Form E) :=
    IsBoundedSMul.of_norm_smul_le fun r x ↦ opNorm_smul_le r x
  have ht : ContDiffOn ℝ 1 (fun q : ℝ × (E × ℝ) ↦ q.1) S := contDiff_fst.contDiffOn
  have hl : ContDiffOn ℝ 1 (fun q : ℝ × (E × ℝ) ↦ D.left q.2) S :=
    D.leftC1.comp contDiff_snd.contDiffOn (fun q hq ↦ hq.2)
  have hr : ContDiffOn ℝ 1 (fun q : ℝ × (E × ℝ) ↦ D.right q.2) S :=
    D.rightC1.comp contDiff_snd.contDiffOn (fun q hq ↦ hq.2)
  have hA : ContDiffOn ℝ 1 (family D) S :=
    ((contDiffOn_const.sub ht).smul hl).add (ht.smul hr)
  have hα : ContDiffOn ℝ 1 (fun q : ℝ × (E × ℝ) ↦ primitive D q.2) S :=
    (primitive_C1 D hU).comp contDiff_snd.contDiffOn (fun q hq ↦ hq.2)
  exact (contDiffOn_dualInverse e _ hA hreg).clm_apply hα.neg

omit [CompleteSpace E] in
theorem vectorField_zeroSection (D : CylinderForms U ε)
    (e : (E × ℝ) ≃L[ℝ] ((E × ℝ) →L[ℝ] ℝ)) (t : ℝ) (x : E) :
    vectorField D e (t,(x,0)) = 0 := by
  simp [vectorField,primitive_zeroSection]

/-- The actual solved field is tangent to *every* nearby moment level. -/
theorem vectorField_tangent (D : CylinderForms U ε)
    (e : (E × ℝ) ≃L[ℝ] ((E × ℝ) →L[ℝ] ℝ)) (q : ℝ × (E × ℝ))
    (hq : q.2 ∈ Strip U ε) (hreg : Function.Bijective (family D q)) :
    (vectorField D e q).2 = 0 := by
  let X : E × ℝ := (D.generator q.2.1,0)
  let V := vectorField D e q
  have hm : family D q X = momentDifferential :=
    pencil_common_moment _ _ _ X _ (D.leftMoment q.2 hq) (D.rightMoment q.2 hq)
  have he := vectorField_equation D e q hreg
  have hα := primitive_horizontal D q.2 hq
  have hsk := pencil_skew (D.left q.2) (D.right q.2) q.1
    (D.leftAlt q.2 hq) (D.rightAlt q.2 hq) X V
  calc
    V.2 = momentDifferential V := rfl
    _ = family D q X V := (congrArg (fun L : (E × ℝ) →L[ℝ] ℝ ↦ L V) hm).symm
    _ = -family D q V X := hsk
    _ = 0 := by simp only [show family D q V = -primitive D q.2 from he,
      neg_apply,neg_neg,show primitive D q.2 X = 0 from hα]

/-- Any genuine C¹ trajectory of the solved field preserves the moment
coordinate exactly, without a separate moment-preserving-flow assumption. -/
theorem trajectory_moment_constant (D : CylinderForms U ε)
    (e : (E × ℝ) ≃L[ℝ] ((E × ℝ) →L[ℝ] ℝ)) (γ : ℝ → E × ℝ)
    (hreg : ∀ q ∈ Time ×ˢ Strip U ε, Function.Bijective (family D q))
    (hγ : ∀ t ∈ Time, γ t ∈ Strip U ε ∧
      HasDerivWithinAt γ (vectorField D e (t, γ t)) Time t)
    (t : ℝ) (ht : t ∈ Time) : (γ t).2 = (γ 0).2 := by
  have hzero (v : ℝ) (hv : v ∈ Time) :
      HasDerivWithinAt (fun r ↦ (γ r).2) 0 Time v := by
    have hq := (hγ v hv).1
    have h := momentDifferential.hasFDerivAt.comp_hasDerivWithinAt v (hγ v hv).2
    exact h.congr_deriv (vectorField_tangent D e (v,γ v) hq (hreg _ ⟨hv,hq⟩))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hzero
    (C := 0) (fun v hv ↦ by simp) t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa only [zero_mul] using h) (norm_nonneg _)))

end NativeDHRelativeMoserField
