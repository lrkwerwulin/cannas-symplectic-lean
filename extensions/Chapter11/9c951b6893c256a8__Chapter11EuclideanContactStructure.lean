import CannasHarness.Chapter11EuclideanReebTranslation

/-! The literal Euclidean kernel is an actual ContactStructure, including
nondegeneracy for EVERY smooth local defining form as Definition10.2 requires.
This removes a packaging premise from the original translation example. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch11EuclideanContactStructure
open Ch11NativeEuclideanContact Ch11EuclideanReebTranslation
open Ch10GrayNativeContactCoordinates

private theorem local_covector_smooth (n : ℕ) {U : Set (Model n)}
    (β : Form (Model n) (Model n) 1) (hβ : IsDefiningFormOn (hyperplanes n) β U) (p : Model n) :
    ContDiffOn ℝ ∞ (fun q : Model n => unbundleOne (β q)) U := by
  have h := hβ.1 p
  rw [inChart_self] at h
  change ContDiffOn ℝ ∞ (fun q : Model n => show Alt1 (Model n) from β q) (univ ∩ id ⁻¹' U) at h
  have hRaw : ContDiffOn ℝ ∞ (fun q : Model n => show Alt1 (Model n) from β q) U := by simpa only [preimage_id,univ_inter] using h
  exact (unbundleOne (E := Model n)).contDiff.comp_contDiffOn hRaw

/-- Every original local defining covector is the actual smooth, nonzero
scalar β(∂z) times the literal coordinate covector. -/
theorem local_defining_covector_eq (n : ℕ) {U : Set (Model n)}
    (β : Form (Model n) (Model n) 1) (hβ : IsDefiningFormOn (hyperplanes n) β U)
    {p : Model n} (hp : p ∈ U) :
    unbundleOne (β p) = (unbundleOne (β p) (vertical n)) • covector n p ∧
      unbundleOne (β p) (vertical n) ≠ 0 := by
  let b : Model n →L[ℝ] ℝ := unbundleOne (β p)
  have hK (u : Model n) : covector n p u = 0 ↔ b u = 0 := by
    have h := (hβ.2 p hp).2 u
    change covector n p u = 0 ↔ β p ![u] = 0 at h
    have he := unbundleOne_apply (show Alt1 (Model n) from β p) u
    constructor
    · intro ha
      exact he.trans (h.mp ha)
    · intro hb
      exact h.mpr (he.symm.trans hb)
  have hEq : b = b (vertical n) • covector n p := by
    apply ContinuousLinearMap.ext
    intro u
    have h0 : covector n p (u - covector n p u • vertical n) = 0 := by
      rw [map_sub,map_smul,covector_vertical,smul_eq_mul,mul_one,sub_self]
    have hb := (hK _).mp h0
    simp only [map_sub,map_smul,smul_eq_mul] at hb
    change b u = b (vertical n) * covector n p u
    linear_combination hb
  refine ⟨hEq,?_⟩
  intro h0
  have hb0 : b = 0 := by rw [hEq,h0,zero_smul]
  apply (hβ.2 p hp).1
  exact (unbundleOne (E := Model n)).injective (hb0.trans (map_zero _).symm)

/-- Kernel directions kill the derivative-of-scale terms in the ACTUAL
native exterior derivative of every smooth original local defining form. -/
theorem local_exterior_on_kernel (n : ℕ) {U : Set (Model n)} (hU : IsOpen U)
    (β : Form (Model n) (Model n) 1) (hβ : IsDefiningFormOn (hyperplanes n) β U)
    {p : Model n} (hp : p ∈ U) (u v : Model n)
    (hu : covector n p u = 0) (hv : covector n p v = 0) :
    Form.eval₂ β.exteriorDerivative p u v =
      unbundleOne (β p) (vertical n) * Form.eval₂ (alpha n).exteriorDerivative p u v := by
  let b : Model n → Model n →L[ℝ] ℝ := fun q => unbundleOne (β q)
  let f : Model n → ℝ := fun q => b q (vertical n)
  have hb : DifferentiableAt ℝ b p :=
    ((local_covector_smooth n β hβ p).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ f p := hb.clm_apply (differentiableAt_const (vertical n))
  have ha := (covector_smooth n).contDiffAt.differentiableAt (by simp) (x := p)
  have hD := hf.hasFDerivAt.smul ha.hasFDerivAt
  change HasFDerivAt (fun q => f q • covector n q)
    (f p • fderiv ℝ (covector n) p + (fderiv ℝ f p).smulRight (covector n p)) p at hD
  have hEq : b =ᶠ[𝓝 p] fun q => f q • covector n q := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (local_defining_covector_eq n β hβ hq).1
  have hFD : fderiv ℝ b p = fderiv ℝ (fun q => f q • covector n q) p := hEq.fderiv_eq
  have hChart : chartCovector β p = b := by
    funext q
    unfold chartCovector
    rw [inChart_self]
  have hNative := chartCovector_exterior_eval_base hU β hβ.1 p hp u v
  rw [hChart,chartAt_self_eq] at hNative
  change dCoordinate b p u v = _ at hNative
  rw [← hNative,exterior_eval]
  change (fderiv ℝ b p) u v - (fderiv ℝ b p) v u = _
  have hFD' := hFD.trans hD.fderiv
  change (fderiv ℝ b p) u v - (fderiv ℝ b p) v u =
    f p * (inner ℝ u.1.1 v.1.2 - inner ℝ v.1.1 u.1.2)
  rw [hFD']
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul,hu,hv,mul_zero,add_zero]
  rw [covector_fderiv_eval,covector_fderiv_eval]
  ring

/-- Nondegeneracy for every original locally defining form, not only α. -/
theorem every_local_defining_contact (n : ℕ) (U : Set (Model n)) (β : Form (Model n) (Model n) 1)
    (hU : IsOpen U) (hβ : IsDefiningFormOn (hyperplanes n) β U) {p : Model n} (hp : p ∈ U) :
    β.exteriorDerivative.IsNondegenerateOn p (hyperplanes n p) := by
  intro u hu hRad
  change covector n p u = 0 at hu
  have hn := (local_defining_covector_eq n β hβ hp).2
  apply ((alpha_isContact n).2 p).2 u
  · exact (alpha_eval n p u).trans hu
  · intro v hv
    have hv' : covector n p v = 0 := by exact hv
    have h := hRad v hv'
    rw [local_exterior_on_kernel n hU β hβ hp u v hu hv'] at h
    exact (mul_eq_zero.mp h).resolve_left hn

/-- The literal original Euclidean field of contact hyperplanes. -/
def contactStructure (n : ℕ) : ContactStructure (Model n) (Model n) where
  hyperplanes := hyperplanes n
  codimension_one p := by
    let L := (covector n p).toLinearMap
    have hSur : Function.Surjective L := by
      intro r
      refine ⟨r • vertical n,?_⟩
      change covector n p (r • vertical n) = r
      rw [map_smul,covector_vertical]
      exact mul_one r
    have he := (L.quotKerEquivOfSurjective hSur).finrank_eq
    exact he.trans (Module.finrank_self ℝ)
  locally_defined p := by
    refine ⟨univ,isOpen_univ,mem_univ p,alpha n,?_,?_⟩
    · intro q
      exact (alpha_smooth n q).mono inter_subset_left
    · intro q _
      refine ⟨(alpha_isContact n).2 q |>.1,fun v => ?_⟩
      rfl
  contact U β hU hβ p hp := every_local_defining_contact n U β hU hβ hp

/-- Exact original Definition11.1 predicate for the actual constructed
contact structure and actual all-time diffeomorphisms, with no premise. -/
theorem translation_isContactomorphism (n : ℕ) (t : ℝ) :
    IsContactomorphism (contactStructure n) (translationDiffeomorph n t) := by
  intro p
  exact translation_preserves_hyperplanes n t p

#print axioms local_exterior_on_kernel
#print axioms every_local_defining_contact
#print axioms contactStructure
#print axioms translation_isContactomorphism
end CannasHarness.Smooth.Ch11EuclideanContactStructure
