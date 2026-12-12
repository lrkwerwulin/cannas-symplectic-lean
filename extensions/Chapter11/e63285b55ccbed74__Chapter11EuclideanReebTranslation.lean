import CannasHarness.Chapter11NativeEuclideanContact
import CannasHarness.CodexAIGCNeighborhoods

/-! Cannas §11.1 Example1: the actual ∂z Reeb field and complete
vertical translations, including native ODE and exact hyperplane preservation.
Neither a Reeb flow nor preservation is supplied as an assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch11EuclideanReebTranslation
open Ch11NativeEuclideanContact

/-- The printed ∂z is a genuinely smooth native tangent section. -/
def reebField (n : ℕ) : SmoothVectorField (Model n) (Model n) where
  atPoint := fun _ => show TangentSpace 𝓘(ℝ,Model n) _ from vertical n
  smooth := by
    change ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,Model n).tangent ∞
      ((tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,Model n) (⊤ : ℕ∞)).symm ∘
        fun p : Model n => (p,vertical n))
    apply (tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,Model n) (⊤ : ℕ∞)).symm.contMDiff.comp
    rw [← modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk (contDiff_const (c := vertical n))).contMDiff

/-- Both actual native Reeb identities for every n. -/
theorem reebField_isReeb (n : ℕ) : IsReebVectorField (alpha n) (reebField n) := by
  intro p
  constructor
  · simp [reebField,vertical]
  · intro v
    rw [exterior_eval]
    simp [reebField,vertical]

/-- The exact Reeb equations force the literal ∂z vector, not merely
an unspecified unique field. -/
theorem reebPoint_unique (n : ℕ) (p r : Model n)
    (hOne : Form.eval₁ (alpha n) p r = 1)
    (hRad : ∀ v : Model n, Form.eval₂ (alpha n).exteriorDerivative p r v = 0) :
    r = vertical n := by
  have hx : r.1.1 = 0 := by
    have h := hRad ((0,r.1.1),0)
    rw [exterior_eval] at h
    simpa using h
  have hy : r.1.2 = 0 := by
    have h := hRad ((r.1.2,0),0)
    rw [exterior_eval] at h
    have hi : inner ℝ r.1.2 r.1.2 = 0 := by simpa using h
    exact inner_self_eq_zero.mp hi
  have hz : r.2 = 1 := by simpa [alpha_eval,hx,hy] using hOne
  exact Prod.ext (Prod.ext hx hy) hz

/-- The printed field is the unique actual smooth Reeb field. -/
theorem reebField_unique (n : ℕ) (R : SmoothVectorField (Model n) (Model n))
    (hR : IsReebVectorField (alpha n) R) : R = reebField n := by
  have he : R.atPoint = (reebField n).atPoint := by
    funext p
    exact reebPoint_unique n p (R.atPoint p) (hR p).1 (hR p).2
  cases R
  cases he
  rfl

/-- The actual all-real-time vertical translation. -/
def translation (n : ℕ) (t : ℝ) (p : Model n) : Model n := p + t • vertical n

theorem translation_printed (n : ℕ) (t : ℝ) (p : Model n) :
    translation n t p = (p.1,p.2+t) := by
  apply Prod.ext
  · change p.1 + t • (0 : DarbouxModel n) = p.1
    simp
  · change p.2 + t * 1 = p.2+t
    simp

theorem translation_add (n : ℕ) (s t : ℝ) (p : Model n) :
    translation n s (translation n t p) = translation n (s+t) p := by
  simp [translation,add_smul]
  module

/-- Genuine smooth diffeomorphisms, with actual negative-time inverses. -/
def translationDiffeomorph (n : ℕ) (t : ℝ) :
    Diffeomorph 𝓘(ℝ,Model n) 𝓘(ℝ,Model n) (Model n) (Model n) ∞ where
  toFun := translation n t
  invFun := translation n (-t)
  left_inv p := by rw [translation_add]; simp [translation]
  right_inv p := by rw [translation_add]; simp [translation]
  contMDiff_toFun := (contDiff_id.add (contDiff_const (c := t • vertical n))).contMDiff
  contMDiff_invFun := (contDiff_id.add (contDiff_const (c := (-t) • vertical n))).contMDiff

/-- The full all-time native isotopy, without compactness or a supplied flow. -/
def translationIsotopy (n : ℕ) : Isotopy (Model n) (Model n) where
  atTime := translationDiffeomorph n
  starts p := by
    change p + (0 : ℝ) • vertical n = p
    simp
  smooth := by
    change ContMDiff (𝓘(ℝ,Model n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Model n) ∞
      (fun pt : Model n × ℝ => pt.1 + pt.2 • vertical n)
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    have h : ContDiff ℝ ∞ (fun pt : Model n × ℝ => pt.1 + pt.2 • vertical n) :=
      contDiff_fst.add (contDiff_snd.smul contDiff_const)
    exact h.contMDiff

/-- The genuine native autonomous ODE is solved at every real time. -/
theorem translation_isFlowOf (n : ℕ) : IsFlowOf (translationIsotopy n) (reebField n) := by
  intro p t
  have h : HasDerivAt (fun s : ℝ => p + s • vertical n) (vertical n) t := by
    simpa using (hasDerivAt_id t).smul_const (vertical n) |>.const_add p
  exact hasMFDerivAt_iff_hasFDerivAt.mpr h.hasFDerivAt

theorem translation_mfderiv (n : ℕ) (t : ℝ) (p : Model n) :
    mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,Model n) (translationDiffeomorph n t) p =
      ContinuousLinearMap.id ℝ (Model n) := by
  rw [mfderiv_eq_fderiv]
  exact (hasFDerivAt_id p |>.add_const (t • vertical n)).fderiv

/-- Strict preservation of the actual native contact one-form. -/
theorem translation_pullback (n : ℕ) (t : ℝ) :
    Form.pullback (E := Model n) (translationDiffeomorph n t) (alpha n) = alpha n := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [hv]
  change (alpha n (translation n t p)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,Model n) (translationDiffeomorph n t) p) ![v 0] = _
  rw [translation_mfderiv]
  change Form.eval₁ (alpha n) (translation n t p) (v 0) = Form.eval₁ (alpha n) p (v 0)
  rw [alpha_eval,alpha_eval,translation_printed]

/-- The actual printed contact hyperplanes, as native tangent submodules. -/
def hyperplanes (n : ℕ) (p : Model n) : Submodule ℝ (TangentSpace 𝓘(ℝ,Model n) p) :=
  LinearMap.ker (covector n p).toLinearMap

/-- Exact Definition11.1 hyperplane preservation for the explicit original
contact form. This direct equality has no supplied ContactStructure premise. -/
theorem translation_preserves_hyperplanes (n : ℕ) (t : ℝ) (p : Model n) :
    (hyperplanes n p).map (mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,Model n) (translationDiffeomorph n t) p).toLinearMap =
      hyperplanes n (translationDiffeomorph n t p) := by
  rw [translation_mfderiv]
  change (hyperplanes n p).map (LinearMap.id) = _
  rw [Submodule.map_id]
  apply Submodule.ext
  intro v
  change covector n p v = 0 ↔ covector n (translation n t p) v = 0
  rw [covector_apply,covector_apply,translation_printed]

/-- If the explicit original kernel is packaged in the book's existing
ContactStructure record, these same genuine maps inhabit its exact
IsContactomorphism predicate. The unconditional equality is above. -/
theorem translation_isContactomorphism (n : ℕ) (H : ContactStructure (Model n) (Model n))
    (hH : ∀ p, H.hyperplanes p = hyperplanes n p) (t : ℝ) :
    IsContactomorphism H (translationDiffeomorph n t) := by
  intro p
  rw [hH,hH]
  exact translation_preserves_hyperplanes n t p

#print axioms reebField_isReeb
#print axioms reebField_unique
#print axioms translation_isFlowOf
#print axioms translation_pullback
#print axioms translation_preserves_hyperplanes
end CannasHarness.Smooth.Ch11EuclideanReebTranslation
