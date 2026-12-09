import CannasHarness.CodexAIGCChapter30NativeWeightedShellAveraging
import CannasHarness.CodexAIGCChapter30NativeCutoffChartSum

/-! The radial oriented shell integral is the actual correction of the
moving Cartan primitive, including honest compact support and integrability. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4700000
set_option maxSynthPendingDepth 5

noncomputable section
open scoped Manifold ContDiff Topology Interval BigOperators
open Metric Set Filter MeasureTheory Module
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCartanBoundary
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision

variable {m : ℕ}

private theorem ambient_selfChart_tensor {k : ℕ} (A : Form (Model (m+1)) (Model (m+1)) k)
    (z y : Model (m+1)) : Form.inChart A z y = A y := by
  let E := Model (m+1)
  unfold Form.inChart Form.pullback
  rw [chartAt_self_eq,OpenPartialHomeomorph.refl_symm]
  change (show NativeAlt E k from A y).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : E → E) y) = A y
  rw [mfderiv_id]
  rfl

theorem ambientCutoffDifferential_eq (χ : Model (m+1) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (z : Model (m+1)) :
    nativeOneCovector (show NativeAlt (Model (m+1)) 1 from nativeCutoffDifferential χ z) =
      fderiv ℝ χ z := by
  let E := Model (m+1)
  have hz : z ∈ (chartAt E z).target := by rw [chartAt_self_eq]; trivial
  have he := nativeCutoffDifferential_chartCovector χ hχ.contMDiff z hz
  rw [ambient_selfChart_tensor,chartAt_self_eq,OpenPartialHomeomorph.refl_symm] at he
  exact he

theorem ambient_radialCorrectionCoeff_matches
    (U : TopologicalSpace.Opens (Model (m+1))) (β : Form (Model (m+1)) U (m*2+1))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : Model (m+1)) :
    squaredRadialCorrectionCoeff ψ (nativeOpenFormExtend U β) z =
      (show NativeAlt (Model (m+1)) ((m*2+1)+1) from
        nativeCutoffCorrection U (squaredRadialCutoff ψ) β z) (sphereAmbientBasis m) := by
  let E := Model (m+1)
  let χ := squaredRadialCutoff (m := m) ψ
  let i : U → E := Subtype.val
  have hχ : ContDiff ℝ ∞ χ := hψ.comp (contDiff_norm_sq ℝ)
  by_cases hz : z ∈ U
  · let p : U := ⟨z,hz⟩
    unfold squaredRadialCorrectionCoeff
    change wedgeCovector (fderiv ℝ χ z) (nativeOpenFormExtend U β p.val) (sphereAmbientBasis m) =
      (show NativeAlt E ((m*2+1)+1) from nativeOpenFormExtend U
        (nativeWedgeOne (nativeCutoffDifferential (χ ∘ i)) β) p.val) (sphereAmbientBasis m)
    rw [nativeOpenFormExtend_apply,nativeOpenFormExtend_apply]
    have he := congrFun (nativeCutoffDifferential_pullback U χ hχ.contMDiff).symm p
    rw [nativeOpenPullback_eval] at he
    change wedgeCovector (fderiv ℝ χ z) (β p) (sphereAmbientBasis m) =
      wedgeCovector (nativeOneCovector (show NativeAlt E 1 from nativeCutoffDifferential (χ ∘ i) p))
        (β p) (sphereAmbientBasis m)
    rw [he,ambientCutoffDifferential_eq χ hχ]
  · unfold squaredRadialCorrectionCoeff nativeCutoffCorrection
    rw [nativeOpenFormExtend_off U _ hz,nativeOpenFormExtend_off U _ hz]
    change wedgeCovector (fderiv ℝ χ z) (0 : NativeAlt E (m*2+1)) (sphereAmbientBasis m) = 0
    have hzero : wedgeCovector (fderiv ℝ χ z) (0 : NativeAlt E (m*2+1)) = 0 :=
      (wedgeCovector_rightLinear (k := m*2+1) (fderiv ℝ χ z)).map_zero
    rw [hzero]
    rfl

def actualWeightedPrimitive (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (α : NativeEvenInvariantForms (blockAction w)) : Form (Model (m+1)) (Moving w) (m*2+1) :=
  regradeForm (by omega : 2*m+1=m*2+1)
    (nativeLocalizationCandidate (connection w hw) (fun k => (blockAction w).movingRestrict (α k)) m).val

theorem actualWeightedPrimitive_isSmooth (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (α : NativeEvenInvariantForms (blockAction w)) :
    (actualWeightedPrimitive w hw α).IsSmooth := by
  have hregrade {k l : ℕ} (h : k=l) (A : Form (Model (m+1)) (Moving w) k) (hA : A.IsSmooth) :
      (regradeForm h A).IsSmooth := by subst l; exact hA
  exact hregrade _ _ (nativeLocalizationCandidate (connection w hw)
    (fun k => (blockAction w).movingRestrict (α k)) m).property.1

theorem actualWeightedPrimitive_exteriorDerivative (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (α : NativeEvenInvariantForms (blockAction w))
    (hα : NativeEvenCartanEquations (blockAction w) (m+1) α) :
    (actualWeightedPrimitive w hw α).exteriorDerivative =
      Form.pullback (E := Model (m+1)) (Subtype.val : Moving w → Model (m+1))
        (regradeForm (by omega : 2*(m+1)=(m*2+1)+1) (α (m+1)).val) := by
  let E := Model (m+1)
  let β := (nativeLocalizationCandidate (connection w hw)
    (fun k => (blockAction w).movingRestrict (α k)) m).val
  let A := (α (m+1)).val
  let i : Moving w → E := Subtype.val
  have hD {k l : ℕ} (h : k=l) (B : Form E (Moving w) k) :
      (regradeForm h B).exteriorDerivative = regradeForm (congrArg (·+1) h) B.exteriorDerivative := by
    subst l
    rfl
  have hP {k l : ℕ} (h : k=l) (B : Form E E k) :
      regradeForm h (Form.pullback (E := E) i B) = Form.pullback (E := E) i (regradeForm h B) := by
    subst l
    rfl
  have hβ : β.exteriorDerivative = Form.pullback (E := E) i A :=
    congrArg Subtype.val (shrinkingPrimitive_derivative_top w hw α hα)
  unfold actualWeightedPrimitive
  rw [hD,hβ,hP]

theorem actualWeightedPrimitive_sphere_pullback (w : Fin (m+1) → ℤ) (hw : ∀ i, w i ≠ 0)
    (α : NativeEvenInvariantForms (blockAction w)) {r : ℝ} (hr : 0 < r) :
    Form.pullback (E := SphereModel m) (sphereRadial r)
      (nativeOpenFormExtend (Moving w) (actualWeightedPrimitive w hw α)) =
      sphereFormRegrade (radialBoundaryForm w (fun k => (α k).val) r) := by
  let E := Model (m+1)
  let i : Moving w → E := Subtype.val
  let f := sphereRadialMoving w hw hr
  let A := nativeOpenFormExtend (Moving w) (actualWeightedPrimitive w hw α)
  have hρ : Form.pullback (E := SphereModel m) (sphereRadial r) A =
      Form.pullback (E := SphereModel m) f (Form.pullback (E := E) i A) := by
    funext q
    unfold Form.pullback
    rw [sphereRadial_mfderiv,sphereRadialMoving_mfderiv,nativeOpenInclusion_mfderiv]
    rfl
  rw [hρ,show Form.pullback (E := E) i A = actualWeightedPrimitive w hw α from
    nativeOpenFormExtend_restrict (Moving w) _]
  have hP {k l : ℕ} (h : k=l) (B : Form E (Moving w) k) :
      Form.pullback (E := SphereModel m) f (regradeForm h B) =
        regradeForm h (Form.pullback (E := SphereModel m) f B) := by
    subst l
    rfl
  unfold actualWeightedPrimitive sphereFormRegrade
  rw [hP,sphereRadialMoving_pullback_primitive]

end CannasHarness.Smooth.NativeCartanExcision
