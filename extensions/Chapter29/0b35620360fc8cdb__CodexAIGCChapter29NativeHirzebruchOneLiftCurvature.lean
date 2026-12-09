import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneLiouville

/-! Exterior derivative of the checked Liouville identity. The
two-form coefficients use the true flat exterior derivative, and
their exact normalization is the homogeneous real symplectic
pairing, with no extra scalar or sign. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

open Set Topology
open scoped Manifold ContDiff InnerProductSpace BigOperators
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

section FlatForms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def hirzFlatCoeff {k : ℕ} (b : Form E E k) (x : E) : E [⋀^Fin k]→L[ℝ] ℝ := b x

theorem hirzFlat_pullbackValue {k : ℕ} (f : E → F) (b : Form F F k) (x : E) :
    hirzFlatCoeff (Form.pullback (E := E) f b) x =
      (hirzFlatCoeff b (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
  unfold hirzFlatCoeff Form.pullback
  rw [mfderiv_eq_fderiv]
  rfl

theorem hirzFlat_pullback_contDiff {k : ℕ} (f : E →L[ℝ] F) (b : Form F F k)
    (hb : ContDiff ℝ ∞ (hirzFlatCoeff b)) :
    ContDiff ℝ ∞ (hirzFlatCoeff (Form.pullback (E := E) f b)) := by
  let L : (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM f
  have h : hirzFlatCoeff (Form.pullback (E := E) f b) = L ∘ hirzFlatCoeff b ∘ f := by
    funext p
    rw [hirzFlat_pullbackValue,f.fderiv]
    rfl
  rw [h]
  exact L.contDiff.comp (hb.comp f.contDiff)

theorem hirzFlat_pullback_differentiableAt {k : ℕ} (f : E → F) (b : Form F F k)
    (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ (hirzFlatCoeff b)) (x : E) :
    DifferentiableAt ℝ (hirzFlatCoeff (Form.pullback (E := E) f b)) x := by
  rw [show hirzFlatCoeff (Form.pullback (E := E) f b) =
    (fun y ↦ (hirzFlatCoeff b (f y)).compContinuousLinearMap (fderiv ℝ f y)) from
      funext (hirzFlat_pullbackValue f b)]
  have h₁ : DifferentiableAt ℝ (fun y ↦ hirzFlatCoeff b (f y)) x :=
    (hb.differentiable (by simp) (f x)).comp x (hf.differentiable (by simp) x)
  have h₂ : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.contDiffAt.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).differentiableAt (by simp)
  exact h₁.continuousAlternatingMapCompContinuousLinearMap h₂

theorem hirzFlat_extDeriv_pullback {k : ℕ} (f : E → F) (b : Form F F k)
    (hf : ContDiff ℝ ∞ f) (hb : Differentiable ℝ (hirzFlatCoeff b)) :
    extDeriv (hirzFlatCoeff (Form.pullback (E := E) f b)) =
      hirzFlatCoeff (Form.pullback (E := E) f (extDeriv (hirzFlatCoeff b))) := by
  rw [show hirzFlatCoeff (Form.pullback (E := E) f b) =
    (fun y ↦ (hirzFlatCoeff b (f y)).compContinuousLinearMap (fderiv ℝ f y)) from
      funext (hirzFlat_pullbackValue f b)]
  funext x
  rw [hirzFlat_pullbackValue]
  have hf₂ : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le (by
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  exact extDeriv_pullback (hb (f x)) hf₂ (by simp)

end FlatForms

theorem hirzLiouvilleComplex_contDiff (n : ℕ) : ContDiff ℝ ∞ (hirzFlatCoeff (hirzLiouvilleComplex n)) := by
  apply hirzFlat_pullback_contDiff
  change ContDiff ℝ ∞ (ambientSigma n)
  rw [sigma_eq_linear]
  exact ContinuousLinearMap.contDiff _

def hirzComplexCurvature (n : ℕ) : Form (HopfCoords n) (HopfCoords n) 2 :=
  extDeriv (hirzFlatCoeff (hirzLiouvilleComplex n))

theorem hirzComplexCurvature_eval (n : ℕ) (x u v : HopfCoords n) :
    Form.eval₂ (hirzComplexCurvature n) x u v =
      ∑ i, hirzComplexPairing (u i) (v i) := by
  let L := realifyHopfCoordsCLM n
  have h : extDeriv (hirzFlatCoeff (hirzLiouvilleComplex n)) =
      hirzFlatCoeff (Form.pullback (E := HopfCoords n) L (extDeriv (ambientSigma n))) :=
    hirzFlat_extDeriv_pullback L _ L.contDiff (sigma_differentiable n)
  change hirzFlatCoeff (hirzComplexCurvature n) x ![u,v] = _
  change extDeriv (hirzFlatCoeff (hirzLiouvilleComplex n)) x ![u,v] = _
  rw [h,hirzFlat_pullbackValue,L.fderiv]
  change (extDeriv (ambientSigma n) (L x)) (L ∘ ![u,v]) = _
  have hv : L ∘ ![u,v] = ![L u,L v] := by funext i; fin_cases i <;> rfl
  rw [hv,sigma_extDeriv_eval,inner_quarterTurn]
  apply Finset.sum_congr rfl
  intro i _
  change hirzComplexPairing (complexCoordinates n (L u) i) (complexCoordinates n (L v) i) = _
  rw [realifyHopfCoordsCLM_apply,realifyHopfCoordsCLM_apply,
    complexCoordinates_realify,complexCoordinates_realify]

section FlatFamilies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pullbacks of the actual flat curvature two-forms agree on all
smooth normalized lift families of the degree-one level. -/
theorem hirzOneCurvature_lifts
    (u v : E → HopfCoords 1) (r : E → ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hr : ContDiff ℝ ∞ r)
    (hU : ∀ x, Complex.normSq (u x 0) + Complex.normSq (u x 1) = 1)
    (hV : ∀ x, Complex.normSq (v x 0) + Complex.normSq (v x 1) = 1)
    (hR : ∀ x, (r x)^2 = 2 - Complex.normSq (u x 0)) :
    Form.pullback (E := E) (fun t ↦ hirzBlowupTriple (v t) (u t)) (hirzComplexCurvature 2) +
      Form.pullback (E := E) v (hirzComplexCurvature 1) =
      Form.pullback (E := E) u (hirzComplexCurvature 1) +
      Form.pullback (E := E) (fun t ↦ hirzRadial (r t) (v t)) (hirzComplexCurvature 1) := by
  let X : E → HopfCoords 2 := fun t ↦ hirzBlowupTriple (v t) (u t)
  let W : E → HopfCoords 1 := fun t ↦ hirzRadial (r t) (v t)
  have hX : ContDiff ℝ ∞ X := hirzOneTripleFamily_contDiff u v hu hv
  have hW : ContDiff ℝ ∞ W := hirzOneRadialFamily_contDiff r v hr hv
  have H := hirzOneLiouville_lifts u v r hu hv hr hU hV hR
  change Form.pullback (E := E) X (hirzLiouvilleComplex 2) +
    Form.pullback (E := E) v (hirzLiouvilleComplex 1) =
    Form.pullback (E := E) u (hirzLiouvilleComplex 1) +
    Form.pullback (E := E) W (hirzLiouvilleComplex 1) at H
  let A := hirzFlatCoeff (Form.pullback (E := E) X (hirzLiouvilleComplex 2))
  let B := hirzFlatCoeff (Form.pullback (E := E) v (hirzLiouvilleComplex 1))
  let C := hirzFlatCoeff (Form.pullback (E := E) u (hirzLiouvilleComplex 1))
  let D := hirzFlatCoeff (Form.pullback (E := E) W (hirzLiouvilleComplex 1))
  have hCoeff : A+B = C+D := congrArg hirzFlatCoeff H
  have T := congrArg extDeriv hCoeff
  change Form.pullback (E := E) X _ + Form.pullback (E := E) v _ =
    Form.pullback (E := E) u _ + Form.pullback (E := E) W _
  funext x
  have Hₓ := congrFun T x
  rw [extDeriv_add
    (hirzFlat_pullback_differentiableAt X _ hX (hirzLiouvilleComplex_contDiff 2) x)
    (hirzFlat_pullback_differentiableAt v _ hv (hirzLiouvilleComplex_contDiff 1) x),
    extDeriv_add
    (hirzFlat_pullback_differentiableAt u _ hu (hirzLiouvilleComplex_contDiff 1) x)
    (hirzFlat_pullback_differentiableAt W _ hW (hirzLiouvilleComplex_contDiff 1) x)] at Hₓ
  rw [hirzFlat_extDeriv_pullback X _ hX ((hirzLiouvilleComplex_contDiff 2).differentiable (by simp)),
    hirzFlat_extDeriv_pullback v _ hv ((hirzLiouvilleComplex_contDiff 1).differentiable (by simp)),
    hirzFlat_extDeriv_pullback u _ hu ((hirzLiouvilleComplex_contDiff 1).differentiable (by simp)),
    hirzFlat_extDeriv_pullback W _ hW ((hirzLiouvilleComplex_contDiff 1).differentiable (by simp))] at Hₓ
  exact Hₓ

/-- The existing level's genuine ambient symplectic pullback is
the sum of the two ordinary complex curvature pullbacks. -/
theorem hirzAmbient_pullback_pair (u v : E → HopfCoords 1)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    Form.pullback (E := E) (fun t ↦ (u t,v t)) hirzAmbientSymplectic.form =
      Form.pullback (E := E) u (hirzComplexCurvature 1) +
      Form.pullback (E := E) v (hirzComplexCurvature 1) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : (![w 0,w 1] : Fin 2 → TangentSpace 𝓘(ℝ,E) x) = w := by
    funext j; fin_cases j <;> rfl
  rw [← hw]
  let h : E → HirzAmbient := fun t ↦ (u t,v t)
  let a : E := w 0
  let b : E := w 1
  change (hirzFlatCoeff (Form.pullback (E := E) h hirzAmbientSymplectic.form) x) ![a,b] =
    (hirzFlatCoeff (Form.pullback (E := E) u (hirzComplexCurvature 1)) x) ![a,b] +
    (hirzFlatCoeff (Form.pullback (E := E) v (hirzComplexCurvature 1)) x) ![a,b]
  rw [hirzFlat_pullbackValue h,hirzFlat_pullbackValue u,hirzFlat_pullbackValue v]
  have hpair : fderiv ℝ h x = (fderiv ℝ u x).prod (fderiv ℝ v x) :=
    (hu x).fderiv_prodMk (hv x)
  rw [hpair]
  change hirzFlatCoeff hirzAmbientSymplectic.form (h x)
      (⇑((fderiv ℝ u x).prod (fderiv ℝ v x)) ∘ ![a,b]) =
    hirzFlatCoeff (hirzComplexCurvature 1) (u x) (⇑(fderiv ℝ u x) ∘ ![a,b]) +
    hirzFlatCoeff (hirzComplexCurvature 1) (v x) (⇑(fderiv ℝ v x) ∘ ![a,b])
  have hp {Y : Type} (L : E → Y) : L ∘ ![a,b] = ![L a,L b] := by
    funext j
    fin_cases j <;> rfl
  rw [hp ((fderiv ℝ u x).prod (fderiv ℝ v x)),hp (fderiv ℝ u x),hp (fderiv ℝ v x)]
  change (hirzAmbientSymplectic.form (h x)) ![(fderiv ℝ u x a,fderiv ℝ v x a),
    (fderiv ℝ u x b,fderiv ℝ v x b)] =
    Form.eval₂ (hirzComplexCurvature 1) (u x) (fderiv ℝ u x a) (fderiv ℝ u x b) +
    Form.eval₂ (hirzComplexCurvature 1) (v x) (fderiv ℝ v x a) (fderiv ℝ v x b)
  rw [hirzComplexCurvature_eval,hirzComplexCurvature_eval]
  change Form.eval₂ hirzAmbientForm (h x) _ _ = _
  rw [hirzAmbientForm_eval]
  change _ = (∑ i : Fin 2, hirzComplexPairing (fderiv ℝ u x a i) (fderiv ℝ u x b i)) +
    (∑ i : Fin 2, hirzComplexPairing (fderiv ℝ v x a i) (fderiv ℝ v x b i))
  simp only [Fin.sum_univ_two]
  rfl

end FlatFamilies

end CannasHarness.Delzant.Ch29Hirzebruch
