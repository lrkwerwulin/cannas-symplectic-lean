import CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
import CannasHarness.Chapter25ActualHopfNativeCapCurvature

/-! On each true cap clock-window of the original round Hopf bundle,
the chartwise exterior of the actual normalized α equals the pullback
of the original base cap curvature. Hence it kills literal vertical
vectors and is invariant under original phase rotation. No global
smoothness, area normalization, or integration assertion is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4600000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeTotalCurvature
open Set Function Complex ComplexConjugate
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeCapCurvature
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
  (bookRoundSphereDenominator bookRoundSphereDenominator_pos)

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  hopfS3_real_isManifold bookRoundSphere_real_isManifold actualHopfRadianGroupChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR
local notation "D" => bookRoundSphereDenominator

/-- The base coordinate of the original projection in the given cap. -/
def actualHopfCapBaseCoordinate (i : Fin 2) (z : HopfS3) : ℂ :=
  actualCapStereo i (actualHopfRound z)

private theorem readBase_contMDiffAt (i : Fin 2) (b : HopfS2) (hb : b ∈ cap i) :
    ContMDiffAt IB IB ∞ (actualCapStereo i) b :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (actualCapStereo_atlas i))
    ((actualCapStereo_source i).symm ▸ hb)

private theorem capBaseCoordinate_contMDiffAt (i : Fin 2) (z : HopfS3)
    (hz : actualHopfRound z ∈ cap i) :
    ContMDiffAt IT IB ∞ (actualHopfCapBaseCoordinate i) z :=
  (readBase_contMDiffAt i _ hz).comp z actualHopfRound_contMDiff.contMDiffAt

/-- The actual pullback of the explicit base stereo curvature. The
meaningful local domain is the literal open total cap `π⁻¹(cap i)`. -/
def actualHopfTotalCapForm (i : Fin 2) (z : HopfS3) (u v : TangentSpace IT z) : ℝ :=
  actualHopfStereoCurvature (actualHopfCapBaseCoordinate i z)
    (mfderiv IT IB (actualHopfCapBaseCoordinate i) z u)
    (mfderiv IT IB (actualHopfCapBaseCoordinate i) z v)

theorem actualHopfTotalCapForm_pullback (i : Fin 2) (z : HopfS3)
    (hz : actualHopfRound z ∈ cap i) (u v : TangentSpace IT z) :
    actualHopfTotalCapForm i z u v =
      actualHopfStereoCurvature (actualCapStereo i (actualHopfRound z))
        (mfderiv IB IB (actualCapStereo i) (actualHopfRound z)
          (mfderiv IT IB actualHopfRound z u))
        (mfderiv IB IB (actualCapStereo i) (actualHopfRound z)
          (mfderiv IT IB actualHopfRound z v)) := by
  have hA := (readBase_contMDiffAt i _ hz).mdifferentiableAt (by simp)
  have hB := actualHopfRound_contMDiff.mdifferentiableAt (x := z) (by simp)
  have hU := mfderiv_comp_apply z hA hB u
  have hV := mfderiv_comp_apply z hA hB v
  change mfderiv IT IB (actualHopfCapBaseCoordinate i) z u = _ at hU
  change mfderiv IT IB (actualHopfCapBaseCoordinate i) z v = _ at hV
  rw [actualHopfTotalCapForm,hU,hV]
  rfl

theorem actualHopfTotalCapForm_on_vertical (i : Fin 2) (z : HopfS3)
    (hz : actualHopfRound z ∈ cap i) (u v : TangentSpace IT z)
    (hu : u ∈ (mfderiv IT IB actualHopfRound z).ker) :
    actualHopfTotalCapForm i z u v = 0 ∧ actualHopfTotalCapForm i z v u = 0 := by
  let L : ℂ →L[ℝ] ℂ := mfderiv IB IB (actualCapStereo i) (actualHopfRound z)
  let U : ℂ := L (mfderiv IT IB actualHopfRound z u)
  let V : ℂ := L (mfderiv IT IB actualHopfRound z v)
  let F := actualHopfStereoCurvature (actualCapStereo i (actualHopfRound z))
  have h₀ : (show ℂ from mfderiv IT IB actualHopfRound z u) = 0 := hu
  have hU : U = 0 := by
    change L (show ℂ from mfderiv IT IB actualHopfRound z u) = 0
    rw [h₀,map_zero]
  constructor
  · rw [actualHopfTotalCapForm_pullback i z hz u v]
    change F U V = 0
    rw [hU,map_zero]
    rfl
  · rw [actualHopfTotalCapForm_pullback i z hz v u]
    change F V U = 0
    rw [hU,map_zero]

/-- Phase rotation fixes the actual base point and preserves the
differential of its actual projection, so the true pullback is invariant. -/
theorem actualHopfTotalCapForm_phase_invariant (i : Fin 2) (g : RadianGroup)
    (z : HopfS3) (hz : actualHopfRound z ∈ cap i) (u v : TangentSpace IT z) :
    actualHopfTotalCapForm i (rotate g z) (mfderiv IT IT (rotate g) z u)
      (mfderiv IT IT (rotate g) z v) = actualHopfTotalCapForm i z u v := by
  have hi : actualHopfRound (rotate g z) ∈ cap i :=
    (actualHopfRound_rotation g z).symm ▸ hz
  have hR := (actualHopfConnection_rotate_contMDiff g).mdifferentiableAt (x := z) (by simp)
  have hP := actualHopfRound_contMDiff.mdifferentiableAt (x := rotate g z) (by simp)
  have he : actualHopfRound ∘ rotate g = actualHopfRound :=
    funext (actualHopfRound_rotation g)
  have hU := mfderiv_comp_apply z hP hR u
  have hV := mfderiv_comp_apply z hP hR v
  rw [he] at hU hV
  rw [actualHopfTotalCapForm_pullback i (rotate g z) hi,
    actualHopfTotalCapForm_pullback i z hz,← hU,← hV,actualHopfRound_rotation]

private theorem actualHopfCapParam_baseCoordinate (i : Fin 2) (p : ℂ × ℝ) :
    actualHopfCapBaseCoordinate i (actualHopfCapParam i p) = p.1 := by
  rw [actualHopfCapBaseCoordinate,actualHopfCapParam_projects,actualCapStereo_inverse_right]

private theorem actualHopfCapParam_baseDerivative (i : Fin 2) (p s : ℂ × ℝ) :
    mfderiv IT IB (actualHopfCapBaseCoordinate i) (actualHopfCapParam i p)
      (mfderiv IBR IT (actualHopfCapParam i) p s) = s.1 := by
  have hm : actualHopfRound (actualHopfCapParam i p) ∈ cap i := by
    rw [actualHopfCapParam_projects]
    exact (actualCapStereoInverse i p.1).property
  have ha := (capBaseCoordinate_contMDiffAt i _ hm).mdifferentiableAt (by simp)
  have hp := (actualHopfCapParam_contMDiff i).mdifferentiableAt (x := p) (by simp)
  have h := mfderiv_comp_apply p ha hp s
  have he : actualHopfCapBaseCoordinate i ∘ actualHopfCapParam i = (Prod.fst : ℂ × ℝ → ℂ) :=
    funext (actualHopfCapParam_baseCoordinate i)
  rw [he,mfderiv_fst] at h
  exact h.symm

private theorem stereoPotential_eval_diff (w v : ℂ) :
    DifferentiableAt ℝ (fun y : ℂ => actualHopfStereoPotential y v) w := by
  have hD : DifferentiableAt ℝ D w := by
    change DifferentiableAt ℝ (fun y : ℂ => 1 + (y.re*y.re + y.im*y.im)) w
    exact (differentiableAt_const _).add
      ((Complex.reCLM.differentiableAt.mul Complex.reCLM.differentiableAt).add
        (Complex.imCLM.differentiableAt.mul Complex.imCLM.differentiableAt))
  have hn : DifferentiableAt ℝ (fun y : ℂ => -(conj y * v).im) w :=
    (Complex.imCLM.differentiableAt.comp w
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt).mul_const v)).neg
  have he : (fun y : ℂ => actualHopfStereoPotential y v) = fun y : ℂ => -(conj y*v).im / D y :=
    funext (fun y => actualHopfStereoPotential_apply y v)
  rw [he]
  have hI : DifferentiableAt ℝ (fun y : ℂ => (D y)⁻¹) w :=
    hD.inv (bookRoundSphereDenominator_pos w).ne'
  simp only [div_eq_mul_inv]
  change DifferentiableAt ℝ
    ((fun y : ℂ => -(conj y * v).im) * (fun y : ℂ => (D y)⁻¹)) w
  exact hn.mul hI

private theorem fderiv_fst_add_const {f : ℂ → ℝ} (p s : ℂ × ℝ) (a : ℝ)
    (hf : DifferentiableAt ℝ f p.1) :
    fderiv ℝ (fun q : ℂ × ℝ => f q.1 + a) p s = fderiv ℝ f p.1 s.1 := by
  exact congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L s)
    ((hf.hasFDerivAt.comp p hasFDerivAt_fst).add_const a).fderiv

/-- Coefficients of the same α pulled back through the actual inverse
of the specified true radian window chart. -/
def actualHopfClockConnectionCoeff (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) : ℝ :=
  let f : ℂ × ℝ → HopfS3 := fun q => ((actualHopfCapClockChart i a).symm q).val
  actualHopfConnection (f p) (mfderiv IBR IT f p s)

private theorem clockConnectionCoeff_formula (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) :
    actualHopfClockConnectionCoeff i a p s = actualHopfStereoPotential p.1 s.1 + s.2 := by
  have he : (fun q : ℂ × ℝ => ((actualHopfCapClockChart i a).symm q).val) =
      actualHopfCapParam i := by
    funext q
    rw [actualHopfCapClockChart_inverse]
    rfl
  unfold actualHopfClockConnectionCoeff
  rw [he]
  rcases p with ⟨w,t⟩
  rcases s with ⟨u,v⟩
  rw [actualHopfConnection_capParam,actualHopfStereoPotential_apply]
  rfl

/-- The actual total-space exterior in every real cap clock chart:
differentiate the true α coefficients against the constant chart
vectors, then compare with the pullback of the accepted cap curvature.
The chart is a genuine C∞ invertible local window on its target. -/
theorem actualHopfClockExterior_eq_pullback (i : Fin 2) (a : ℝ)
    (p u v : ℂ × ℝ) :
    fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q v) p u -
      fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q u) p v =
    actualHopfTotalCapForm i ((actualHopfCapClockChart i a).symm p).val
      (mfderiv IBR IT (fun q => ((actualHopfCapClockChart i a).symm q).val) p u)
      (mfderiv IBR IT (fun q => ((actualHopfCapClockChart i a).symm q).val) p v) := by
  have hU : (fun q => actualHopfClockConnectionCoeff i a q u) =
      fun q : ℂ × ℝ => actualHopfStereoPotential q.1 u.1 + u.2 :=
    funext (fun q => clockConnectionCoeff_formula i a q u)
  have hV : (fun q => actualHopfClockConnectionCoeff i a q v) =
      fun q : ℂ × ℝ => actualHopfStereoPotential q.1 v.1 + v.2 :=
    funext (fun q => clockConnectionCoeff_formula i a q v)
  have hP : (fun q : ℂ × ℝ => ((actualHopfCapClockChart i a).symm q).val) =
      actualHopfCapParam i := by
    funext q
    rw [actualHopfCapClockChart_inverse]
    rfl
  let F : (ℂ × ℝ → HopfS3) → ℝ := fun h =>
    actualHopfTotalCapForm i (h p) (mfderiv IBR IT h p u) (mfderiv IBR IT h p v)
  change _ = F (fun q : ℂ × ℝ => ((actualHopfCapClockChart i a).symm q).val)
  rw [hU,hV]
  have hForm : actualHopfTotalCapForm i (actualHopfCapParam i p)
      (mfderiv IBR IT (actualHopfCapParam i) p u)
      (mfderiv IBR IT (actualHopfCapParam i) p v) =
        actualHopfStereoCurvature p.1 u.1 v.1 := by
    let U : ℂ := mfderiv IT IB (actualHopfCapBaseCoordinate i) (actualHopfCapParam i p)
      (mfderiv IBR IT (actualHopfCapParam i) p u)
    let V : ℂ := mfderiv IT IB (actualHopfCapBaseCoordinate i) (actualHopfCapParam i p)
      (mfderiv IBR IT (actualHopfCapParam i) p v)
    have hu : U = u.1 := actualHopfCapParam_baseDerivative i p u
    have hv : V = v.1 := actualHopfCapParam_baseDerivative i p v
    change actualHopfStereoCurvature (actualHopfCapBaseCoordinate i (actualHopfCapParam i p)) U V = _
    rw [hu,hv,actualHopfCapParam_baseCoordinate]
  have hL :
      fderiv ℝ (fun q : ℂ × ℝ => actualHopfStereoPotential q.1 v.1 + v.2) p u -
        fderiv ℝ (fun q : ℂ × ℝ => actualHopfStereoPotential q.1 u.1 + u.2) p v =
      actualHopfStereoCurvature p.1 u.1 v.1 := by
    rw [fderiv_fst_add_const p u v.2 (stereoPotential_eval_diff p.1 v.1),
      fderiv_fst_add_const p v u.2 (stereoPotential_eval_diff p.1 u.1)]
    exact (actualHopfStereoCurvature_is_exterior p.1 u.1 v.1).symm
  exact hL.trans ((congrArg F hP).trans hForm).symm

#print axioms actualHopfTotalCapForm_pullback
#print axioms actualHopfTotalCapForm_on_vertical
#print axioms actualHopfTotalCapForm_phase_invariant
#print axioms actualHopfClockExterior_eq_pullback
end CannasHarness.Chapter25ActualHopfNativeTotalCurvature
