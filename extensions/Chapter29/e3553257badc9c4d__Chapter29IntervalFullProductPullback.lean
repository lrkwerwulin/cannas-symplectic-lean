import CannasHarness.Chapter29IntervalGlobalSymplectic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Full actual local product pullback on the interval zero level

The phase direction is not discarded. Actual native derivatives of
circle-phase times the genuine normalized slices are computed. The
ambient standard form annihilates the vertical direction and its full
product pullback is the quotient local form. No full native smooth
structure on the original level is assumed here.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalFullProductPullback
open CannasHarness.Chapter28OneDimensionalFacets
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalSmoothSlices
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalSymplecticTransition
open CannasHarness.Chapter29IntervalGlobalSymplectic

/-- Half the actual differential of squared Euclidean radius in C². -/
def tangentPair (z h : C2) : ℝ := radialDot (z 0) (h 0) + radialDot (z 1) (h 1)

def verticalVector (z : C2) : C2 := Complex.I • z

theorem ambientForm_unitary (u : Circle) (v w : C2) :
    ambientForm ((u : ℂ) • v) ((u : ℂ) • w) = ambientForm v w := by
  change planeArea ((u : ℂ)*v 0) ((u : ℂ)*w 0) +
    planeArea ((u : ℂ)*v 1) ((u : ℂ)*w 1) = _
  rw [planeArea_mul,planeArea_mul,Circle.norm_coe]
  simp [ambientForm]

/-- The actual infinitesimal diagonal circle direction annihilates every
actual radius-level tangent direction. -/
theorem ambientForm_vertical (z h : C2) :
    ambientForm (verticalVector z) h = -tangentPair z h := by
  simp [ambientForm,planeArea,verticalVector,tangentPair,radialDot,
    Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im]
  ring

theorem ambientForm_vertical_annihilates {z h : C2} (hh : tangentPair z h = 0) :
    ambientForm (verticalVector z) h = 0 := by rw [ambientForm_vertical,hh,neg_zero]

/-- Full bilinear identity including arbitrary two phase velocities. -/
theorem ambientForm_add_vertical (z h k : C2) (s t : ℝ)
    (hh : tangentPair z h = 0) (hk : tangentPair z k = 0) :
    ambientForm (h + (Complex.I*(s : ℂ)) • z) (k + (Complex.I*(t : ℂ)) • z) =
      ambientForm h k := by
  simp only [ambientForm,planeArea,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  dsimp [tangentPair,radialDot] at hh hk
  linear_combination t*hh - s*hk

/-- The actual native derivatives of both genuine slices are tangent to
the exact squared-radius level, not a supplied horizontality hypothesis. -/
theorem normalizedSlice_tangent {a b : ℝ} (hab : a < b) (i : Fin 2) (z h : ℂ) :
    tangentPair (normalizedSlice hab i z).val
      (fderiv ℝ (fun w : ℂ ↦ (normalizedSlice hab i w).val) z h) = 0 := by
  fin_cases i
  · change tangentPair (firstSlice a b z) (fderiv ℝ (firstSlice a b) z h) = 0
    rw [firstSlice_fderiv hab z h,scale_fderiv_apply hab z h]
    simp only [tangentPair,firstSlice,firstDirection,radialDot,
      Matrix.cons_val_zero,Matrix.cons_val_one,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    field_simp [(denominator_pos z).ne']
    dsimp [denominator]
    ring
  · change tangentPair (secondSlice a b z) (fderiv ℝ (secondSlice a b) z h) = 0
    rw [secondSlice_fderiv hab z h,scale_fderiv_apply hab z h]
    simp only [tangentPair,secondSlice,secondDirection,radialDot,
      Matrix.cons_val_zero,Matrix.cons_val_one,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    field_simp [(denominator_pos z).ne']
    dsimp [denominator]
    ring

abbrev AngleModel := ℂ × ℝ

def anglePhase (x : AngleModel) : ℂ := (Circle.exp x.2 : ℂ)

def anglePhaseDerivative (x : AngleModel) : AngleModel →L[ℝ] ℂ :=
  (anglePhase x * Complex.I) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ))

theorem contDiff_anglePhase : ContDiff ℝ ∞ anglePhase := by
  have hc : ContDiff ℝ ∞ (fun x : AngleModel ↦ (x.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hm : ContDiff ℝ ∞ (fun x : AngleModel ↦ (x.2 : ℂ)*Complex.I) :=
    hc.mul contDiff_const
  convert! hm.cexp using 1

theorem hasFDerivAt_anglePhase (x : AngleModel) :
    HasFDerivAt anglePhase (anglePhaseDerivative x) x := by
  have hs : HasFDerivAt (fun y : AngleModel ↦ y.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) x :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt
  have hc : HasFDerivAt (fun y : AngleModel ↦ (y.2 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hs
  convert! (hc.mul_const Complex.I).cexp using 1
  apply ContinuousLinearMap.ext
  intro h
  change (anglePhase x * Complex.I)*(h.2 : ℂ) =
    Complex.exp ((x.2 : ℂ)*Complex.I)*(Complex.I*(h.2 : ℂ))
  simp [anglePhase,Circle.coe_exp,mul_assoc]

/-- Actual phase-angle parametrization, whose image is on the original
moment level. The real angle is in radians and is allowed to vary. -/
def angleParam {a b : ℝ} (hab : a < b) (i : Fin 2) (x : AngleModel) : C2 :=
  anglePhase x • (normalizedSlice hab i x.1).val

theorem angleParam_mem {a b : ℝ} (hab : a < b) (i : Fin 2) (x : AngleModel) :
    angleParam hab i x ∈ intervalZeroLevel a b :=
  circle_smul_mem (normalizedSlice hab i x.1).property (Circle.exp x.2)

def angleLevelPoint {a b : ℝ} (hab : a < b) (i : Fin 2) (x : AngleModel) : Level a b :=
  ⟨angleParam hab i x,angleParam_mem hab i x⟩

theorem contDiff_angleParam {a b : ℝ} (hab : a < b) (i : Fin 2) :
    ContDiff ℝ ∞ (angleParam hab i) := by
  letI : IsBoundedSMul ℂ C2 := by
    convert! (NormedSpace.toIsBoundedSMul (𝕜 := ℂ) (E := C2)) using 1
  exact contDiff_anglePhase.smul ((contDiff_normalizedSlice hab i).comp contDiff_fst)

/-- Full actual native derivative, retaining both the base velocity and
the arbitrary phase velocity. -/
theorem angleParam_fderiv {a b : ℝ} (hab : a < b) (i : Fin 2) (x h : AngleModel) :
    fderiv ℝ (angleParam hab i) x h =
      anglePhase x •
        (fderiv ℝ (fun w : ℂ ↦ (normalizedSlice hab i w).val) x.1 h.1 +
          (Complex.I*(h.2 : ℂ)) • (normalizedSlice hab i x.1).val) := by
  letI : IsBoundedSMul ℂ C2 := by
    convert! (NormedSpace.toIsBoundedSMul (𝕜 := ℂ) (E := C2)) using 1
  let S : ℂ → C2 := fun w ↦ (normalizedSlice hab i w).val
  let DS : AngleModel →L[ℝ] C2 :=
    (fderiv ℝ S x.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have hs0 : HasFDerivAt S (fderiv ℝ S x.1) x.1 :=
    (((contDiff_normalizedSlice hab i).differentiable (by norm_num)) x.1).hasFDerivAt
  have hs : HasFDerivAt (fun y : AngleModel ↦ S y.1) DS x :=
    hs0.comp x (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt
  have H : HasFDerivAt (angleParam hab i)
      (anglePhase x • DS + (anglePhaseDerivative x).smulRight (S x.1)) x := by
    convert! (hasFDerivAt_anglePhase x).smul hs using 1
  rw [H.fderiv]
  funext j
  simp [DS,S,anglePhaseDerivative,Pi.smul_apply,smul_eq_mul]
  ring

/-- Every point of the actual inherited nonzero-coordinate level patch
is reached by this genuine phase-angle parametrization. No global
injectivity in the periodic angle coordinate is asserted. -/
theorem angleParam_covers_patch {a b : ℝ} (hab : a < b) (i : Fin 2)
    (p : LevelPatch a b i) : ∃ x : AngleModel, angleParam hab i x = p.val.val := by
  let wu := localReadout i p
  obtain ⟨t,ht⟩ := Circle.exp_surjective wu.2
  refine ⟨(wu.1,t),?_⟩
  change (Circle.exp t : ℂ) • (normalizedSlice hab i wu.1).val = p.val.val
  rw [ht]
  exact congrArg (fun q : LevelPatch a b i ↦ q.val.val) (localParam_localReadout hab i p)

theorem angleLevelPoint_quotient {a b : ℝ} (hab : a < b) (i : Fin 2) (x : AngleModel) :
    Quotient.mk (circleSetoid a b) (angleLevelPoint hab i x) =
      Quotient.mk (circleSetoid a b) (normalizedSlice hab i x.1) :=
  localParam_quotient hab i (x.1,Circle.exp x.2)

def angleQuotient {a b : ℝ} (hab : a < b) (i : Fin 2) (x : AngleModel) : OrbitQuotient a b :=
  Quotient.mk (circleSetoid a b) (angleLevelPoint hab i x)

theorem angleQuotient_eq {a b : ℝ} (hab : a < b) (i : Fin 2) :
    angleQuotient hab i = fun x : AngleModel ↦ (orbitChart hab i).symm x.1 := by
  funext x
  rw [angleQuotient,angleLevelPoint_quotient,orbitChart_inverse]

/-- Full product pullback: both phase velocities are arbitrary and all
vertical and mixed terms are proved to vanish, rather than omitted. -/
theorem angleParam_pullback {a b : ℝ} (hab : a < b) (i : Fin 2) (x h k : AngleModel) :
    ambientForm (fderiv ℝ (angleParam hab i) x h) (fderiv ℝ (angleParam hab i) x k) =
      localForm a b x.1 h.1 k.1 := by
  calc
    ambientForm (fderiv ℝ (angleParam hab i) x h) (fderiv ℝ (angleParam hab i) x k) =
      ambientForm
        (fderiv ℝ (fun w : ℂ ↦ (normalizedSlice hab i w).val) x.1 h.1 +
          (Complex.I*(h.2 : ℂ)) • (normalizedSlice hab i x.1).val)
        (fderiv ℝ (fun w : ℂ ↦ (normalizedSlice hab i w).val) x.1 k.1 +
          (Complex.I*(k.2 : ℂ)) • (normalizedSlice hab i x.1).val) := by
            rw [angleParam_fderiv hab i x h,angleParam_fderiv hab i x k]
            exact ambientForm_unitary (Circle.exp x.2) _ _
    _ = ambientForm
        (fderiv ℝ (fun w : ℂ ↦ (normalizedSlice hab i w).val) x.1 h.1)
        (fderiv ℝ (fun w : ℂ ↦ (normalizedSlice hab i w).val) x.1 k.1) :=
      ambientForm_add_vertical _ _ _ h.2 k.2
        (normalizedSlice_tangent hab i x.1 h.1) (normalizedSlice_tangent hab i x.1 k.1)
    _ = localForm a b x.1 h.1 k.1 := normalizedSlice_pullback hab i x.1 h.1 k.1

open CannasHarness.Smooth

/-- Native alternating tensor for the actual standard form on C². -/
def ambientAlternating : C2 [⋀^Fin 2]→L[ℝ] ℝ :=
  planeAlternating.compContinuousLinearMap (ContinuousLinearMap.proj (R := ℝ) 0) +
    planeAlternating.compContinuousLinearMap (ContinuousLinearMap.proj (R := ℝ) 1)

@[simp] theorem ambientAlternating_apply (v : Fin 2 → C2) :
    ambientAlternating v = ambientForm (v 0) (v 1) := rfl

def ambientDifferentialForm : Form C2 C2 2 := fun _ ↦ ambientAlternating

theorem ambientPullback_value {a b : ℝ} (hab : a < b) (i : Fin 2) (x h k : AngleModel) :
    (Form.pullback (E := AngleModel) (M := AngleModel) (angleParam hab i)
      ambientDifferentialForm x) ![h,k] =
      ambientForm (fderiv ℝ (angleParam hab i) x h) (fderiv ℝ (angleParam hab i) x k) := by
  unfold Form.pullback ambientDifferentialForm
  rw [mfderiv_eq_fderiv]
  rfl

theorem angleQuotient_contMDiff {a b : ℝ} (hab : a < b) (i : Fin 2) :
    letI := actualOrbitChartedSpace hab
    letI := actualOrbit_isManifold hab
    ContMDiff 𝓘(ℝ,AngleModel) 𝓘(ℝ,ℂ) ∞ (angleQuotient hab i) := by
  letI := actualOrbitChartedSpace hab
  letI := actualOrbit_isManifold hab
  rw [angleQuotient_eq]
  have he : orbitChart hab i ∈ IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) :=
    IsManifold.subset_maximalAtlas ⟨i,rfl⟩
  have hi : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (orbitChart hab i).symm := by
    intro z
    exact contMDiffAt_symm_of_mem_maximalAtlas he (by simp)
  exact hi.comp (contDiff_fst.contMDiff)

/-- Value of the actual GLOBAL quotient form on the full product map,
including arbitrary phase velocities in both arguments. -/
theorem quotientProductPullback_value {a b : ℝ} (hab : a < b) (i : Fin 2)
    (x h k : AngleModel) :
    letI := actualOrbitChartedSpace hab
    letI := actualOrbit_isManifold hab
    (Form.pullback (E := AngleModel) (M := AngleModel) (angleQuotient hab i)
      (actualQuotientSymplecticForm hab).form x) ![h,k] =
      ambientForm (fderiv ℝ (angleParam hab i) x h) (fderiv ℝ (angleParam hab i) x k) := by
  letI := actualOrbitChartedSpace hab
  letI := actualOrbit_isManifold hab
  have he : orbitChart hab i ∈ IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) :=
    IsManifold.subset_maximalAtlas ⟨i,rfl⟩
  have hi : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (orbitChart hab i).symm := by
    intro z
    exact contMDiffAt_symm_of_mem_maximalAtlas he (by simp)
  have hf : ContMDiff 𝓘(ℝ,AngleModel) 𝓘(ℝ,ℂ) ∞ (Prod.fst : AngleModel → ℂ) :=
    contDiff_fst.contMDiff
  have hd : mfderiv 𝓘(ℝ,AngleModel) 𝓘(ℝ,ℂ)
      ((orbitChart hab i).symm ∘ (Prod.fst : AngleModel → ℂ)) x =
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm x.1).comp
        (ContinuousLinearMap.fst ℝ ℂ ℝ) := by
    rw [mfderiv_comp x (hi.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,fderiv_fst]
  rw [angleQuotient_eq]
  unfold Form.pullback
  trans (Form.pullback (E := ℂ) (M := ℂ) (orbitChart hab i).symm
    (actualQuotientSymplecticForm hab).form x.1) ![h.1,k.1]
  · have hh := congrArg (fun L : AngleModel →L[ℝ] ℂ ↦
      (((actualQuotientSymplecticForm hab).form ((orbitChart hab i).symm x.1)).compContinuousLinearMap L)
        ![h,k]) hd
    convert! hh using 1
  · rw [actualQuotientSymplecticForm_pullback_chart hab i x.1]
    convert! (angleParam_pullback hab i x h k).symm using 1

/-- Full equality of native differential forms on the actual phase-angle
product parametrization, not merely an identity on constant-phase slices.
The parametrization covers every point of each actual level patch. -/
theorem fullProductReduction_identity {a b : ℝ} (hab : a < b) (i : Fin 2) :
    letI := actualOrbitChartedSpace hab
    letI := actualOrbit_isManifold hab
    Form.pullback (E := AngleModel) (M := AngleModel) (angleQuotient hab i)
      (actualQuotientSymplecticForm hab).form =
    Form.pullback (E := AngleModel) (M := AngleModel) (angleParam hab i)
      ambientDifferentialForm := by
  letI := actualOrbitChartedSpace hab
  letI := actualOrbit_isManifold hab
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  convert! (quotientProductPullback_value hab i x (v 0) (v 1)).trans
    (ambientPullback_value hab i x (v 0) (v 1)).symm using 1

end CannasHarness.Chapter29IntervalFullProductPullback
