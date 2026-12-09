import CannasHarness.CodexAIGCUnnumbered27CP1GlobalScalar
import CannasHarness.CodexAIGCUnnumbered27CP1SmoothRotation
import CannasHarness.CodexAIGCUnnumbered24ResidualForm

/-! §27.3 p.180 b003: the differential identity for the intrinsic
fundamental vector of the actual global projective action. -/
set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27CP1Moment
open Ch15ProjectiveCharts Ch16ProjectiveFSDescent
local notation "X" => Ch15Chart 1
local notation "P" => CP 1
local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "I" => 𝓘(ℝ,X)
local notation "J" => 𝓘(ℝ,C)
local notation "R" => 𝓘(ℝ,ℝ)

private theorem pivot_memAtlas (i : Fin 2) :
    affinePartialHomeomorph i ∈ IsManifold.maximalAtlas I ∞ P :=
  IsManifold.subset_maximalAtlas ⟨i,rfl⟩

private theorem parameter_smooth (i : Fin 2) : ContMDiff I I ∞ (fromAffine i) :=
  contMDiffOn_univ.mp (contMDiffOn_symm_of_mem_maximalAtlas (pivot_memAtlas i))

/-- Unit angular generator for the literal circle Lie group. -/
def cp1CircleGenerator : C := mfderiv R J Circle.exp 0 (1 : ℝ)

private theorem exp_ambient_derivative (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ)) ((Circle.exp t : ℂ) * Complex.I) t := by
  simp only [Circle.coe_exp]
  have hi : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.mul_const Complex.I)
  have hh := ((Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hi
  simpa [ContinuousLinearMap.toSpanSingleton_apply, mul_comm, Function.comp_def] using hh

private theorem exp_zero_derivative :
    HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) Complex.I 0 := by
  simpa only [Circle.exp_zero, Circle.coe_one, one_mul] using exp_ambient_derivative 0

private theorem inv_exp_zero_derivative :
    HasDerivAt (fun t : ℝ => (↑(Circle.exp t)⁻¹ : ℂ)) (-Complex.I) 0 := by
  have he : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) Complex.I (-(0 : ℝ)) := by
    rw [neg_zero]; exact exp_zero_derivative
  have h := he.scomp 0 (hasDerivAt_neg (0 : ℝ))
  simpa only [Circle.exp_neg, Function.comp_def, neg_zero, neg_one_smul] using h

private theorem fundamental_fromAffine (i : Fin 2) (z : X)
    (m : ℝ → ℂ) (a : ℂ) (hm : HasDerivAt m a 0) (hm0 : m 0 = 1)
    (hchart : ∀ t, diagonalRotation (Circle.exp t) (fromAffine i z) =
      fromAffine i (m t • z)) :
    diagonalSmoothAction.fundamental cp1CircleGenerator (fromAffine i z) =
      mfderiv I I (fromAffine i) z (a • z) := by
  let p := fromAffine i z
  let orb : Circle → P := fun g => diagonalRotation g p
  let l : ℝ → X := fun t => m t • z
  have hl0 : l 0 = z := by
    change m 0 • z = z
    rw [hm0, one_smul]
  have hl : HasDerivAt l (a • z) 0 := hm.smul_const z
  have hO : ContMDiff J I ∞ orb :=
    diagonalRotation_contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hE : MDifferentiableAt R J Circle.exp 0 :=
    (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)
  have hOrb : MDifferentiableAt J I orb (Circle.exp 0) :=
    hO.mdifferentiableAt (by simp)
  have hcomp1 : (mfderiv R I (orb ∘ Circle.exp) 0 : ℝ →L[ℝ] X) =
      (mfderiv J I orb (1 : Circle)).comp (mfderiv R J Circle.exp 0) := by
    rw [mfderiv_comp 0 hOrb hE, Circle.exp_zero]
  have hcomp2 : (mfderiv R I (fromAffine i ∘ l) 0 : ℝ →L[ℝ] X) =
      (mfderiv I I (fromAffine i) z).comp (fderiv ℝ l 0) := by
    rw [mfderiv_comp 0 ((parameter_smooth i).mdifferentiableAt (by simp))
      (mdifferentiableAt_iff_differentiableAt.mpr hl.differentiableAt), mfderiv_eq_fderiv, hl0]
    rfl
  have he : orb ∘ Circle.exp = fromAffine i ∘ l := funext hchart
  let d (f : ℝ → P) : ℝ →L[ℝ] X := mfderiv R I f 0
  have hcomp : (mfderiv J I orb (1 : Circle)).comp (mfderiv R J Circle.exp 0) =
      (mfderiv I I (fromAffine i) z).comp (fderiv ℝ l 0) :=
    hcomp1.symm.trans ((congrArg d he).trans hcomp2)
  have hh := congrArg (fun L : ℝ →L[ℝ] X => L 1) hcomp
  have hl' : fderiv ℝ l 0 (1 : ℝ) = a • z := by
    rw [hl.hasFDerivAt.fderiv]
    simp
  change (mfderiv J I orb (1 : Circle) cp1CircleGenerator : X) =
    mfderiv I I (fromAffine i) z (fderiv ℝ l 0 1) at hh
  erw [hl'] at hh
  exact hh

/-- In the first chart the native fundamental field is the pushforward of iz. -/
theorem fundamental_fromAffine_zero (z : X) :
    diagonalSmoothAction.fundamental cp1CircleGenerator (fromAffine (0 : Fin 2) z) =
      mfderiv I I (fromAffine (0 : Fin 2)) z (affineAngularGenerator z) :=
  fundamental_fromAffine 0 z (fun t => (Circle.exp t : ℂ)) Complex.I exp_zero_derivative
    (by rw [Circle.exp_zero,Circle.coe_one]) (fun t => diagonalRotation_fromAffine_zero (Circle.exp t) z)

/-- In the opposite chart the native fundamental field pushes forward −iz. -/
theorem fundamental_fromAffine_one (z : X) :
    diagonalSmoothAction.fundamental cp1CircleGenerator (fromAffine (1 : Fin 2) z) =
      mfderiv I I (fromAffine (1 : Fin 2)) z (oppositeAffineAngularGenerator z) :=
  fundamental_fromAffine 1 z (fun t => (↑(Circle.exp t)⁻¹ : ℂ)) (-Complex.I)
    inv_exp_zero_derivative (by simp) (fun t => diagonalRotation_fromAffine_one (Circle.exp t) z)

private theorem parameter_tangent_surjective (i : Fin 2) (z : X) :
    Function.Surjective (mfderiv I I (fromAffine i) z) := by
  let p := fromAffine i z
  have hp : p ∈ affineDomain i := fromAffine_mem i z
  have hChart : ContMDiffAt I I ∞ (affineCoordinates i) p :=
    contMDiffAt_of_mem_maximalAtlas (pivot_memAtlas i) hp
  have hsec : (fromAffine i ∘ affineCoordinates i) =ᶠ[nhds p] id := by
    have hU : IsOpen (affineDomain i) := (affinePartialHomeomorph i).open_source
    filter_upwards [hU.mem_nhds hp] with y hy
    exact fromAffine_affineCoordinates i y hy
  have h := ch24_surjective_mfderiv_of_localSection
    ((parameter_smooth i).mdifferentiableAt (by simp))
    (hChart.mdifferentiableAt (by simp)) hsec
  change Function.Surjective (mfderiv I I (fromAffine i) (affineCoordinates i (fromAffine i z))) at h
  rw [affineCoordinates_fromAffine] at h
  exact h

private theorem intrinsic_fromAffine (i : Fin 2) (z A : X)
    (hA : diagonalSmoothAction.fundamental cp1CircleGenerator (fromAffine i z) =
      mfderiv I I (fromAffine i) z A)
    (hlocal : ∀ u : X, fderiv ℝ (fun y => scalarMomentComponent (fromAffine i y)) z u =
      Form.eval₂ (Form.pullback (E := X) (F := X) (fromAffine i) projectiveFSForm) z A u)
    (v : TangentSpace I (fromAffine i z)) :
    mfderiv I R scalarMomentComponent (fromAffine i z) v =
      Form.eval₂ projectiveFSForm (fromAffine i z)
        (diagonalSmoothAction.fundamental cp1CircleGenerator (fromAffine i z)) v := by
  obtain ⟨u,rfl⟩ := parameter_tangent_surjective i z v
  let du : X →L[ℝ] X := mfderiv I I (fromAffine i) z
  let dm : X →L[ℝ] ℝ := mfderiv I R scalarMomentComponent (fromAffine i z)
  have hchain : (fderiv ℝ (fun y => scalarMomentComponent (fromAffine i y)) z : X →L[ℝ] ℝ) =
      dm.comp du := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp z (scalarMomentComponent_contMDiff.mdifferentiableAt (by simp))
      ((parameter_smooth i).mdifferentiableAt (by simp))
  have h := hlocal (show X from u)
  let w : X [⋀^Fin 2]→L[ℝ] ℝ := projectiveFSForm (fromAffine i z)
  let F : X := diagonalSmoothAction.fundamental cp1CircleGenerator (fromAffine i z)
  change dm (du u) = w ![F,du u]
  have hF : F = du A := hA
  rw [hF]
  have hv : (fun j : Fin 2 => du (![A, (show X from u)] j)) = ![du A,du u] := by
    funext j
    fin_cases j <;> rfl
  change fderiv ℝ (fun y => scalarMomentComponent (fromAffine i y)) z u =
      w (fun j => du (![A, (show X from u)] j)) at h
  erw [hchain, hv] at h
  exact h

/-- Intrinsic moment differential for the actual global smooth action,
including both fixed points and the two-chart overlap. -/
theorem scalarMomentComponent_intrinsic_differential (p : P) (v : TangentSpace I p) :
    mfderiv I R scalarMomentComponent p v =
      Form.eval₂ projectiveFSForm p (diagonalSmoothAction.fundamental cp1CircleGenerator p) v := by
  obtain ⟨i,hi⟩ := exists_mem_affineDomain p
  let z := affineCoordinates i p
  have h := fromAffine_affineCoordinates i p hi
  change fromAffine i z = p at h
  revert v
  rw [← h]
  fin_cases i
  · exact intrinsic_fromAffine 0 z (affineAngularGenerator z) (fundamental_fromAffine_zero z)
      (affineMoment_differential z)
  · exact intrinsic_fromAffine 1 z (oppositeAffineAngularGenerator z) (fundamental_fromAffine_one z)
      (oppositeAffineMoment_differential z)

end CannasHarness.Smooth.Ch27CP1Moment

#print axioms CannasHarness.Smooth.Ch27CP1Moment.fundamental_fromAffine_zero
#print axioms CannasHarness.Smooth.Ch27CP1Moment.fundamental_fromAffine_one

#print axioms CannasHarness.Smooth.Ch27CP1Moment.scalarMomentComponent_intrinsic_differential
