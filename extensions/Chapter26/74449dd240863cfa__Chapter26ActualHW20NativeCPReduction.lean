import CannasHarness.Chapter26ActualHW20NativeCPReductionAtlas
import CannasHarness.Chapter26ActualHW20NativeCPSpherePullback
import CannasHarness.Chapter27NativeSmoothClosedPullback
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Actual regular circle reduction with the original FS form

The reduced form is a genuine smooth closed nondegenerate form on
the literal orbit quotient. Its pullback by the actual quotient
projection is the flat form restricted to the actual sphere tangent.
Submersivity and surjectivity show uniqueness of that reduction form.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 7600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Metric Module ContinuousAlternatingMap
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch26HW20Hopf Ch27NativePullback
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

local instance hw20ReductionSphereRealInner (m : ℕ) : InnerProductSpace ℝ (RoundC m) :=
  InnerProductSpace.rclikeToReal ℂ (RoundC m)

local instance hw20ReductionSphereDimension (m : ℕ) :
    Fact (finrank ℝ (RoundC m) = (2*m+1)+1) := ⟨by
  rw [finrank_real_of_complex,finrank_euclideanSpace,Fintype.card_fin]
  omega⟩

variable (n : ℕ)
local notation "F" => HW20CPModel n
local notation "P" => HW20NativeCP n
local notation "Q" => HW20ReducedOrbit n
local notation "S" => BookRoundSphere n
local notation "IP" => 𝓘(ℝ,F)
local notation "IT" => 𝓡 (2*n+1)

/-- Literal scalar action is free on the actual zero level. -/
theorem hw20MomentZero_circle_free (g : Circle) (p : HW20MomentZero n) (h : g • p = p) : g = 1 := by
  have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp ((bookRoundMoment_zero_iff n _).mp p.property)
  have hz : p.val ≠ 0 := norm_ne_zero_iff.mp (hn.symm ▸ one_ne_zero)
  obtain ⟨i,hi⟩ := hw20CP_some_nonzero_pivot p.val hz
  have h0 : (g : ℂ) * p.val i = p.val i := congrArg (fun q : HW20MomentZero n => q.val i) h
  apply Circle.ext
  rw [Circle.coe_one]
  exact mul_right_cancel₀ hi (h0.trans (one_mul _).symm)

/-- Actual regularity of the printed scalar at every point of
the literal zero level. Its derivative evaluates to minus one on the
outward radial vector. -/
theorem hw20MomentZero_regular (p : HW20MomentZero n) :
    Function.Surjective (fderiv ℝ (bookRoundMoment n) p.val) := by
  let z := p.val
  have hd : HasFDerivAt (bookRoundMoment n) ((-(1/2) : ℝ) • bookSquareNormD z) z :=
    ((bookSquareNorm_hasFDerivAt z).const_mul (-(1/2) : ℝ)).add_const (1/2)
  have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp ((bookRoundMoment_zero_iff n _).mp p.property)
  have hInner : (inner ℂ z z).re = 1 :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) z).trans (by rw [hn,one_pow])
  have hEval : (fderiv ℝ (bookRoundMoment n) z) z = -1 := by
    rw [hd.fderiv]
    change -(1/2 : ℝ) * bookSquareNormD z z = -1
    rw [bookSquareNormD_apply,hInner]
    norm_num
  intro t
  refine ⟨(-t) • z,?_⟩
  rw [map_smul,hEval,smul_eq_mul]
  ring

/-- Literal orbit projection composed with the exact identification
of the actual scalar zero level and its original unit sphere. -/
def hw20SphereToReduction (p : S) : Q :=
  Quotient.mk (MulAction.orbitRel Circle (HW20MomentZero n)) ((hw20MomentZeroSphere n).symm p)

theorem hw20SphereToReduction_surjective : Surjective (hw20SphereToReduction n) := by
  intro q
  obtain ⟨p,rfl⟩ := Quotient.exists_rep q
  refine ⟨hw20MomentZeroSphere n p,?_⟩
  unfold hw20SphereToReduction
  rw [Homeomorph.symm_apply_apply]

theorem hw20ReductionDiffeo_sphereProjection (p : S) :
    hw20ActualReductionDiffeo n (hw20SphereToReduction n p) = hw20CPSphereProjection n p :=
  hw20ActualReductionDiffeo_mk n ((hw20MomentZeroSphere n).symm p)

private theorem hw20SphereToReduction_eq_composition :
    hw20SphereToReduction n = (hw20ActualReductionDiffeo n).symm ∘ hw20CPSphereProjection n := by
  funext p
  change hw20SphereToReduction n p =
    (hw20ActualReductionDiffeo n).symm (hw20CPSphereProjection n p)
  rw [← hw20ReductionDiffeo_sphereProjection n p]
  exact ((hw20ActualReductionDiffeo n).symm_apply_apply _).symm

theorem hw20SphereToReduction_smooth : ContMDiff IT IP ∞ (hw20SphereToReduction n) := by
  rw [hw20SphereToReduction_eq_composition]
  exact (hw20ActualReductionDiffeo n).symm.contMDiff.comp (hw20CPSphereProjection_smooth n)

theorem hw20SphereToReduction_submersive (p : S) :
    Function.Surjective (mfderiv IT IP (hw20SphereToReduction n) p) := by
  let H := hw20ActualReductionDiffeo n
  let f := hw20CPSphereProjection n
  let L : F ≃L[ℝ] F := H.symm.mfderivToContinuousLinearEquiv (by simp) (f p)
  let B : TangentSpace IT p →L[ℝ] F := mfderiv IT IP f p
  have hB : Function.Surjective B := hw20CPSphereProjection_submersive n p
  have hc := mfderiv_comp p (H.symm.mdifferentiable (by simp) (f p))
    ((hw20CPSphereProjection_smooth n).mdifferentiableAt (by simp))
  have h : (show TangentSpace IT p →L[ℝ] F from mfderiv IT IP (hw20SphereToReduction n) p) =
      L.toContinuousLinearMap.comp B :=
    (congrArg (fun q : S → Q => (show TangentSpace IT p →L[ℝ] F from mfderiv IT IP q p))
      (hw20SphereToReduction_eq_composition n)).trans hc
  intro x
  obtain ⟨u,hu⟩ := hB (L.symm x)
  exact ⟨u,(congrArg (fun T : TangentSpace IT p →L[ℝ] F => T u) h).trans
    ((congrArg L hu).trans (L.apply_symm_apply x))⟩

private theorem hw20ReductionFS_pullback_nondegenerate :
    Form.IsNondegenerate (Form.pullback (E := F) (hw20ActualReductionDiffeo n) (hw20OriginalFubiniStudy n).form) := by
  intro q u hu
  let H := hw20ActualReductionDiffeo n
  let T : F ≃L[ℝ] F := H.mfderivToContinuousLinearEquiv (by simp) q
  apply T.injective
  have h : T u = 0 := by
    apply (hw20OriginalFubiniStudy n).isSymplectic.2.2 (H q)
    intro w
    obtain ⟨v,rfl⟩ := T.surjective w
    have h₀ := hu v
    have he : T ∘ ![u,v] = ![T u,T v] := by funext j; fin_cases j <;> rfl
    change (hw20OriginalFubiniStudy n).form (H q) (T ∘ ![u,v]) = 0 at h₀
    rwa [he] at h₀
  exact h.trans T.map_zero.symm

/-- Actual reduced symplectic form on the literal native orbit
quotient. It will be identified by its original reduction pullback. -/
def hw20ActualReducedSymplectic : SymplecticForm F Q := by
  let H := hw20ActualReductionDiffeo n
  let wCP := hw20OriginalFubiniStudy n
  exact {
    form := Form.pullback H wCP.form
    isSymplectic := ⟨native_pullback_smooth _ H.contMDiff _ wCP.isSymplectic.1,
      native_pullback_closed _ H.contMDiff _ wCP.isSymplectic.1 wCP.isSymplectic.2.1,
      hw20ReductionFS_pullback_nondegenerate n⟩ }

theorem hw20ActualReduction_isSymplectomorphism :
    IsSymplectomorphism (hw20ActualReducedSymplectic n) (hw20OriginalFubiniStudy n)
      (hw20ActualReductionDiffeo n) := rfl

/-- Literal defining reduction identity, on the actual sphere tangent. -/
theorem hw20ActualReducedSymplectic_pullback (p : S) (u v : TangentSpace IT p) :
    Form.eval₂ (Form.pullback (hw20SphereToReduction n) (hw20ActualReducedSymplectic n).form) p u v =
      bookStandardOmegaEval (bookSphereInclD n p u) (bookSphereInclD n p v) := by
  let q := hw20SphereToReduction n
  let H := hw20ActualReductionDiffeo n
  let f := hw20CPSphereProjection n
  let C : F →L[ℝ] F := mfderiv IP IP H (q p)
  let D : TangentSpace IT p →L[ℝ] F := mfderiv IT IP q p
  let L : TangentSpace IT p →L[ℝ] F := mfderiv IT IP f p
  have hf : H ∘ q = f := funext (hw20ReductionDiffeo_sphereProjection n)
  have hd := mfderiv_comp p ((H.contMDiffAt (x := q p)).mdifferentiableAt (by simp))
    ((hw20SphereToReduction_smooth n).mdifferentiableAt (by simp))
  have h : C.comp D = L :=
    hd.symm.trans (congrArg (fun g : S → P => (show TangentSpace IT p →L[ℝ] F from mfderiv IT IP g p)) hf)
  change (hw20OriginalFubiniStudy n).form (H (q p)) (C ∘ D ∘ ![u,v]) = _
  have he : C ∘ D ∘ ![u,v] = L ∘ ![u,v] := by
    funext k
    exact congrArg (fun T : TangentSpace IT p →L[ℝ] F => T (![u,v] k)) h
  have hp : H (q p) = f p := congrFun hf p
  rw [hp,he]
  exact hw20CPSphereProjection_pullback n p u v

/-- The reduction form is characterized by the original pullback; it
is not an arbitrary form chosen after the quotient identification. -/
theorem hw20ActualReducedSymplectic_unique (B : Form F Q 2)
    (hB : ∀ (p : S) (u v : TangentSpace IT p),
      Form.eval₂ (Form.pullback (hw20SphereToReduction n) B) p u v =
        bookStandardOmegaEval (bookSphereInclD n p u) (bookSphereInclD n p v)) :
    B = (hw20ActualReducedSymplectic n).form := by
  funext q
  obtain ⟨p,rfl⟩ := hw20SphereToReduction_surjective n q
  let D : TangentSpace IT p →L[ℝ] F := mfderiv IT IP (hw20SphereToReduction n) p
  have hD : Function.Surjective D := hw20SphereToReduction_submersive n p
  apply ContinuousAlternatingMap.ext
  intro vs
  obtain ⟨u,hu⟩ := hD (vs 0)
  obtain ⟨v,hv⟩ := hD (vs 1)
  have he : D ∘ ![u,v] = vs := by
    funext k
    fin_cases k
    · exact hu
    · exact hv
  rw [← he]
  exact (hB p u v).trans (hw20ActualReducedSymplectic_pullback n p u v).symm

#print axioms hw20MomentZero_circle_free
#print axioms hw20MomentZero_regular
#print axioms hw20SphereToReduction_surjective
#print axioms hw20SphereToReduction_smooth
#print axioms hw20SphereToReduction_submersive
#print axioms hw20ActualReduction_isSymplectomorphism
#print axioms hw20ActualReducedSymplectic_pullback
#print axioms hw20ActualReducedSymplectic_unique
end CannasHarness.Smooth.Ch26HW20NativeCP
