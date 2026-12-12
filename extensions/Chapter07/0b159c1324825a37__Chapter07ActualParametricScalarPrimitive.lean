import CannasHarness.Chapter07ActualParametricTwoFormPrimitive
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! Actual jointly parameterized scalar primitive for the overlap one-form.
The spatial exactness is the official Mathlib Poincaré theorem for the
literal segment integral; the all-order parameter dependence comes
from integration on the same time-space product, not smooth choice. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Function Topology MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Interval

namespace CannasHarness.Chapter07ActualParametricScalarPrimitive
open Chapter07ActualParametricTwoFormPrimitive
open Chapter28ActualClosedConvexIntervalAverage Chapter28ActualConvexRadialTwoFormData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "L₁" => (E→L[ℝ]ℝ)
local notation "J" => Icc (0:ℝ) 1

/-- True bounded identification of alternating degree-one forms with
covectors. It is not a projection onto a proper subspace. -/
def asCovector : A₁→L[ℝ]L₁ :=
  (ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0:Fin 1)).symm.toLinearIsometry.toContinuousLinearMap

theorem asCovector_eval (A : A₁) (v : E) : asCovector A v=A ![v] := by
  let L := ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0:Fin 1)
  have h := L.apply_symm_apply A
  exact congrArg (fun B : A₁=>B ![v]) h

/-- The true zero exterior derivative gives the symmetric derivative of the
actual covector family, including on the original convex boundary. -/
theorem covector_fderivWithin_symmetric_of_closed
    (A : E→A₁) (D : Set E) (x : E) (hx : UniqueDiffWithinAt ℝ D x)
    (hA : DifferentiableWithinAt ℝ A D x) (hClosed : extDerivWithin A D x=0)
    (u v : E) :
    fderivWithin ℝ (fun y=>asCovector (A y)) D x u v=
      fderivWithin ℝ (fun y=>asCovector (A y)) D x v u := by
  have h := (asCovector (E:=E)).hasFDerivAt.comp_hasFDerivWithinAt x hA.hasFDerivWithinAt
  change HasFDerivWithinAt (fun y=>asCovector (A y)) _ D x at h
  rw [h.fderivWithin hx]
  simp only [ContinuousLinearMap.comp_apply,asCovector_eval]
  have h0 := congrArg (fun B : E [⋀^Fin 2]→L[ℝ]ℝ=>B ![u,v]) hClosed
  rw [show extDerivWithin A D x=alternatizeUncurryFin (fderivWithin ℝ A D x) from rfl,
    actualRadialAlternatize_one_eval] at h0
  change _ = (0 : ℝ) at h0
  exact sub_eq_zero.mp h0

/-- Original one-form evaluated on the constant segment velocity. -/
def parametricCovectorIntegrand (A : ℝ×E→L₁) (c : E) (p : (ℝ×E)×ℝ) : ℝ :=
  A (parametricRadialPoint c p) (p.1.2-c)

def parametricRadialScalar (A : ℝ×E→L₁) (c : E) (p : ℝ×E) : ℝ :=
  curveIntegral (fun y=>A (p.1,y)) (Path.segment c p.2)

theorem parametricRadialScalar_eq_intervalIntegral (A : ℝ×E→L₁) (c : E) (p : ℝ×E) :
    parametricRadialScalar A c p = ∫r : ℝ in 0..1,parametricCovectorIntegrand A c (p,r) := by
  unfold parametricRadialScalar
  rw [curveIntegral_segment]
  apply intervalIntegral.integral_congr
  intro r _hr
  simp only [parametricCovectorIntegrand,parametricRadialPoint,actualConvexRadialPoint,
    AffineMap.lineMap_apply_module']
  rw [add_comm (r • (p.2-c)) c]

/-- Actual smoothness of the segment integral holds even without closedness.
Closedness enters only the spatial derivative theorem below. -/
theorem parametricRadialScalar_smooth
    (A : ℝ×E→L₁) (s : Set ℝ) (hs : IsClosed s) (hCs : Convex ℝ s)
    (hIs : (interior s).Nonempty) (D : Set E) (hD : IsClosed D)
    (hCv : Convex ℝ D) (hInt : (interior D).Nonempty) (c : E) (hc : c∈D)
    (hA : ContDiffOn ℝ ∞ A (s×ˢD)) :
    ContDiffOn ℝ ∞ (parametricRadialScalar A c) (s×ˢD) := by
  have hIprod : (interior (s×ˢD)).Nonempty := by
    rw [interior_prod_eq]
    exact hIs.prod hInt
  have hF := hA.comp (parametricRadialPoint_contDiff c).contDiffOn (parametricRadialPoint_maps hCv c hc)
  have hx : ContDiff ℝ ∞ (fun p : (ℝ×E)×ℝ=>p.1.2-c) :=
    (contDiff_snd.comp contDiff_fst).sub contDiff_const
  have hG : ContDiffOn ℝ ∞ (parametricCovectorIntegrand A c) ((s×ˢD)×ˢJ) :=
    hF.clm_apply hx.contDiffOn
  exact (actualClosedConvexAverage_contDiffOn (s×ˢD) (hs.prod hD) (hCs.prod hCv) hIprod
    (parametricCovectorIntegrand A c) hG).congr
    (fun p _=>parametricRadialScalar_eq_intervalIntegral A c p)

theorem parametricRadialScalar_hasFDerivWithinAt
    (A : ℝ×E→L₁) {s : Set ℝ} (D : Set E) (hCv : Convex ℝ D) (c : E) (hc : c∈D)
    (hA : ContDiffOn ℝ ∞ A (s×ˢD))
    (hSym : ∀t∈s,∀x∈D,∀u v : E,
      fderivWithin ℝ (fun y=>A (t,y)) D x u v=fderivWithin ℝ (fun y=>A (t,y)) D x v u)
    (t : ℝ) (ht : t∈s) (x : E) (hx : x∈D) :
    HasFDerivWithinAt (fun y=>parametricRadialScalar A c (t,y)) (A (t,x)) D x := by
  have hAt : DifferentiableOn ℝ (fun y=>A (t,y)) D :=
    (hA.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy=>⟨ht,hy⟩)).differentiableOn
      (by simp)
  exact hCv.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (fun y hy=>(hAt y hy).hasFDerivWithinAt)
    (fun y hy u _hu v _hv=>hSym t ht y hy u v) hc hx

/-- Construct genuine jointly smooth scalar primitives for the actual
closed one-form family, with the spatial derivative equal to that SAME
covector on the whole convex domain. -/
theorem parametric_closed_oneform_has_smooth_scalar_primitive
    (A : ℝ×E→A₁) (s : Set ℝ) (hs : IsClosed s) (hCs : Convex ℝ s)
    (hIs : (interior s).Nonempty) (D : Set E) (hD : IsClosed D)
    (hCv : Convex ℝ D) (hInt : (interior D).Nonempty) (c : E) (hc : c∈D)
    (hA : ContDiffOn ℝ ∞ A (s×ˢD))
    (hC : ∀t∈s,∀x∈D,extDerivWithin (fun y=>A (t,y)) D x=0) :
    let F := parametricRadialScalar (fun p=>asCovector (A p)) c
    ContDiffOn ℝ ∞ F (s×ˢD) ∧
      ∀t∈s,∀x∈D,HasFDerivWithinAt (fun y=>F (t,y)) (asCovector (A (t,x))) D x := by
  dsimp only
  have hCA := (asCovector (E:=E)).contDiff.comp_contDiffOn hA
  have hUD := uniqueDiffOn_convex hCv hInt
  constructor
  · exact parametricRadialScalar_smooth (fun p=>asCovector (A p)) s hs hCs hIs D hD hCv hInt c hc hCA
  · intro t ht x hx
    refine parametricRadialScalar_hasFDerivWithinAt _ D hCv c hc hCA ?_ t ht x hx
    intro t' ht' x' hx' u v
    have hAt : DifferentiableOn ℝ (fun y=>A (t',y)) D :=
      (hA.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy=>⟨ht',hy⟩)).differentiableOn
        (by simp)
    exact covector_fderivWithin_symmetric_of_closed _ D x' (hUD _ hx') (hAt _ hx') (hC t' ht' x' hx') u v

#print axioms covector_fderivWithin_symmetric_of_closed
#print axioms parametricRadialScalar_smooth
#print axioms parametricRadialScalar_hasFDerivWithinAt
#print axioms parametric_closed_oneform_has_smooth_scalar_primitive
end CannasHarness.Chapter07ActualParametricScalarPrimitive

