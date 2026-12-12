import CannasHarness.Chapter10ActualProtectedLocalSuspension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The preserved original endpoint has a genuine local smooth
inverse obtained by following the same actual complete flow
backwards from the actual time-one slice. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000000
noncomputable section
open Set Function Filter Topology Metric Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ActualProtectedLocalEndpoint
open Ch10ActualProtectedLocalSuspension Ch27NativeCompactFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "F" => (E×ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IU" => ModelWithCorners.prod IP IR

theorem actual_protected_model_motion_contDiff
    {X : F→E} {W : Set F} (P : ActualProtectedModelMotion X W) :
    ContDiff ℝ ∞ P.flow.eval := by
  have h0 : ContMDiff 𝓘(ℝ,F×ℝ) IU ∞ (id : F×ℝ→F×ℝ) := by
    have hF : ContMDiff 𝓘(ℝ,F×ℝ) IP ∞ (Prod.fst : F×ℝ→F) := contDiff_fst.contMDiff
    have hS : ContMDiff 𝓘(ℝ,F×ℝ) IR ∞ (Prod.snd : F×ℝ→ℝ) := contDiff_snd.contMDiff
    exact hF.prodMk hS
  exact (P.flow_smooth.comp h0).contDiff

def actualProtectedEndpointEval {X : F→E} {W : Set F} (P : ActualProtectedModelMotion X W) :
    E→E := fun x=>(P.flow.eval ((x,0),1)).1

def actualProtectedEndpointBackward {X : F→E} {W : Set F} (P : ActualProtectedModelMotion X W) :
    E→E := fun x=>(P.flow.eval ((x,1),-1)).1

theorem actual_protected_endpoint_eval_smooth {X : F→E} {W : Set F}
    (P : ActualProtectedModelMotion X W) : ContDiff ℝ ∞ (actualProtectedEndpointEval P) :=
  contDiff_fst.comp ((actual_protected_model_motion_contDiff P).comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const))

theorem actual_protected_endpoint_backward_smooth {X : F→E} {W : Set F}
    (P : ActualProtectedModelMotion X W) : ContDiff ℝ ∞ (actualProtectedEndpointBackward P) :=
  contDiff_fst.comp ((actual_protected_model_motion_contDiff P).comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const))

theorem actual_protected_endpoint_center {X : F→E} {W : Set F}
    (P : ActualProtectedModelMotion X W) : actualProtectedEndpointEval P 0=0 := by
  have h1 : (1:ℝ)∈Ioo (-P.radius) (1+P.radius) := ⟨by linarith [P.pos],by linarith [P.pos]⟩
  exact congrArg Prod.fst (P.center 1 h1)

theorem actual_protected_endpoint_backward_inverse
    {X : F→E} {W : Set F} (P : ActualProtectedModelMotion X W) :
    EqOn (actualProtectedEndpointBackward P ∘ actualProtectedEndpointEval P) id (ball 0 P.radius) := by
  intro x hx
  have h1 : (1:ℝ)∈Ioo (-P.radius) (1+P.radius) := ⟨by linarith [P.pos],by linarith [P.pos]⟩
  have hb : P.flow.eval ((x,0),1)=(actualProtectedEndpointEval P x,1) :=
    Prod.ext rfl (P.clock x hx 1 h1)
  change (P.flow.eval ((actualProtectedEndpointEval P x,1),-1)).1=x
  rw [←hb,←P.flow.time_add]
  norm_num [P.flow.zero]

variable [FiniteDimensional ℝ E]

/-- The true original time-one spatial evaluation is locally a smooth
invertible map with exactly the native backwards complete-flow inverse
on the actual image. No assumed endpoint diffeomorphism. -/
theorem exists_actual_protected_endpoint {X : F→E} {W : Set F}
    (P : ActualProtectedModelMotion X W) :
    ∃ e : OpenPartialHomeomorph E E,0∈e.source ∧ e 0=0 ∧
      e.source⊆ball 0 P.radius ∧ (e : E→E)=actualProtectedEndpointEval P ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      EqOn e.symm (actualProtectedEndpointBackward P) e.target := by
  let f := actualProtectedEndpointEval P
  let g := actualProtectedEndpointBackward P
  let L : E→L[ℝ]E := fderiv ℝ f 0
  let B : E→L[ℝ]E := fderiv ℝ g (f 0)
  have hf := actual_protected_endpoint_eval_smooth P
  have hg := actual_protected_endpoint_backward_smooth P
  have hGF : g ∘ f=ᶠ[𝓝 (0:E)] id := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self P.pos)] with x hx
    exact actual_protected_endpoint_backward_inverse P hx
  have hD : HasFDerivAt (g ∘ f) (B.comp L) 0 :=
    ((hg.differentiable (by simp) (f 0)).hasFDerivAt).comp 0
      ((hf.differentiable (by simp) 0).hasFDerivAt)
  have hId : B.comp L=ContinuousLinearMap.id ℝ E :=
    hD.fderiv.symm.trans (hGF.fderiv_eq.trans (fderiv_id))
  have hInv (x : E) : B (L x)=x :=
    congrArg (fun Z : E→L[ℝ]E=>Z x) hId
  have hInj : Function.Injective L := (show Function.LeftInverse B L from hInv).injective
  have hSurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hInj
  let S : E≃L[ℝ]E := (LinearEquiv.ofBijective L.toLinearMap ⟨hInj,hSurj⟩).toContinuousLinearEquiv
  have hS : HasFDerivAt f (S : E→L[ℝ]E) 0 :=
    (hf.differentiable (by simp) 0).hasFDerivAt
  let e₀ := hf.contDiffAt.toOpenPartialHomeomorph f hS (by simp)
  have hO : (0:E)∈e₀.source :=
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hS (by simp)
  let e := e₀.restrOpen (ball 0 P.radius) isOpen_ball
  have heS : e.source=e₀.source∩ball 0 P.radius := e₀.restrOpen_source _ _
  have h0 : (0:E)∈e.source := heS.symm ▸ ⟨hO,mem_ball_self P.pos⟩
  have he : (e : E→E)=f := rfl
  have hC : e 0=0 := (congrFun he 0).trans (actual_protected_endpoint_center P)
  have hi : EqOn e.symm g e.target := by
    intro y hy
    let x := e.symm y
    have hx : x∈e.source := e.map_target hy
    have hxB : x∈ball (0:E) P.radius := (heS ▸ hx).2
    have hFx : f x=y := (congrFun he x).symm.trans (e.right_inv hy)
    have hGx : g (f x)=x := actual_protected_endpoint_backward_inverse P hxB
    change x=g y
    exact hGx.symm.trans (congrArg g hFx)
  exact ⟨e,h0,hC,fun _ hx=>(heS ▸ hx).2,he,he.symm ▸ hf.contDiffOn,hg.contDiffOn.congr hi,hi⟩

#print axioms actual_protected_model_motion_contDiff
#print axioms actual_protected_endpoint_backward_inverse
#print axioms exists_actual_protected_endpoint
end CannasHarness.Smooth.Ch10ActualProtectedLocalEndpoint

