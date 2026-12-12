import CannasHarness.Chapter28OriginalEquivariantMoserFlow
import CannasHarness.Chapter10GrayCoordinateVariationRepair

/-! Differentiable pullback along the ACTUAL all-window flow. The spatial
variational equation is derived from genuine elapsed-time ODE and
native symmetric second derivatives, not included as a flow hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualFlowTwoFormVariation
open CannasHarness.Smooth
open NativeRelativeFormHomotopy
open CannasHarness.Chapter28AlternatingPrimitiveBridge
open CannasHarness.Chapter28ActualLocalAllWindowFlow
open CannasHarness.Smooth.Ch10GrayCoordinateVariationRepair
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Alt2" => E [⋀^Fin 2]→L[ℝ] ℝ

/-- Exact actual spatial derivative: the joint dx is the derivative of
the true time slice, not a separately specified variational tensor. -/
theorem dx_eq_slice (f : ℝ × E → E) (hf : ContDiff ℝ ∞ f) (t : ℝ) (x v : E) :
    dx f (t,x) v = fderiv ℝ (fun y ↦ f (t,y)) x v := by
  have H := ((hf.differentiable (by simp) (t,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)).fderiv
  exact (congrArg (fun A : E →L[ℝ] E ↦ A v) H).symm

/-- The original local ODE holds as an actual open time-space germ,
which is what differentiation in the initial point requires. -/
theorem actualTimeMap_dt_germ {X : ℝ × E → E} {U : Set E}
    (C : ActualAllWindowFlow X U) {q : ℝ × E} (hq : q ∈ openWindow ×ˢ C.domain) :
    dt (actualTimeMap C) =ᶠ[𝓝 q] fun z ↦ X (z.1,actualTimeMap C z) := by
  have hn : openWindow ×ˢ C.domain ∈ 𝓝 q := (isOpen_Ioo.prod C.domain_open).mem_nhds hq
  filter_upwards [hn] with z hz
  have hd := ((actualTimeMap_smooth C).differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
  change HasDerivAt (fun s : ℝ ↦ actualTimeMap C (s,z.2)) (dt (actualTimeMap C) z) z.1 at hd
  exact hd.unique (actualTimeMap_equation C z.1 hz.1 z.2 hz.2)

/-- Actual native spatial variational equation, derived rather than
assumed, on the same single common initial-point domain. -/
theorem actualTimeMap_spatialVariation {X : ℝ × E → E} {U : Set E}
    (C : ActualAllWindowFlow X U) {t : ℝ} (ht : t ∈ openWindow)
    {x : E} (hx : x ∈ C.domain) (hX : DifferentiableAt ℝ X (t,actualTimeMap C (t,x))) (v : E) :
    HasDerivAt (fun s : ℝ ↦ dx (actualTimeMap C) (s,x) v)
      (fderiv ℝ X (t,actualTimeMap C (t,x)) (0,dx (actualTimeMap C) (t,x) v)) t :=
  spatialVariation_hasDerivAt (actualTimeMap C) X (q := (t,x)) (actualTimeMap_smooth C).contDiffAt hX
    (actualTimeMap_dt_germ C (q := (t,x)) ⟨ht,hx⟩) v

/-- Full genuine two-form coefficient transport derivative. Unlike the
Moser contraction equation, this differentiates the ACTUAL moving
pullback in time, including BOTH evolving tangent vectors. -/
theorem actual_twoForm_coefficient_hasDerivAt {X : ℝ × E → E} {U : Set E}
    (C : ActualAllWindowFlow X U) (B : ℝ × E → BilinearForm E)
    {t : ℝ} (ht : t ∈ openWindow) {x : E} (hx : x ∈ C.domain)
    (hB : DifferentiableAt ℝ B (t,actualTimeMap C (t,x)))
    (hX : DifferentiableAt ℝ X (t,actualTimeMap C (t,x))) (a b : E) :
    HasDerivAt (fun s : ℝ ↦ B (s,actualTimeMap C (s,x))
        (dx (actualTimeMap C) (s,x) a) (dx (actualTimeMap C) (s,x) b))
      ((fderiv ℝ B (t,actualTimeMap C (t,x))) (1,X (t,actualTimeMap C (t,x)))
          (dx (actualTimeMap C) (t,x) a) (dx (actualTimeMap C) (t,x) b) +
        B (t,actualTimeMap C (t,x))
          ((fderiv ℝ X (t,actualTimeMap C (t,x))) (0,dx (actualTimeMap C) (t,x) a))
          (dx (actualTimeMap C) (t,x) b) +
        B (t,actualTimeMap C (t,x)) (dx (actualTimeMap C) (t,x) a)
          ((fderiv ℝ X (t,actualTimeMap C (t,x))) (0,dx (actualTimeMap C) (t,x) b))) t := by
  have hf := actualTimeMap_equation C t ht x hx
  have hg : HasDerivAt (fun s : ℝ ↦ (s,actualTimeMap C (s,x)))
      (1,X (t,actualTimeMap C (t,x))) t := (hasDerivAt_id t).prodMk hf
  have hΩ : HasDerivAt (fun s : ℝ ↦ B (s,actualTimeMap C (s,x)))
      (fderiv ℝ B (t,actualTimeMap C (t,x)) (1,X (t,actualTimeMap C (t,x)))) t :=
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := ℝ × E) (E := BilinearForm E) t hB.hasFDerivAt hg
  have ha := actualTimeMap_spatialVariation C ht hx hX a
  have hb := actualTimeMap_spatialVariation C ht hx hX b
  have H := (hΩ.clm_apply ha).clm_apply hb
  apply H.congr_deriv
  simp only [add_apply]

/-- Literal native form pullback by the ACTUAL time slice. -/
def actualTwoFormPullback {X : ℝ × E → E} {U : Set E}
    (C : ActualAllWindowFlow X U) (A : ℝ × E → Alt2) (t : ℝ) : Form E E 2 :=
  Form.pullback (fun x : E ↦ actualTimeMap C (t,x)) (fun y : E ↦ A (t,y))

private theorem comp_pair (A : Alt2) (L : E →L[ℝ] E) (a b : E) :
    A.compContinuousLinearMap L ![a,b] = A ![L a,L b] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The differentiated coefficient is EXACTLY the evaluated native
pullback, with the actual derivative of the real time slice. -/
theorem actualTwoFormPullback_pair {X : ℝ × E → E} {U : Set E}
    (C : ActualAllWindowFlow X U) (A : ℝ × E → Alt2) (t : ℝ) (x a b : E) :
    actualTwoFormPullback C A t x ![a,b] =
      twoToBilin (A (t,actualTimeMap C (t,x)))
        (dx (actualTimeMap C) (t,x) a) (dx (actualTimeMap C) (t,x) b) := by
  change (A (t,actualTimeMap C (t,x))).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun y : E ↦ actualTimeMap C (t,y)) x) ![a,b] = _
  erw [comp_pair (E := E)]
  rw [mfderiv_eq_fderiv]
  rw [dx_eq_slice (actualTimeMap C) (actualTimeMap_smooth C),
    dx_eq_slice (actualTimeMap C) (actualTimeMap_smooth C),twoToBilin_apply]

/-- Actual native evaluated pullback derivative, with both spatial
variation terms present. Constancy from Moser cancellation is separate. -/
theorem actual_native_twoForm_pullback_hasDerivAt {X : ℝ × E → E} {U : Set E}
    (C : ActualAllWindowFlow X U) (A : ℝ × E → Alt2)
    {t : ℝ} (ht : t ∈ openWindow) {x : E} (hx : x ∈ C.domain)
    (hA : DifferentiableAt ℝ A (t,actualTimeMap C (t,x)))
    (hX : DifferentiableAt ℝ X (t,actualTimeMap C (t,x))) (a b : E) :
    let B : ℝ × E → BilinearForm E := fun z ↦ twoToBilin (A z)
    let p : ℝ × E := (t,actualTimeMap C (t,x))
    let u := dx (actualTimeMap C) (t,x) a
    let v := dx (actualTimeMap C) (t,x) b
    HasDerivAt (fun s : ℝ ↦ actualTwoFormPullback C A s x ![a,b])
      (fderiv ℝ B p (1,X p) u v + B p (fderiv ℝ X p (0,u)) v +
        B p u (fderiv ℝ X p (0,v))) t := by
  dsimp only
  letI : NormedAddCommGroup (BilinearForm E) := ContinuousLinearMap.toNormedAddCommGroup
  have hT : HasFDerivAt (twoToBilin (F := E)) (twoToBilin (F := E)) (A (t,actualTimeMap C (t,x))) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Alt2) (F := BilinearForm E) (twoToBilin (F := E))
  have hB : DifferentiableAt ℝ (fun z : ℝ × E ↦ twoToBilin (A z)) (t,actualTimeMap C (t,x)) :=
    (HasFDerivAt.comp (𝕜 := ℝ) (E := ℝ × E) (F := Alt2) (G := BilinearForm E)
      (t,actualTimeMap C (t,x)) hT hA.hasFDerivAt).differentiableAt
  have H := actual_twoForm_coefficient_hasDerivAt C (fun z ↦ twoToBilin (A z)) ht hx hB hX a b
  have he : (fun s : ℝ ↦ actualTwoFormPullback C A s x ![a,b]) =
      (fun s : ℝ ↦ twoToBilin (A (s,actualTimeMap C (s,x)))
        (dx (actualTimeMap C) (s,x) a) (dx (actualTimeMap C) (s,x) b)) :=
    funext fun s ↦ actualTwoFormPullback_pair C A s x a b
  rw [he]
  exact H

end CannasHarness.Chapter28ActualFlowTwoFormVariation
