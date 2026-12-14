import CannasHarness.Chapter20ActualJointLegendre
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
Cannas da Silva §20.3, PDF131 p.123 b004–b005: the actual coordinate
transition over open source and target. The underlying chart maps may be
extended arbitrarily off their specified domains. No atlas is installed.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace CannasHarness.Chapter20ActualOpenLegendreOverlap

open CannasHarness.Chapter20ActualJointLegendre

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Overlap (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  e : OpenPartialHomeomorph X Y
  forwardSmooth : ContDiffOn ℝ ∞ (e : X → Y) e.source
  backwardSmooth : ContDiffOn ℝ ∞ (e.symm : Y → X) e.target

namespace Overlap

def reverse (c : Overlap X Y) : Overlap Y X :=
  ⟨c.e.symm,c.backwardSmooth,c.forwardSmooth⟩

theorem forward_at (c : Overlap X Y) {x : X} (hx : x ∈ c.e.source) :
    ContDiffAt ℝ ∞ (c.e : X → Y) x :=
  c.forwardSmooth.contDiffAt (c.e.open_source.mem_nhds hx)

theorem backward_at (c : Overlap X Y) {y : Y} (hy : y ∈ c.e.target) :
    ContDiffAt ℝ ∞ (c.e.symm : Y → X) y :=
  c.backwardSmooth.contDiffAt (c.e.open_target.mem_nhds hy)

theorem left_inverse_germ (c : Overlap X Y) {x : X} (hx : x ∈ c.e.source) :
    ((c.e.symm : Y → X) ∘ (c.e : X → Y)) =ᶠ[𝓝 x] id := by
  filter_upwards [c.e.open_source.mem_nhds hx] with z hz
  exact c.e.left_inv hz

theorem right_inverse_germ (c : Overlap X Y) {y : Y} (hy : y ∈ c.e.target) :
    ((c.e : X → Y) ∘ (c.e.symm : Y → X)) =ᶠ[𝓝 y] id :=
  c.reverse.left_inverse_germ hy

/-- The inverse derivative is obtained from an actual local inverse germ,
not an equality of the arbitrarily extended total functions. -/
theorem backward_forward (c : Overlap X Y) {x : X} (hx : x ∈ c.e.source) :
    (fderiv ℝ (c.e.symm : Y → X) (c.e x)).comp (fderiv ℝ (c.e : X → Y) x) =
      ContinuousLinearMap.id ℝ X := by
  have hy : c.e x ∈ c.e.target := c.e.map_source hx
  have hc := ((c.backward_at hy).differentiableAt (by simp)).hasFDerivAt.comp x
    ((c.forward_at hx).differentiableAt (by simp)).hasFDerivAt
  have hi := hc.congr_of_eventuallyEq (c.left_inverse_germ hx).symm
  exact hi.fderiv.symm.trans (hasFDerivAt_id x).fderiv

theorem forward_backward (c : Overlap X Y) {y : Y} (hy : y ∈ c.e.target) :
    (fderiv ℝ (c.e : X → Y) (c.e.symm y)).comp (fderiv ℝ (c.e.symm : Y → X) y) =
      ContinuousLinearMap.id ℝ Y :=
  c.reverse.backward_forward hy

theorem backward_forward_apply (c : Overlap X Y) {x : X} (hx : x ∈ c.e.source) (u : X) :
    fderiv ℝ (c.e.symm : Y → X) (c.e x) (fderiv ℝ (c.e : X → Y) x u) = u :=
  congrArg (fun A : X →L[ℝ] X => A u) (c.backward_forward hx)

def tangent (c : Overlap X Y) (z : X × X) : Y × Y :=
  (c.e z.1, fderiv ℝ (c.e : X → Y) z.1 z.2)

def cotangent (c : Overlap X Y) (z : X × Covector X) : Y × Covector Y :=
  (c.e z.1, z.2.comp (fderiv ℝ (c.e.symm : Y → X) (c.e z.1)))

theorem tangent_left_inv (c : Overlap X Y) {z : X × X} (hz : z.1 ∈ c.e.source) :
    c.reverse.tangent (c.tangent z) = z := by
  exact Prod.ext (c.e.left_inv hz) (c.backward_forward_apply hz z.2)

theorem cotangent_left_inv (c : Overlap X Y) {z : X × Covector X} (hz : z.1 ∈ c.e.source) :
    c.reverse.cotangent (c.cotangent z) = z := by
  apply Prod.ext
  · exact c.e.left_inv hz
  · ext v
    change z.2 (fderiv ℝ (c.e.symm : Y → X) (c.e z.1)
      (fderiv ℝ (c.e : X → Y) (c.e.symm (c.e z.1)) v)) = z.2 v
    rw [c.e.left_inv hz, c.backward_forward_apply hz]

theorem cotangent_right_inv (c : Overlap X Y) {z : Y × Covector Y} (hz : z.1 ∈ c.e.target) :
    c.cotangent (c.reverse.cotangent z) = z :=
  c.reverse.cotangent_left_inv hz

theorem cotangent_smooth_at (c : Overlap X Y) {z : X × Covector X}
    (hz : z.1 ∈ c.e.source) : ContDiffAt ℝ ∞ c.cotangent z := by
  have hb : ContDiffAt ℝ ∞ (fun p : X × Covector X => c.e p.1) z := by
    change ContDiffAt ℝ ∞ ((c.e : X → Y) ∘ (Prod.fst : X × Covector X → X)) z
    exact (c.forward_at hz).comp z contDiffAt_fst
  have hj : ContDiffAt ℝ ∞ (fun p : X × Covector X =>
      fderiv ℝ (c.e.symm : Y → X) (c.e p.1)) z := by
    change ContDiffAt ℝ ∞
      ((fderiv ℝ (c.e.symm : Y → X)) ∘ (fun p : X × Covector X => c.e p.1)) z
    exact ((c.backward_at (c.e.map_source hz)).fderiv_right (m := ∞) (by simp)).comp z hb
  have hp : ContDiffAt ℝ ∞ (fun p : X × Covector X => p.2) z := contDiffAt_snd
  exact hb.prodMk (hp.clm_comp hj)

theorem cotangent_smooth_on (c : Overlap X Y) :
    ContDiffOn ℝ ∞ c.cotangent (c.e.source ×ˢ (univ : Set (Covector X))) :=
  fun _ hz => (c.cotangent_smooth_at hz.1).contDiffWithinAt

/-- Actual cotangent open chart transition, with source and target pulled
back from the original chart projections, never enlarged to the whole product. -/
def cotangentPartial (c : Overlap X Y) :
    OpenPartialHomeomorph (X × Covector X) (Y × Covector Y) where
  toPartialEquiv :=
    { toFun := c.cotangent
      invFun := c.reverse.cotangent
      source := c.e.source ×ˢ univ
      target := c.e.target ×ˢ univ
      map_source' := fun _ hp => ⟨c.e.map_source hp.1, trivial⟩
      map_target' := fun _ hp => ⟨c.e.map_target hp.1, trivial⟩
      left_inv' := fun _ hp => c.cotangent_left_inv hp.1
      right_inv' := fun _ hp => c.cotangent_right_inv hp.1 }
  open_source := c.e.open_source.prod isOpen_univ
  open_target := c.e.open_target.prod isOpen_univ
  continuousOn_toFun := c.cotangent_smooth_on.continuousOn
  continuousOn_invFun := c.reverse.cotangent_smooth_on.continuousOn

theorem cotangentPartial_smooth (c : Overlap X Y) :
    ContDiffOn ℝ ∞ (c.cotangentPartial : (X × Covector X) → (Y × Covector Y))
        c.cotangentPartial.source ∧
      ContDiffOn ℝ ∞ (c.cotangentPartial.symm : (Y × Covector Y) → (X × Covector X))
        c.cotangentPartial.target :=
  ⟨c.cotangent_smooth_on, c.reverse.cotangent_smooth_on⟩

/-- Different representatives of the same forward germ give the same inverse
germ, even when their source domains and extensions differ. -/
theorem inverse_germ_eq (c d : Overlap X Y) {x : X}
    (hc : x ∈ c.e.source) (hd : x ∈ d.e.source)
    (he : (c.e : X → Y) =ᶠ[𝓝 x] (d.e : X → Y)) :
    (c.e.symm : Y → X) =ᶠ[𝓝 (c.e x)] (d.e.symm : Y → X) := by
  have hy : c.e x ∈ c.e.target := c.e.map_source hc
  have ht : Tendsto (c.e.symm : Y → X) (𝓝 (c.e x)) (𝓝 x) := by
    have h0 := (c.backward_at hy).continuousAt
    simpa only [ContinuousAt, c.e.left_inv hc] using h0
  have hDom : ∀ᶠ y in 𝓝 (c.e x), c.e.symm y ∈ d.e.source :=
    ht.eventually (d.e.open_source.mem_nhds hd)
  have hEq := he.comp_tendsto ht
  filter_upwards [c.e.open_target.mem_nhds hy, hDom, hEq] with y hyc hxd hEx
  have hY : d.e (c.e.symm y) = y := hEx.symm.trans (c.e.right_inv hyc)
  calc
    c.e.symm y = d.e.symm (d.e (c.e.symm y)) := (d.e.left_inv hxd).symm
    _ = d.e.symm y := congrArg (d.e.symm : Y → X) hY

theorem cotangent_germ_eq (c d : Overlap X Y) {x : X}
    (hc : x ∈ c.e.source) (hd : x ∈ d.e.source)
    (he : (c.e : X → Y) =ᶠ[𝓝 x] (d.e : X → Y)) (p : Covector X) :
    c.cotangent =ᶠ[𝓝 (x,p)] d.cotangent := by
  have hh := (c.inverse_germ_eq d hc hd he).fderiv (𝕜 := ℝ)
  have ht : Tendsto (c.e : X → Y) (𝓝 x) (𝓝 (c.e x)) := (c.forward_at hc).continuousAt
  have hD := (hh.comp_tendsto ht).comp_tendsto
    (continuous_fst.continuousAt (x := (x,p)))
  have hC := he.comp_tendsto (continuous_fst.continuousAt (x := (x,p)))
  filter_upwards [hC,hD] with z h0 h1
  apply Prod.ext
  · exact h0
  · change z.2.comp (fderiv ℝ (c.e.symm : Y → X) (c.e z.1)) =
      z.2.comp (fderiv ℝ (d.e.symm : Y → X) (d.e z.1))
    change c.e z.1 = d.e z.1 at h0
    change fderiv ℝ (c.e.symm : Y → X) (c.e z.1) =
      fderiv ℝ (d.e.symm : Y → X) (c.e z.1) at h1
    rw [h1,h0]

theorem actual_cotangent_derivative_germ_eq (c d : Overlap X Y) {x : X}
    (hc : x ∈ c.e.source) (hd : x ∈ d.e.source)
    (he : (c.e : X → Y) =ᶠ[𝓝 x] (d.e : X → Y)) (p : Covector X) :
    fderiv ℝ c.cotangent (x,p) = fderiv ℝ d.cotangent (x,p) :=
  (c.cotangent_germ_eq d hc hd he p).fderiv_eq

/-- Literal recharting of F, with differentiability required only on the open
old chart product, not of its arbitrary total extension. -/
theorem actual_momentum_on_target (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (c.e.source ×ˢ (univ : Set X))) {y : Y}
    (hy : y ∈ c.e.target) (w : Y) :
    momentum (F ∘ c.reverse.tangent) (y,w) =
      (momentum F (c.reverse.tangent (y,w))).comp (fderiv ℝ (c.e.symm : Y → X) y) := by
  let v := fderiv ℝ (c.e.symm : Y → X) y w
  have hx : (c.e.symm y,v) ∈ c.e.source ×ˢ (univ : Set X) := ⟨c.e.map_target hy,trivial⟩
  have hF := (hf.contDiffAt ((c.e.open_source.prod isOpen_univ).mem_nhds hx)).differentiableAt
    (by simp)
  have h0 : HasFDerivAt (fun _ : X => c.e.symm y) (0 : X →L[ℝ] X) v :=
    hasFDerivAt_const (c.e.symm y) v
  have hId : HasFDerivAt (fun u : X => u) (ContinuousLinearMap.id ℝ X) v := hasFDerivAt_id v
  have hxv : DifferentiableAt ℝ (fun u : X => F (c.e.symm y,u)) v := by
    exact (hF.hasFDerivAt.comp v (h0.prodMk hId)).differentiableAt
  have hvel : HasFDerivAt (fun u : X => F (c.e.symm y,u))
      (momentum F (c.reverse.tangent (y,w))) v := hxv.hasFDerivAt
  have hNow : HasFDerivAt
      ((fun u : X => F (c.e.symm y,u)) ∘ (fderiv ℝ (c.e.symm : Y → X) y))
      ((momentum F (c.reverse.tangent (y,w))).comp (fderiv ℝ (c.e.symm : Y → X) y)) w :=
    hvel.comp w (fderiv ℝ (c.e.symm : Y → X) y).hasFDerivAt
  exact hNow.fderiv

theorem actual_legendre_open_square (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (c.e.source ×ˢ (univ : Set X))) {z : X × X}
    (hz : z.1 ∈ c.e.source) :
    legendre (F ∘ c.reverse.tangent) (c.tangent z) =
      c.cotangentPartial (legendre F z) := by
  apply Prod.ext
  · rfl
  · change momentum (F ∘ c.reverse.tangent) (c.tangent z) =
      (momentum F z).comp (fderiv ℝ (c.e.symm : Y → X) (c.e z.1))
    let w := fderiv ℝ (c.e : X → Y) z.1 z.2
    calc
      _ = (momentum F (c.reverse.tangent (c.tangent z))).comp
          (fderiv ℝ (c.e.symm : Y → X) (c.e z.1)) :=
        c.actual_momentum_on_target F hf (c.e.map_source hz) w
      _ = _ := by rw [c.tangent_left_inv hz]

#print axioms backward_forward
#print axioms forward_backward
#print axioms cotangentPartial
#print axioms cotangentPartial_smooth
#print axioms inverse_germ_eq
#print axioms actual_cotangent_derivative_germ_eq
#print axioms actual_momentum_on_target
#print axioms actual_legendre_open_square

end Overlap
end CannasHarness.Chapter20ActualOpenLegendreOverlap
