import CannasHarness.Chapter20ActualOpenLegendreOverlap
import CannasHarness.Chapter20ActualLocalHamiltonian
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
Cannas da Silva §20.3, PDF131 p.123 b001–b005: the same restricted
Legendre Hamiltonian on an actual open chart overlap. Fiber hypotheses are
transported only between the two true chart bases, not across their extensions.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff Topology

noncomputable section

namespace CannasHarness.Chapter20ActualOpenHamiltonianCovariance

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20ActualOpenLegendreOverlap
open CannasHarness.Chapter20ActualLocalHamiltonian

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def recharted (c : Overlap X Y) (F : X × X → ℝ) : Y × Y → ℝ :=
  F ∘ c.reverse.tangent

/-- The tangent chart map needs to be smooth only above its actual source. -/
theorem tangent_smooth_at (c : Overlap X Y) {z : X × X} (hz : z.1 ∈ c.e.source) :
    ContDiffAt ℝ ∞ c.tangent z := by
  have hx := c.forward_at hz
  have hA : ContDiffAt ℝ ∞ (fun p : X × X => c.e p.1) z := by
    change ContDiffAt ℝ ∞ ((c.e : X → Y) ∘ (Prod.fst : X × X → X)) z
    exact hx.comp z contDiffAt_fst
  have hB : ContDiffAt ℝ ∞ (fun p : X × X => fderiv ℝ (c.e : X → Y) p.1) z := by
    change ContDiffAt ℝ ∞ ((fderiv ℝ (c.e : X → Y)) ∘ (Prod.fst : X × X → X)) z
    exact (hx.fderiv_right (m := ∞) (by simp)).comp z contDiffAt_fst
  exact hA.prodMk (hB.clm_apply contDiffAt_snd)

theorem recharted_smooth_on (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X)) :
    ContDiffOn ℝ ∞ (recharted c F) (tangentProduct c.e.target Y) := by
  intro z hz
  have hx : c.reverse.tangent z ∈ tangentProduct c.e.source X :=
    ⟨c.e.map_target hz.1,trivial⟩
  have hF := hf.contDiffAt ((open_tangentProduct (V := X) c.e.source
    c.e.open_source).mem_nhds hx)
  exact (hF.comp z (tangent_smooth_at c.reverse hz.1)).contDiffWithinAt

/-- The continuous linear equivalence is the derivative of the actual partial
inverse at a point of its target, with actual forward derivative as inverse. -/
def velocityEquiv (c : Overlap X Y) {y : Y} (hy : y ∈ c.e.target) : Y ≃L[ℝ] X := by
  let B := fderiv ℝ (c.e.symm : Y → X) y
  let A := fderiv ℝ (c.e : X → Y) (c.e.symm y)
  have hAB (w : Y) : A (B w) = w :=
    congrArg (fun L : Y →L[ℝ] Y => L w) (c.forward_backward hy)
  have hBA (v : X) : B (A v) = v := by
    change fderiv ℝ (c.e.symm : Y → X) y (A v) = v
    rw [← c.e.right_inv hy]
    exact c.backward_forward_apply (c.e.map_target hy) v
  exact
    { toLinearEquiv :=
        { toLinearMap := B.toLinearMap
          invFun := A
          left_inv := hAB
          right_inv := hBA }
      continuous_toFun := B.continuous
      continuous_invFun := A.continuous }

theorem velocityEquiv_apply (c : Overlap X Y) {y : Y} (hy : y ∈ c.e.target) (v : Y) :
    velocityEquiv c hy v = fderiv ℝ (c.e.symm : Y → X) y v := rfl

def covectorEquiv (c : Overlap X Y) {y : Y} (hy : y ∈ c.e.target) :
    Covector X ≃L[ℝ] Covector Y :=
  (velocityEquiv c hy).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem covectorEquiv_apply (c : Overlap X Y) {y : Y} (hy : y ∈ c.e.target)
    (p : Covector X) :
    covectorEquiv c hy p = p.comp (fderiv ℝ (c.e.symm : Y → X) y) := by
  ext u
  rfl

theorem momentum_factor_on_fiber (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X)) {y : Y}
    (hy : y ∈ c.e.target) :
    (fun w : Y => momentum (recharted c F) (y,w)) =
      (covectorEquiv c hy : Covector X → Covector Y) ∘
        (fun v : X => momentum F (c.e.symm y,v)) ∘ (velocityEquiv c hy : Y → X) := by
  funext w
  have hm := c.actual_momentum_on_target F hf hy w
  change momentum (recharted c F) (y,w) =
    covectorEquiv c hy (momentum F (c.e.symm y,velocityEquiv c hy w))
  rw [covectorEquiv_apply c hy, velocityEquiv_apply c hy]
  exact hm

theorem fibersBijective_recharted (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X))
    (hb : FibersBijective c.e.source F) : FibersBijective c.e.target (recharted c F) := by
  intro y hy
  rw [momentum_factor_on_fiber c F hf hy]
  exact (covectorEquiv c hy).bijective.comp
    ((hb (c.e.symm y) (c.e.map_target hy)).comp (velocityEquiv c hy).bijective)

/-- Genuine new vertical Hessian, transported by the true local inverse jet
on the input and its actual covector precomposition on the output. -/
theorem fibersRegular_recharted (c : Overlap X Y) (F : X × X → ℝ)
    (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X))
    (hnd : FibersRegular c.e.source F) : FibersRegular c.e.target (recharted c F) := by
  rintro ⟨y,w⟩ hy
  let B := velocityEquiv c hy
  let P := covectorEquiv c hy
  let u : X × X := (c.e.symm y,B w)
  have hu : u ∈ tangentProduct c.e.source X := ⟨c.e.map_target hy,trivial⟩
  obtain ⟨K,hK⟩ := hnd u hu.1
  have hU := (open_tangentProduct (V := X) c.e.source c.e.open_source).mem_nhds hu
  have hm :=
    ((momentum_smooth_on c.e.source F c.e.open_source hf).contDiffAt hU).differentiableAt (by simp)
  have hSl : DifferentiableAt ℝ (fun v : X => (c.e.symm y,v)) (B w) :=
    ((differentiable_const (c.e.symm y)).prodMk differentiable_id).differentiableAt
  have hOld : DifferentiableAt ℝ (fun v : X => momentum F (c.e.symm y,v)) (B w) := by
    change DifferentiableAt ℝ ((momentum F) ∘ (fun v : X => (c.e.symm y,v))) (B w)
    exact hm.comp (B w) hSl
  have hK' : HasFDerivAt (fun v : X => momentum F (c.e.symm y,v)) K.toContinuousLinearMap (B w) := by
    rw [← hK]
    exact hOld.hasFDerivAt
  let T := (B.trans K).trans P
  refine ⟨T, ?_⟩
  change fderiv ℝ (fun v : Y => momentum (recharted c F) (y,v)) w = T.toContinuousLinearMap
  rw [momentum_factor_on_fiber c F hf hy]
  have hNew : HasFDerivAt
      ((P : Covector X → Covector Y) ∘ (fun v : X => momentum F (c.e.symm y,v)) ∘ (B : Y → X))
      T.toContinuousLinearMap w :=
    P.toContinuousLinearMap.hasFDerivAt.comp w (hK'.comp w B.toContinuousLinearMap.hasFDerivAt)
  exact hNew.fderiv

theorem actual_restricted_inverse_commutes
    (c : Overlap X Y) (F : X × X → ℝ) (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X))
    (hb : FibersBijective c.e.source F) {p : X × Covector X} (hp : p.1 ∈ c.e.source) :
    localInverse c.e.target (recharted c F) (fibersBijective_recharted c F hf hb)
      (c.cotangentPartial p) =
      c.tangent (localInverse c.e.source F hb p) := by
  let z := localInverse c.e.source F hb p
  have hz : z ∈ tangentProduct c.e.source X := localInverse_mapsTo c.e.source F hb ⟨hp,trivial⟩
  have hLp : legendre F z = p := legendre_local_right_inv c.e.source F hb ⟨hp,trivial⟩
  have hw : c.tangent z ∈ tangentProduct c.e.target Y := ⟨c.e.map_source hz.1,trivial⟩
  have hL : legendre (recharted c F) (c.tangent z) = c.cotangentPartial p := by
    rw [← hLp]
    exact c.actual_legendre_open_square F hf hz.1
  rw [← hL]
  exact legendre_local_left_inv c.e.target (recharted c F) (fibersBijective_recharted c F hf hb) hw

theorem actual_restricted_hamiltonian_commutes
    (c : Overlap X Y) (F : X × X → ℝ) (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X))
    (hb : FibersBijective c.e.source F) {p : X × Covector X} (hp : p.1 ∈ c.e.source) :
    hamiltonianOn c.e.target (recharted c F) (fibersBijective_recharted c F hf hb)
      (c.cotangentPartial p) = hamiltonianOn c.e.source F hb p := by
  let z := localInverse c.e.source F hb p
  have hz : z.1 ∈ c.e.source := hp
  have hbase : z.1 = p.1 := localInverse_base c.e.source F hb p
  unfold hamiltonianOn
  rw [actual_restricted_inverse_commutes c F hf hb hp]
  change p.2 (fderiv ℝ (c.e.symm : Y → X) (c.e p.1)
      (fderiv ℝ (c.e : X → Y) z.1 z.2)) - recharted c F (c.tangent z) =
    p.2 z.2 - F z
  have hval : recharted c F (c.tangent z) = F z :=
    congrArg F (c.tangent_left_inv hz)
  rw [hval, ← hbase, c.backward_forward_apply hz]

/-- Smooth on the target of the actual cotangent partial overlap, derived
from old-base data alone and the actual recharting. -/
theorem actual_restricted_hamiltonian_smooth_target [CompleteSpace Y]
    (c : Overlap X Y) (F : X × X → ℝ) (hf : ContDiffOn ℝ ∞ F (tangentProduct c.e.source X))
    (hb : FibersBijective c.e.source F) (hnd : FibersRegular c.e.source F) :
    ContDiffOn ℝ ∞
      (hamiltonianOn c.e.target (recharted c F) (fibersBijective_recharted c F hf hb))
      c.cotangentPartial.target :=
  hamiltonianOn_smooth c.e.target (recharted c F) c.e.open_target (recharted_smooth_on c F hf)
    (fibersBijective_recharted c F hf hb) (fibersRegular_recharted c F hf hnd)

#print axioms tangent_smooth_at
#print axioms recharted_smooth_on
#print axioms momentum_factor_on_fiber
#print axioms fibersBijective_recharted
#print axioms fibersRegular_recharted
#print axioms actual_restricted_inverse_commutes
#print axioms actual_restricted_hamiltonian_commutes
#print axioms actual_restricted_hamiltonian_smooth_target

end CannasHarness.Chapter20ActualOpenHamiltonianCovariance
