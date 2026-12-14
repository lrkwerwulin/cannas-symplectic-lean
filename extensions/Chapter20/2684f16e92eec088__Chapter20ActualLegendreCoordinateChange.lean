import CannasHarness.Chapter20ActualJointLegendre
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
Cannas da Silva §20.3 (PDF131 p.123 b004–b005, PDF132 p.124 b001):
compatibility of the actual momentum, same-inverse Hamiltonian, and canonical
cotangent tensors for a genuine change between full coordinate models.
No atlas gluing or arbitrary open-restricted chart compatibility is assumed.
-/

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff

noncomputable section

namespace CannasHarness.Chapter20ActualLegendreCoordinateChange

open CannasHarness.Chapter20ActualJointLegendre

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Change (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  e : X ≃ Y
  forwardSmooth : ContDiff ℝ ∞ (e : X → Y)
  backwardSmooth : ContDiff ℝ ∞ (e.symm : Y → X)

namespace Change

def reverse (c : Change X Y) : Change Y X :=
  ⟨c.e.symm,c.backwardSmooth,c.forwardSmooth⟩

def tangent (c : Change X Y) (z : X × X) : Y × Y :=
  (c.e z.1, fderiv ℝ (c.e : X → Y) z.1 z.2)

def cotangent (c : Change X Y) (z : X × Covector X) : Y × Covector Y :=
  (c.e z.1, z.2.comp (fderiv ℝ (c.e.symm : Y → X) (c.e z.1)))

theorem backward_forward (c : Change X Y) (x : X) (a : X) :
    fderiv ℝ (c.e.symm : Y → X) (c.e x) (fderiv ℝ (c.e : X → Y) x a) = a := by
  have hd : HasFDerivAt ((c.e.symm : Y → X) ∘ (c.e : X → Y))
      ((fderiv ℝ (c.e.symm : Y → X) (c.e x)).comp (fderiv ℝ (c.e : X → Y) x)) x :=
    (c.backwardSmooth.differentiable (by simp) (c.e x)).hasFDerivAt.comp x
      (c.forwardSmooth.differentiable (by simp) x).hasFDerivAt
  have hfn : ((c.e.symm : Y → X) ∘ (c.e : X → Y)) = id := by
    funext z
    exact c.e.symm_apply_apply z
  rw [hfn] at hd
  have hD := hd.fderiv.symm.trans (hasFDerivAt_id x).fderiv
  exact congrArg (fun L : X →L[ℝ] X => L a) hD

theorem forward_backward (c : Change X Y) (y : Y) (a : Y) :
    fderiv ℝ (c.e : X → Y) (c.e.symm y) (fderiv ℝ (c.e.symm : Y → X) y a) = a :=
  c.reverse.backward_forward y a

theorem tangent_reverse_comp (c : Change X Y) (z : X × X) :
    c.reverse.tangent (c.tangent z) = z := by
  apply Prod.ext
  · exact c.e.symm_apply_apply z.1
  · change fderiv ℝ (c.e.symm : Y → X) (c.e z.1) (fderiv ℝ (c.e : X → Y) z.1 z.2) = z.2
    exact c.backward_forward z.1 z.2

theorem cotangent_reverse_comp (c : Change X Y) (z : X × Covector X) :
    c.reverse.cotangent (c.cotangent z) = z := by
  apply Prod.ext
  · exact c.e.symm_apply_apply z.1
  · ext u
    change z.2 (fderiv ℝ (c.e.symm : Y → X) (c.e z.1)
      (fderiv ℝ (c.e : X → Y) (c.e.symm (c.e z.1)) u)) = z.2 u
    rw [c.e.symm_apply_apply, c.backward_forward]

theorem tangent_smooth (c : Change X Y) : ContDiff ℝ ∞ c.tangent :=
  (c.forwardSmooth.comp contDiff_fst).prodMk
    (((c.forwardSmooth.fderiv_right (by simp)).comp contDiff_fst).clm_apply contDiff_snd)

theorem cotangent_smooth (c : Change X Y) : ContDiff ℝ ∞ c.cotangent := by
  have hbase : ContDiff ℝ ∞ (fun z : X × Covector X => c.e z.1) :=
    c.forwardSmooth.comp contDiff_fst
  have hJ : ContDiff ℝ ∞ (fun z : X × Covector X =>
      fderiv ℝ (c.e.symm : Y → X) (c.e z.1)) :=
    (c.backwardSmooth.fderiv_right (by simp)).comp hbase
  have hP : ContDiff ℝ ∞ (fun z : X × Covector X => z.2) := contDiff_snd
  exact hbase.prodMk (hP.clm_comp hJ)

/-- Lagrangian in the new coordinates, with the velocity actually transformed
by the derivative of the same inverse coordinate change. -/
def newLagrangian (c : Change X Y) (F : X × X → ℝ) : Y × Y → ℝ :=
  F ∘ c.reverse.tangent

theorem newLagrangian_smooth (c : Change X Y) (F : X × X → ℝ)
    (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (c.newLagrangian F) :=
  hf.comp c.reverse.tangent_smooth

theorem momentum_new (c : Change X Y) (F : X × X → ℝ)
    (hf : Differentiable ℝ F) (w : Y × Y) :
    momentum (c.newLagrangian F) w =
      (momentum F (c.reverse.tangent w)).comp
        (fderiv ℝ (c.e.symm : Y → X) w.1) := by
  let B := fderiv ℝ (c.e.symm : Y → X) w.1
  have hv : Differentiable ℝ (fun v : X => (c.e.symm w.1, v)) :=
    (differentiable_const (c.e.symm w.1)).prodMk differentiable_id
  have hfib : Differentiable ℝ (fun v : X => F (c.e.symm w.1, v)) :=
    hf.comp hv
  have hp : HasFDerivAt (fun v : X => F (c.e.symm w.1, v))
      (momentum F (c.reverse.tangent w)) (B w.2) := (hfib _).hasFDerivAt
  have hP : HasFDerivAt ((fun v : X => F (c.e.symm w.1, v)) ∘ B)
      ((momentum F (c.reverse.tangent w)).comp B) w.2 :=
    hp.comp w.2 B.hasFDerivAt
  exact hP.fderiv

theorem actual_legendre_commutes (c : Change X Y) (F : X × X → ℝ)
    (hf : Differentiable ℝ F) (z : X × X) :
    legendre (c.newLagrangian F) (c.tangent z) = c.cotangent (legendre F z) := by
  apply Prod.ext
  · rfl
  · change momentum (c.newLagrangian F) (c.tangent z) =
      (momentum F z).comp (fderiv ℝ (c.e.symm : Y → X) (c.e z.1))
    rw [c.momentum_new F hf, c.tangent_reverse_comp]
    rfl

theorem fiber_bijective_new (c : Change X Y) (F : X × X → ℝ)
    (hf : Differentiable ℝ F)
    (hb : ∀ x : X, Function.Bijective (fun v : X => momentum F (x,v))) (y : Y) :
    Function.Bijective (fun w : Y => momentum (c.newLagrangian F) (y,w)) := by
  let B := fderiv ℝ (c.e.symm : Y → X) y
  let A := fderiv ℝ (c.e : X → Y) (c.e.symm y)
  have hAB (w : Y) : A (B w) = w := c.forward_backward y w
  have hBA (v : X) : B (A v) = v := by
    dsimp [A,B]
    simpa only [c.e.apply_symm_apply] using c.backward_forward (c.e.symm y) v
  have hB : Function.Bijective B := by
    exact ⟨Function.LeftInverse.injective hAB, Function.RightInverse.surjective hBA⟩
  have hP : Function.Bijective (fun p : Covector X => p.comp B) := by
    have hleft : Function.LeftInverse (fun q : Covector Y => q.comp A)
        (fun p : Covector X => p.comp B) := by
      intro p
      ext u
      change p (B (A u)) = p u
      rw [hBA]
    have hright : Function.RightInverse (fun q : Covector Y => q.comp A)
        (fun p : Covector X => p.comp B) := by
      intro p
      ext u
      change p (A (B u)) = p u
      rw [hAB]
    exact ⟨hleft.injective, hright.surjective⟩
  have hfactor : (fun w : Y => momentum (c.newLagrangian F) (y,w)) =
      (fun p : Covector X => p.comp B) ∘
        (fun v : X => momentum F (c.e.symm y,v)) ∘ B := by
    funext w
    exact c.momentum_new F hf (y,w)
  rw [hfactor]
  exact hP.comp ((hb (c.e.symm y)).comp hB)

theorem inverse_legendre_commutes
    (c : Change X Y) (F : X × X → ℝ) (hf : Differentiable ℝ F)
    (hb : ∀ x : X, Function.Bijective (fun v : X => momentum F (x,v)))
    (z : X × Covector X) :
    (legendreEquiv (c.newLagrangian F) (c.fiber_bijective_new F hf hb)).symm
        (c.cotangent z) = c.tangent ((legendreEquiv F hb).symm z) := by
  let e := legendreEquiv (c.newLagrangian F) (c.fiber_bijective_new F hf hb)
  apply e.injective
  change e (e.symm (c.cotangent z)) =
    legendre (c.newLagrangian F) (c.tangent ((legendreEquiv F hb).symm z))
  rw [e.apply_symm_apply, c.actual_legendre_commutes F hf]
  have hz : legendre F ((legendreEquiv F hb).symm z) = z :=
    (legendreEquiv F hb).apply_symm_apply z
  rw [hz]

theorem hamiltonian_commutes (c : Change X Y) (F : X × X → ℝ)
    (hf : Differentiable ℝ F)
    (hb : ∀ x : X, Function.Bijective (fun v : X => momentum F (x,v)))
    (z : X × Covector X) :
    hamiltonian (c.newLagrangian F) (c.fiber_bijective_new F hf hb) (c.cotangent z) =
      hamiltonian F hb z := by
  let p := (legendreEquiv F hb).symm z
  have hp : p.1 = z.1 :=
    congrArg Prod.fst ((legendreEquiv F hb).apply_symm_apply z)
  unfold hamiltonian
  rw [c.inverse_legendre_commutes F hf hb]
  change z.2 (fderiv ℝ (c.e.symm : Y → X) (c.e z.1)
      (fderiv ℝ (c.e : X → Y) p.1 p.2)) - c.newLagrangian F (c.tangent p) =
    z.2 p.2 - F p
  have hval : c.newLagrangian F (c.tangent p) = F p :=
    congrArg F (c.tangent_reverse_comp p)
  rw [hval, ← hp, c.backward_forward]

/-- Actual Jacobian of the cotangent change including its derivative-of-Jacobian block. -/
def cotangentDifferential (c : Change X Y) (z : X × Covector X) :
    (X × Covector X) →L[ℝ] (Y × Covector Y) :=
  let DX := (fderiv ℝ (c.e : X → Y) z.1).comp
    (ContinuousLinearMap.fst ℝ X (Covector X))
  let B := fderiv ℝ (c.e.symm : Y → X) (c.e z.1)
  let DB := (fderiv ℝ (fderiv ℝ (c.e.symm : Y → X)) (c.e z.1)).comp DX
  DX.prod (((ContinuousLinearMap.compL ℝ Y X ℝ z.2).comp DB) +
    ((ContinuousLinearMap.compL ℝ Y X ℝ).flip B).comp
      (ContinuousLinearMap.snd ℝ X (Covector X)))

theorem cotangent_hasFDerivAt (c : Change X Y) (z : X × Covector X) :
    HasFDerivAt c.cotangent (c.cotangentDifferential z) z := by
  let A := fderiv ℝ (c.e : X → Y) z.1
  let DX := A.comp (ContinuousLinearMap.fst ℝ X (Covector X))
  let hJ : X × Covector X → (Y →L[ℝ] X) := fun u =>
    fderiv ℝ (c.e.symm : Y → X) (c.e u.1)
  let DB := (fderiv ℝ (fderiv ℝ (c.e.symm : Y → X)) (c.e z.1)).comp DX
  have hX : HasFDerivAt (fun u : X × Covector X => c.e u.1) DX z := by
    change HasFDerivAt ((c.e : X → Y) ∘ (ContinuousLinearMap.fst ℝ X (Covector X))) DX z
    exact (c.forwardSmooth.differentiable (by simp) z.1).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ X (Covector X)).hasFDerivAt
  have hJd : HasFDerivAt hJ DB z := by
    change HasFDerivAt
      ((fderiv ℝ (c.e.symm : Y → X)) ∘ (fun u : X × Covector X => c.e u.1)) DB z
    exact ((c.backwardSmooth.fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) (c.e z.1)).hasFDerivAt.comp z hX
  exact hX.prodMk ((ContinuousLinearMap.snd ℝ X (Covector X)).hasFDerivAt.clm_comp hJd)

theorem tautological_cotangent_actual_pullback (c : Change X Y)
    (z u : X × Covector X) :
    (c.cotangent z).2 ((fderiv ℝ c.cotangent z) u).1 = z.2 u.1 := by
  rw [(c.cotangent_hasFDerivAt z).fderiv]
  change z.2 (fderiv ℝ (c.e.symm : Y → X) (c.e z.1)
    (fderiv ℝ (c.e : X → Y) z.1 u.1)) = z.2 u.1
  rw [c.backward_forward]

/-- The literal canonical cotangent 2-form evaluated on the two actual
differentiated tangent vectors. The nonlinear Hessian terms cancel by symmetry. -/
theorem canonical_cotangent_actual_pullback (c : Change X Y)
    (z u v : X × Covector X) :
    ((fderiv ℝ c.cotangent z) v).2 (((fderiv ℝ c.cotangent z) u).1) -
      ((fderiv ℝ c.cotangent z) u).2 (((fderiv ℝ c.cotangent z) v).1) =
        v.2 u.1 - u.2 v.1 := by
  let A := fderiv ℝ (c.e : X → Y) z.1
  let B := fderiv ℝ (c.e.symm : Y → X) (c.e z.1)
  let B' := fderiv ℝ (fderiv ℝ (c.e.symm : Y → X)) (c.e z.1)
  have hsym : IsSymmSndFDerivAt ℝ (c.e.symm : Y → X) (c.e z.1) :=
    c.backwardSmooth.contDiffAt.isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top)
  have hswap : B' (A v.1) (A u.1) = B' (A u.1) (A v.1) :=
    hsym.eq (A v.1) (A u.1)
  have hu : B (A u.1) = u.1 := c.backward_forward z.1 u.1
  have hv : B (A v.1) = v.1 := c.backward_forward z.1 v.1
  rw [(c.cotangent_hasFDerivAt z).fderiv]
  change z.2 (B' (A v.1) (A u.1)) + v.2 (B (A u.1)) -
    (z.2 (B' (A u.1) (A v.1)) + u.2 (B (A v.1))) = v.2 u.1 - u.2 v.1
  rw [hswap, hu, hv]
  ring

#print axioms backward_forward
#print axioms cotangent_reverse_comp
#print axioms tangent_smooth
#print axioms cotangent_smooth
#print axioms momentum_new
#print axioms actual_legendre_commutes
#print axioms fiber_bijective_new
#print axioms inverse_legendre_commutes
#print axioms hamiltonian_commutes
#print axioms cotangent_hasFDerivAt
#print axioms tautological_cotangent_actual_pullback
#print axioms canonical_cotangent_actual_pullback

end Change
end CannasHarness.Chapter20ActualLegendreCoordinateChange
