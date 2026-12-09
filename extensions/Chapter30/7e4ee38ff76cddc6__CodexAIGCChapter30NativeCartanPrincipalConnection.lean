import CannasHarness.CodexAIGCChapter30NativeCartanPrincipalSplitting
import CannasHarness.CodexAIGCChapter30NativeCartanCircleAngular

/-! Homework 23(2c), actual smooth circle action, orbit-generator equivariance
and connection splitting on the native alternating-tensor forms. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section

open scoped ContDiff Manifold
open ContinuousAlternatingMap
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

structure NativeCircleAction (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] where
  act : Circle → M → M
  unit : ∀ p, act 1 p = p
  mul : ∀ g h p, act g (act h p) = act (g*h) p
  smooth : ContMDiff ((𝓡 1).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞ (fun z : Circle × M => act z.1 z.2)

namespace NativeCircleAction

variable (a : NativeCircleAction E M)

theorem translate_smooth (g : Circle) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (a.act g) :=
  a.smooth.comp (contMDiff_const.prodMk contMDiff_id)

def orbitCurve (p : M) (t : ℝ) : M := a.act (Circle.exp t) p

theorem orbitCurve_smooth (p : M) : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (a.orbitCurve p) :=
  a.smooth.comp (contMDiff_circleExp.prodMk contMDiff_const)

theorem orbitCurve_zero (p : M) : a.orbitCurve p 0 = p := by
  simp [orbitCurve, a.unit]

/-- The genuine infinitesimal generator, using radians as in 2(b). -/
def generator (p : M) : E :=
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (a.orbitCurve p) 0 (1 : ℝ)

def translateD (g : Circle) (p : M) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (a.act g) p

theorem translateD_generator (g : Circle) (p : M) :
    a.translateD g p (a.generator p) = a.generator (a.act g p) := by
  have hcomp : a.act g ∘ a.orbitCurve p = a.orbitCurve (a.act g p) := by
    funext t
    change a.act g (a.act (Circle.exp t) p) = a.act (Circle.exp t) (a.act g p)
    rw [a.mul, a.mul, mul_comm g]
  have H := mfderiv_comp_of_eq
    ((a.translate_smooth g p).mdifferentiableAt (by simp))
    ((a.orbitCurve_smooth p 0).mdifferentiableAt (by simp))
    (a.orbitCurve_zero p)
  rw [hcomp] at H
  have h := congrArg (fun L : ℝ →L[ℝ] E => L 1) H
  change a.generator (a.act g p) = a.translateD g (a.orbitCurve p 0) (a.generator p) at h
  rw [a.orbitCurve_zero] at h
  exact h.symm

abbrev Invariant {k : ℕ} (α : Form E M k) : Prop :=
  ∀ g, Form.pullback (E := E) (a.act g) α = α

abbrev Horizontal {k : ℕ} (α : Form E M k) : Prop :=
  ∀ p, HorizontalAt (a.generator p) (α p)

def insert {k : ℕ} (α : Form E M (k+1)) : Form E M k :=
  fun p => (show NativeAlt E _ from α p).curryLeft (a.generator p)

theorem insert_invariant {k : ℕ} (α : Form E M (k+1)) (h : a.Invariant α) :
    a.Invariant (a.insert α) := by
  intro g
  funext p
  have H := congrFun (h g) p
  change (show NativeAlt E _ from α (a.act g p)).compContinuousLinearMap (a.translateD g p) = α p at H
  change ((show NativeAlt E _ from α (a.act g p)).curryLeft (a.generator (a.act g p))).compContinuousLinearMap
    (a.translateD g p) = (show NativeAlt E _ from α p).curryLeft (a.generator p)
  rw [← a.translateD_generator g p, ← curryLeft_compContinuousLinearMap, H]

theorem insert_horizontal {k : ℕ} (α : Form E M (k+1)) :
    a.Horizontal (a.insert α) := fun p => insertion_horizontal (a.generator p) (α p)

end NativeCircleAction

/-- An actual smooth invariant covector with its normalization on the
radian infinitesimal circle velocity, not an assumed splitting. -/
structure NativeCircleConnection (a : NativeCircleAction E M) where
  oneForm : Form E M 1
  smooth : oneForm.IsSmooth
  invariant : a.Invariant oneForm
  normalized : ∀ p, Form.eval₁ oneForm p (a.generator p) = 1

namespace NativeCircleConnection

variable {a : NativeCircleAction E M} (θ : NativeCircleConnection a)

def covector (p : M) : E →L[ℝ] ℝ :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm (θ.oneForm p)

theorem covector_eval (p : M) (v : E) : θ.covector p v = Form.eval₁ θ.oneForm p v := by
  let e := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  have h := congrArg (fun f : NativeAlt E 1 => f ![v]) (e.apply_symm_apply (θ.oneForm p))
  exact h

theorem covector_normalized (p : M) : θ.covector p (a.generator p) = 1 := by
  rw [θ.covector_eval, θ.normalized]

theorem covector_invariant (g : Circle) (p : M) (v : E) :
    θ.covector (a.act g p) (a.translateD g p v) = θ.covector p v := by
  rw [θ.covector_eval, θ.covector_eval]
  have H := congrArg (fun σ : Form E M 1 => Form.eval₁ σ p v) (θ.invariant g)
  change θ.oneForm (a.act g p) (fun i => a.translateD g p (![v] i)) =
    Form.eval₁ θ.oneForm p v at H
  have hv : (fun i => a.translateD g p (![v] i)) = ![a.translateD g p v] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rwa [hv] at H

def wedge {k : ℕ} (β : Form E M k) : Form E M (k+1) :=
  fun p => (show NativeAlt E (k+1) from wedgeCovector (E := E) (θ.covector p) (β p))

theorem wedge_invariant {k : ℕ} (β : Form E M k) (hβ : a.Invariant β) :
    a.Invariant (θ.wedge β) := by
  intro g
  funext p
  ext v
  have H := congrFun (hβ g) p
  change (show NativeAlt E _ from β (a.act g p)).compContinuousLinearMap (a.translateD g p) = β p at H
  change wedgeCovector (θ.covector (a.act g p)) (β (a.act g p))
      (fun i => a.translateD g p (v i)) = wedgeCovector (θ.covector p) (show NativeAlt E _ from β p) v
  rw [wedgeCovector_apply, wedgeCovector_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [θ.covector_invariant]
  have h := congrArg (fun σ : NativeAlt E k => σ (i.removeNth v)) H
  exact congrArg (fun c : ℝ => (-1 : ℝ)^i.val * (θ.covector p (v i) * c)) h

theorem wedge_insert_horizontal {k : ℕ} (β : Form E M k) (h : a.Horizontal β) :
    a.insert (θ.wedge β) = β := by
  funext p
  exact insert_wedge_horizontal _ _ (θ.covector_normalized p) _ (h p)

def horizontalPart {k : ℕ} (α : Form E M (k+1)) : Form E M (k+1) :=
  α - θ.wedge (a.insert α)

theorem horizontalPart_isHorizontal {k : ℕ} (α : Form E M (k+1)) :
    a.Horizontal (θ.horizontalPart α) := fun p =>
  decomposition_horizontal _ _ (θ.covector_normalized p) _

theorem horizontalPart_invariant {k : ℕ} (α : Form E M (k+1)) (h : a.Invariant α) :
    a.Invariant (θ.horizontalPart α) := by
  intro g
  funext p
  have hα := congrFun (h g) p
  have hβ := congrFun (θ.wedge_invariant _ (a.insert_invariant α h) g) p
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg₂ (· - ·)
    (congrArg (fun γ : NativeAlt E (k+1) => γ v) hα)
    (congrArg (fun γ : NativeAlt E (k+1) => γ v) hβ)

theorem reconstruct {k : ℕ} (α : Form E M (k+1)) :
    θ.horizontalPart α + θ.wedge (a.insert α) = α := by
  simp [horizontalPart]

end NativeCircleConnection

end CannasHarness.Smooth.Ch30CartanPrincipal
