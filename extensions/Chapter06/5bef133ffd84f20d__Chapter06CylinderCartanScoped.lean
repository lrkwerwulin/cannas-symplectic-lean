import CannasHarness.Chapter16LocalExteriorCalculus
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-! Exact narrow reuse of the historical all-degree cylinder exterior
splitting from CodexAIGCChapter26CylinderCartan (SHA145a2e82...).
No invariant-group, homotopy integration, or new numbered credit. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set Filter Topology
namespace CannasHarness.Smooth.Ch06CylinderCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "ιE" => ContinuousLinearMap.inr ℝ ℝ E

/-- Purely spatial restriction of a form on the real cylinder. -/
def cylinderHorizontal {k : ℕ} (A : ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] ℝ)
    (t : ℝ) (x : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  (A (t,x)).compContinuousLinearMap ιE

/-- Insert the positive time tangent first, then restrict all remaining
arguments to the spatial directions. -/
def cylinderVertical {k : ℕ} (A : ℝ × E → (ℝ × E) [⋀^Fin (k+1)]→L[ℝ] ℝ)
    (t : ℝ) (x : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  ((A (t,x)).curryLeft (1,0)).compContinuousLinearMap ιE

private theorem remove_succ_cons {F : Type*} {k : ℕ} (i : Fin (k+1)) (q : F)
    (v : Fin (k+1) → F) :
    @Fin.removeNth (k+1) (fun _ => F) i.succ (Fin.cons q v) = @Fin.cons k (fun _ => F) q (i.removeNth v) := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [Fin.removeNth_apply]
  · simp [Fin.removeNth_apply, Fin.succ_succAbove_succ]

/-- The precise time/spatial split, with both signs fixed by insertion of
the time tangent in slot zero. No closedness or integrability is assumed. -/
theorem cylinder_extDeriv_split {k : ℕ}
    (A : ℝ × E → (ℝ × E) [⋀^Fin (k+1)]→L[ℝ] ℝ) (t : ℝ) (x : E)
    (hA : DifferentiableAt ℝ A (t,x))
    (hB : DifferentiableAt ℝ (cylinderVertical A t) x) (v : Fin (k+1) → E) :
    extDeriv A (t,x) (Fin.cons (1,0) (ιE ∘ v)) =
      deriv (fun s => cylinderHorizontal A s x v) t -
        extDeriv (cylinderVertical A t) x v := by
  rw [extDeriv_apply hA, Fin.sum_univ_succ, extDeriv_apply hB]
  have ht : fderiv ℝ (fun z => A z (ιE ∘ v)) (t,x) (1,0) =
      deriv (fun s => cylinderHorizontal A s x v) t := by
    let j : ℝ → ℝ × E := fun s => (s,x)
    have hj : HasDerivAt j ((1,0) : ℝ × E) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hd : DifferentiableAt ℝ (fun z => A z (ιE ∘ v)) (j t) :=
      ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ (ιE ∘ v) |>.differentiableAt.comp (j t) hA
    exact (hd.hasFDerivAt.comp_hasDerivAt t hj).deriv.symm
  have hx (i : Fin (k+1)) :
      fderiv ℝ (fun z => A z (Fin.cons (1,0) (ιE ∘ i.removeNth v))) (t,x) ((0,v i) : ℝ × E) =
        fderiv ℝ (fun y => cylinderVertical A t y (i.removeNth v)) x (v i) := by
    let j : E → ℝ × E := fun y => (t,y)
    have hj : HasFDerivAt j ιE x := (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    let b : Fin (k+1) → ℝ × E := Fin.cons ((1,0) : ℝ × E) (ιE ∘ i.removeNth v)
    have hd : DifferentiableAt ℝ (fun z => A z b) (j x) :=
      ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ b |>.differentiableAt.comp (j x) hA
    have h := (hd.hasFDerivAt.comp x hj).fderiv
    exact (DFunLike.congr_fun h (v i)).symm
  have hv (i : Fin (k+1)) : i.removeNth (ιE ∘ v) = ιE ∘ i.removeNth v := rfl
  simp only [Fin.removeNth_zero,Fin.tail_cons,Fin.cons_zero,Fin.val_zero,pow_zero,one_smul,ht,
    remove_succ_cons, hv, Fin.cons_succ]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.val_succ,pow_succ]
  simp [Function.comp_apply, ContinuousLinearMap.inr_apply, hx]


#print axioms cylinder_extDeriv_split
end CannasHarness.Smooth.Ch06CylinderCalculus
