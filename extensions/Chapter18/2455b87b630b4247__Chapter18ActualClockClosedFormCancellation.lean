import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-! A closed actual two-form on a spacetime cylinder with spatial
exact clock insertion has constant horizontal evaluation. This
derives the evolution rather than assuming Cartan's identity.
The cancellation is the actual symmetry of the second derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff BigOperators
namespace CannasHarness.Smooth.Ch18ActualFlowPreservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Z" => (ℝ×E)
local notation "Two" => (Z [⋀^Fin 2]→L[ℝ]ℝ)
local notation "clock" => ((1,0) : Z)
local notation "xslot" => (fun u : E => ((0,u) : Z))

/-- Exact expansion on the three selected tangent slots. -/
theorem actual_spacetime_exterior_on_clock_and_spatial
    (A : Z→Two) (q : Z) (hA : DifferentiableAt ℝ A q) (u v : E) :
    extDeriv A q ![clock,xslot u,xslot v] =
      fderiv ℝ (fun z => A z ![xslot u,xslot v]) q clock -
      fderiv ℝ (fun z => A z ![clock,xslot v]) q (xslot u) +
      fderiv ℝ (fun z => A z ![clock,xslot u]) q (xslot v) := by
  rw [extDeriv_apply hA,Fin.sum_univ_three]
  have h0 : (0:Fin 3).removeNth (![clock,xslot u,xslot v] : Fin 3→Z) = ![xslot u,xslot v] := by
    funext i
    fin_cases i <;> rfl
  have h1 : (1:Fin 3).removeNth (![clock,xslot u,xslot v] : Fin 3→Z) = ![clock,xslot v] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (2:Fin 3).removeNth (![clock,xslot u,xslot v] : Fin 3→Z) = ![clock,xslot u] := by
    funext i
    fin_cases i <;> rfl
  simp only [h0,h1,h2,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one,pow_two,neg_one_mul,neg_neg,
    one_smul,neg_smul,sub_eq_add_neg]
  rfl

private theorem actual_derivative_of_scalar_covector_eval (K : Z→ℝ) (q a b : Z)
    (hK : ContDiffAt ℝ ∞ K q) :
    fderiv ℝ (fun z => fderiv ℝ K z b) q a = fderiv ℝ (fderiv ℝ K) q a b := by
  let L : (Z→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ b
  have hD : DifferentiableAt ℝ (fderiv ℝ K) q :=
    (hK.fderiv_right (m:=1) (by
      exact (WithTop.coe_le_coe.mpr (show (1:ENat)+1 ≤ ⊤ from le_top)))).differentiableAt one_ne_zero
  have h := (L.hasFDerivAt.comp q hD.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h a

theorem actual_spacetime_closed_exact_clock_zero_temporal_derivative
    (A : Z→Two) (K : Z→ℝ) (U : Set Z) (hU : IsOpen U)
    (hA : ∀ q∈U, DifferentiableAt ℝ A q)
    (hC : ∀ q∈U, extDeriv A q=0)
    (hK : ∀ q∈U, ContDiffAt ℝ ∞ K q)
    (hClock : ∀ q∈U, ∀ b : E, A q ![clock,xslot b]=fderiv ℝ K q (xslot b))
    (t : ℝ) (x u v : E) (hx : (t,x)∈U) :
    HasDerivAt (fun r : ℝ => A (r,x) ![xslot u,xslot v]) 0 t := by
  let q : Z := (t,x)
  have step (b : E) :
      (fun z => A z ![clock,xslot b]) =ᶠ[𝓝 q] (fun z => fderiv ℝ K z (xslot b)) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact hClock z hz b
  have hs := (hK q hx).isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  have h := actual_spacetime_exterior_on_clock_and_spatial A q (hA q hx) u v
  rw [hC q hx,(step v).fderiv_eq,(step u).fderiv_eq,
    actual_derivative_of_scalar_covector_eval K q (xslot u) (xslot v) (hK q hx),
    actual_derivative_of_scalar_covector_eval K q (xslot v) (xslot u) (hK q hx),
    hs (xslot u) (xslot v)] at h
  change (0 : ℝ) = _ at h
  have hz : fderiv ℝ (fun z => A z ![xslot u,xslot v]) q clock=0 := by linarith
  let j : ℝ→Z := fun r => (r,x)
  have hj : HasDerivAt j clock t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hD : DifferentiableAt ℝ (fun z => A z ![xslot u,xslot v]) q :=
    (ContinuousAlternatingMap.apply ℝ Z ℝ (![xslot u,xslot v] : Fin 2→Z)).differentiableAt.comp q (hA q hx)
  have H := hD.hasFDerivAt.comp_hasDerivAt t hj
  change HasDerivAt (fun r : ℝ => A (r,x) ![xslot u,xslot v])
    (fderiv ℝ (fun z => A z ![xslot u,xslot v]) q clock) t at H
  rwa [hz] at H

#print axioms actual_spacetime_exterior_on_clock_and_spatial
#print axioms actual_spacetime_closed_exact_clock_zero_temporal_derivative
end CannasHarness.Smooth.Ch18ActualFlowPreservation
