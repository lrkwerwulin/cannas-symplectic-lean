import CannasHarness.Chapter06NativePullbackCalculus

/-! Full author-corrected original Proposition6.4, arbitrary form degree.
The Lie derivative at time t is the derivative of rho_s composed rho_t^{-1}
at s=t, as in the author's 2022 website erratum (p2, print36 lines9/13).
No proof under the incorrect literal time-zero definition is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06TimeDependentPullback
open Ch06PullbackCalculus

theorem bounded_map_deriv {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) (f : ℝ → A) (t : ℝ) (hf : DifferentiableAt ℝ f t) :
    deriv (fun s : ℝ => L (f s)) t=L (deriv f t) := by
  have H := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := A) (E := B)
    (f := f) (l := L) t L.hasFDerivAt hf.hasDerivAt
  exact H.deriv

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {k : ℕ}

/-- The coefficient-time partial derivative commutes with the genuine
fixed pullback by the actual rho_t diffeomorphism. -/
theorem partial_form_time (ρ : Isotopy E M) (α : ℝ → Form E M k)
    (hα : Form.IsSmoothFamily α univ) (x : M) (t : ℝ) :
    deriv (fun s : ℝ => twoTimePullback ρ α x (t,s)) t=
      (Form.pullback (E := E) (F := E) (ρ.atTime t) (formTimeDerivative α t)) x := by
  let p := ρ.atTime t x
  let L : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (mfderiv IE IE (ρ.atTime t) x)
  exact bounded_map_deriv L (fun s : ℝ => α s p) t (fixed_point_time_differentiable α hα p t)

/-- The moving-map partial derivative is the ACTUAL recentered current-time
Lie derivative, pulled back by rho_t; no group law is required. -/
theorem partial_lie_time (ρ : Isotopy E M) (α : ℝ → Form E M k)
    (hα : Form.IsSmoothFamily α univ) (x : M) (t : ℝ) :
    deriv (fun s : ℝ => twoTimePullback ρ α x (s,t)) t=
      (Form.pullback (E := E) (F := E) (ρ.atTime t) (lieDerivativeAtTime ρ t (α t))) x := by
  let φ := ρ.atTime t
  let p := φ x
  let β : ℝ → Form E M k := fun s => Form.pullback (E := E) (F := E) (ρ.atTime s) (α t)
  let γ : ℝ → Form E M k := fun s =>
    Form.pullback (E := E) (F := E) (fun q : M => ρ.atTime s (φ.symm q)) (α t)
  let C : ℝ → E [⋀^Fin k]→L[ℝ] ℝ := fun s => γ s p
  let L : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (mfderiv IE IE φ x)
  let R : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (mfderiv IE IE φ.symm p)
  have hγ (s : ℝ) : γ s=Form.pullback (E := E) (F := E) φ.symm (β s) :=
    (pullback_comp (α t) φ.symm (ρ.atTime s)
      (φ.symm.contMDiff.mdifferentiable (by simp))
      ((ρ.atTime s).contMDiff.mdifferentiable (by simp))).symm
  have hR (s : ℝ) : C s=R (twoTimePullback ρ α x (s,t)) := by
    change γ s p=(β s x).compContinuousLinearMap (mfderiv IE IE φ.symm p)
    rw [hγ s]
    change (β s (φ.symm p)).compContinuousLinearMap (mfderiv IE IE φ.symm p)=_
    rw [show φ.symm p=x from φ.symm_apply_apply x]
  have hL (s : ℝ) : L (C s)=twoTimePullback ρ α x (s,t) := by
    have H := congrFun (pullback_inverse (β s) φ) x
    rw [←hγ s] at H
    exact H
  have hB : DifferentiableAt ℝ (fun s : ℝ => twoTimePullback ρ α x (s,t)) t :=
    DifferentiableAt.comp (f := fun s : ℝ => (s,t)) (g := twoTimePullback ρ α x) t
      (twoTimePullback_differentiableAt ρ α hα x t t)
      (differentiableAt_id.prodMk (differentiableAt_const t))
  have hC : DifferentiableAt ℝ C t := by
    have H : DifferentiableAt ℝ (fun s : ℝ => R (twoTimePullback ρ α x (s,t))) t :=
      R.differentiableAt.comp t hB
    have he : C=(fun s : ℝ => R (twoTimePullback ρ α x (s,t))) := funext hR
    rw [←he] at H
    exact H
  have H := bounded_map_deriv L C t hC
  have he : (fun s : ℝ => L (C s))=(fun s : ℝ => twoTimePullback ρ α x (s,t)) := funext hL
  rw [he] at H
  exact H

/-- Full native Proposition6.4 for EVERY degree k, under the author's
corrected current-time transport convention, with actual smooth isotopy. -/
theorem proposition_6_4 (ρ : Isotopy E M) (α : ℝ → Form E M k) :
    derivativeOfTimeDependentPullbackStatement ρ α := by
  intro hα t
  funext x
  let L : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (mfderiv IE IE (ρ.atTime t) x)
  have H := deriv_diagonal_eq_partials (twoTimePullback ρ α x) t
    (twoTimePullback_differentiableAt ρ α hα x t t)
  rw [partial_lie_time ρ α hα x t,partial_form_time ρ α hα x t] at H
  change deriv (fun s : ℝ => twoTimePullback ρ α x (s,s)) t=
    L (lieDerivativeAtTime ρ t (α t) (ρ.atTime t x)+formTimeDerivative α t (ρ.atTime t x))
  rw [map_add]
  exact H

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- At time zero, rho_0=id makes the author's corrected convention agree
with the ordinary flow-at-zero derivative. This is not an all-time claim
for the uncorrected printed time-dependent definition. -/
theorem corrected_lie_zero_eq_flow (ρ : Isotopy E M) (α : Form E M k) :
    lieDerivativeAtTime ρ 0 α=lieDerivativeByFlow ρ α := by
  have hi (p : M) : (ρ.atTime 0).symm p=p := by
    calc
      (ρ.atTime 0).symm p=ρ.atTime 0 ((ρ.atTime 0).symm p) := (ρ.starts _).symm
      _=p := (ρ.atTime 0).apply_symm_apply p
  have hF : (fun s : ℝ => Form.pullback (E := E) (F := E)
      (fun p : M => ρ.atTime s ((ρ.atTime 0).symm p)) α)=
      (fun s : ℝ => Form.pullback (E := E) (F := E) (ρ.atTime s) α) := by
    funext s
    have he : (fun p : M => ρ.atTime s ((ρ.atTime 0).symm p))=ρ.atTime s := by
      funext p
      rw [hi]
    rw [he]
  exact congrArg (fun β : ℝ → Form E M k => formTimeDerivative β 0) hF

#print axioms partial_form_time
#print axioms partial_lie_time
#print axioms proposition_6_4
#print axioms corrected_lie_zero_eq_flow
end CannasHarness.Smooth.Ch06TimeDependentPullback
