import CannasHarness.CodexAIGCChapter20LegendreEnvelope
import CannasHarness.CodexAIGCChapter20BundleLegendreSmooth
import CannasHarness.CodexAIGCUnnumbered04MixedHessianOmega
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Euler–Lagrange and Hamilton equations in one chart
Cannas da Silva §20.3, PDF 132:b001, the local dynamical equivalence. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set Filter Topology

namespace CannasHarness.Smooth.Ch20Bundle

open Variation.Ch19
open Ch11ContactAnnihilator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "D" => (E →L[ℝ] ℝ)
local notation "IT" => ModelWithCorners.tangent 𝓘(ℝ,E)

/-- Chart position and genuine cotangent coordinate of a native phase point. -/
def phaseCoordinates (p : M) (q : CotangentBundle E M) : CotangentModel E :=
  (chartAt E p q.proj, coordinateCovector p q)

omit [FiniteDimensional ℝ E] in
/-- The actual phase lift in the chart, written as chart Legendre on
position and the within-interval velocity. -/
theorem phaseCoordinates_bundleLegendre_velocityLift
    (F : TangentBundle I M → ℝ) (p : M) (γ : ℝ → M)
    (hfiber : ∀ q : M, Legendre.HessianPositive (fiberLagrangian F q))
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ,ℝ) I ∞ γ (Icc a b))
    (hU : MapsTo γ (Icc a b) (chartAt E p).source) :
    phaseCoordinates p (bundleLegendre F (velocityLift (E := E) γ a b t)) =
      chartLegendre F p ((chartAt E p ∘ γ) t, derivWithin (chartAt E p ∘ γ) (Icc a b) t) := by
  let v := velocityLift (E := E) γ a b t
  have hc : phaseCoordinates p (bundleLegendre F v) = chartLegendre F p (chartVelocity p v) :=
    Prod.ext rfl (coordinateCovector_bundleLegendre F p v (hU ht)
      ((hfiber _).1.differentiable (by simp) _))
  rw [chartVelocity_velocityLift p γ hab ht hγ hU] at hc
  exact hc

/-- Coordinate equation using the genuine canonical alternating form
on the cotangent model. -/
def ChartHamiltonEquation (H : CotangentModel E → ℝ) (ρ : ℝ → CotangentModel E)
    (t : ℝ) : Prop :=
  ∀ u : CotangentModel E, generatingCoordinateOmega E ![deriv ρ t,u] = fderiv ℝ H (ρ t) u

/-- Checked local dynamical comparison for the coordinate Legendre lift,
with actual time derivatives, not an abstract derivative data record. -/
theorem chartHamiltonEquation_iff_eulerLagrangeAt
    (F : TangentBundle I M → ℝ) (p : M) (x : ℝ → E)
    (hF : ContMDiff IT 𝓘(ℝ,ℝ) ∞ F)
    (hfiber : ∀ q : M, Legendre.HessianPositive (fiberLagrangian F q))
    (a b t : ℝ) (ht : t ∈ Ioo a b) (hx : ContDiffOn ℝ ∞ x (Icc a b))
    (hU : MapsTo x (Icc a b) (chartAt E p).target) :
    let v := fun s ↦ derivWithin x (Icc a b) s
    let ρ := fun s ↦ chartLegendre F p (x s, v s)
    ChartHamiltonEquation (chartHamiltonian F p) ρ t ↔
      ∀ u : E,
        positionDerivative (chartLagrangian F p) (x t) (v t) u =
          derivWithin (fun s ↦ (ρ s).2 u) (Icc a b) t := by
  dsimp only
  let v := fun s ↦ derivWithin x (Icc a b) s
  let ρ := fun s ↦ chartLegendre F p (x s, v s)
  let ξ : ℝ → D := fun s ↦ (ρ s).2
  have hnhds : Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hm : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hxd : DifferentiableAt ℝ x t := ((hx t hm).contDiffAt hnhds).differentiableAt (by simp)
  have hvel : ContDiffOn ℝ ∞ v (Icc a b) := by
    have hh := hx.fderivWithin (m := ∞) (uniqueDiffOn_Icc (ht.1.trans ht.2)) (by simp)
    exact hh.clm_apply contDiffOn_const
  have hz : (x t, v t) ∈ (chartAt E p).target ×ˢ (univ : Set E) := ⟨hU hm, mem_univ _⟩
  have ho : IsOpen ((chartAt E p).target ×ˢ (univ : Set E)) :=
    (chartAt E p).open_target.prod isOpen_univ
  have hchart := ((chartLegendre_contDiffOn F hF p) _ hz).contDiffAt (ho.mem_nhds hz)
  have hρ : DifferentiableAt ℝ ρ t := by
    change DifferentiableAt ℝ (chartLegendre F p ∘ fun s ↦ (x s, v s)) t
    exact (hchart.differentiableAt (by simp)).comp t
      (hxd.prodMk (((hvel t hm).contDiffAt hnhds).differentiableAt (by simp)))
  have hξ : DifferentiableAt ℝ ξ t := differentiable_snd.differentiableAt.comp t hρ
  have hcomp : deriv ρ t = (v t, deriv ξ t) := by
    have he := (hxd.hasDerivAt.prodMk hξ.hasDerivAt).deriv
    change deriv ρ t = (deriv x t, deriv ξ t) at he
    rw [show v t = deriv x t from derivWithin_of_mem_nhds hnhds]
    exact he
  have heval (u : E) : derivWithin (fun s ↦ ξ s u) (Icc a b) t = deriv ξ t u := by
    rw [derivWithin_of_mem_nhds hnhds]
    exact (((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt).comp_hasDerivAt t hξ.hasDerivAt).deriv
  change ChartHamiltonEquation (chartHamiltonian F p) ρ t ↔
    ∀ u : E, positionDerivative (chartLagrangian F p) (x t) (v t) u =
      derivWithin (fun s ↦ ξ s u) (Icc a b) t
  simp only [heval]
  unfold ChartHamiltonEquation
  rw [hcomp]
  simp only [generatingCoordinateOmega_eval]
  constructor
  · intro hh u
    have hh' := hh (u, 0)
    change (0 : D) (v t) - deriv ξ t u = fderiv ℝ (chartHamiltonian F p)
      (chartLegendre F p (x t, v t)) (u, 0) at hh'
    rw [chartHamiltonian_fderiv_at_Legendre F hF hfiber p _ (hU hm)] at hh'
    simpa using (congrArg Neg.neg hh').symm
  · intro hh u
    change u.2 (v t) - deriv ξ t u.1 =
      fderiv ℝ (chartHamiltonian F p) (chartLegendre F p (x t, v t)) u
    rw [chartHamiltonian_fderiv_at_Legendre F hF hfiber p _ (hU hm), ← hh]

/-- Along an actual manifold path in one chart, the coordinate expression
of its actual bundle Legendre lift solves Hamilton's equations at every
interior time exactly when the existing coordinate Euler–Lagrange
predicate holds. No global change-of-chart theorem is invoked here. -/
theorem chartHamiltonEquation_iff_eulerLagrangeOn_native
    (F : TangentBundle I M → ℝ) (p : M) (γ : ℝ → M)
    (hF : ContMDiff IT 𝓘(ℝ,ℝ) ∞ F)
    (hfiber : ∀ q : M, Legendre.HessianPositive (fiberLagrangian F q))
    {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ,ℝ) I ∞ γ (Icc a b))
    (hU : MapsTo γ (Icc a b) (chartAt E p).source) :
    (∀ t ∈ Ioo a b, ChartHamiltonEquation (chartHamiltonian F p)
      (fun s ↦ phaseCoordinates p (bundleLegendre F (velocityLift (E := E) γ a b s))) t) ↔
    Variation.EulerLagrangeOn (chartLagrangian F p) (chartAt E p ∘ γ) a b := by
  let x := chartAt E p ∘ γ
  let v := fun s ↦ derivWithin x (Icc a b) s
  let ρ := fun s ↦ chartLegendre F p (x s, v s)
  let q := fun s ↦ phaseCoordinates p (bundleLegendre F (velocityLift (E := E) γ a b s))
  have hx₀ : ContMDiffOn I I ∞ (chartAt E p) (chartAt E p).source := contMDiffOn_chart
  have hx : ContDiffOn ℝ ∞ x (Icc a b) := (hx₀.comp hγ hU).contDiffOn
  have hU' : MapsTo x (Icc a b) (chartAt E p).target :=
    fun s hs ↦ (chartAt E p).map_source (hU hs)
  have he : EqOn q ρ (Icc a b) :=
    fun s hs ↦ phaseCoordinates_bundleLegendre_velocityLift F p γ hfiber hab hs hγ hU
  have hh (t : ℝ) (ht : t ∈ Ioo a b) :
      ChartHamiltonEquation (chartHamiltonian F p) q t ↔
        ChartHamiltonEquation (chartHamiltonian F p) ρ t := by
    have hn : q =ᶠ[nhds t] ρ := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact he hs
    unfold ChartHamiltonEquation
    rw [hn.deriv_eq, hn.eq_of_nhds]
  unfold Variation.EulerLagrangeOn
  change (∀ t ∈ Ioo a b, ChartHamiltonEquation (chartHamiltonian F p) q t) ↔ _
  apply forall₂_congr
  intro t ht
  exact (hh t ht).trans (chartHamiltonEquation_iff_eulerLagrangeAt F p x hF hfiber a b t ht hx hU')

#print axioms chartHamiltonEquation_iff_eulerLagrangeOn_native
#print axioms phaseCoordinates_bundleLegendre_velocityLift
#print axioms chartHamiltonEquation_iff_eulerLagrangeAt
end CannasHarness.Smooth.Ch20Bundle
