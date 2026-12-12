import CannasHarness.Chapter28ActualAdjustedMomentDerivative
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualEquivariantMomentumInverse

variable {G E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual native local inverse on one invariant open ball, derived from
the Banach inverse theorem and the openness of the invertible derivative
locus. The inverse's actual equivariance holds on its full open target;
neither its smoothness there nor its target invariance is a premise. -/
theorem exists_actualEquivariantMomentumInverse
    (f:E→F) (L:E≃L[ℝ]F) (U:Set E) (hU:IsOpen U) (h0:(0:E)∈U)
    (hf:ContDiffOn ℝ ∞ f U) (hD:HasFDerivAt f L.toContinuousLinearMap 0)
    (ρ:G→E→E) (σ:G→F→F)
    (hNorm:∀g:G,∀x:E,‖ρ g x‖=‖x‖)
    (hEq:∀g:G,∀x∈U,f (ρ g x)=σ g (f x)) :
    ∃ r>0,∃ e:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) E F ∞,
      e.source=ball 0 r ∧ e.source⊆U ∧ (e:E→F)=f ∧
      (∀g:G,∀x∈e.source,ρ g x∈e.source ∧ e (ρ g x)=σ g (e x)) ∧
      (∀g:G,∀y∈e.target,σ g y∈e.target ∧ e.symm (σ g y)=ρ g (e.symm y)) := by
  let O : Set (E→L[ℝ]F) := range (fun T:E≃L[ℝ]F↦T.toContinuousLinearMap)
  let V := U ∩ (fderiv ℝ f) ⁻¹' O
  have hC : ContinuousOn (fderiv ℝ f) U :=
    hf.continuousOn_fderiv_of_isOpen hU (by simp)
  have hV : IsOpen V := hC.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  have h0V : (0:E)∈V := by
    refine ⟨h0,?_⟩
    change fderiv ℝ f 0∈O
    rw [hD.fderiv]
    exact mem_range_self L
  have hAt := hf.contDiffAt (hU.mem_nhds h0)
  let e₀ := hAt.toOpenPartialHomeomorph f hD (by simp)
  have h0e : (0:E)∈e₀.source := hAt.mem_toOpenPartialHomeomorph_source hD (by simp)
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp (e₀.open_source.inter hV) 0 ⟨h0e,h0V⟩
  let B : Set E := ball 0 r
  let e₁ := e₀.restrOpen B isOpen_ball
  have hS : e₁.source=B := by
    rw [e₀.restrOpen_source B isOpen_ball]
    exact inter_eq_right.mpr (fun _ hx↦(hrV hx).1)
  have hSB : e₁.source=ball 0 r := hS
  have he : (e₁:E→F)=f := rfl
  have hSU : e₁.source⊆U := fun _ hx↦(hrV (hSB ▸ hx)).2.1
  have hInv : ContDiffOn ℝ ∞ e₁.symm e₁.target := by
    intro y hy
    have hx := e₁.map_target hy
    have hxU := hSU hx
    obtain ⟨A,hA⟩ := (hrV (hSB ▸ hx)).2.2
    change (A:E→L[ℝ]F)=fderiv ℝ f (e₁.symm y) at hA
    have hA' : HasFDerivAt f (A:E→L[ℝ]F) (e₁.symm y) := by
      rw [hA]
      exact ((hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
    rw [←he] at hA'
    exact (e₁.contDiffAt_symm hy hA'
      (he.symm ▸ hf.contDiffAt (hU.mem_nhds hxU))).contDiffWithinAt
  let e : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) E F ∞ := {
    toPartialEquiv := e₁.toPartialEquiv
    open_source := e₁.open_source
    open_target := e₁.open_target
    contMDiffOn_toFun := (he.symm ▸ hf.mono hSU).contMDiffOn
    contMDiffOn_invFun := hInv.contMDiffOn }
  have hEqF : ∀g:G,∀x∈e₁.source,ρ g x∈e₁.source ∧ e₁ (ρ g x)=σ g (e₁ x) := by
    intro g x hx
    have hMove : ρ g x∈e₁.source := by
      rw [hS] at hx ⊢
      simpa only [B,mem_ball,dist_zero_right,hNorm] using hx
    refine ⟨hMove,?_⟩
    exact hEq g x (hSU hx)
  refine ⟨r,hr,e,hS,hSU,he,hEqF,?_⟩
  intro g y hy
  have hy₁ : y∈e₁.target := hy
  let x := e₁.symm y
  have hx : x∈e₁.source := e₁.map_target hy₁
  have hX := (hEqF g x hx)
  have hy' : e₁ (ρ g x)=σ g y := hX.2.trans (congrArg (σ g) (e₁.right_inv hy₁))
  have hT : σ g y ∈ e₁.target := hy' ▸ e₁.map_source hX.1
  refine ⟨hT,?_⟩
  change e₁.symm (σ g y)=ρ g x
  rw [←hy',e₁.left_inv hX.1]

#print axioms exists_actualEquivariantMomentumInverse
end CannasHarness.Chapter28ActualEquivariantMomentumInverse
