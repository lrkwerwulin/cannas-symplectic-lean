import CannasHarness.Chapter28ActualLocalNativeComparisonClosed

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualMixedComparisonSectionJets
open CannasHarness.Smooth

variable {L D E Y M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Group L] [TopologicalSpace L] [ChartedSpace D L] [LieGroup 𝓘(ℝ,D) ∞ L]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "X" => (L×Y)
local notation "V" => (D×Y)
local notation "Iₗ" => 𝓘(ℝ,D)
local notation "Iᵧ" => 𝓘(ℝ,Y)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance mixedAtlas : ChartedSpace V X := prodChartedSpace D L Y Y

/-- Genuine right translation on the unchanged native angular
group, with the actual differentiable inverse. -/
def actualNativeAngularRightTranslation (t:L) : Diffeomorph Iₗ Iₗ L L ∞ where
  toEquiv := ⟨(fun l↦l*t),(fun l↦l*t⁻¹),
    (by intro l; change (l*t)*t⁻¹=l; rw [mul_assoc,mul_inv_cancel,mul_one]),
    (by intro l; change (l*t⁻¹)*t=l; rw [mul_assoc,inv_mul_cancel,mul_one])⟩
  contMDiff_toFun := contMDiff_id.mul contMDiff_const
  contMDiff_invFun := contMDiff_id.mul contMDiff_const

/-- All angular tangent directions at every actual mixed-chart
point are genuine fundamental velocities of the group action.
No point need lie on the zero section or regular stratum. -/
theorem actualNativeMixedChart_angular_jet_range
    (ψ:SmoothAction D L E M) (e:PartialDiffeomorph Iₓ Iₘ X M ∞)
    (t:L) (y:Y) (hy:(t,y)∈e.source)
    (hOrb:∀l:L,e (l*t,y)=ψ.action l (e (t,y))) (u:D) :
    ∃v:D,(mfderiv Iₓ Iₘ (e:X→M) (t,y):V→L[ℝ]E) (u,0)=ψ.fundamental v (e (t,y)) := by
  let j : L→X := fun l↦(l,y)
  let a : L→M := (e:X→M) ∘ j
  let σ : Diffeomorph Iₗ Iₗ L L ∞ := actualNativeAngularRightTranslation t
  let d : D≃L[ℝ]D := σ.mfderivToContinuousLinearEquiv (by simp : (∞:ℕ∞ω)≠0) (1:L)
  obtain ⟨v,hv⟩ := d.surjective u
  let m : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) (t,y)
  have hj : ContMDiff Iₗ Iₓ ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have hJ : (mfderiv Iₗ Iₓ j t:D→L[ℝ]V)=ContinuousLinearMap.inl ℝ D Y := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_prod_left
  have hm := e.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0) hy
  have ha : MDifferentiableAt Iₗ Iₘ a t := hm.comp t (hj.mdifferentiableAt (by simp))
  have he : (mfderiv Iₗ Iₘ a t:D→L[ℝ]E)=m.comp (ContinuousLinearMap.inl ℝ D Y) :=
    (mfderiv_comp t hm (hj.mdifferentiableAt (by simp))).trans
      (congrArg (fun U:D→L[ℝ]V↦m.comp U) hJ)
  have hσ : σ (1:L)=t := one_mul t
  have hcomp : (mfderiv Iₗ Iₘ (a ∘ (σ:L→L)) (1:L):D→L[ℝ]E)=
      (mfderiv Iₗ Iₘ a (σ (1:L)):D→L[ℝ]E).comp d.toContinuousLinearMap :=
    mfderiv_comp 1 (hσ.symm ▸ ha) (σ.contMDiff.mdifferentiableAt (by simp))
  let J : L→D→L[ℝ]E := fun x↦(mfderiv Iₗ Iₘ a x:D→L[ℝ]E).comp d.toContinuousLinearMap
  have hmid : J (σ (1:L))=J t := congrArg J hσ
  have heq : a ∘ (σ:L→L)=fun l↦ψ.action l (e (t,y)) := funext hOrb
  let R : (L→M)→(D→L[ℝ]E) := fun f↦mfderiv Iₗ Iₘ f (1:L)
  have hp := congrArg (fun U:D→L[ℝ]E↦U v)
    ((congrArg R heq).symm.trans (hcomp.trans hmid))
  change ψ.fundamental v (e (t,y))=(mfderiv Iₗ Iₘ a t:D→L[ℝ]E) (d v) at hp
  rw [hv] at hp
  exact ⟨v,((congrArg (fun U:D→L[ℝ]E↦U u) he).symm.trans hp.symm)⟩

omit [LieGroup 𝓘(ℝ,D) ∞ L] [Group L] in
/-- The true transverse part of the actual product chart jet
is the derivative of the unchanged fixed-angle section. -/
theorem actualNativeMixedChart_fiber_jet
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (t:L) (y:Y) (hy:(t,y)∈e.source) (v:Y) :
    (mfderiv Iᵧ Iₘ (fun w:Y↦e (t,w)) y:Y→L[ℝ]E) v=
      (mfderiv Iₓ Iₘ (e:X→M) (t,y):V→L[ℝ]E) (0,v) := by
  let j : Y→X := fun y↦(t,y)
  have hj : ContMDiff Iᵧ Iₓ ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  have hJ : (mfderiv Iᵧ Iₓ j y:Y→L[ℝ]V)=ContinuousLinearMap.inr ℝ D Y := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_prod_right
  have hm := e.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0) hy
  have h := congrArg (fun U:Y→L[ℝ]E↦U v) (mfderiv_comp y hm (hj.mdifferentiableAt (by simp)))
  change _=(mfderiv Iₓ Iₘ (e:X→M) (t,y):V→L[ℝ]E) ((mfderiv Iᵧ Iₓ j y:Y→L[ℝ]V) v) at h
  rw [hJ] at h
  exact h

end CannasHarness.Chapter28ActualMixedComparisonSectionJets
