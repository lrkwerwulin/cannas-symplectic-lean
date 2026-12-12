import CannasHarness.Chapter28ActualMarkedHamiltonianPairing

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMomentRestrictionAlongTorus
open CannasHarness.Smooth

variable {T G M D Dg E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Dg] [NormedSpace ℝ Dg]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup T] [TopologicalSpace T] [ChartedSpace D T]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace Dg G]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₜ" => 𝓘(ℝ,D)
local notation "Iɢ" => 𝓘(ℝ,Dg)
local notation "Iₘ" => 𝓘(ℝ,E)

/-- The literal original action along a smooth marked torus
homomorphism. The resulting action is jointly native smooth. -/
def actualMomentRestrictedAction
    (rT:T→*G) (hr:ContMDiff Iₜ Iɢ ∞ rT) (ψ:SmoothAction Dg G E M) :
    SmoothAction D T E M where
  action t p := ψ.action (rT t) p
  one p := by rw [map_one,ψ.one]
  mul t s p := by rw [map_mul,ψ.mul]
  smooth := ψ.smooth.comp ((hr.comp contMDiff_fst).prodMk contMDiff_snd)

/-- Evaluation of preservation at the actual native derivative. -/
theorem actualSmoothAction_element_contMDiff (ψ:SmoothAction Dg G E M) (g:G) :
    ContMDiff Iₘ Iₘ ∞ (ψ.action g) :=
  ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)

theorem actualSmoothAction_preservesEval₂
    (ψ:SmoothAction Dg G E M) (η:Form E M 2)
    (hη:∀g:G,η.pullback (ψ.action g)=η) (g:G) (p:M) (u v:E) :
    let d : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action g) p
    Form.eval₂ η (ψ.action g p) (d u) (d v)=Form.eval₂ η p u v := by
  let d : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action g) p
  have h := congrArg (fun f:Form E M 2↦f p ![u,v]) (hη g)
  change η (ψ.action g p) (d ∘ ![u,v])=η p ![u,v] at h
  change η (ψ.action g p) ![d u,d v]=η p ![u,v]
  have he : d ∘ ![u,v]=![d u,d v] := by funext i; fin_cases i <;> rfl
  exact (congrArg (η (ψ.action g p)) he).symm.trans h

/-- The native fundamental field of the restricted action uses
the real derivative of the actual group homomorphism. -/
theorem actualMomentRestrictedAction_fundamental
    (rT:T→*G) (hr:ContMDiff Iₜ Iɢ ∞ rT) (ψ:SmoothAction Dg G E M)
    (u:D) (p:M) :
    (actualMomentRestrictedAction rT hr ψ).fundamental u p=
      ψ.fundamental ((mfderiv Iₜ Iɢ rT (1:T):D→L[ℝ]Dg) u) p := by
  let g : G→M := fun a↦ψ.action a p
  have hg : ContMDiff Iɢ Iₘ ∞ g :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hh := mfderiv_comp (1:T)
    ((hg (rT 1)).mdifferentiableAt (by simp)) ((hr 1).mdifferentiableAt (by simp))
  have he := congrArg (fun A:D→L[ℝ]E↦A u) hh
  rw [map_one] at he
  exact he

section Abelian
variable {A K : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [CommGroup K] [TopologicalSpace K] [ChartedSpace A K]

theorem actualAbelianAdjointAtOne_apply (g:K) (u:A) : (adjointAtOne g u:A)=u := by
  have h : (fun x:K↦g*x*g⁻¹)=id := by
    funext x
    change g*x*g⁻¹=x
    rw [mul_comm g x,mul_assoc,mul_inv_cancel,mul_one]
  unfold adjointAtOne
  rw [h,mfderiv_id]
  rfl
end Abelian

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The literal moment map on the same manifold is restricted
by the actual derivative of the marked torus homomorphism.
Smoothness, signed Hamiltonian equation and equivariance all
hold without specifying a replacement moment equation. -/
theorem actualMomentRestrictionAlongTorus
    (rT:T→*G) (hr:ContMDiff Iₜ Iɢ ∞ rT)
    (ψ:SmoothAction Dg G E M) (η:SymplecticForm E M)
    (μ:M→Dg→L[ℝ]ℝ) (hμ:IsMomentMap ψ η μ) :
    IsMomentMap (actualMomentRestrictedAction rT hr ψ) η
      (fun p↦(μ p).comp (mfderiv Iₜ Iɢ rT (1:T))) := by
  let J : D→L[ℝ]Dg := mfderiv Iₜ Iɢ rT (1:T)
  have hJ : ContDiff ℝ ∞ (fun ξ:Dg→L[ℝ]ℝ↦ξ.comp J) :=
    ((ContinuousLinearMap.compL ℝ D Dg ℝ).flip J).contDiff
  constructor
  · exact hJ.contMDiff.comp hμ.smooth
  · intro u p v
    change (mfderiv Iₘ 𝓘(ℝ,ℝ) (fun q:M↦μ q (J u)) p:E→L[ℝ]ℝ) v=
      Form.eval₂ η.form p ((actualMomentRestrictedAction rT hr ψ).fundamental u p) v
    rw [actualMomentRestrictedAction_fundamental]
    exact hμ.hamiltonian (J u) p v
  · intro a p u
    change μ (ψ.action (rT a) p) (J u)=μ p (J (adjointAtOne a⁻¹ u))
    rw [actualAbelianAdjointAtOne_apply]
    exact (hμ.equivariant (rT a) p (J u)).trans
      (congrArg (μ p) (actualAbelianAdjointAtOne_apply (rT a)⁻¹ (J u)))

end CannasHarness.Chapter28ActualMomentRestrictionAlongTorus
