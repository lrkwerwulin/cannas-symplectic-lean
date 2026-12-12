import CannasHarness.Chapter11ViterboActualPositiveEnergyBand
import CannasHarness.Chapter11ViterboActualQuadraticTailGradient
import Mathlib.Analysis.ODE.ExistUnique

/-! Genuine full-line solutions of a C¹ autonomous vector field
cannot be nonconstant and stop. The ordinary local uniqueness
property gives a clopen constant-position set for any zero of the
velocity. A Hamiltonian solution additionally stays in one energy
fiber on the entire line. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualNonstationaryHamiltonian
open Ch11ViterboActualPositiveEnergyBand Ch11ViterboActualQuadraticTailGradient
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_viterbo_nonconstant_autonomous_trajectory_ne_stationary
    {V : E→E} (hV : ContDiff ℝ 1 V) {γ : ℝ→E}
    (hγ : ∀t,HasDerivAt γ (V (γ t)) t) (hNon : ∃t,γ t≠γ 0) :
    ∀t,V (γ t)≠0 := by
  intro t ht
  let A : Set ℝ := {s | γ s=γ t}
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun s=>(hγ s).continuousAt
  have hClosed : IsClosed A := isClosed_eq hc continuous_const
  have hOpen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    change γ s=γ t at hs
    obtain ⟨K,U,hU,hLip⟩ := (hV.contDiffAt (x:=γ t)).exists_lipschitzOnWith
    have hU' : U∈𝓝 (γ s) := by rwa [hs]
    have hγU : ∀ᶠ w in 𝓝 s,γ w∈U := hc.continuousAt.preimage_mem_nhds hU'
    let c : ℝ→E := fun _=>γ t
    have hcD (w : ℝ) : HasDerivAt c (V (c w)) w := by
      change HasDerivAt c (V (γ t)) w
      rw [ht]
      exact hasDerivAt_const w (γ t)
    have h0 : c s∈U := mem_of_mem_nhds hU
    have hEq : γ=ᶠ[𝓝 s] c :=
      ODE_solution_unique_of_eventually (v:=fun _=>V) (s:=fun _=>U) (K:=K)
        (Filter.Eventually.of_forall fun _=>hLip)
        (hγU.mono fun w hw=>⟨hγ w,hw⟩)
        (Filter.Eventually.of_forall fun w=>⟨hcD w,h0⟩) hs
    exact hEq
  have hAll : A=univ := (show IsClopen A from ⟨hClosed,hOpen⟩).eq_univ ⟨t,rfl⟩
  have hAt (w : ℝ) : γ w=γ t := by change w∈A; rw [hAll]; trivial
  obtain ⟨w,hw⟩ := hNon
  exact hw ((hAt w).trans (hAt 0).symm)

end CannasHarness.Smooth.Ch11ViterboActualNonstationaryHamiltonian

namespace CannasHarness.Smooth.Ch11ViterboActualNonstationaryHamiltonian
open Ch11ViterboActualPositiveEnergyBand Ch11ViterboActualQuadraticTailGradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actual_viterbo_gradient_trajectory_energy_and_regularity
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (g : E→ℝ) (hg : ContDiff ℝ ∞ g) (γ : ℝ→E)
    (hd : ∀t,HasDerivAt γ (J (actualViterboCompactGradient g (γ t))) t)
    (hNon : ∃t,γ t≠γ 0) :
    (∀t,g (γ t)=g (γ 0)) ∧ (∀t,deriv γ t≠0) := by
  let p := actualViterboCompactGradient g
  let V := J∘p
  let A : StrongDual ℝ E→L[ℝ]E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by rw [ENat.coe_top_add_one])
  have hp : ContDiff ℝ 1 p := A.contDiff.comp (hD.of_le (by simp))
  have hV : ContDiff ℝ 1 V := J.contDiff.comp hp
  have hReg := actual_viterbo_nonconstant_autonomous_trajectory_ne_stationary hV hd hNon
  have he (t : ℝ) : HasDerivAt (g∘γ) 0 t := by
    have h : HasDerivAt (g∘γ) (inner ℝ (p (γ t)) (J (p (γ t)))) t :=
      HasFDerivAt.comp_hasDerivAt_of_eq t
        (actual_viterbo_compact_gradient_hasFDerivAt g hg (γ t)) (hd t) rfl
    rwa [viterbo_inner_with_orthogonal_complex_structure_self_zero J hJ hJi] at h
  have hConst (t : ℝ) : (g∘γ) t=(g∘γ) 0 :=
    is_const_of_deriv_eq_zero (fun w=>(he w).differentiableAt) (fun w=>(he w).deriv) t 0
  refine ⟨hConst,fun t=>?_⟩
  rw [(hd t).deriv]
  exact hReg t

#print axioms actual_viterbo_nonconstant_autonomous_trajectory_ne_stationary
#print axioms actual_viterbo_gradient_trajectory_energy_and_regularity
end CannasHarness.Smooth.Ch11ViterboActualNonstationaryHamiltonian
