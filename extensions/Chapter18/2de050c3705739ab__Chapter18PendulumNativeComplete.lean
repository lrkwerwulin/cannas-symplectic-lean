import CannasHarness.Chapter18PendulumCotangentCover
import CannasHarness.Chapter18PendulumComplete

/-! HW13 normalized pendulum on the original native T*S¹.
The genuine angular covering is proved symplectic, its derivative is proved
bijective, and the actual Hamiltonian curves are transported, not postulated. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumNativeComplete
open Ch26TorusTranslation Ch18PendulumAngularFiber Ch18PendulumAngularSmooth
open Ch18OscillatorComplete Ch18PendulumPhase Ch18PendulumCotangentCover

local instance pendulumT2 : T2Space P := angularCylinderDiffeomorph.toHomeomorph.symm.t2Space

/-- Smoothness of the original actual cotangent Hamiltonian follows from the
genuine angular covector and base-inclusion maps. -/
theorem original_pendulumEnergy_smooth (mass length : ℝ) :
    ContMDiff 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,ℝ) ∞ (Ch18Simple.pendulumEnergy mass length) := by
  have hp : ContMDiff 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,C) ∞ (fun p : P => p.proj) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_proj (CotangentFiber C Circle)
  have hr : ContMDiff 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,ℝ) ∞
      (fun p : P => (p.proj:ℂ).re) :=
    Complex.reCLM.contDiff.comp_contMDiff (circle_coe_smooth.comp hp)
  let g : Plane → ℝ := fun y =>
    y.1^2/(2*mass*length^2)+mass*length*(1-y.2)
  have hg : ContDiff ℝ ∞ g :=
    ((contDiff_id.fst.pow 2).div_const _).add
      (contDiff_const.mul (contDiff_const.sub contDiff_id.snd))
  have hm : ContMDiff 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,Plane) ∞
      (fun p : P => (Ch18Simple.angularCovectorValue p,(p.proj:ℂ).re)) := by
    exact angularCovectorValue_smooth.prodMk_space hr
  exact hg.comp_contMDiff hm

theorem angularCover_deriv_injective (x : Plane) :
    Function.Injective (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x) := by
  intro u v huv
  have hq := congrArg (fun w : CotangentModel C =>
    Form.eval₂ Ch18Simple.pendulumForm.form (angularCover x) w
      (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x (0,1))) huv
  have hp := congrArg (fun w : CotangentModel C =>
    Form.eval₂ Ch18Simple.pendulumForm.form (angularCover x) w
      (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x (1,0))) huv
  rw [angularCover_canonical_pair,angularCover_canonical_pair] at hq hp
  exact Prod.ext (by simpa using hq) (by simpa using hp)

theorem angularCover_deriv_surjective (x : Plane) :
    Function.Surjective (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x) := by
  let D : Plane →L[ℝ] CotangentModel C :=
    mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x
  have hdual : Module.finrank ℝ (C →L[ℝ] ℝ) = Module.finrank ℝ C :=
    (LinearMap.toContinuousLinearMap : (C →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (C →L[ℝ] ℝ)).finrank_eq.symm.trans
      (Subspace.dual_finrank_eq (K := ℝ) (V := C))
  have hdim : Module.finrank ℝ Plane = Module.finrank ℝ (CotangentModel C) := by
    change Module.finrank ℝ Plane = Module.finrank ℝ (C × (C →L[ℝ] ℝ))
    rw [Module.finrank_prod,Module.finrank_prod,hdual]
    simp [C,Ch18Simple.C,CircleModel]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) hdim).mp (angularCover_deriv_injective x)

theorem normalized_energy_cover :
    Ch18Simple.pendulumEnergy 1 1 ∘ angularCover = energy := by
  funext x
  rw [Function.comp_apply,original_energy_angularCover]
  norm_num [energy]

theorem normalized_energy_chain (x v : Plane) :
    mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) energy x v =
      mfderiv 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,ℝ) (Ch18Simple.pendulumEnergy 1 1)
        (angularCover x)
        (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x v) := by
  rw [←normalized_energy_cover]
  exact mfderiv_comp_apply x
    ((original_pendulumEnergy_smooth 1 1).mdifferentiableAt (by simp))
    (angularCover_smooth.mdifferentiableAt (by simp)) v

/-- Exact native contraction identity for the actual Hamiltonian vector. -/
theorem hamiltonian_contraction {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (w : SymplecticForm E M) (H : M → ℝ) (p : M) (v : E) :
    Form.eval₂ w.form p (hamiltonianVector w H p) v =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p v := by
  have h := (contractionEquiv w p).apply_symm_apply
    (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p))
  exact congrArg (fun A : E [⋀^Fin 1]→L[ℝ] ℝ => A ![v]) h

/-- Native Hamiltonian covariance, obtained from genuine canonical-form
preservation and the proved surjectivity, not an equation hypothesis. -/
theorem angularCover_hamiltonianVector (x : Plane) :
    mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x
      (hamiltonianVector planeSymplectic energy x) =
    hamiltonianVector Ch18Simple.pendulumForm (Ch18Simple.pendulumEnergy 1 1)
      (angularCover x) := by
  apply (contractionEquiv Ch18Simple.pendulumForm (angularCover x)).injective
  change (contractionEquiv Ch18Simple.pendulumForm (angularCover x)) _ =
    (contractionEquiv Ch18Simple.pendulumForm (angularCover x))
      ((contractionEquiv Ch18Simple.pendulumForm (angularCover x)).symm _)
  rw [LinearEquiv.apply_symm_apply]
  apply ContinuousAlternatingMap.ext
  intro vs
  have hvs : vs = ![vs 0] := by funext i; fin_cases i; rfl
  rw [hvs]
  obtain ⟨v,hv⟩ := angularCover_deriv_surjective x (vs 0)
  change Form.eval₂ Ch18Simple.pendulumForm.form (angularCover x)
    (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover x
      (hamiltonianVector planeSymplectic energy x)) (vs 0) =
    mfderiv 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,ℝ) (Ch18Simple.pendulumEnergy 1 1)
      (angularCover x) (vs 0)
  rw [←hv,angularCover_canonical_pair]
  exact (planeTensor_pair (hamiltonianVector planeSymplectic energy x) v).symm.trans
    ((hamiltonian_contraction planeSymplectic energy x v).trans (normalized_energy_chain x v))

/-- Every genuine all-time coordinate curve gives a genuine all-time
Hamiltonian curve in the original native cotangent bundle. -/
theorem angularCover_integralCurve (γ : ℝ → Plane)
    (hγ : IsMIntegralCurve (I := 𝓘(ℝ,Plane)) γ
      (hamiltonianVector planeSymplectic energy)) :
    IsMIntegralCurve (I := 𝓘(ℝ,CotangentModel C)) (angularCover ∘ γ)
      (hamiltonianVector Ch18Simple.pendulumForm (Ch18Simple.pendulumEnergy 1 1)) := by
  intro t
  have h := ((angularCover_smooth.mdifferentiableAt (by simp)).hasMFDerivAt).comp t (hγ t)
  apply h.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  change mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,CotangentModel C) angularCover (γ t)
      (((1 : ℝ →L[ℝ] ℝ) r) • hamiltonianVector planeSymplectic energy (γ t)) =
    ((1 : ℝ →L[ℝ] ℝ) r) •
      hamiltonianVector Ch18Simple.pendulumForm (Ch18Simple.pendulumEnergy 1 1) (angularCover (γ t))
  rw [map_smul,angularCover_hamiltonianVector]

theorem original_pendulum_section_C1 :
    ContMDiff 𝓘(ℝ,CotangentModel C) (𝓘(ℝ,CotangentModel C).tangent) 1
      (fun p : P => (⟨p,hamiltonianVector Ch18Simple.pendulumForm
        (Ch18Simple.pendulumEnergy 1 1) p⟩ : TangentBundle 𝓘(ℝ,CotangentModel C) P)) :=
  (Ch18SmoothHamiltonianSection.hamiltonianVector_section_smooth
    Ch18Simple.pendulumForm (Ch18Simple.pendulumEnergy 1 1)
    (original_pendulumEnergy_smooth 1 1)).of_le (by simp)

/-- Genuine complete ODE through EVERY original native T*S¹ point. -/
theorem original_exists_global_hamiltonian_curve (p : P) :
    ∃ β : ℝ → P, β 0=p ∧
      IsMIntegralCurve (I := 𝓘(ℝ,CotangentModel C)) β
        (hamiltonianVector Ch18Simple.pendulumForm (Ch18Simple.pendulumEnergy 1 1)) := by
  obtain ⟨x,rfl⟩ := angularCover_surjective p
  obtain ⟨γ,hγ0,hγ⟩ := Ch18PendulumComplete.exists_global_hamiltonian_curve x
  refine ⟨angularCover ∘ γ,?_,angularCover_integralCurve γ hγ⟩
  exact congrArg angularCover hγ0

/-- Native global uniqueness, not uniqueness merely among selected lifts. -/
theorem original_existsUnique_global_hamiltonian_curve (p : P) :
    ∃! β : ℝ → P, β 0=p ∧
      IsMIntegralCurve (I := 𝓘(ℝ,CotangentModel C)) β
        (hamiltonianVector Ch18Simple.pendulumForm (Ch18Simple.pendulumEnergy 1 1)) := by
  obtain ⟨β,hβ0,hβ⟩ := original_exists_global_hamiltonian_curve p
  refine ⟨β,⟨hβ0,hβ⟩,?_⟩
  intro δ hδ
  exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless original_pendulum_section_C1
    hδ.2 hβ (hδ.1.trans hβ0.symm)

#print axioms original_pendulumEnergy_smooth
#print axioms angularCover_deriv_surjective
#print axioms angularCover_hamiltonianVector
#print axioms angularCover_integralCurve
#print axioms original_exists_global_hamiltonian_curve
#print axioms original_existsUnique_global_hamiltonian_curve
end CannasHarness.Smooth.Ch18PendulumNativeComplete
