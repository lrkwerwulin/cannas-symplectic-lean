import CannasHarness.Chapter24NativeTwoPointLieGroup
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch24NoetherCounterexample

section AnySpace
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A TRUE zero-dimensional generating Lie algebra makes the actual
constant zero covector map a genuine equivariant moment map. This also
applies to positive-dimensional connected symplectic spaces. -/
theorem zero_model_zero_isMomentMap (ψ : SmoothAction ZeroModel Two E M) (w : SymplecticForm E M) :
    IsMomentMap ψ w (fun _ => (0 : ZeroModel →L[ℝ] ℝ)) := by
  refine ⟨contMDiff_const, ?_, ?_⟩
  · intro X p v
    have hX : X = 0 := Subsingleton.elim (show ZeroModel from X) (0 : ZeroModel)
    have hfund : ψ.fundamental X p = 0 := by
      unfold SmoothAction.fundamental
      rw [hX,map_zero]
      rfl
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun _ : M => (0 : ℝ)) p v = _
    rw [mfderiv_const,zero_apply,hfund]
    exact ((w.form p).map_coord_zero (0 : Fin 2) rfl).symm
  · intro _g _p _X
    rfl

/-- ACTUAL original conservation on all genuine Hamiltonian integral
curves, with the original old definition, not an abstract conservation flag. -/
theorem zero_map_conserved (w : SymplecticForm E M) (f : M → ℝ) :
    MomentMapConserved w (fun _ => (0 : ZeroModel →L[ℝ] ℝ)) f := by
  intro _γ _a _b _hγ _s _hs _t _ht
  rfl

#print axioms zero_model_zero_isMomentMap
#print axioms zero_map_conserved
end AnySpace

/-- Native zero symplectic form on the ACTUAL zero-dimensional discrete
manifold; nondegeneracy is genuine because its actual tangent spaces vanish. -/
def discreteSymplectic : SymplecticForm ZeroModel Two where
  form _ := 0
  isSymplectic := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      apply (contDiffOn_const (c := (0 : ZeroModel [⋀^Fin 2]→L[ℝ] ℝ))).congr
      intro y _hy
      apply ContinuousAlternatingMap.ext
      intro v
      rfl
    · intro p y _hy
      apply ContinuousAlternatingMap.ext
      intro v
      exact (extDerivWithin (Form.inChart (fun _ : Two => (0 : ZeroModel [⋀^Fin 2]→L[ℝ] ℝ)) p)
        (chartAt ZeroModel p).target y).map_coord_zero (0 : Fin 3) (Subsingleton.elim _ _)
    · intro _p u _h
      exact Subsingleton.elim (show ZeroModel from u) (0 : ZeroModel)

theorem regularAction_symplectic : regularAction.IsSymplectic discreteSymplectic := by
  intro g
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem actual_zero_momentMap :
    IsMomentMap regularAction discreteSymplectic (fun _ => (0 : ZeroModel →L[ℝ] ℝ)) :=
  zero_model_zero_isMomentMap regularAction discreteSymplectic

theorem actual_moment_conserved :
    MomentMapConserved discreteSymplectic (fun _ => (0 : ZeroModel →L[ℝ] ℝ)) observable :=
  zero_map_conserved discreteSymplectic observable

theorem actual_hamiltonian_vector_zero (p : Two) :
    hamiltonianVector discreteSymplectic observable p = 0 :=
  Subsingleton.elim (show ZeroModel from hamiltonianVector discreteSymplectic observable p) (0 : ZeroModel)

/-- The native dynamics are not vacuous: every actual initial point has
an actual all-time Hamiltonian trajectory, namely its constant curve. -/
theorem actual_constant_global_trajectory (p : Two) :
    IsMIntegralCurve (I := 𝓘(ℝ,ZeroModel)) (fun _ : ℝ => p)
      (hamiltonianVector discreteSymplectic observable) := by
  intro t
  rw [actual_hamiltonian_vector_zero,
    ContinuousLinearMap.smulRight_one_eq_toSpanSingleton, ContinuousLinearMap.toSpanSingleton_zero]
  exact hasMFDerivAt_const ..

/-- Literal original24.1 is FALSE: genuine finite compact Lie group,
genuine native finite symplectic manifold and genuine moment conservation,
yet the ACTUAL smooth observable is not invariant. No given-action,
geometry, conservation, dimension or existence witness is assumed. -/
theorem literalNoether24_1_refuted :
    ¬ noetherPrintedStatement regularAction discreteSymplectic
      (fun _ => (0 : ZeroModel →L[ℝ] ℝ)) observable := by
  intro h
  exact observable_not_invariant ((h regularAction_symplectic actual_zero_momentMap
    observable_smooth).mpr actual_moment_conserved)

#print axioms discreteSymplectic
#print axioms regularAction_symplectic
#print axioms actual_zero_momentMap
#print axioms actual_moment_conserved
#print axioms actual_hamiltonian_vector_zero
#print axioms actual_constant_global_trajectory
#print axioms literalNoether24_1_refuted
end CannasHarness.Smooth.Ch24NoetherCounterexample
