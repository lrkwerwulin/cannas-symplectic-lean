import CannasHarness.Chapter25ActualSU2TwoCommutatorAngularJet

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter ComplexConjugate
open scoped Topology
open CannasHarness.Smooth.Ch25SU2
namespace CannasHarness.Independent.Ch25SU2Jet

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev S := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
private def combinedNative (u₁ v₁ u₂ v₂ : ℂ) (t : ℝ) : S :=
  (rationalSU2Path u₁ t*rationalSU2Path v₁ t*(rationalSU2Path u₁ t)⁻¹*(rationalSU2Path v₁ t)⁻¹) *
  (rationalSU2Path u₂ t*rationalSU2Path v₂ t*(rationalSU2Path u₂ t)⁻¹*(rationalSU2Path v₂ t)⁻¹)

private def signed (u₁ v₁ u₂ v₂ : ℂ) : ℂ :=
  ((2*((u₁.re*v₁.im-u₁.im*v₁.re)+(u₂.re*v₂.im-u₂.im*v₂.re)) : ℝ) : ℂ)*Complex.I

theorem literal_native_SU2_path :
    ∃ U : ℂ → ℝ → S,
      (∀ w t, (U w t).val = (Real.sqrt (1+t^2*Complex.normSq w))⁻¹ •
        ((1 : M) + t • !![0,w;-conj w,0])) ∧
      (∀ w, U w 0 = 1) := by
  exact ⟨rationalSU2Path,rationalSU2Path_matrix,rationalSU2Path_zero⟩

private theorem comparison (z : Circle) (u₁ v₁ u₂ v₂ : ℂ) (t : ℝ) :
    genusThreeCommRelator (genusThreeCommutatorVariation z u₁ v₁ u₂ v₂ t) =
      combinedNative u₁ v₁ u₂ v₂ t := by
  simp [genusThreeCommRelator,genusThreeCommutatorVariation,su2PairCommutator,combinedNative]

theorem literal_two_native_SU2_commutators_diagonal_exact (u₁ v₁ u₂ v₂ : ℂ) :
    ∃ J : ℝ → ℂ, Continuous J ∧ J 0 = signed u₁ v₁ u₂ v₂ ∧ ∀ t : ℝ,
      (combinedNative u₁ v₁ u₂ v₂ t).val 0 0 = 1+(t : ℂ)^2*J t ∧
      (combinedNative u₁ v₁ u₂ v₂ t).val 1 1 = 1+(t : ℂ)^2*conj (J t) := by
  refine ⟨twoCommutatorDiagJet u₁ v₁ u₂ v₂,twoCommutatorDiagJet_continuous _ _ _ _,
    twoCommutatorDiagJet_zero _ _ _ _,fun t => ?_⟩
  simpa only [comparison] using
    genusThreeCommutatorVariation_diagonal_exact quarterPhase u₁ v₁ u₂ v₂ t

theorem literal_two_native_SU2_commutators_punctured_limit (u₁ v₁ u₂ v₂ : ℂ) :
    Tendsto (fun t : ℝ => ((combinedNative u₁ v₁ u₂ v₂ t).val 0 0 - 1)/(t : ℂ)^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (signed u₁ v₁ u₂ v₂)) := by
  simpa only [comparison,signed,literalTwoParticleAngular,literalPairAngular] using
    genuine_genusThree_commutator_second_diagonal_limit quarterPhase u₁ v₁ u₂ v₂

#print axioms literal_native_SU2_path
#print axioms literal_two_native_SU2_commutators_diagonal_exact
#print axioms literal_two_native_SU2_commutators_punctured_limit
end CannasHarness.Independent.Ch25SU2Jet
