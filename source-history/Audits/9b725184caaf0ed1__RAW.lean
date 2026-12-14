import CannasHarness.Chapter24ActualNormalResidualZeroDoubleQuotient

set_option autoImplicit false
set_option warningAsError true
open Set Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch22OrbitStabilizer
open CannasHarness.Smooth.Ch24NativeNormalMomentStages
open CannasHarness.Smooth.Ch24NativeNormalResidualDual
open CannasHarness.Smooth.Ch24ActualResidualZeroStages

namespace CannasRaw24ResidualZeroQuotient

variable {C D E F G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  (N : Subgroup G) [N.Normal] [ChartedSpace C N]
  [ChartedSpace F (G ⧸ N)] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (e : NativeNormalExactDifferential N C D F)
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)

theorem literalNativeResidualZeroQuotientComparison :
    letI : MulAction G M := asMulAction ψ
    let L := firstZeroLevel N e ψ w μ hm
    let Z := nativeFinalLevel ψ w μ hm 0 (fun _ _ ↦ rfl)
    let R := residualZeroSubAction N e ψ w μ hm
    let qZ := Quotient.mk (MulAction.orbitRel N Z)
    let qL := Quotient.mk (MulAction.orbitRel N L)
    let Rq := Quotient.mk (MulAction.orbitRel (G ⧸ N) R)
    let Zq := Quotient.mk (MulAction.orbitRel G Z)
    (Z : Set M) = μ ⁻¹' {0} ∧
    ((R : Set (Quotient (MulAction.orbitRel N L))) =
      (descendedResidualFunctional N e ψ w μ hm) ⁻¹' {0}) ∧
    ∃ (E₁ : Quotient (MulAction.orbitRel N Z) ≃ₜ R)
      (E₂ : Quotient (MulAction.orbitRel (G ⧸ N) R) ≃ₜ Quotient (MulAction.orbitRel G Z)),
      (∀ (z : Z) (u : L), u.val = z.val → (E₁ (qZ z)).val = qL u) ∧
      ∀ z : Z, E₂ (Rq (E₁ (qZ z))) = Zq z := by
  letI : MulAction G M := asMulAction ψ
  refine ⟨rfl,residualZeroSubAction_carrier N e ψ w μ hm,directZeroFirstQuotientHomeomorph N e ψ w μ hm,
    residualZeroDoubleQuotientHomeomorph N e ψ w μ hm,?_,
    residualZeroDoubleQuotientHomeomorph_mk N e ψ w μ hm⟩
  intro z u h
  rw [directZeroFirstQuotientHomeomorph_mk]
  exact congrArg _ (Subtype.ext h.symm)

#print axioms literalNativeResidualZeroQuotientComparison
end CannasRaw24ResidualZeroQuotient

