import CannasHarness.Chapter27ActualFullRankSourceDensity
import CannasHarness.Chapter27ActualIntegerCircleCriticalValues

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27IntegerSubtorus Ch27ActualLatticeCensor Ch27GeneralConvexity Ch27ActualIntegerLine
open CannasHarness.Chapter29StandardCircleProductManifold

section Effective
variable {I M E : Type*} [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- Actual original group effectivity prohibits a globally fixing
nonzero integer circle. No injectivity or saturation of the circle
parametrization is asserted: a globally trivial monomial hom would
have zero native derivative, contradicting its actual integer column. -/
theorem actual_effective_action_no_globally_trivial_integer_circle :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M),
    (∀ g : I → Circle, (∀ p : M, ψ.action g p=p) → g=1) →
    ∀ k : I → ℤ, k≠0 →
      ∃ (p : M) (z : Fin 1 → Circle), ψ.action (integerTorusHom (integerCircleColumn k) z) p≠p := by
  letI := standardCircleProductChartedSpace I
  letI := standardCircleProductChartedSpace (Fin 1)
  intro ψ hEff k hk
  by_contra hN
  push Not at hN
  let A := integerCircleColumn k
  have hF : (integerTorusHom A : (Fin 1 → Circle) → I → Circle) =
      fun _ : Fin 1 → Circle => 1 := funext fun z => hEff _ fun p => hN p z
  have hZero : integerMatrixCLM A=0 := (actual_integer_torus_derivative A).symm.trans (by
    change (show CircleProductModel (Fin 1) →L[ℝ] CircleProductModel I from
      mfderiv 𝓘(ℝ,CircleProductModel (Fin 1)) 𝓘(ℝ,CircleProductModel I)
        (integerTorusHom A) 1)=0
    rw [hF]
    exact mfderiv_const (c := (1 : I → Circle)))
  have hK0 : originalNativeIntegerGenerator k=0 :=
    (actual_integer_circle_matrix_on_one k).symm.trans (congrArg
      (fun L : CircleProductModel (Fin 1) →L[ℝ] CircleProductModel I => L actualOneCircleVector) hZero)
  apply hk
  funext i
  have hi := congrArg (fun X : CircleProductModel I => X i (0 : Fin 1)) hK0
  have hi' : (k i : ℝ)=0 := by simpa [originalNativeIntegerGenerator,circleCoordinateOne] using hi
  exact_mod_cast hi'
end Effective

section Rank
variable {I M : Type*} [Fintype I] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [ConnectedSpace M]

/-- Actually find a genuine full-rank source point under original
effectivity on a connected native manifold. No compactness, principal
orbit dimension theorem or preferred chart is a premise. -/
theorem actual_effective_native_torus_has_full_rank_source :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ g : I → Circle, (∀ p : M, ψ.action g p=p) → g=1) →
      ∃ p : M, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel I →L[ℝ] ℝ) μ p) := by
  classical
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ hEff
  have hD := actual_original_full_rank_source_dense_of_no_global_lattice_circle ψ w μ hμ
    (actual_effective_action_no_globally_trivial_integer_circle ψ hEff)
  obtain ⟨p,_hp,hpD⟩ := hD.inter_open_nonempty univ isOpen_univ univ_nonempty
  exact ⟨p,hpD⟩

end Rank

#print axioms actual_effective_action_no_globally_trivial_integer_circle
#print axioms actual_effective_native_torus_has_full_rank_source
end CannasHarness.Smooth.Ch27HigherRank
