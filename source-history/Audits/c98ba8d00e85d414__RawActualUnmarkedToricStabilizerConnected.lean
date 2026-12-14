import CannasHarness.Chapter28ActualUnmarkedToricStabilizerConnected

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
noncomputable section
open Set Function Module BigOperators
open scoped ContDiff Manifold
namespace RawActualUnmarkedToricStabilizerConnected
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualFiniteKernelWeightSurjective
open CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualUnmarkedToricStabilizerConnected
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

theorem raw_original_effective_toric_stabilizer_connected
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    ConnectedSpace (ψ.stabilizer p) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,hC⟩ :=
    exists_actualUnmarkedToricStabilizer_characters_bijective ψ p Ω μ hμ hω hEff hToric
  apply connectedSpace_iff_univ.mpr
  rw [← hC]
  exact isConnected_connectedComponent

theorem raw_original_toric_chars_each_tuple_has_one_actual_stabilizer
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    ∃ (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (P : NativeCompatibleHermitianData S.W),
      letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
      ∃ (K : Type) (b : Basis K ℂ S.W) (φ : K → (ψ.stabilizer p) →ₜ* Circle),
        Finite K ∧
        (∀ (i : K) (h : ψ.stabilizer p),
          mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action h.val) p (b i).val = ((φ i h : ℂ) • b i).val) ∧
        ∀ t : K → Circle, ∃! h : ψ.stabilizer p, ∀ j : K, φ j h = t j := by
  obtain ⟨S,P,-,K,b,φ,hFin,hEig,-,hB,-⟩ :=
    exists_actualUnmarkedToricStabilizer_characters_bijective ψ p Ω μ hμ hω hEff hToric
  refine ⟨S,P,K,b,φ,hFin,hEig,fun t ↦ ?_⟩
  obtain ⟨h,he⟩ := hB.2 t
  exact ⟨h,congrFun he,fun a ha ↦ hB.1 ((funext ha).trans he.symm)⟩

/-- The finite-kernel surjectivity lemma really applies to doubling,
with no integer-inverse or trivial-kernel implication. -/
theorem raw_doubled_phase_surjective_but_still_not_injective :
    let A : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ ↦ 2
    Surjective (actualWeightPhaseHom A) ∧ ¬Injective (actualWeightPhaseHom A) := by
  let A : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ ↦ 2
  let a : Fin 1 → Fin 1 → ℤ := fun i j ↦ A j i
  have hInd : LinearIndependent ℝ (fun j ↦ realIntegerLatticePoint (a j)) := by
    apply linearIndependent_unique_iff.mpr
    intro ha
    have he := congrFun ha (0 : Fin 1)
    change (2 : ℝ) = 0 at he
    norm_num at he
  have hFin : ((actualWeightPhaseHom A) ⁻¹' {1}).Finite :=
    actualIntegerArrayMonomial_finite_kernel a hInd
  refine ⟨actualWeightPhaseHom_surjective_of_finite_kernel A rfl hFin,?_⟩
  let t : Fin 1 → Circle := fun _ ↦ Circle.exp Real.pi
  have hn : t ≠ 1 := fun h ↦ Circle.exp_pi_ne_one (congrFun h (0 : Fin 1))
  have hOne : actualWeightPhaseHom A t = 1 := by
    funext n
    change (∏ _j : Fin 1, (Circle.exp Real.pi) ^ (2 : ℤ)) = 1
    rw [Fin.prod_univ_one,← Circle.exp_intCast_mul]
    simpa only [Int.cast_ofNat] using Circle.exp_two_pi
  exact fun h ↦ hn (h (hOne.trans (map_one (actualWeightPhaseHom A)).symm))

#print axioms raw_original_effective_toric_stabilizer_connected
#print axioms raw_original_toric_chars_each_tuple_has_one_actual_stabilizer
#print axioms raw_doubled_phase_surjective_but_still_not_injective
end RawActualUnmarkedToricStabilizerConnected
