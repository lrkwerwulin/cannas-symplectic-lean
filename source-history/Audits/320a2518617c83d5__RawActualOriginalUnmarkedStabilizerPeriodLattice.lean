import CannasHarness.Chapter28ActualOriginalUnmarkedStabilizerPeriodLattice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace RawActualOriginalUnmarkedStabilizerPeriodLattice
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualUnmarkedFullLineRealPhase
open CannasHarness.Chapter28ActualUnmarkedSaturatedCharacterLattice
open CannasHarness.Chapter28ActualOriginalUnmarkedStabilizerPeriodLattice

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

theorem raw_original_toric_lattice_and_true_signed_jet
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    let H := ψ.stabilizer p
    ∃ (K : Type) (φ : K → H →ₜ* Circle)
      (B : ActualUnmarkedFullLine H ≃ₗ[ℝ] (K → ℝ))
      (C : actualUnmarkedSaturatedLattice H ≃ₗ[ℤ] (K → ℤ)),
      Finite K ∧ Bijective (fun (h : H) (j : K) ↦ φ j h) ∧
      (∀ (v : ActualUnmarkedFullLine H) (j : K),
        HasDerivAt (fun t : ℝ ↦ (φ j (actualUnmarkedFullLinePeriod H (t • v)) : ℂ))
          (((2 * Real.pi * B v j : ℝ) : ℂ) * Complex.I) 0) ∧
      ∀ y : K → ℤ,
        actualUnmarkedSaturatedLatticeRealInclusion H (C.symm y) = B.symm (realIntegerLatticePoint y) := by
  obtain ⟨-,-,-,K,-,φ,hFin,-,-,hBij,-,⟨L⟩⟩ :=
    exists_actualOriginalUnmarkedToricPeriodLattice ψ p Ω μ hμ hω hEff hToric
  exact ⟨K,φ,L.realCoordinates,L.integralCoordinates,hFin,hBij,L.signed_jet,L.integral_inverse⟩

/-- For the true full rank-one torus, doubling does not fill the
saturated integer intersection. Nontrivial finite covers cannot be
promoted to ambient primitive lattice marks. -/
theorem raw_doubled_column_misses_actual_saturated_integer_point :
    let H : Subgroup (Fin 1 → Circle) := ⊤
    (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ actualUnmarkedSaturatedLattice H ∧
      ¬ ∃ m : ℤ, m • (fun _ : Fin 1 ↦ (2 : ℤ)) = (fun _ : Fin 1 ↦ (1 : ℤ)) := by
  refine ⟨?_,?_⟩
  · apply (actualUnmarkedSaturatedLattice_mem ⊤ _).mpr
    apply (mem_fullRealLineSpace (actualTorusClosedLift (⊤ : Subgroup (Fin 1 → Circle))) _).mpr
    intro t
    change actualTorusPeriodization (t • realIntegerLatticePoint (fun _ : Fin 1 ↦ 1)) ∈
      (⊤ : Subgroup (Fin 1 → Circle))
    exact Subgroup.mem_top _
  · rintro ⟨m,he⟩
    have hp := congrFun he (0 : Fin 1)
    change m * 2 = 1 at hp
    omega

#print axioms raw_original_toric_lattice_and_true_signed_jet
#print axioms raw_doubled_column_misses_actual_saturated_integer_point
end RawActualOriginalUnmarkedStabilizerPeriodLattice
