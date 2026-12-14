import CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalUnmarkedPrimitiveToricPhase
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualOriginalUnmarkedStabilizerPeriodLattice
open CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterColumns
open CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterPhase
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- Starting from the raw original effective toric action, the
original characters themselves are continuous group coordinates
with a literal inverse monomial. Its columns are primitive in the
original ambient lattice. The inverse acts as the exact coordinate
rotations in the same original native tangent slice. -/
theorem exists_actualOriginalUnmarkedPrimitiveToricPhase
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    let H := ψ.stabilizer p
    ∃ (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (P : NativeCompatibleHermitianData S.W),
      P.B = (actualNativeOrbitBilinear Ω.form p).restrict S.W ∧
      letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
      ∃ (K : Type) (hK : Fintype K),
        letI : Fintype K := hK
        ∃ (b : Basis K ℂ S.W) (φ : K → H →ₜ* Circle)
          (L : ActualUnmarkedCharacterPeriodLattice H φ) (χ : H ≃ₜ* (K → Circle)),
          let a := actualUnmarkedPrimitiveCharacterColumn L
          (∀ (h : H) (j : K), χ h j = φ j h) ∧
          (∀ (t : K → Circle), (χ.symm t).val = actualIntegerArrayMonomial a t) ∧
          (∀ (j : K) (m : ℤ) (z : N → ℤ), m • z = a j → IsUnit m) ∧
          IsClosedEmbedding (actualIntegerArrayMonomial a) ∧
          range (actualIntegerArrayMonomial a) = (H : Set G) ∧
          ∀ (t : K → Circle) (j : K),
            mfderiv Iₘ Iₘ (ψ.action (actualIntegerArrayMonomial a t)) p (b j).val =
              ((t j : ℂ) • b j).val := by
  obtain ⟨S,P,hPB,K,b,φ,hFin,hEig,-,hBij,-,⟨L⟩⟩ :=
    exists_actualOriginalUnmarkedToricPeriodLattice ψ p Ω μ hμ hω hEff hToric
  let H := ψ.stabilizer p
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hFin
  letI : Fintype K := Fintype.ofFinite K
  let χ := actualUnmarkedPrimitiveCharacterPhaseEquiv L hBij
  let a := actualUnmarkedPrimitiveCharacterColumn L
  have hχ (h : H) (j : K) : χ h j = φ j h :=
    actualUnmarkedPrimitiveCharacterPhaseEquiv_apply L hBij h j
  have hInv (t : K → Circle) : (χ.symm t).val = actualIntegerArrayMonomial a t :=
    actualUnmarkedPrimitiveCharacterPhaseEquiv_inverse_val L hBij t
  obtain ⟨hEmb,hRng⟩ := actualUnmarkedPrimitiveCharacterMonomial_embedding_range L hBij
  refine ⟨S,P,hPB,K,inferInstance,b,φ,L,χ,hχ,hInv,
    actualUnmarkedPrimitiveCharacterColumn_isUnit_of_dvd L,hEmb,hRng,?_⟩
  intro t j
  have hφ : φ j (χ.symm t) = t j :=
    (hχ (χ.symm t) j).symm.trans (congrFun (χ.apply_symm_apply t) j)
  rw [←hInv t,hEig j (χ.symm t),hφ]

#print axioms exists_actualOriginalUnmarkedPrimitiveToricPhase
end CannasHarness.Chapter28ActualOriginalUnmarkedPrimitiveToricPhase
