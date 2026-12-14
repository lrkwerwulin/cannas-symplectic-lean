import CannasHarness.Chapter28ActualUnmarkedToricStabilizerConnected
import CannasHarness.Chapter28ActualUnmarkedSaturatedCharacterLattice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalUnmarkedStabilizerPeriodLattice
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualClosedFullStabilizerFinitePhase
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualUnmarkedHaarSliceRank
open CannasHarness.Chapter28ActualUnmarkedHaarCharacterFinitePhase
open CannasHarness.Chapter28ActualUnmarkedToricStabilizerConnected
open CannasHarness.Chapter28ActualUnmarkedFullLineRealPhase
open CannasHarness.Chapter28ActualUnmarkedFullLineCharacterJet
open CannasHarness.Chapter28ActualUnmarkedSaturatedCharacterLattice

variable {N K : Type} [Fintype N]
local notation "G" => (N → Circle)

/-- Both actual coordinate isomorphisms on the same original full
line and saturated integer intersection. The derivative uses the
actual characters, not a choice of pre-existing ambient marks. -/
structure ActualUnmarkedCharacterPeriodLattice
    (H : Subgroup G) (φ : K → H →ₜ* Circle) where
  realCoordinates : ActualUnmarkedFullLine H ≃ₗ[ℝ] (K → ℝ)
  integralCoordinates : actualUnmarkedSaturatedLattice H ≃ₗ[ℤ] (K → ℤ)
  period_eval : ∀ (v : ActualUnmarkedFullLine H) (j : K),
    φ j (actualUnmarkedFullLinePeriod H v) = periodOneCircle (realCoordinates v j)
  signed_jet : ∀ (v : ActualUnmarkedFullLine H) (j : K),
    HasDerivAt (fun t : ℝ ↦ (φ j (actualUnmarkedFullLinePeriod H (t • v)) : ℂ))
      (((2 * Real.pi * realCoordinates v j : ℝ) : ℂ) * Complex.I) 0
  integral_forward : ∀ z : actualUnmarkedSaturatedLattice H,
    realIntegerLatticePoint (integralCoordinates z) =
      realCoordinates (actualUnmarkedSaturatedLatticeRealInclusion H z)
  integral_inverse : ∀ y : K → ℤ,
    actualUnmarkedSaturatedLatticeRealInclusion H (integralCoordinates.symm y) =
      realCoordinates.symm (realIntegerLatticePoint y)

variable {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- Construct the lattice from the exact original Haar frame via
its actual finite phase and the signed complex coefficients on
that phase. No original matrix mark or ambient primitive set is
supplied as input. -/
theorem exists_actualOriginalUnmarkedPeriodLattice_of_frame
    [Fintype K] (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (P : NativeCompatibleHermitianData S.W)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
    ∀ (b : Basis K ℂ S.W) (φ : K → (ψ.stabilizer p) →ₜ* Circle),
      (∀ (j : K) (h : ψ.stabilizer p),
        mfderiv Iₘ Iₘ (ψ.action h.val) p (b j).val = ((φ j h : ℂ) • b j).val) →
      Injective (fun (h : ψ.stabilizer p) (j : K) ↦ φ j h) →
      Nonempty (ActualUnmarkedCharacterPeriodLattice (ψ.stabilizer p) φ) := by
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  intro b φ hEig hFaith
  obtain ⟨k,a,f,hk,hInd,he,-,-,hFin⟩ := exists_actualOriginalStabilizer_finite_phase ψ p
  obtain ⟨A,-,-,hRows⟩ := actualUnmarkedHaarSlice_phase_integer_rows ψ p Ω S P a f he b φ hEig
  have hDim : Fintype.card (Fin k) = finrank ℝ (ActualUnmarkedFullLine (ψ.stabilizer p)) :=
    (Fintype.card_fin k).trans hk
  have hRank : Fintype.card (Fin k) = Fintype.card K :=
    hDim.trans (actualUnmarkedHaarSlice_basis_card ψ p Ω S P hToric b).symm
  let φ₀ (j : K) : (ψ.stabilizer p) →* Circle := (φ j).toMonoidHom
  obtain ⟨B,-,hPort,hJet⟩ := exists_actualUnmarkedFullLineCharacterEquiv
    (ψ.stabilizer p) a f he hInd hDim (hFin 1) φ₀ hFaith A hRank hRows
  obtain ⟨C,hFor,hInv⟩ :=
    exists_actualUnmarkedSaturatedCharacterLatticeEquiv (ψ.stabilizer p) B φ₀ hFaith hPort
  exact ⟨⟨B,C,hPort,hJet,hFor,hInv⟩⟩

variable [PreconnectedSpace M]

/-- Original effective toric data supplies the connected full H,
faithful bijective continuous characters, and the signed intrinsic
period lattice, without assuming a primitive ambient basis. -/
theorem exists_actualOriginalUnmarkedToricPeriodLattice
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    ∃ (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (P : NativeCompatibleHermitianData S.W),
      P.B = (actualNativeOrbitBilinear Ω.form p).restrict S.W ∧
      letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
      ∃ (K : Type) (b : Basis K ℂ S.W) (φ : K → (ψ.stabilizer p) →ₜ* Circle),
        Finite K ∧
        (∀ (j : K) (h : ψ.stabilizer p),
          mfderiv Iₘ Iₘ (ψ.action h.val) p (b j).val = ((φ j h : ℂ) • b j).val) ∧
        Continuous (fun (h : ψ.stabilizer p) (j : K) ↦ φ j h) ∧
        Bijective (fun (h : ψ.stabilizer p) (j : K) ↦ φ j h) ∧
        connectedComponent (1 : ψ.stabilizer p) = univ ∧
        Nonempty (ActualUnmarkedCharacterPeriodLattice (ψ.stabilizer p) φ) := by
  obtain ⟨S,P,hPB,K,b,φ,hFin,hEig,hCont,hBij,hConn⟩ :=
    exists_actualUnmarkedToricStabilizer_characters_bijective ψ p Ω μ hμ hω hEff hToric
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hFin
  letI : Fintype K := Fintype.ofFinite K
  have hL := exists_actualOriginalUnmarkedPeriodLattice_of_frame ψ p Ω S P hToric b φ hEig hBij.1
  exact ⟨S,P,hPB,K,b,φ,hFin,hEig,hCont,hBij,hConn,hL⟩

#print axioms exists_actualOriginalUnmarkedPeriodLattice_of_frame
#print axioms exists_actualOriginalUnmarkedToricPeriodLattice
end CannasHarness.Chapter28ActualOriginalUnmarkedStabilizerPeriodLattice
