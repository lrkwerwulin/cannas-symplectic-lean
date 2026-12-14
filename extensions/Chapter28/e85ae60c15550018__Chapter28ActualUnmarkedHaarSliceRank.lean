import CannasHarness.Chapter28ActualOriginalWholeHaarCharacters
import CannasHarness.Chapter28ActualOriginalMarkedSliceRank
import CannasHarness.Chapter28ActualStockStabilizerNativeKernel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualUnmarkedHaarSliceRank
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarComplement
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualOriginalMarkedSliceRank
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

/-- For the literal same Haar slice W, its complex dimension is
the dimension of the actual original stabilizer line space. This
does not compute the number of components of that subgroup or
presuppose a mark, chosen parameterization, or effective action. -/
theorem actualUnmarkedHaarSlice_finrank
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω)
    (P : NativeCompatibleHermitianData S.W)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
    finrank ℝ S.W = 2 * finrank ℝ (actualOriginalStockOrbitJet ψ p).ker ∧
    finrank ℂ S.W = finrank ℝ (fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))) := by
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  let O := (actualOriginalStockOrbitJet ψ p).toLinearMap
  have hAmbient : finrank ℝ D = Fintype.card N := by
    change finrank ℝ (N → EuclideanSpace ℝ (Fin 1)) = _
    rw [Module.finrank_pi_fintype]
    simp
  have hS : finrank ℝ S.W = 2 * finrank ℝ (actualOriginalStockOrbitJet ψ p).ker :=
    actualComplementSlice_finrank_toric O (actualNativeOrbitBilinear Ω.form p)
      (actualNativeOrbitBilinear_nondegenerate Ω p) S.W S.orbit_slice_split
      S.orbit_slice_disjoint (hToric.trans (congrArg (2 * ·) hAmbient.symm))
  have hC := nativeJComplex_finrank P.J P.square_neg
  have hK := (actualOriginalStockStabilizerKernelEquiv ψ p).finrank_eq
  exact ⟨hS,by omega⟩

/-- Every actual complex basis of this W has exactly the number
of slots of the finite phase cover of the original identity
component; no basis of the integral lattice is being declared. -/
theorem actualUnmarkedHaarSlice_basis_card
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω)
    (P : NativeCompatibleHermitianData S.W)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
    ∀ {I : Type} [Fintype I] (_b : Basis I ℂ S.W),
      Fintype.card I = finrank ℝ (fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))) := by
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  intro I _ b
  exact (Module.finrank_eq_card_basis b).symm.trans (actualUnmarkedHaarSlice_finrank ψ p Ω S P hToric).2

#print axioms actualUnmarkedHaarSlice_finrank
#print axioms actualUnmarkedHaarSlice_basis_card
end CannasHarness.Chapter28ActualUnmarkedHaarSliceRank
