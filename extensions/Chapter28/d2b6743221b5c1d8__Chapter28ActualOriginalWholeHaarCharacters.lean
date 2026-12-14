import CannasHarness.Chapter28ActualWholeHaarSlicePolar
import CannasHarness.Chapter28ActualOriginalWholeHaarFaithfulSlice
import CannasHarness.Chapter28ActualCommonHermitianCharacterFrame

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalWholeHaarCharacters
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
open CannasHarness.Chapter28ActualUnmarkedStabilizerSymplecticJet
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualOriginalWholeHaarFaithfulSlice
open CannasHarness.Chapter28ActualWholeHaarSlicePolar
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualCommonHermitianCharacterFrame

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

local instance originalHMeasurable (ψ : SmoothAction D G E M) (p : M) :
    MeasurableSpace (ψ.stabilizer p) := borel (ψ.stabilizer p)
local instance originalHBorel (ψ : SmoothAction D G E M) (p : M) :
    BorelSpace (ψ.stabilizer p) := ⟨rfl⟩
local instance originalHCompact (ψ : SmoothAction D G E M) (p : M) :
    CompactSpace (ψ.stabilizer p) := actualUnmarkedStabilizer_compactSpace ψ p

/-- Construct genuine original signed Hermitian data on the exact
unmarked Haar slice. This step does not even need an effective
action or preconnected ambient manifold. -/
theorem exists_actualOriginalWholeHaarCompatibleHermitian
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω) :
    let Q := actualOriginalFullHaarSliceRep ψ p Ω S
    ∃ P : NativeCompatibleHermitianData S.W,
      P.B = (actualNativeOrbitBilinear Ω.form p).restrict S.W ∧
      (∀ x y : S.W, P.B (P.J x) (P.J y) = P.B x y) ∧
      (∀ (h : ψ.stabilizer p) (w : S.W), Q h (P.J w) = P.J (Q h w)) ∧
      (∀ (h : ψ.stabilizer p) (x y : S.W),
        nativeHermitianPairing P (Q h x) (Q h y) = nativeHermitianPairing P x y) ∧
      ∀ x y : S.W, (nativeHermitianPairing P x y).im = Form.eval₂ Ω.form p x.val y.val := by
  let Q := actualOriginalFullHaarSliceRep ψ p Ω S
  let B := (actualNativeOrbitBilinear Ω.form p).restrict S.W
  have hBA : B.IsAlt := fun w ↦ actualNativeOrbitBilinear_alt Ω.form p w.val
  have hRB := actualOriginalFullHaarSliceRep_preserves ψ p Ω S hω
  obtain ⟨J,hJ,hJB,hSym,hPos,hComm⟩ := exists_actualWholeHaarSliceCompatibleComplex
    Q (actualOriginalFullHaarSliceRep_continuous ψ p Ω S) B hBA S.slice_form_nondegenerate hRB
  let P : NativeCompatibleHermitianData S.W :=
    { B := B, J := J, alternating := hBA, square_neg := hJ,
      compatible_symmetric := hSym, compatible_positive := hPos }
  have hC (h : ψ.stabilizer p) (w : S.W) : Q h (P.J w) = P.J (Q h w) :=
    (hComm h w).symm
  refine ⟨P,rfl,hJB,hC,fun h x y ↦ nativeHermitianPairing_invariant P (Q h).toLinearEquiv (hRB h)
    (hC h) x y,?_⟩
  intro x y
  exact actualNativeOrbitBilinear_eval Ω.form p x.val y.val

variable [PreconnectedSpace M]

/-- Full compact H, not just its identity component or a given
parametrization, has a jointly diagonalized actual complex action
on the same W. The resulting continuous characters may repeat;
their simultaneous value map is faithful. No dimension comparison
with H, surjectivity, or integral marking is asserted. -/
theorem exists_actualOriginalWholeHaarFaithfulCharacterFrame
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1) :
    ∃ P : NativeCompatibleHermitianData S.W,
      P.B = (actualNativeOrbitBilinear Ω.form p).restrict S.W ∧
      letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
      ∃ (ι : Type) (b : Basis ι ℂ S.W) (φ : ι → (ψ.stabilizer p) →ₜ* Circle),
        Finite ι ∧ finrank ℝ S.W = 2 * finrank ℂ S.W ∧
        (∀ (i : ι) (h : ψ.stabilizer p),
          mfderiv Iₘ Iₘ (ψ.action h.val) p (b i).val = ((φ i h : ℂ) • b i).val) ∧
        Injective (fun (h : ψ.stabilizer p) (i : ι) ↦ φ i h) := by
  let Q := actualOriginalFullHaarSliceRep ψ p Ω S
  obtain ⟨P,hPB,-,hJ,-,-⟩ := exists_actualOriginalWholeHaarCompatibleHermitian ψ p Ω S hω
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  let R : (ψ.stabilizer p) →* (S.W ≃ₗ[ℝ] S.W) :=
    { toFun := fun h ↦ (Q h).toLinearEquiv
      map_one' := by rw [map_one Q]; rfl
      map_mul' := fun h k ↦ by rw [map_mul Q]; rfl }
  have hR (h : ψ.stabilizer p) (x y : S.W) : P.B (R h x) (R h y) = P.B x y := by
    rw [hPB]
    exact actualOriginalFullHaarSliceRep_preserves ψ p Ω S hω h x y
  have hRi : Injective R := by
    intro h k he
    apply actualOriginalWholeHaarSliceRep_faithful ψ p Ω S hω hEff
    apply ContinuousLinearEquiv.ext
    funext x
    exact congrArg (fun L : S.W ≃ₗ[ℝ] S.W ↦ L x) he
  have hCont (x : S.W) : Continuous (fun h : ψ.stabilizer p ↦ R h x) :=
    (actualOriginalFullHaarSliceRep_continuous ψ p Ω S).clm_apply continuous_const
  obtain ⟨ι,b,φ,hFin,hφ⟩ := exists_actualCommonHermitianCharacterFrame P R hR hJ hCont
  refine ⟨P,hPB,ι,b,φ,hFin,nativeJComplex_finrank P.J P.square_neg,?_,
    actualHermitianCharacterFrame_tuple_injective P R hRi hJ b φ hφ⟩
  intro i h
  exact (actualOriginalFullHaarSliceRep_apply ψ p Ω S h (b i)).symm.trans
    (congrArg Subtype.val (hφ i h))

#print axioms exists_actualOriginalWholeHaarCompatibleHermitian
#print axioms exists_actualOriginalWholeHaarFaithfulCharacterFrame
end CannasHarness.Chapter28ActualOriginalWholeHaarCharacters
