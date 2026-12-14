import CannasHarness.Chapter28ActualUnmarkedHaarSliceRank
import CannasHarness.Chapter28ActualNativeCharacterSmoothReadout
import CannasHarness.Chapter28ActualStockCharacterIntegerMatrix

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualUnmarkedHaarCharacterFinitePhase
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualNativeCharacterSmoothReadout
open CannasHarness.Chapter28ActualStockCharacterIntegerMatrix

variable {I N E M : Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "T" => (I → Circle)
local notation "Iₜ" => 𝓘(ℝ,CircleProductModel I)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance phaseAtlas : ChartedSpace (CircleProductModel I) T := standardCircleProductChartedSpace I

/-- Smoothness follows on the literal genuine phase map, using a
linear projection on the native, known invariant slice. It requires
no inverse to that phase map, and no claimed smooth manifold on H. -/
theorem actualUnmarkedHaarSlice_phase_operator_smooth
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω)
    (a : I → N → ℤ) (f : T →* ψ.stabilizer p)
    (he : ∀ t : T, (f t).val = actualIntegerArrayMonomial a t) :
    ContMDiff Iₜ 𝓘(ℝ,S.W →L[ℝ] S.W) ∞
      (fun t : T ↦ (actualOriginalFullHaarSliceRep ψ p Ω S (f t)).toContinuousLinearMap) := by
  let Q := actualOriginalFullHaarSliceRep ψ p Ω S
  obtain ⟨V,hV⟩ := S.W.exists_isCompl
  let P : E →L[ℝ] S.W := (S.W.projectionOnto V hV).toContinuousLinearMap
  let R := actualUnmarkedStabilizerNativeOperator ψ p ∘ f
  have hR : ContMDiff Iₜ 𝓘(ℝ,E →L[ℝ] E) ∞ R :=
    actualUnmarkedStabilizerNativeOperator_smooth_phase ψ p a f he
  have hP : ContMDiff Iₜ 𝓘(ℝ,S.W →L[ℝ] S.W) ∞ (fun t : T ↦ P.comp ((R t).comp S.W.subtypeL)) :=
    contMDiff_const.clm_comp (hR.clm_comp contMDiff_const)
  apply hP.congr
  intro t
  apply ContinuousLinearMap.ext
  intro w
  change Q (f t) w = P (R t w.val)
  have hval : R t w.val = (Q (f t) w).val :=
    (actualOriginalFullHaarSliceRep_apply ψ p Ω S (f t) w).symm
  rw [hval]
  exact (S.W.projectionOnto_apply_of_mem_left hV (Q (f t) w).property).symm

variable [DecidableEq I]

/-- Read a genuine integer matrix, with the signed period-one
derivative, only on the actual finite phase. It is not required
that f be injective, cover all H, or give a saturated mark. -/
theorem actualUnmarkedHaarSlice_phase_integer_rows
    {K : Type} (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (P : NativeCompatibleHermitianData S.W)
    (a : I → N → ℤ) (f : T →* ψ.stabilizer p)
    (he : ∀ t : T, (f t).val = actualIntegerArrayMonomial a t) :
    letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
    ∀ (b : Basis K ℂ S.W) (φ : K → (ψ.stabilizer p) →ₜ* Circle),
    (∀ (j : K) (h : ψ.stabilizer p),
      mfderiv Iₘ Iₘ (ψ.action h.val) p (b j).val = ((φ j h : ℂ) • b j).val) →
    ∃ A : Matrix K I ℤ,
      (∀ j : K, ContMDiff Iₜ 𝓘(ℝ,ℂ) ∞ (fun t : T ↦ (φ j (f t) : ℂ))) ∧
      (∀ (j : K) (i : I),
        actualStockCharacterSingleDerivative ((φ j).toMonoidHom.comp f) i =
          (((2 * Real.pi * (A j i : ℝ) : ℝ) : ℂ) * Complex.I)) ∧
      ∀ (j : K) (t : T), φ j (f t) = ∏ i : I, (t i)^(A j i) := by
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  intro b φ hEigen
  let Q := actualOriginalFullHaarSliceRep ψ p Ω S
  let ρ (h : ψ.stabilizer p) (w : S.W) := Q h w
  have hSmooth := actualUnmarkedHaarSlice_phase_operator_smooth ψ p Ω S a f he
  have hu (j : K) (h : ψ.stabilizer p) : ρ h (b j) = (φ j h : ℂ) • b j := by
    apply Subtype.ext
    exact (actualOriginalFullHaarSliceRep_apply ψ p Ω S h (b j)).trans (hEigen j h)
  have hComplex (j : K) : ContMDiff Iₜ 𝓘(ℝ,ℂ) ∞ (fun t : T ↦ (φ j (f t) : ℂ)) :=
    actualNativeCircleCharacter_marked_contMDiff P ρ f (b j) (b.ne_zero j) (φ j)
      (hSmooth.clm_apply contMDiff_const) (hu j)
  obtain ⟨A,hA,hEq⟩ := actualStockCharacters_have_native_integer_matrix
    (fun j : K ↦ (φ j).toMonoidHom.comp f) hComplex
  exact ⟨A,hComplex,hA,hEq⟩

#print axioms actualUnmarkedHaarSlice_phase_operator_smooth
#print axioms actualUnmarkedHaarSlice_phase_integer_rows
end CannasHarness.Chapter28ActualUnmarkedHaarCharacterFinitePhase
