import CannasHarness.Chapter28ActualUnmarkedCentralFiberFermat
import CannasHarness.Chapter28ActualOriginalUnmarkedPrimitiveLocalMaximum
import CannasHarness.Chapter28ActualOriginalCentralFiberLocalOrbit

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalUnmarkedCentralFiberLocalOrbit
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOrbitSymplecticSubspace
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullHaarOrbitRightInverse
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualOriginalUnmarkedStabilizerPeriodLattice
open CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterColumns
open CannasHarness.Chapter28ActualOriginalUnmarkedPrimitiveToricPhase
open CannasHarness.Chapter28ActualUnmarkedPrimitiveBochner
open CannasHarness.Chapter28ActualOriginalUnmarkedPrimitiveLocalMaximum
open CannasHarness.Chapter28ActualUnmarkedCentralFiberFermat
open CannasHarness.Chapter28ActualOriginalCentralFiberLocalOrbit

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- Exact original central vector fiber in an open native window, with
one normalized equivariant chart and the same genuine primitive local
maxima. Only the larger chart source, not the final window, is asserted
invariant by the displayed phase action. -/
structure ActualOriginalUnmarkedCentralFiberPatch {K : Type} [Fintype K]
    (ψ : SmoothAction D G E M) (p : M) (μ : M → D →L[ℝ] ℝ) (a : K → N → ℤ) where
  chart : PartialDiffeomorph Iₘ Iₘ M E ∞
  window : Set M
  window_open : IsOpen window
  center_mem : p ∈ window
  window_in_source : window ⊆ chart.source
  chart_center : chart p = 0
  inverse_center : chart.symm 0 = p
  inverse_jet : (mfderiv Iₘ Iₘ chart.symm 0 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E
  chart_equivariant : ∀ q ∈ chart.source, ∀ t : K → Circle,
    ψ.action (actualIntegerArrayMonomial a t) q ∈ chart.source ∧
      chart (ψ.action (actualIntegerArrayMonomial a t) q) =
        (mfderiv Iₘ Iₘ (ψ.action (actualIntegerArrayMonomial a t)) p : E →L[ℝ] E) (chart q)
  local_fiber_orbit : ∀ q ∈ window, μ q = μ p ↔ q ∈ ψ.orbit p
  primitive_local_max : ∀ k : K,
    IsLocalMax (fun q : M ↦ μ q (actualUnmarkedPrimitiveAmbientVelocity a k)) p

variable [T2Space M]

/-- A faithful primitive coordinate supplier on the real original slice
gives the exact central-fiber orbit patch without a supplied ambient
basis or local orbit premise. The proof combines the derived intrinsic
Fermat locus with the actual residual moment and orbit jets. -/
theorem actualOriginalUnmarkedCentralFiber_localOrbit_of_slicePhase
    {K : Type} [Fintype K] (ψ : SmoothAction D G E M) (p : M) (a : K → N → ℤ)
    (χ : (ψ.stabilizer p) ≃ₜ* (K → Circle))
    (hInv : ∀ t : K → Circle, (χ.symm t).val = actualIntegerArrayMonomial a t)
    (Ω : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hω : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (P : NativeCompatibleHermitianData S.W)
    (hB : P.B = (actualNativeOrbitBilinear Ω.form p).restrict S.W) :
    letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
    ∀ b : Basis K ℂ S.W,
      (∀ (t : K → Circle) (j : K),
        (mfderiv Iₘ Iₘ (ψ.action (actualIntegerArrayMonomial a t)) p : E →L[ℝ] E)
          (b j).val = ((t j : ℂ) • b j).val) →
      Nonempty (ActualOriginalUnmarkedCentralFiberPatch ψ p μ a) := by
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  intro b hb
  obtain ⟨_f,_hf,_hf0,_hf₀,_hF,hLocalMax⟩ :=
    actualOriginalUnmarkedPrimitiveMoment_local_maximum ψ p a χ hInv Ω μ hω hμ S P hB b hb
  have hMax (k : K) : IsLocalMax (fun q : M ↦ μ q (actualUnmarkedPrimitiveAmbientVelocity a k)) p := by
    obtain ⟨_c,_A,_V,_hA,_hCA,_hVo,_hpV,_hVs,hm,_hEq⟩ := hLocalMax k
    exact hm
  have hp (t : K → Circle) : ψ.action (actualIntegerArrayMonomial a t) p = p := by
    rw [← hInv t]
    exact (χ.symm t).property
  obtain ⟨e,he,he0,hi,_hD,hJet,hEquiv⟩ := exists_actualUnmarkedMonomialBochnerChart ψ p a hp
  obtain ⟨V,hVo,hpV,hVs,hVF⟩ :=
    actualUnmarkedPrimitiveLevels_near_lie_in_fixedComplement ψ p a hp χ hInv Ω μ hω hμ S P e he
      (fun q hq t ↦ (hEquiv q hq t).2) hMax b hb
  let B := actualNativeOrbitBilinear Ω.form p
  let Z := actualOriginalFullHaarSliceOrthogonal ψ p Ω S
  have hWZ : IsCompl S.W Z := actualSymplecticSummand_isCompl_ortho B
    (actualNativeOrbitBilinear_alt Ω.form p).isRefl S.W S.slice_form_nondegenerate
  have hNear (q : M) (hq : q ∈ V) (hμq : μ q = μ p) : e q ∈ Z :=
    hVF q hq (fun k ↦ congrArg (fun v : D →L[ℝ] ℝ ↦ v (actualUnmarkedPrimitiveAmbientVelocity a k)) hμq)
  obtain ⟨A,hAo,hpA,hAV,hOrbit⟩ :=
    actualOriginalCentralFiber_localOrbit_on_normalizedChart ψ p Ω μ hμ S.W e he0 hi hJet
      V hVo hpV hVs S.orbit_slice_split hWZ hNear
  exact ⟨⟨e,A,hAo,hpA,hAV.trans hVs,he0,hi,hJet,hEquiv,hOrbit,hMax⟩⟩

variable [PreconnectedSpace M]

/-- For each actual point of the original effective half-dimensional
Hamiltonian torus action, its original center fiber is locally just its
orbit. The original saturated character lattice and literal primitive
phase are constructed, not supplied. No global moment image or fiber
hypothesis is needed for this local result. -/
theorem exists_actualOriginalUnmarkedCentralFiber_localOrbit
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    ∃ (K : Type) (hK : Fintype K) (φ : K → ψ.stabilizer p →ₜ* Circle),
      letI : Fintype K := hK
      ∃ (L : ActualUnmarkedCharacterPeriodLattice (ψ.stabilizer p) φ)
        (χ : (ψ.stabilizer p) ≃ₜ* (K → Circle)),
        let a := actualUnmarkedPrimitiveCharacterColumn L
        (∀ (h : ψ.stabilizer p) (k : K), χ h k = φ k h) ∧
        (∀ t : K → Circle, (χ.symm t).val = actualIntegerArrayMonomial a t) ∧
        (∀ (j : K) (m : ℤ) (z : N → ℤ), m • z = a j → IsUnit m) ∧
        range (actualIntegerArrayMonomial a) = (ψ.stabilizer p : Set G) ∧
        Nonempty (ActualOriginalUnmarkedCentralFiberPatch ψ p μ a) := by
  obtain ⟨S,P,hB,K,hK,b,φ,L,χ,hχ,hInv,hPrim,_hEmb,hRng,hb⟩ :=
    exists_actualOriginalUnmarkedPrimitiveToricPhase ψ p Ω μ hμ hω hEff hToric
  letI : Fintype K := hK
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  let a := actualUnmarkedPrimitiveCharacterColumn L
  have h := actualOriginalUnmarkedCentralFiber_localOrbit_of_slicePhase ψ p a χ hInv Ω μ hω hμ
    S P hB b hb
  exact ⟨K,hK,φ,L,χ,hχ,hInv,hPrim,hRng,h⟩

#print axioms actualOriginalUnmarkedCentralFiber_localOrbit_of_slicePhase
#print axioms exists_actualOriginalUnmarkedCentralFiber_localOrbit
end CannasHarness.Chapter28ActualOriginalUnmarkedCentralFiberLocalOrbit
