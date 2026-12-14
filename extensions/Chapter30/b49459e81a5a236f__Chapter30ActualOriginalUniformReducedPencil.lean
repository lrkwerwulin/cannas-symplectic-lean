import CannasHarness.Chapter30ActualNativeClockPencilDifferential
import CannasHarness.Chapter30ActualOriginalFreeReferenceDH

/-! A single positive clock radius for the actual original free
reference quotient, in arbitrary dimension. The genuine reference
connection, corrected closed descendant and moving quotient are
from the same original proper Hamiltonian circle action. There is
no supplied native nondegeneracy, chartwise horizon, or flow. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30ActualJointPencil Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K] {M : Type} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension K n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IF" => 𝓘(ℝ,EF)
local instance actualNativeOriginalUniformReducedPencilCharts : ChartedSpace D G := standardCircleProductChartedSpace K

variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Atlas" => actualRankOneOriginalReferenceStockAtlas hμ c rOK hω hFree
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation "Curv" => BookNativeStockWeightedReferenceCurvature Atlas
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "Band(" C ")" => L×Clock(C)
local notation:max "BaseBand(" C ")" => Q×Clock(C)
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "rankAt(" C "," t ")" => actual_rank_one_proper_flow_layer_rank hμ c C t
local notation:max "freeAt(" C "," t ")" => actual_original_rank_one_flow_layer_free hμ c hFree C t

theorem exists_actual_rank_one_original_uniform_buffered_reduced_pencil (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
    ∃ (C : CFlow) (K0 : Curv) (Γ : Form (EF×ℝ) (BaseBand(C)) 2) (ε : ℝ),
      0<ε ∧ ε<C.bump.rIn ∧ Γ.IsSmooth ∧ Γ.IsClosed ∧
      Form.pullback (E:=EL×ℝ) (actualNativeStockClockProjection π C.bump.rIn) Γ=
        actualRankOneOriginalBasicTubeForm hμ c rOK hω hFree C K0 ∧
      ∀ (t : Clock(C)), |t.val|<ε →
        let θ := actualNativeClosedClockPrimitive t Γ
        let P := fun s : ℝ => actualNativeClockRelativePencil W0.form K0.beta Γ s t
        θ.IsSmooth ∧
        (∀ s∈Icc (-1:ℝ) 2,(P s).IsSymplectic) ∧
        ∀ (s : ℝ) (q : Q), Form.exteriorDerivative (P s) q=0 ∧
          HasDerivAt (fun u : ℝ => (show EF [⋀^Fin 2]→L[ℝ]ℝ from P u q))
            (show EF [⋀^Fin 2]→L[ℝ]ℝ from Form.exteriorDerivative θ q) s := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  letI : CompactSpace Q := actual_rank_one_original_reference_base_compact hμ c
    (hP.isCompact_preimage (isCompact_singleton (x:=c)))
  let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
  obtain ⟨C,K0,Γ,⟨hΓs,hΓc,hΓ⟩,_⟩ :=
    exists_actual_rank_one_original_proper_basic_tube hμ c rOK hω hFree hP
  let b := (EuclideanSpace.basisFun (Fin (2*actualFreeReducedHalfDimension K n)) ℝ).toBasis
  have hRef := actual_rank_one_original_fixed_clock_reference_form hμ c rOK hω hFree C K0 Γ hΓ
  obtain ⟨ε,hε,hr,hND⟩ := exists_actual_native_clock_pencil_uniform_nondegenerate
    C.bump.rIn_pos b W0 K0.beta K0.beta_smooth Γ hΓs hRef
  refine ⟨C,K0,Γ,ε,hε,hr,hΓs,hΓc,hΓ,?_⟩
  intro t ht
  let θ := actualNativeClosedClockPrimitive t Γ
  let P := fun s : ℝ => actualNativeClockRelativePencil W0.form K0.beta Γ s t
  have hΓt := actual_rank_one_original_fixed_clock_reduced_form hμ c rOK hω hFree C t K0 Γ hΓ
  have hEx := actual_rank_one_original_flow_layer_exact_difference hμ c rOK hω hFree C t K0 Γ hΓs hΓc hΓ
  have hD : Form.pullback (E:=EF) (actualNativeClockSection t) Γ-W0.form=Form.exteriorDerivative θ := by
    let B := actualRankOneOriginalFlowReducedOnReference hμ c rOK hω hFree C t
    change Form.pullback (E:=EF) (actualNativeClockSection t) Γ=B+t.val • K0.beta at hΓt
    rw [hΓt,show B=W0.form-t.val • K0.beta+Form.exteriorDerivative θ from hEx.2]
    abel
  have hProp (s : ℝ) : (P s).IsSmooth ∧ (P s).IsClosed :=
    actual_native_clock_relative_pencil_smooth_closed
      W0.form K0.beta W0.isSymplectic.1 W0.isSymplectic.2.1 K0.beta_smooth K0.beta_closed Γ hΓs hΓc s t
  refine ⟨hEx.1,fun s hs=>⟨(hProp s).1,(hProp s).2,hND t ht s hs⟩,?_⟩
  intro s q
  exact ⟨actual_native_closed_two_exterior_zero _ (hProp s).2 q,
    actual_native_clock_pencil_derivative_exact W0.form K0.beta Γ s t q θ hD⟩

#print axioms exists_actual_rank_one_original_uniform_buffered_reduced_pencil
end CannasHarness.Smooth.Ch30ActualBasicBand
