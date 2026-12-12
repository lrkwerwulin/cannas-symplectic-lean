import CannasHarness.Chapter28ActualStockActiveLineFromNativeMax
import CannasHarness.Chapter28ActualPrimitivePhaseEmbedding

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeBookActiveFactors
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Chapter28ActualStockActiveLineFromNativeMax
open CannasHarness.Chapter28ActualFullPhasePeriodReadout
open CannasHarness.Chapter28ActualSignedMomentPhaseMatch
open CannasHarness.Chapter28ActualPrimitivePhaseEmbedding
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29StandardCircleProductManifold

variable {N E M I J K A : Type}
  [Fintype N] [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "G" => (N→Circle)
local notation "DG" => CircleProductModel N
local notation "DC" => CircleProductModel (Fin 1)
local instance stockAtlas : ChartedSpace DG G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup 𝓘(ℝ,DG) ∞ G := standardCircleProductLieGroup N

variable (ψ : SmoothAction (CircleProductModel N) (N→Circle) E M)
  (Ω : SymplecticForm E M)
  (μ : M→(CircleProductModel N)→L[ℝ]ℝ)
  (hμ : IsMomentMap (D:=CircleProductModel N) («G»:=N→Circle) (E:=E) (M:=M) ψ Ω μ) (p:M)
variable (χ : ψ.stabilizer p≃*(K→Circle))
variable (U : (K→ℝ)→ₗ[ℝ](N→ℝ)) (Uℤ : (K→ℤ)→ₗ[ℤ](N→ℤ))
variable (hCal : ActualFullPhaseCalibration (ψ.stabilizer p) χ U)
  (hInt : ∀ a:K→ℤ,U (realIntegerLatticePoint a)=realIntegerLatticePoint (Uℤ a))
variable (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
variable (hR:∀ j,realIntegerLatticePoint (B j)=R j)
variable (normal:A→(N→ℝ)) (bound:A→ℝ) (rows:Finset A) (idx:I→A)
variable (hImage:range (actualStockMarkedMomentCovector μ)=finiteHalfspacePolytope normal bound rows)

local notation "H" => ψ.stabilizer p
local notation "m" => actualStockMarkedMomentCovector μ
local notation "b" => (fun i:I↦B (Sum.inl i))
local notation "mark" => integerTorusHom (fun k i↦b i k)
local notation "S" => (fun a:K→ℤ↦restrictedMoment (D':=DC) μ (actualStockIntegerCircle (Uℤ a)))
local notation "X" => actualStockCirclePeriodGenerator

variable (hIdx : ∀ i:I,idx i∈rows)
variable (hAct : ∀ i:I,actualStockMarkedMomentCovector μ p (normal (idx i))=bound (idx i))
variable (hRow : ∀ i:I,R (Sum.inl i)=normal (idx i))
variable (hCover : ∀ j∈rows,actualStockMarkedMomentCovector μ p (normal j)=bound j→j∈range idx)
variable (hRates : ∀ a:K→ℤ, (∀ q:M,
    restrictedMoment (D':=CircleProductModel (Fin 1)) μ (actualStockIntegerCircle (Uℤ a)) q actualStockCirclePeriodGenerator≤
    restrictedMoment (D':=CircleProductModel (Fin 1)) μ (actualStockIntegerCircle (Uℤ a)) p actualStockCirclePeriodGenerator) ↔ ∀ k:K,0≤a k)

include hμ hCal hInt hR hImage hIdx hAct hRow hCover hRates in
/-- Actual native Hamiltonian data produce the active line inclusion
before matching. Hence the entire book active block is the same
embedded original stabilizer, with exact original phases. The
signed scalar support equivalence for the restricted action remains
the distinctly named analytic input. -/
theorem actualNativeHamiltonian_bookActiveMark :
    ∃ e:I≃K,
      (∀i:I,b i=Uℤ ((Pi.basisFun ℤ K) (e i))) ∧
      (∀a:I→Circle,(χ.symm (fun k↦a (e.symm k))).val=mark a) ∧
      range mark=(H:Set G) ∧ IsClosedEmbedding (mark : (I→Circle)→G) := by
  have hLine (i:I) : ∀ t:ℝ,
      actualTorusPeriodization (t•realIntegerLatticePoint (b i))∈H := by
    apply actualStockIntegralLine_mem_stabilizer_of_globalMax ψ Ω μ hμ p (b i)
    intro q
    rw [hR,hRow,hAct]
    have hq : m q∈finiteHalfspacePolytope normal bound rows := hImage ▸ mem_range_self q
    exact hq (idx i) (hIdx i)
  have hSigned (a:K→ℤ) :
      (∀q:M,m q (realIntegerLatticePoint (Uℤ a))≤m p (realIntegerLatticePoint (Uℤ a))) ↔
        ∀ k:K,0≤a k := by
    simpa only [actualStockIntegerRestrictedMoment_eval] using hRates a
  obtain ⟨e,he,hPhase⟩ := actualSignedMoment_matches_primitivePhases
    B R hR normal bound rows idx H χ U Uℤ hCal hInt m p hImage hIdx hAct hRow hCover hLine hSigned
  exact ⟨e,he,actualPrimitivePhase_embedding_value H χ b e hLine hPhase,
    actualPrimitivePhase_embedding_range H χ b e hLine hPhase,
    actualPrimitivePhase_embedding_closed H χ b e hLine hPhase⟩

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

include hμ hCal hInt hR hImage hIdx hAct hRow hCover hRates in
/-- After genuine full-H weight lines have been constructed, their
originating complex representation intertwines on the entire book
active torus, not just individual primitive circles or derivatives. -/
theorem actualNativeHamiltonian_bookActiveSlice
    (ρ : H→*(W≃L[ℝ]W)) (F : W≃L[ℝ](K→ℂ))
    (hRep : ∀g:H,∀w:W,∀k:K,F (ρ g w) k=(χ g k:ℂ)*F w k) :
    ∃ e:I≃K,
      range mark=(H:Set G) ∧
      ∀ a:I→Circle,∃ g:H,g.val=mark a ∧
        ∀ w:W,∀ i:I,F (ρ g w) (e i)=(a i:ℂ)*F w (e i) := by
  obtain ⟨e,_he,hVal,hH,_hEmb⟩ := actualNativeHamiltonian_bookActiveMark
    ψ Ω μ hμ p χ U Uℤ hCal hInt B R hR normal bound rows idx hImage hIdx hAct hRow hCover hRates
  refine ⟨e,hH,?_⟩
  intro a
  let g := χ.symm (fun k↦a (e.symm k))
  refine ⟨g,hVal a,?_⟩
  intro w i
  rw [hRep]
  have he : χ g (e i)=a i := by
    simp [g]
  rw [he]

end CannasHarness.Chapter28ActualNativeBookActiveFactors

