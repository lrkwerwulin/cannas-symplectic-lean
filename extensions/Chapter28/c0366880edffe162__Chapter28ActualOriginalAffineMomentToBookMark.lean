import CannasHarness.Chapter28ActualAffineMixedChartReadout
import CannasHarness.Chapter28ActualOriginalMixedMomentToBookMark

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module Topology
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter28ActualOriginalAffineMomentToBookMark
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter28ActualStockActiveLineFromNativeMax
open CannasHarness.Chapter28ActualFullPhasePeriodReadout
open CannasHarness.Chapter28ActualAffineMixedChartReadout
open CannasHarness.Chapter28ActualOriginalMixedMomentToBookMark
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29StandardCircleProductManifold

variable {N E M A L I J K Y W : Type}
  [Fintype N] [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [Group L] [TopologicalSpace L] [CompactSpace L]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "G" => (N→Circle)
local notation "DG" => CircleProductModel N
local instance stockAtlas : ChartedSpace DG G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup 𝓘(ℝ,DG) ∞ G := standardCircleProductLieGroup N

variable (ψ : SmoothAction (CircleProductModel N) (N→Circle) E M)
  (Ω : SymplecticForm E M) (μ : M→(CircleProductModel N)→L[ℝ]ℝ)
  (hμ : IsMomentMap (D:=CircleProductModel N) («G»:=N→Circle) (E:=E) (M:=M) ψ Ω μ) (p:M)
variable (χ : ψ.stabilizer p≃*(K→Circle))
variable (U : (K→ℝ)→ₗ[ℝ](N→ℝ)) (Uℤ : (K→ℤ)→ₗ[ℤ](N→ℤ))
variable (hCal : ActualFullPhaseCalibration (ψ.stabilizer p) χ U)
  (hInt : ∀a:K→ℤ,U (realIntegerLatticePoint a)=realIntegerLatticePoint (Uℤ a))
variable (normal:A→(N→ℝ)) (bound:A→ℝ) (rows:Finset A)
variable (hImage:range (actualStockMarkedMomentCovector μ)=finiteHalfspacePolytope normal bound rows)
variable (hConn:IsPreconnected (μ ⁻¹' {μ p}))
variable (B : Basis (I⊕J) ℤ (N→ℤ)) (R : Basis (I⊕J) ℝ (N→ℝ))
variable (hR : ∀j,realIntegerLatticePoint (B j)=R j) (idx:I→A)

local notation "m" => actualStockMarkedMomentCovector μ
local notation "H" => ψ.stabilizer p
local notation "b" => (fun i:I↦B (Sum.inl i))
local notation "mark" => integerTorusHom (fun k i↦b i k)

variable (C : OpenPartialHomeomorph (L×(Y×W)) M) (r:L→*(N→Circle))
variable (Φ : Y≃L[ℝ](J→ℝ)) (Ψ : W≃L[ℝ](K→ℂ))
variable (lin : Y→L[ℝ]((N→ℝ)→L[ℝ]ℝ)) (Q : W→((N→ℝ)→L[ℝ]ℝ))
variable (f : J→(N→ℝ)) (γ:ℝ)

include hμ hCal hInt hImage hConn hR in
/-- Actual original affine slice formula to actual book active mark.
No normalized mixed chart, local convex germ, signed support
test, active-line inclusion, or equality of stabilizers is supplied.
The input is the genuine original raw local affine moment chart and
the period-calibrated full representation frame; it is not the
construction of that original affine chart. -/
theorem actualOriginalNativeAffine_bookActiveMark
    (hIdx : ∀i:I,idx i∈rows) (hAct : ∀i:I,m p (normal (idx i))=bound (idx i))
    (hRow : ∀i:I,R (Sum.inl i)=normal (idx i))
    (hCover : ∀a∈rows,m p (normal a)=bound a→a∈range idx)
    (hQ:Continuous Q) (hQ0:Q 0=0) (hγ:0<γ)
    (hAxis : ∀g:L,(g,0,0)∈C.source) (hCenter : ∀g:L,C (g,0,0)=ψ.action (r g) p)
    (hM : ∀ z∈C.source,m (C z)-m p=lin z.2.1+Q z.2.2)
    (hLf : ∀ y:Y,∀ j:J,lin y (f j)=Φ y j)
    (hLu : ∀ y:Y,∀ a:K→ℤ,lin y (realIntegerLatticePoint (Uℤ a))=0)
    (hQu : ∀ w:W,∀ a:K→ℤ,Q w (realIntegerLatticePoint (Uℤ a))=
      -(γ*∑i:K,(a i:ℝ)*Complex.normSq (Ψ w i))) :
    ∃ e:I≃K,
      (∀i:I,b i=Uℤ ((Pi.basisFun ℤ K) (e i))) ∧
      (∀a:I→Circle,(χ.symm (fun k↦a (e.symm k))).val=mark a) ∧
      range mark=(H:Set G) ∧ IsClosedEmbedding (mark : (I→Circle)→G) := by
  let C' := actualAffineSignedChart Φ Ψ Q f hQ C
  obtain ⟨ha,hc,hf,hw⟩ := actualAffineSignedChart_readout Φ Ψ Q f hQ C m p (fun g:L↦ψ.action (r g) p)
    lin (fun a:K→ℤ↦realIntegerLatticePoint (Uℤ a)) γ hQ0 hAxis hCenter hM hLf hLu hQu
  exact actualOriginalNativeMixed_bookActiveMark ψ Ω μ hμ p Uℤ normal bound rows hImage hConn
    C' r ha hc f γ hγ hf hw χ U hCal hInt B R hR idx hIdx hAct hRow hCover

end CannasHarness.Chapter28ActualOriginalAffineMomentToBookMark

