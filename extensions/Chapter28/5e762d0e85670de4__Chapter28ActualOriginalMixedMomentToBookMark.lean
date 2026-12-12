import CannasHarness.Chapter28ActualMixedSignedSupport
import CannasHarness.Chapter28ActualNativeBookActiveFactors

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module Topology
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter28ActualOriginalMixedMomentToBookMark
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Chapter28ActualStockActiveLineFromNativeMax
open CannasHarness.Chapter28ActualFullPhasePeriodReadout
open CannasHarness.Chapter28ActualMixedOrbitCenterSaturation
open CannasHarness.Chapter28ActualMixedSignedSupport
open CannasHarness.Chapter28ActualNativeBookActiveFactors
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29StandardCircleProductManifold

variable {N E M L I J K A : Type}
  [Fintype N] [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [Group L] [TopologicalSpace L] [CompactSpace L]
local notation "G" => (N→Circle)
local notation "DG" => CircleProductModel N
local notation "DC" => CircleProductModel (Fin 1)
local instance stockAtlas : ChartedSpace DG G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup 𝓘(ℝ,DG) ∞ G := standardCircleProductLieGroup N

variable (ψ : SmoothAction (CircleProductModel N) (N→Circle) E M) (Ω : SymplecticForm E M)
variable (μ : M→(CircleProductModel N)→L[ℝ]ℝ)
variable (hμ : IsMomentMap (D:=CircleProductModel N) («G»:=N→Circle) (E:=E) (M:=M) ψ Ω μ) (p:M)
variable (Uℤ : (K→ℤ)→ₗ[ℤ](N→ℤ))
variable (normal:A→(N→ℝ)) (bound:A→ℝ) (rows:Finset A)
variable (hImage:range (actualStockMarkedMomentCovector μ)=finiteHalfspacePolytope normal bound rows)
variable (hConn:IsPreconnected (μ ⁻¹' {μ p}))

variable (C : OpenPartialHomeomorph (SignedCell L J K) M)
variable (r : L→*(N→Circle))
variable (hAxis : ∀ g:L,actualCenterAxis (J:=J) (K:=K) g∈C.source)
variable (hCenter : ∀ g:L,C (actualCenterAxis (J:=J) (K:=K) g)=ψ.action (r g) p)
variable (f : J→(N→ℝ)) (γ : ℝ) (hγ : 0<γ)

local notation "m" => actualStockMarkedMomentCovector μ
local notation "u" => (fun a:K→ℤ↦realIntegerLatticePoint (Uℤ a))
local notation "S" => (fun a:K→ℤ↦restrictedMoment (D':=DC) μ (actualStockIntegerCircle (Uℤ a)))
local notation "X" => actualStockCirclePeriodGenerator
local notation "H" => ψ.stabilizer p

variable (hFree : ∀ z∈C.source,∀ j:J,
  actualStockMarkedMomentCovector μ (C z) (f j)-actualStockMarkedMomentCovector μ p (f j)=z.2.1 j)
variable (hWeight : ∀ z∈C.source,∀ a:K→ℤ,
  actualStockMarkedMomentCovector μ (C z) (realIntegerLatticePoint (Uℤ a))-
    actualStockMarkedMomentCovector μ p (realIntegerLatticePoint (Uℤ a))=
      -(γ*∑i:K,(a i:ℝ)*Complex.normSq (z.2.2 i)))

omit [Fintype J] [DecidableEq K] in
include hμ hImage hConn hCenter hAxis hγ hFree hWeight in
/-- Derive the signed support for the true restricted original
Hamiltonian, with unchanged period-one clock. Convexity comes
from the original finite halfspaces and orbit-center invariance
from the actual original equivariant moment equation. The full
native central fiber supplied by §27.1 is used in the same marking. -/
theorem actualOriginalNativeMixed_signedSupport (a:K→ℤ) :
    (∀q:M,S a q X≤S a p X) ↔ ∀k:K,0≤a k := by
  let j := actualStockPeriodExponentialJet (K:=N)
  let A₀ := (ContinuousLinearMap.compL ℝ (N→ℝ) DG ℝ).flip j
  have hcm : Continuous m := A₀.continuous.comp hμ.smooth.continuous
  have hF : m ⁻¹' {m p}=μ ⁻¹' {μ p} := by
    ext q
    change m q=m p ↔ μ q=μ p
    constructor
    · intro h
      ext y
      obtain ⟨v,rfl⟩ := (actualStockPeriodExponentialJet_bijective (K:=N)).2 y
      exact congrArg (fun f : (N→ℝ)→L[ℝ]ℝ↦f v) h
    · intro he
      exact congrArg (fun f:DG→L[ℝ]ℝ↦f.comp j) he
  have hC : IsPreconnected (m ⁻¹' {m p}) := hF.symm ▸ hConn
  have hCv : Convex ℝ (range m) := by
    rw [hImage]
    intro x hx y hy a b ha hb hab i hi
    change a*x (normal i)+b*y (normal i)≤bound i
    calc
      _≤a*bound i+b*bound i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i hi) ha) (mul_le_mul_of_nonneg_left (hy i hi) hb)
      _=bound i := by rw [←add_mul,hab,one_mul]
  let b (g:L) := ψ.action (r g) p
  have hBp : b 1=p := by
    change ψ.action (r 1) p=p
    rw [map_one,ψ.one]
  have hInv (g:L) : m (b g)=m p := by
    have he : μ (b g)=μ p := by
      ext Y
      change μ (ψ.action (r g) p) Y=μ p Y
      rw [hμ.equivariant,abelian_adjoint]
    exact congrArg (fun f:DG→L[ℝ]ℝ↦f.comp j) he
  have hr := actualMixedChart_signedSupport_iff C m p b hCenter hAxis f u γ hγ
    hInv hFree hWeight 1 hBp hC hcm hCv a
  simpa only [actualStockIntegerRestrictedMoment_eval] using hr

variable (χ : ψ.stabilizer p≃*(K→Circle)) (U : (K→ℝ)→ₗ[ℝ](N→ℝ))
variable (hCal : ActualFullPhaseCalibration (ψ.stabilizer p) χ U)
  (hInt : ∀ a:K→ℤ,U (realIntegerLatticePoint a)=realIntegerLatticePoint (Uℤ a))
variable (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
variable (hR:∀ j,realIntegerLatticePoint (B j)=R j) (idx:I→A)
local notation "b" => (fun i:I↦B (Sum.inl i))
local notation "mark" => integerTorusHom (fun k i↦b i k)

include hμ hImage hConn hCenter hAxis hγ hFree hWeight hCal hInt hR in
/-- The actual original mixed chart, connected native central
fiber, and genuine full-H phase calibration imply the exact book
active mark, all original phase inverse comparisons, and primitive
permutation. A signed support test or original active stabilizer
inclusion is no longer an input. Constructing this chart from raw
arbitrary original geometry is logically subsequent. -/
theorem actualOriginalNativeMixed_bookActiveMark
    (hIdx : ∀ i:I,idx i∈rows) (hAct : ∀ i:I,m p (normal (idx i))=bound (idx i))
    (hRow : ∀ i:I,R (Sum.inl i)=normal (idx i))
    (hCover : ∀ i∈rows,m p (normal i)=bound i→i∈range idx) :
    ∃ e:I≃K,
      (∀i:I,b i=Uℤ ((Pi.basisFun ℤ K) (e i))) ∧
      (∀a:I→Circle,(χ.symm (fun k↦a (e.symm k))).val=mark a) ∧
      range mark=(H:Set G) ∧ IsClosedEmbedding (mark : (I→Circle)→G) :=
  actualNativeHamiltonian_bookActiveMark ψ Ω μ hμ p χ U Uℤ hCal hInt B R hR
    normal bound rows idx hImage hIdx hAct hRow hCover
    (actualOriginalNativeMixed_signedSupport ψ Ω μ hμ p Uℤ normal bound rows hImage hConn
      C r hAxis hCenter f γ hγ hFree hWeight)

end CannasHarness.Chapter28ActualOriginalMixedMomentToBookMark

