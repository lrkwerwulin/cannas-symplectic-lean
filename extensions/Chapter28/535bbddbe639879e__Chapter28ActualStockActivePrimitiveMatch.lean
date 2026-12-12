import CannasHarness.Chapter28ActualStockMomentActiveNormalMatch
import CannasHarness.Chapter28ActualStockMarkedLeftPeriodBasis
import CannasHarness.Chapter28ActualSameMomentGermPrimitiveNormals

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualStockActivePrimitiveMatch
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice
open CannasHarness.Chapter28ActualStockNativePeriodMomentCone
open CannasHarness.Chapter28ActualStockMomentActiveNormalMatch
open CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer
open CannasHarness.Chapter28ActualStockMarkedLeftPeriodBasis
open CannasHarness.Chapter28ActualStockProperPeriodComplement
open CannasHarness.Chapter28ActualSameMomentGermPrimitiveNormals
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockAmbientPrimitiveCurveMatching
open CannasHarness.Chapter29StandardCircleProductManifold

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (Fin n→Circle)
local notation "V" => (Fin n→ℝ)
local notation "B" => CircleProductModel (Fin n)
local notation "VD" => (V→L[ℝ]ℝ)
local notation "BD" => (B→L[ℝ]ℝ)
local notation "Iᵀ" => 𝓘(ℝ,B)
local notation "Iᴿ" => 𝓘(ℝ,ℝ)
local instance stockCharts : ChartedSpace B T := standardCircleProductChartedSpace (Fin n)
variable (ψ : SmoothAction (CircleProductModel (Fin n)) (Fin n→Circle) E M) (p : M)
local notation "P" => fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))
local notation "L" => actualOriginalStockNativePeriodLattice ψ p
local notation "δ" => actualOriginalStockMomentDualEquiv
variable {J : Type}

/-- The genuinely constructed intrinsic primitive one-parameter
subgroup is literally the stock period line of the corresponding
transported original integral vector. -/
theorem actualOriginalStockPeriodBasisCurve_ambient
    (b : Basis J ℤ L) (j : J) (γ : ℝ→(ψ.stabilizer p))
    (h0 : γ 0=1) (hMul : ∀ t s,γ (t+s)=γ t*γ s)
    (hJet : HasMFDerivAt Iᴿ Iᵀ (fun t↦(γ t).val) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (b j).val.val)) :
    ∀ t : ℝ,(γ t).val=actualTorusPeriodization
      (t•stockIntegralPeriodCast (actualOriginalStockPeriodBasis ψ p b j).val) := by
  let v : V := stockIntegralPeriodCast (actualOriginalStockPeriodBasis ψ p b j).val
  have hV : actualStockPeriodExponentialJet v=(b j).val.val :=
    actualOriginalStockPeriodBasis_jet ψ p b j
  have hJet' : HasMFDerivAt Iᴿ Iᵀ (fun t↦(γ t).val) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet v)) := by
    rwa [hV]
  have he := actualStockAmbientPrimitiveCurve_eq_stockPeriodLine v (fun t↦(γ t).val)
    (congrArg Subtype.val h0) (fun t s↦congrArg Subtype.val (hMul t s)) hJet'
  exact congrFun he

variable [T2Space M] [CompactSpace M]

/-- The full marked original native primitive normals equal the
actual active primitive book rows, up to a genuine permutation.
The finite presentation is for the same GLOBAL original moment
image, and the left columns are the complete active subfamily of
an actual ambient integral basis. No basis equality or primitive
curve equality is assumed. -/
theorem actualOriginalStockActiveRows_nativePrimitiveMatch
    {I Free : Type} [Finite I] [Fintype Free]
    (b : Basis J ℤ L) (μ : M→BD) (hμ : Continuous μ)
    (U : Set BD) (hU : IsOpen U) (hU0 : (0:BD)∈U)
    (W : Set M) (hW : IsOpen W) (hFiber : μ ⁻¹' ({μ p}:Set BD)⊆W)
    (hLocal : ∀ η∈U, μ p+η∈μ '' W ↔ ∀j : J,η (b j).val.val≤0)
    (normal : I→V) (bound : I→ℝ)
    (hΔ : ∀ x : VD, x∈range (δ ∘ μ) ↔ ∀ i : I,x (normal i)≤bound i)
    (basis : Basis ((actualMomentActiveRows normal bound (δ (μ p)))⊕Free) ℤ (Fin n→ℤ))
    (hLeft : ∀ i : actualMomentActiveRows normal bound (δ (μ p)),
      stockIntegralPeriodCast (basis (Sum.inl i))=normal i.val) :
    ∃ e : actualMomentActiveRows normal bound (δ (μ p))≃J,
      (∀ i,basis (Sum.inl i)=(actualOriginalStockPeriodBasis ψ p b (e i)).val) ∧
      (∀ i,actualStockPeriodExponentialJet (normal i.val)=(b (e i)).val.val) := by
  classical
  let A := actualMomentActiveRows normal bound (δ (μ p))
  letI : Finite A := Finite.of_injective Subtype.val Subtype.val_injective
  letI : Fintype A := Fintype.ofFinite A
  let v : A→V := fun i↦normal i.val
  have hSpan := actualOriginalStockMomentGermActiveRows_span ψ p b μ hμ U hU hU0 W hW hFiber hLocal normal bound hΔ
  have hS : P=stockLeftColumnSpan basis := by
    rw [hSpan,stockLeftColumnSpan]
    simp only [hLeft]
  let Q := stockProperPeriodSubmodule (stockLeftColumnSpan basis)
  let S := stockProperPeriodSubmodule P
  let eQ : Q≃ₗ[ℤ]S := LinearEquiv.ofEq Q S (congrArg stockProperPeriodSubmodule hS.symm)
  let d : Basis A ℤ S := (actualStockMarkedLeftPeriodBasis basis).map eQ
  have hd (i : A) : (d i).val=basis (Sum.inl i) := by
    change (actualStockMarkedLeftPeriodBasis basis i).val=_
    exact actualStockMarkedLeftPeriodBasis_val basis i
  let b₀ := actualOriginalStockPeriodBasis ψ p b
  have hC := actualOriginalStockMomentGermActiveRows_cone_eq ψ p b μ hμ U hU hU0
    W hW hFiber hLocal normal bound hΔ
  have hc : actualMarkedMomentCone (fun j : J↦stockIntegralPeriodCast (b₀ j).val)=
      actualMarkedMomentCone (fun i : A↦stockIntegralPeriodCast (d i).val) := by
    simpa only [hd,hLeft] using hC
  obtain ⟨e,he⟩ := actualSameMarkedCone_reindex_integral_normals P b₀ d hc
  have hV (i : A) : basis (Sum.inl i)=(b₀ (e i)).val :=
    (hd i).symm.trans (congrArg Subtype.val (he i))
  exact ⟨e,hV,fun i↦by
    rw [←hLeft i,hV i]
    exact actualOriginalStockPeriodBasis_jet ψ p b (e i)⟩

end CannasHarness.Chapter28ActualStockActivePrimitiveMatch
