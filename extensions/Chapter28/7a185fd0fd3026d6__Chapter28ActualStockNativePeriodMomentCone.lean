import CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice
import CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer
import CannasHarness.Chapter28ActualCompactMomentSaturation
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualStockNativePeriodMomentCone
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualStockNativeStabilizerPeriodLattice
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer
open CannasHarness.Chapter28ActualCompactMomentSaturation
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter29StandardCircleProductManifold

variable {n : ℕ}
local notation "T" => (Fin n→Circle)
local notation "V" => (Fin n→ℝ)
local notation "B" => CircleProductModel (Fin n)
local notation "VD" => (V→L[ℝ]ℝ)
local notation "BD" => (B→L[ℝ]ℝ)
local instance stockCharts : ChartedSpace B T := standardCircleProductChartedSpace (Fin n)

/-- Exact continuous dual transport along the genuine period-one
native jet; this is not a separate angle or scale convention. -/
def actualOriginalStockMomentDualEquiv : BD≃L[ℝ]VD :=
  let L : V≃L[ℝ]B :=
    (LinearEquiv.ofBijective (actualStockPeriodExponentialJet (K:=Fin n)).toLinearMap
      actualStockPeriodExponentialJet_bijective).toContinuousLinearEquiv
  L.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem actualOriginalStockMomentDualEval (η : BD) (v : V) :
    actualOriginalStockMomentDualEquiv η v=η (actualStockPeriodExponentialJet v) := rfl

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction (CircleProductModel (Fin n)) (Fin n→Circle) E M) (p : M)
variable {J : Type}
local notation "L" => actualOriginalStockNativePeriodLattice ψ p
local notation "P" => fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))

/-- Transport a basis of actual native unit returns to the precise
submodule of the original marked ambient integer lattice. -/
def actualOriginalStockPeriodBasis (b : Basis J ℤ L) :
    Basis J ℤ (stockProperPeriodSubmodule P) :=
  b.map (actualOriginalStockIntegralPeriodEquiv ψ p).symm

theorem actualOriginalStockPeriodBasis_jet (b : Basis J ℤ L) (j : J) :
    actualStockPeriodExponentialJet (stockIntegralPeriodCast (actualOriginalStockPeriodBasis ψ p b j).val)=
      (b j).val.val := by
  rw [←actualOriginalStockIntegralPeriodEquiv_native_val ψ p]
  change (((actualOriginalStockIntegralPeriodEquiv ψ p)
    ((actualOriginalStockIntegralPeriodEquiv ψ p).symm (b j))).val).val=_
  rw [LinearEquiv.apply_symm_apply]

variable [CompactSpace M]

/-- Move a true local native cone description to the SAME fixed
ambient marked moment image, not an independently chosen cone.
Compactness and containment of the entire original moment fiber
are used to pass from a local image to the full image germ. -/
theorem actualOriginalStockMomentGerm_transport
    (b : Basis J ℤ L) (μ : M→BD) (hμ : Continuous μ)
    (U : Set BD) (hU : IsOpen U) (hU0 : (0:BD)∈U)
    (W : Set M) (hW : IsOpen W) (hFiber : μ ⁻¹' ({μ p}:Set BD)⊆W)
    (hLocal : ∀ η∈U, μ p+η∈μ '' W ↔ ∀j : J,η (b j).val.val≤0) :
    ∃ A : Set VD,IsOpen A ∧ (0:VD)∈A ∧
      ∀ ξ∈A, actualOriginalStockMomentDualEquiv (μ p)+ξ ∈
        range (actualOriginalStockMomentDualEquiv ∘ μ) ↔
        ξ∈actualMarkedMomentCone
          (fun j : J↦stockIntegralPeriodCast (actualOriginalStockPeriodBasis ψ p b j).val) := by
  let δ : BD≃L[ℝ]VD := actualOriginalStockMomentDualEquiv
  obtain ⟨S,hS,hSp,hSat⟩ := exists_actualMomentSaturatedOpenNeighborhood μ hμ W hW (μ p) hFiber
  let f : BD→BD := fun η↦μ p+η
  let A : Set VD := δ.symm ⁻¹' (U∩f ⁻¹' S)
  have hA : IsOpen A :=
    (hU.inter (hS.preimage (continuous_const.add continuous_id))).preimage δ.symm.continuous
  have hA0 : (0:VD)∈A := by
    change δ.symm 0∈U∩f ⁻¹' S
    rw [map_zero]
    exact ⟨hU0,by change μ p+0∈S; rwa [add_zero]⟩
  refine ⟨A,hA,hA0,?_⟩
  intro ξ hξ
  have hNative : δ.symm ξ∈U := hξ.1
  have hSξ : μ p+δ.symm ξ∈S := hξ.2
  have hI : μ p+δ.symm ξ∈μ '' W ↔ μ p+δ.symm ξ∈range μ := by
    constructor
    · rintro ⟨x,_hx,he⟩
      exact ⟨x,he⟩
    · rintro ⟨x,he⟩
      have hx : μ x∈S := he.symm ▸ hSξ
      exact ⟨x,hSat hx,he⟩
  have hD : δ (μ p)+ξ∈range (δ ∘ μ) ↔ μ p+δ.symm ξ∈range μ := by
    constructor
    · rintro ⟨x,he⟩
      refine ⟨x, δ.injective ?_⟩
      rw [map_add,δ.apply_symm_apply]
      exact he
    · rintro ⟨x,he⟩
      refine ⟨x,?_⟩
      change δ (μ x)=_
      rw [he,map_add,δ.apply_symm_apply]
  have hR (j : J) : δ.symm ξ (b j).val.val=
      ξ (stockIntegralPeriodCast (actualOriginalStockPeriodBasis ψ p b j).val) := by
    let x : V := stockIntegralPeriodCast (actualOriginalStockPeriodBasis ψ p b j).val
    have h := congrArg (fun y : VD↦y x) (δ.apply_symm_apply ξ)
    change actualOriginalStockMomentDualEquiv (δ.symm ξ) x=ξ x at h
    rw [actualOriginalStockMomentDualEval] at h
    exact (actualOriginalStockPeriodBasis_jet ψ p b j) ▸ h
  change δ (μ p)+ξ∈range (δ ∘ μ) ↔
    ξ∈actualMarkedMomentCone
      (fun j : J↦stockIntegralPeriodCast (actualOriginalStockPeriodBasis ψ p b j).val)
  rw [hD,←hI,hLocal _ hNative]
  change (∀ j : J,δ.symm ξ (b j).val.val≤0) ↔
    ∀ j : J,ξ (stockIntegralPeriodCast (actualOriginalStockPeriodBasis ψ p b j).val)≤0
  simp only [hR]

end CannasHarness.Chapter28ActualStockNativePeriodMomentCone
