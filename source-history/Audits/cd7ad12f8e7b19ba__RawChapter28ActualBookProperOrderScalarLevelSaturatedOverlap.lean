import CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedOverlap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelVelocity
open CannasHarness.Chapter28NativeClockActualTransverseJet
open CannasHarness.Chapter28NativeClockLocalProduct
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedProduct

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [T2Space M] [CompactSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IT" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "K" => ActualBookProperOrderLinearModel (E:=E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedDiffeomorph

open CannasHarness.Chapter28CompactClockSaturatedOverlap
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedOverlap

/-- At two actual positions of the original orbit in a common
order-two overlap, the true transverse readouts coincide, and the
phase difference is exactly the real time difference modulo 1/2. -/
theorem raw_actual_book_order_two_true_overlap_clock
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z 2) (q : connectedComponent p)
    (r₁ r₂ : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    let τ : ℝ := 1/2
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let L := nativeScalarHeightLevel H q
    let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
    let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    ∀ (A₁ : NativeClockLocalProduct Γ r₁ (Y r₁))
      (B₁ : CompactClockSaturatedProduct (G:=AddCircle τ) r₁
        (nativeClockTransverseSlice r₁ A₁.functional) A₁.radius)
      (A₂ : NativeClockLocalProduct Γ r₂ (Y r₂))
      (B₂ : CompactClockSaturatedProduct (G:=AddCircle τ) r₂
        (nativeClockTransverseSlice r₂ A₂.functional) A₂.radius)
      (a : AddCircle τ) (w : clockSaturatedOverlapDisk B₁ B₂)
      (t₁ t₂ : ℝ) (y₁ y₂ : B₂.imageOpen),
      let x := (B₁.homeomorph (a,clockSaturatedOverlap_diskInclusion B₁ B₂ w) : L)
      (y₁:L) = t₁ +ᵥ x → (y₂:L) = t₂ +ᵥ x →
      (B₂.homeomorph.symm y₁).2 = (B₂.homeomorph.symm y₂).2 ∧
        (B₂.homeomorph.symm y₂).1 = ((t₂-t₁:ℝ):AddCircle τ) + (B₂.homeomorph.symm y₁).1 := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  let τ : ℝ := 1/2
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let L := nativeScalarHeightLevel H q
  let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
  let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  change ∀ (A₁ : NativeClockLocalProduct Γ r₁ (Y r₁))
    (B₁ : CompactClockSaturatedProduct (G:=AddCircle τ) r₁
      (nativeClockTransverseSlice r₁ A₁.functional) A₁.radius)
    (A₂ : NativeClockLocalProduct Γ r₂ (Y r₂))
    (B₂ : CompactClockSaturatedProduct (G:=AddCircle τ) r₂
      (nativeClockTransverseSlice r₂ A₂.functional) A₂.radius), _
  intro A₁ B₁ A₂ B₂ a w t₁ t₂ y₁ y₂
  let x := (B₁.homeomorph (a,clockSaturatedOverlap_diskInclusion B₁ B₂ w) : L)
  change (y₁:L) = t₁ +ᵥ x → (y₂:L) = t₂ +ᵥ x → _
  intro hy₁ hy₂
  obtain ⟨_,_,_,_,_,h⟩ := actualBookProperOrderScalarLevelSaturatedOverlap
    z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r₁ r₂ A₁ B₁ A₂ B₂
  have h₁ := h t₁ a w y₁ hy₁
  have h₂ := h t₂ a w y₂ hy₂
  refine ⟨(congrArg Prod.snd h₁).trans (congrArg Prod.snd h₂).symm,?_⟩
  have hco : (t₂ : AddCircle τ) = ((t₂-t₁:ℝ):AddCircle τ) + (t₁:AddCircle τ) := by
    rw [←AddCircle.coe_add,sub_add_cancel]
  let b := clockSaturatedOverlap_phase B₁ B₂ w
  let δ : AddCircle τ := ((t₂-t₁:ℝ):AddCircle τ)
  have hP₁ : (B₂.homeomorph.symm y₁).1 = ((t₁:AddCircle τ)+a)+b := congrArg Prod.fst h₁
  have hP₂ : (B₂.homeomorph.symm y₂).1 = ((t₂:AddCircle τ)+a)+b := congrArg Prod.fst h₂
  calc
    (B₂.homeomorph.symm y₂).1 = ((t₂:AddCircle τ)+a)+b := hP₂
    _ = ((δ+(t₁:AddCircle τ))+a)+b := congrArg (fun u : AddCircle τ => (u+a)+b) hco
    _ = δ + (((t₁:AddCircle τ)+a)+b) := by simp only [add_assoc]
    _ = δ + (B₂.homeomorph.symm y₁).1 := congrArg (fun u : AddCircle τ => δ+u) hP₁.symm

#print axioms raw_actual_book_order_two_true_overlap_clock
