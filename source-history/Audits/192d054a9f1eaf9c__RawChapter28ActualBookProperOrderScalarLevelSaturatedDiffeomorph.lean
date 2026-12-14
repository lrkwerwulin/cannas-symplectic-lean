import CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedDiffeomorph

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

/-- The actual order-two level has a smooth inverse on the whole open
saturation. Feeding the actual point at any real time into that inverse
reads a phase translation in the half-period circle, with unchanged
real transverse coordinate. -/
theorem raw_actual_book_order_two_native_saturated_inverse_clock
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
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    let τ : ℝ := 1/2
    letI := actualAddCircleChartedSpace τ (by norm_num [τ])
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let L := nativeScalarHeightLevel H q
    let Kq := NativeScalarHeightKernel (E:=K z 2 p) H q
    let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
    let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
    ∃ (A : NativeClockLocalProduct Γ r Y)
      (B : CompactClockSaturatedProduct (G:=AddCircle τ) r
        (nativeClockTransverseSlice r A.functional) A.radius),
      letI : ChartedSpace A.functional.ker B.diskOpen :=
        TopologicalSpace.Opens.instChartedSpace (H:=A.functional.ker) B.diskOpen
      letI : ChartedSpace Kq B.imageOpen :=
        TopologicalSpace.Opens.instChartedSpace (H:=Kq) B.imageOpen
      ∃ f : Diffeomorph (ModelWithCorners.prod IR 𝓘(ℝ,A.functional.ker)) 𝓘(ℝ,Kq)
        (AddCircle τ × B.diskOpen) B.imageOpen ∞,
      ContMDiff 𝓘(ℝ,Kq) (ModelWithCorners.prod IR 𝓘(ℝ,A.functional.ker)) ∞
        (f.symm : B.imageOpen → AddCircle τ × B.diskOpen) ∧
      ∀ (t : ℝ) (x : AddCircle τ × B.diskOpen) (y : B.imageOpen),
        (y:L) = t +ᵥ (f x:L) → f.symm y = ((t:AddCircle τ)+x.1,x.2) := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  let τ : ℝ := 1/2
  have hτ : 0<τ := by norm_num [τ]
  letI := actualAddCircleChartedSpace τ hτ
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let L := nativeScalarHeightLevel H q
  let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
  let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  obtain ⟨A,_,B,f,_,_,hF⟩ := exists_actualBookProperOrderScalarLevelSaturatedDiffeomorph
    z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  change ∃ (A : NativeClockLocalProduct Γ r Y)
    (B : CompactClockSaturatedProduct (G:=AddCircle τ) r
       (nativeClockTransverseSlice r A.functional) A.radius), _
  refine ⟨A,B,f,f.symm.contMDiff,?_⟩
  intro t x y hy
  have h : f ((t:AddCircle τ)+x.1,x.2) = y := Subtype.ext ((hF t x).trans hy.symm)
  rw [←h]
  exact f.left_inv _

#print axioms raw_actual_book_order_two_native_saturated_inverse_clock
