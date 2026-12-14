import CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction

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
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction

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

/-- On the original order-two level, time and the actual initial
point vary together in the legitimate native product model. -/
theorem raw_actual_book_order_two_level_joint_clock_smooth
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z 2) (q : connectedComponent p) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let Kq := NativeScalarHeightKernel (E:=K z 2 p) H q
    let I := 𝓘(ℝ,Kq)
    ContMDiff (ModelWithCorners.prod IR I) I ∞
      (fun x : ℝ × nativeScalarHeightLevel H q ↦ x.1 +ᵥ x.2) := by
  exact (actualBookProperOrderScalarLevelRealAddAction_contMDiffVAdd
    z 2 (by decide) hAct μ hμ Ω hHam hAlt hΩ hND p q).contMDiff_vadd

/-- It is the original real clock, not a declared free time action:
the true order-two half period fixes every literal point of this level. -/
theorem raw_actual_book_order_two_actual_level_half_period
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (p : S z 2) (q : connectedComponent p)
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    (1/2:ℝ) +ᵥ r = r := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  let s := ((r:connectedComponent p):S z 2)
  have hF : (s:M) ∈ actualBookCircleOrderFixedSet z 2 :=
    (actualBookCircleOrderFixedSet_iff_dvd_card z 2 hm hAct (s:M) s.property.1).mpr
      (by simpa only [s.property.2] using (dvd_refl (2:ℕ)))
  exact Subtype.ext (Subtype.ext (Subtype.ext hF))

#print axioms raw_actual_book_order_two_level_joint_clock_smooth
#print axioms raw_actual_book_order_two_actual_level_half_period
