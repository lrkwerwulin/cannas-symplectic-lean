import CannasHarness.Chapter28ActualBookScalarLevelFixedPhaseOrbitTransfer

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology IsManifold
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28ActualBookScalarLevelFixedPhaseOrbitTransfer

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
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- At true proper order two, a single available representative
of a fixed ambient phase supplies the unique target class, with no
global level condition on that phase. -/
theorem raw_actual_order_two_fixed_phase_unique_original_orbit_target
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (p : S z 2) (q : connectedComponent p) (g : T) :
    let hm : 0<2 := by decide
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let L := nativeScalarHeightLevel H q
    let ι := fun x : L => (((x:connectedComponent p):S z 2):M)
    let Q := ClockOrbitQuotient (AddCircle (1/(2:ℝ))) L
    let π := (clockOrbitProjection (AddCircle (1/(2:ℝ))) : L → Q)
    ∀ (x y : L), ι y = g • ι x →
      ∃! c : Q, ∃ u v : L, π u = π x ∧ π v = c ∧ ι v = g • ι u := by
  let hm : 0<2 := by decide
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let L := nativeScalarHeightLevel H q
  let ι := fun x : L => (((x:connectedComponent p):S z 2):M)
  let Q := ClockOrbitQuotient (AddCircle (1/(2:ℝ))) L
  let π := (clockOrbitProjection (AddCircle (1/(2:ℝ))) : L → Q)
  change ∀ (x y : L), ι y = g • ι x →
    ∃! c : Q, ∃ u v : L, π u = π x ∧ π v = c ∧ ι v = g • ι u
  intro x y e
  exact actualBookScalarLevelFixedPhase_unique_target_on_actual_domain
    z 2 hm hAct μ hμ Ω hHam hAlt p q g (π x) ⟨x,y,rfl,e⟩

#print axioms raw_actual_order_two_fixed_phase_unique_original_orbit_target
