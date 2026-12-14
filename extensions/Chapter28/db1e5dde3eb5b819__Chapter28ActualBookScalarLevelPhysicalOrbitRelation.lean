import CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
import CannasHarness.Chapter28ClockSaturatedOrbitQuotient

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookScalarLevelPhysicalOrbitRelation
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient

variable {n : ℕ} {M : Type*} [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IT" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- The exact original ambient phase commutes with the exact real
restricted clock. There is no hypothesis that this phase is itself
on that restricted circle. -/
theorem actualBookFixedAmbientPhase_commutes_with_original_clock
    (z : Fin n → ℤ) (g : T) (t : ℝ) (x : M) :
    g • actualBookUnitCircleRealAction z (t,x) = actualBookUnitCircleRealAction z (t,g • x) := by
  let a : T := actualBookUnitCircleAlong z (actualBookUnitCircleClock t)
  change g • (a • x) = a • (g • x)
  rw [← mul_smul,mul_comm g a,mul_smul]

/-- Injectivity of the literal triple subtype inclusion, without
any derivative or quotient projection hypothesis. -/
theorem actualBookScalarLevelPhysicalInclusion_injective [TopologicalSpace M]
    (z : Fin n → ℤ) (m : ℕ) (μ : M → V) (p : S z m) (q : connectedComponent p) :
    Injective (fun r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q =>
      (((r:connectedComponent p):S z m):M)) := by
  intro a b e
  exact Subtype.ext (Subtype.ext (Subtype.ext e))

section LiteralLevel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "IE" => 𝓘(ℝ,E)

/-- Canonical real representatives give the exact original clock,
in the literal reciprocal-period action on the same scalar level. -/
theorem actualBookScalarLevelRealPhase_physical
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let P := AddCircle (1/(m:ℝ))
    let ι := fun r : L => (((r:connectedComponent p):S z m):M)
    ∀ (t : ℝ) (r : L), ι ((t:P) +ᵥ r) = actualBookUnitCircleRealAction z (t,ι r) := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let ι := fun r : L => (((r:connectedComponent p):S z m):M)
  change ∀ (t : ℝ) (r : L), ι ((t:P) +ᵥ r) = actualBookUnitCircleRealAction z (t,ι r)
  intro t r
  exact (congrArg ι (actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe
    z m hm hAct μ hμ Ω hHam hAlt p q t r)).trans
    (actualBookProperOrderScalarLevelRealAddAction_physical z m hm hAct μ hμ Ω hHam hAlt p q t r)


/-- Equality in the stock quotient is equivalent to a true real
clock time between the original physical representatives. -/
theorem actualBookScalarLevelProjection_eq_iff_physical_clock
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let P := AddCircle (1/(m:ℝ))
    let ι := fun r : L => (((r:connectedComponent p):S z m):M)
    let Q := ClockOrbitQuotient P L
    let π := (clockOrbitProjection P : L → Q)
    ∀ (x y : L), π x = π y ↔ ∃ t : ℝ, ι x = actualBookUnitCircleRealAction z (t,ι y) := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let ι := fun r : L => (((r:connectedComponent p):S z m):M)
  let Q := ClockOrbitQuotient P L
  let π := (clockOrbitProjection P : L → Q)
  change ∀ (x y : L), π x = π y ↔ ∃ t : ℝ, ι x = actualBookUnitCircleRealAction z (t,ι y)
  intro x y
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (clockOrbitProjection_eq_iff (G:=P) x y).mp h
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective a
    exact ⟨t,(congrArg ι ha.symm).trans
      (actualBookScalarLevelRealPhase_physical z m hm hAct μ hμ Ω hHam hAlt p q t y)⟩
  · rintro ⟨t,ht⟩
    refine (clockOrbitProjection_eq_iff (G:=P) x y).mpr ⟨(t:P),?_⟩
    apply actualBookScalarLevelPhysicalInclusion_injective z m μ p q
    exact (actualBookScalarLevelRealPhase_physical z m hm hAct μ hμ Ω hHam hAlt p q t y).trans ht.symm

end LiteralLevel

#print axioms actualBookFixedAmbientPhase_commutes_with_original_clock
#print axioms actualBookScalarLevelPhysicalInclusion_injective
#print axioms actualBookScalarLevelRealPhase_physical
#print axioms actualBookScalarLevelProjection_eq_iff_physical_clock
end CannasHarness.Chapter28ActualBookScalarLevelPhysicalOrbitRelation
