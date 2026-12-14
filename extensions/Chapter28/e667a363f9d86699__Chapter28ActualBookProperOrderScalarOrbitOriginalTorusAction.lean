import CannasHarness.Chapter28ActualBookScalarLevelFixedPhaseOrbitTransfer
import CannasHarness.Chapter28ActualBookProperOrderTorusScalarLevelAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarOrbitOriginalTorusAction
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28ActualBookScalarLevelPhysicalOrbitRelation
open CannasHarness.Chapter28ActualBookScalarLevelFixedPhaseOrbitTransfer
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28ActualBookSignedAmbientClockPullback
open CannasHarness.Chapter28ActualBookProperOrderTorusScalarLevelDomain
open CannasHarness.Chapter28ActualBookProperOrderTorusScalarLevelAction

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
/-- The genuine original full torus changes representatives in the
same scalar level. Its quotient map is defined on every old orbit
class, by well-definedness for the old exact orbit relation. -/
def actualBookProperOrderScalarOrbitFullTorusMap
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let P := AddCircle (1/(m:ℝ))
    let Q := ClockOrbitQuotient P L
    T → Q → Q := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  let π := (clockOrbitProjection P : L → Q)
  let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  change T → Q → Q
  intro g
  refine Quotient.lift (fun x : L => π (F g x)) ?_
  intro x y h
  have hp : π x = π y := Quotient.sound h
  have hx := actualBookProperOrderScalarLevelTorusOnLevel_physical z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g x
  have hy := actualBookProperOrderScalarLevelTorusOnLevel_physical z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g y
  exact (actualBookScalarLevelFixedPhase_orbit_class_eq_iff
    z m hm hAct μ hμ Ω hHam hAlt p q g x y (F g x) (F g y) hx hy).mpr hp

/-- At every literal representative this is precisely the old
projection of its original in-level translate. -/
theorem actualBookProperOrderScalarOrbitFullTorusMap_projection
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let P := AddCircle (1/(m:ℝ))
    let Q := ClockOrbitQuotient P L
    let π := (clockOrbitProjection P : L → Q)
    let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    let A := actualBookProperOrderScalarOrbitFullTorusMap z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    ∀ (g : T) (x : L), A g (π x) = π (F g x) := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  let π := (clockOrbitProjection P : L → Q)
  let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  let A := actualBookProperOrderScalarOrbitFullTorusMap z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  exact fun _ _ => rfl

/-- The representative equation fixes the whole map on the actual
stock quotient, including every singular orbit. -/
theorem actualBookProperOrderScalarOrbitFullTorusMap_unique
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let P := AddCircle (1/(m:ℝ))
    let Q := ClockOrbitQuotient P L
    let π := (clockOrbitProjection P : L → Q)
    let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    let A := actualBookProperOrderScalarOrbitFullTorusMap z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    ∀ (g : T) (f : Q → Q), (∀ x : L, f (π x) = π (F g x)) → f = A g := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  let π := (clockOrbitProjection P : L → Q)
  let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  let A := actualBookProperOrderScalarOrbitFullTorusMap z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  change ∀ (g : T) (f : Q → Q), (∀ x : L, f (π x) = π (F g x)) → f = A g
  intro g f hf
  funext b
  refine Quotient.inductionOn b ?_
  intro x
  exact (hf x).trans (actualBookProperOrderScalarOrbitFullTorusMap_projection z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g x).symm

theorem actualBookProperOrderScalarOrbitFullTorusMap_one
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let P := AddCircle (1/(m:ℝ))
    let Q := ClockOrbitQuotient P L
    let A := actualBookProperOrderScalarOrbitFullTorusMap z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    ∀ b : Q, A (1:T) b = b := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  let A := actualBookProperOrderScalarOrbitFullTorusMap z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  let π := (clockOrbitProjection P : L → Q)
  let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  change ∀ b : Q, A (1:T) b = b
  intro b
  refine Quotient.inductionOn b ?_
  intro x
  change π (F (1:T) x) = π x
  exact congrArg π (actualBookProperOrderScalarLevelTorusOnLevel_one z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q x)

theorem actualBookProperOrderScalarOrbitFullTorusMap_mul
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let P := AddCircle (1/(m:ℝ))
    let Q := ClockOrbitQuotient P L
    let A := actualBookProperOrderScalarOrbitFullTorusMap z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    ∀ (g k : T) (b : Q), A (g*k) b = A g (A k b) := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  let A := actualBookProperOrderScalarOrbitFullTorusMap z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  let π := (clockOrbitProjection P : L → Q)
  let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  change ∀ (g k : T) (b : Q), A (g*k) b = A g (A k b)
  intro g k b
  refine Quotient.inductionOn b ?_
  intro x
  change π (F (g*k) x) = π (F g (F k x))
  exact congrArg π (actualBookProperOrderScalarLevelTorusOnLevel_mul z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g k x)

/-- Genuine group action of the original ambient torus on the
same stock scalar-level orbit quotient. No residual group is
identified here. -/
@[implicit_reducible] def actualBookProperOrderScalarOrbitFullTorusMulAction
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let P := AddCircle (1/(m:ℝ))
    let Q := ClockOrbitQuotient P L
    MulAction T Q := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  change MulAction T Q
  exact { smul := actualBookProperOrderScalarOrbitFullTorusMap z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
          one_smul := actualBookProperOrderScalarOrbitFullTorusMap_one z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
          mul_smul := actualBookProperOrderScalarOrbitFullTorusMap_mul z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q }

#print axioms actualBookProperOrderScalarOrbitFullTorusMap
#print axioms actualBookProperOrderScalarOrbitFullTorusMap_projection
#print axioms actualBookProperOrderScalarOrbitFullTorusMap_unique
#print axioms actualBookProperOrderScalarOrbitFullTorusMap_one
#print axioms actualBookProperOrderScalarOrbitFullTorusMap_mul
#print axioms actualBookProperOrderScalarOrbitFullTorusMulAction
end CannasHarness.Chapter28ActualBookProperOrderScalarOrbitOriginalTorusAction
