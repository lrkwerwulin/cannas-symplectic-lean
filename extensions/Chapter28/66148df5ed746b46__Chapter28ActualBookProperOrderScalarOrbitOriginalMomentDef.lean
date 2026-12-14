import CannasHarness.Chapter28ActualBookScalarLevelPhysicalOrbitRelation
import CannasHarness.Chapter28ActualBookAmbientTorusMomentInvariance

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 190000
set_option maxRecDepth 384
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarOrbitOriginalMomentDef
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
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28ActualBookSignedAmbientClockPullback

open CannasHarness.Chapter28ActualBookAmbientTorusMomentInvariance
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn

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
/-- The original ambient covector descends on the same genuine scalar
orbit quotient. Equality of true representatives is exactly an original
clock time, and full ambient moment invariance was derived independently. -/
def actualBookProperOrderScalarOrbitOriginalMoment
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
    Q → V := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  let π := (clockOrbitProjection P : L → Q)
  let ι := fun r : L => (((r:connectedComponent p):S z m):M)
  change Q → V
  let f : L → V := μ ∘ ι
  refine Quotient.lift f ?_
  intro x y h
  have he : π x = π y := Quotient.sound h
  have hrel : ∃ t : ℝ, ι x = actualBookUnitCircleRealAction z (t, ι y) :=
    (actualBookScalarLevelProjection_eq_iff_physical_clock z m hm hAct μ hμ Ω hHam hAlt p q x y).mp he
  obtain ⟨t, ht⟩ := hrel
  let a : T := actualBookUnitCircleAlong z (actualBookUnitCircleClock t)
  change ι x = a • ι y at ht
  have hi : μ (a • ι y) = μ (ι y) :=
    actualBookAmbientTorus_moment_invariant_of_signedHamiltonian
      hAct μ hμ Ω hHam hAlt hSmooth hClosed a (ι y)
  change μ (ι x) = μ (ι y)
  rw [ht]
  exact hi

/-- Every original in-level representative gives the literal ambient
moment, with no change of physical coordinate or of its normalization. -/
theorem actualBookProperOrderScalarOrbitOriginalMoment_projection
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
    let ι := fun r : L => (((r:connectedComponent p):S z m):M)
    let μQ := actualBookProperOrderScalarOrbitOriginalMoment z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    ∀ x : L, μQ (π x) = μ (ι x) := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  let π := (clockOrbitProjection P : L → Q)
  let ι := fun r : L => (((r:connectedComponent p):S z m):M)
  let μQ := actualBookProperOrderScalarOrbitOriginalMoment z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  change ∀ x : L, μQ (π x) = μ (ι x)
  exact fun _ => rfl

#print axioms actualBookProperOrderScalarOrbitOriginalMoment
#print axioms actualBookProperOrderScalarOrbitOriginalMoment_projection
end CannasHarness.Chapter28ActualBookProperOrderScalarOrbitOriginalMomentDef
