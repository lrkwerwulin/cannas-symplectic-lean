import CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhysicalTangent

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2450000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelPairing
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28NativeCyclicFixedPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhysicalTangent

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

/-- The intrinsic pointwise two-slot tensor of the whole actual scalar
level, defined by the actual derivative of its original inclusion into
the connected proper-order component. -/
def actualBookProperOrderScalarLevelPairing
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    let H := actualBookProperOrderComponentHeight z m μ p
    let Kq := NativeScalarHeightKernel (E:=K z m p) H q
    nativeScalarHeightLevel H q → Kq →L[ℝ] Kq →L[ℝ] ℝ :=
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let F := K z m p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  let j := (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p)
  fun r =>
    let d : Kq →L[ℝ] F := mfderiv 𝓘(ℝ,Kq) 𝓘(ℝ,F) j r
    cyclicBilinearPullback (actualBookProperOrderComponentPairing z m hm hAct Ω p (j r)) d

/-- Evaluating this tensor uses the original ambient tensor and the
actual physical composite inclusion, in both slots. -/
theorem actualBookProperOrderScalarLevelPairing_apply
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let F := K z m p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    let j := (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p)
    let i := cyclicStratumComponentInclusion p
    ∀ (r : nativeScalarHeightLevel H q) (v w : Kq),
      let J : Kq →L[ℝ] E := mfderiv 𝓘(ℝ,Kq) IE (i ∘ j) r
      actualBookProperOrderScalarLevelPairing z m hm hAct μ hμ Ω hHam hΩ hND p q r v w =
        Ω (i (j r)) (J v) (J w) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let F := K z m p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  let IF := 𝓘(ℝ,F)
  let IK := 𝓘(ℝ,Kq)
  let j := (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p)
  let i := cyclicStratumComponentInclusion p
  dsimp only
  intro r v w
  let d : Kq →L[ℝ] F := mfderiv IK IF j r
  let di : F →L[ℝ] E := mfderiv IF IE i (j r)
  let J : Kq →L[ℝ] E := mfderiv IK IE (i ∘ j) r
  have hD : J = di.comp d :=
    (actualBookProperOrderScalarLevel_physical_tangent z m hm hAct μ hμ Ω hHam hΩ hND p q r).1
  have hD' (u : Kq) : J u = di (d u) := congrArg (fun A : Kq →L[ℝ] E => A u) hD
  change Ω (i (j r)) (di (d v)) (di (d w)) = Ω (i (j r)) (J v) (J w)
  rw [hD' v,hD' w]

theorem actualBookProperOrderScalarLevelPairing_alternating
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    let H := actualBookProperOrderComponentHeight z m μ p
    ∀ (r : nativeScalarHeightLevel H q) (u : NativeScalarHeightKernel (E:=K z m p) H q),
      actualBookProperOrderScalarLevelPairing z m hm hAct μ hμ Ω hHam hΩ hND p q r u u = 0 := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  dsimp only
  intro r u
  exact (actualBookProperOrderScalarLevelPairing_apply z m hm hAct μ hμ Ω hHam hΩ hND p q r u u).trans
    (hAlt _ _)

#print axioms actualBookProperOrderScalarLevelPairing
#print axioms actualBookProperOrderScalarLevelPairing_apply
#print axioms actualBookProperOrderScalarLevelPairing_alternating
end CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelPairing
