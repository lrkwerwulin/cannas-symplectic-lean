import CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelClock
import CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhysicalTangent

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelVelocity
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentOrbitCurve
open CannasHarness.Chapter28ActualBookProperOrderComponentGenerator
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderTranslatedClock
open CannasHarness.Chapter28ActualBookProperOrderOrbitHeight
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelIntrinsicTangent
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhysicalTangent
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelClock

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

/-- Positive-unit generator of the same physical clock in the true
tangent model of the whole original scalar level. -/
def actualBookProperOrderScalarLevelGenerator
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p)
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    NativeScalarHeightKernel (E:=K z m p) (actualBookProperOrderComponentHeight z m μ p) q :=
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let γ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q
  let Kq := NativeScalarHeightKernel (E:=K z m p) H q
  (show ℝ →L[ℝ] Kq from mfderiv IR 𝓘(ℝ,Kq) (γ r) 0) 1

/-- At every real time the actual full one-dimensional derivative is
the exact positive-unit level generator at the physical time point.
No extra rescaling enters when moving from the original period clock. -/
theorem actualBookProperOrderScalarLevelOrbit_hasMFDerivAt
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p)
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) (t : ℝ) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let γ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q
    let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    let Kq := NativeScalarHeightKernel (E:=K z m p) H q
    HasMFDerivAt IR 𝓘(ℝ,Kq) (γ r) t (ContinuousLinearMap.toSpanSingleton ℝ (Y (γ r t))) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let γ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q
  let Kq := NativeScalarHeightKernel (E:=K z m p) H q
  let IK := 𝓘(ℝ,Kq)
  let J : ℝ →L[ℝ] Kq := mfderiv IR IK (γ r) t
  let b := fun s : ℝ => s+t
  have hb : HasMFDerivAt IR IR b 0 (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜:=ℝ) (0:ℝ)).add_const t).hasMFDerivAt
  have hγ : ContMDiff IR IK ∞ (γ r) :=
    actualBookProperOrderScalarLevelOrbit_contMDiff z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  have hJ : HasMFDerivAt IR IK (γ r) t J :=
    (hγ.mdifferentiableAt (by simp)).hasMFDerivAt
  have ht : b 0 = t := zero_add _
  have hJ' : HasMFDerivAt IR IK (γ r) (b 0) J := ht.symm ▸ hJ
  have heq : (γ r) ∘ b = γ (γ r t) :=
    funext fun s => actualBookProperOrderScalarLevelOrbit_add z m hm hAct μ hμ Ω hHam hAlt p q r s t
  have hD := (hJ'.comp (0:ℝ) hb).mfderiv
  rw [heq] at hD
  refine hJ.congr_mfderiv ?_
  change J = ContinuousLinearMap.toSpanSingleton ℝ ((show ℝ →L[ℝ] Kq from mfderiv IR IK (γ (γ r t)) 0) 1)
  rw [ContinuousLinearMap.toSpanSingleton_apply_map_one, hD]
  rfl

/-- The level velocity is the unique lift of the original component
generator through its actual inclusion derivative. It is nonzero,
and its actual physical pushforward retains the book period-one jet. -/
theorem actualBookProperOrderScalarLevelOrbit_velocity
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p)
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) (t : ℝ) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let γ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q
    let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    let F := K z m p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    let j := (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p)
    let i := cyclicStratumComponentInclusion p
    let x := γ r t
    let d : Kq →L[ℝ] F := mfderiv 𝓘(ℝ,Kq) 𝓘(ℝ,F) j x
    let J : Kq →L[ℝ] E := mfderiv 𝓘(ℝ,Kq) IE (i ∘ j) x
    let X := actualBookProperOrderComponentGenerator z m hm hAct p (j x)
    d (Y x) = X ∧ (∀ w, d w = X → w = Y x) ∧ Y x ≠ 0 ∧
      J (Y x) =
        actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) (i (j x)) (actualBookIntegralLieEmbedding n z) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let γ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q
  let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let F := K z m p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  let IF := 𝓘(ℝ,F)
  let IK := 𝓘(ℝ,Kq)
  let j := (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p)
  let i := cyclicStratumComponentInclusion p
  let x := γ r t
  let d : Kq →L[ℝ] F := mfderiv IK IF j x
  let J : Kq →L[ℝ] E := mfderiv IK IE (i ∘ j) x
  let X := actualBookProperOrderComponentGenerator z m hm hAct p (j x)
  change d (Y x) = X ∧ (∀ w, d w = X → w = Y x) ∧ Y x ≠ 0 ∧ _
  let Γ := actualBookProperOrderComponentOrbitCurve z m hAct p r.1
  have hD := actualBookProperOrderScalarLevelOrbit_hasMFDerivAt z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r t
  have hj : ContMDiff IK IF ∞ j :=
    (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).2.1
  have hDj : HasMFDerivAt IK IF j x d := (hj.mdifferentiableAt (by simp)).hasMFDerivAt
  have hChain : (show ℝ →L[ℝ] F from mfderiv IR IF Γ t) =
      d.comp (ContinuousLinearMap.toSpanSingleton ℝ (Y x)) := (hDj.comp t hD).mfderiv
  have hVel : (show ℝ →L[ℝ] F from mfderiv IR IF Γ t) 1 = X :=
    actualBookProperOrderComponentOrbitCurve_velocity z m hm hAct p r.1 t
  have hdY : d (Y x) = X := by
    rw [hChain] at hVel
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply_one] using hVel
  obtain ⟨_,_,hdI,_⟩ := actualBookProperOrderScalarLevel_i_hasMFDerivAt_and_range
    z m hm hAct μ hμ Ω hHam hΩ hND p q x
  have hInj : Injective d := hdI
  have hXn : X ≠ 0 := actualBookProperOrderComponentGenerator_ne_zero z m hm hAct p (j x)
  refine ⟨hdY,fun w hw => hInj (hw.trans hdY.symm),?_,?_⟩
  · intro hz
    rw [hz,map_zero] at hdY
    exact hXn hdY.symm
  · let di : F →L[ℝ] E := mfderiv IF IE i (j x)
    have hJD : J = di.comp d :=
      (actualBookProperOrderScalarLevel_physical_tangent z m hm hAct μ hμ Ω hHam hΩ hND p q x).1
    have hEval : J (Y x) = di (d (Y x)) :=
      congrArg (fun A : Kq →L[ℝ] E => A (Y x)) hJD
    let Xp : E := actualBookRealOrbitPhysicalGenerator (E:=E) z (i (j x))
    have hP : di X = Xp :=
      actualBookProperOrderComponentGenerator_pushforward (E:=E) z m hm hAct p (j x)
    exact (hEval.trans (congrArg di hdY)).trans (hP.trans
      (actualBookRealOrbitPhysicalGenerator_eq (E:=E) z (i (j x)) hAct))

#print axioms actualBookProperOrderScalarLevelGenerator
#print axioms actualBookProperOrderScalarLevelOrbit_hasMFDerivAt
#print axioms actualBookProperOrderScalarLevelOrbit_velocity
end CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelVelocity
