import CannasHarness.Chapter28ClockOrbitExactDescentBridge
import CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhasePairing
import CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelCharacteristic
import CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitProjectionKernel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold Matrix
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitPointwisePairing
open Cannas.ActualBookNearbyFree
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
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelPairing
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelCharacteristic
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28ClockOrbitCommonModel
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChartedSpace
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitNativeProjection
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitProjectionKernel
open CannasHarness.Chapter28ClockOrbitExactDescentBridge
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhasePairing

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

/-- The original restricted signed alternating two-tensor on this very
fixed-model level. Its evaluation is the unchanged physical pullback. -/
def actualBookProperOrderScalarLevelAlternatingRestriction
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
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let L := nativeScalarHeightLevel H q
    let Kq := NativeScalarHeightKernel (E:=K z m p) H q
    BookNativeTwoForm Kq L :=
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let Kq := NativeScalarHeightKernel (E:=K z m p) H q
  fun (r : L) => clockPairingAlternatingTwo (E:=Kq)
    (actualBookProperOrderScalarLevelPairing z m hm hAct μ hμ Ω hHam hΩ hND p q r)
    (actualBookProperOrderScalarLevelPairing_alternating z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r)

/-- The old generic descent receives the exact same quotient with its
actual centered local right sections, not changed by writing the
period group multiplicatively. -/
def actualBookProperOrderScalarLevelOrbitProjectionData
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
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let L := nativeScalarHeightLevel H q
    let Kq := NativeScalarHeightKernel (E:=K z m p) H q
    let τ : ℝ := 1/(m:ℝ)
    let P := ClockOrbitCommonModel Kq
    letI := actualBookProperOrderScalarLevelOrbitChartedSpace z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    letI := clockOrbitBookTaggedChartedSpace (G:=AddCircle τ) (X:=L) (P:=P)
    BookFixedOrbitProjection (E:=Kq) (F:=P) (Multiplicative (AddCircle τ)) (X:=L) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let Kq := NativeScalarHeightKernel (E:=K z m p) H q
  let τ : ℝ := 1/(m:ℝ)
  let P := ClockOrbitCommonModel Kq
  letI := actualBookProperOrderScalarLevelOrbitChartedSpace z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  obtain ⟨hP,hS⟩ := actualBookProperOrderScalarLevelOrbitNativeProjection z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  refine clockOrbitBookProjection (G:=AddCircle τ) hP ?_
  intro x
  obtain ⟨s,hs,_,he,_⟩ := hS x
  exact ⟨s,hs,he⟩

/-- Construct the pointwise quotient tensor by the actual local section
right lifts. Independence of choice and nondegeneracy are proved below,
conditional on the exact original all-time preservation. -/
def actualBookProperOrderScalarLevelOrbitPairing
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
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let L := nativeScalarHeightLevel H q
    let Kq := NativeScalarHeightKernel (E:=K z m p) H q
    let τ : ℝ := 1/(m:ℝ)
    let P := ClockOrbitCommonModel Kq
    let Q := ClockOrbitQuotient (AddCircle τ) L
    letI := actualBookProperOrderScalarLevelOrbitChartedSpace z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    BookNativeTwoForm P Q :=
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let Kq := NativeScalarHeightKernel (E:=K z m p) H q
  let τ : ℝ := 1/(m:ℝ)
  let P := ClockOrbitCommonModel Kq
  let Q := ClockOrbitQuotient (AddCircle τ) L
  letI := actualBookProperOrderScalarLevelOrbitChartedSpace z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  letI := clockOrbitBookTaggedChartedSpace (G:=AddCircle τ) (X:=L) (P:=P)
  let η : BookNativeTwoForm P Q := bookActualFixedOrbitReducedTwoTensor
    (actualBookProperOrderScalarLevelOrbitProjectionData z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q)
    (actualBookProperOrderScalarLevelAlternatingRestriction z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q)
  η

/-- On the unchanged literal quotient native atlas, the actual upstairs
radical is the actual vertical kernel. Under original ambient clock
preservation, the true descended alternating tensor is uniquely
defined, nondegenerate and has the signed pullback in both slots. The
formula applies to every representative and any two lifts. -/
theorem actualBookProperOrderScalarLevelOrbitPairing_pointwise
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (hPres : actualBookOriginalClockPreservesPairing z Ω)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let L := nativeScalarHeightLevel H q
    let Kq := NativeScalarHeightKernel (E:=K z m p) H q
    let τ : ℝ := 1/(m:ℝ)
    let P := ClockOrbitCommonModel Kq
    let Q := ClockOrbitQuotient (AddCircle τ) L
    letI := actualBookProperOrderScalarLevelOrbitChartedSpace z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    let π : L → Q := clockOrbitProjection (AddCircle τ)
    let j : L → M := fun x => cyclicStratumComponentInclusion p (x:connectedComponent p)
    let IK := 𝓘(ℝ,Kq)
    let IP := 𝓘(ℝ,P)
    let dπ (r : L) : Kq →L[ℝ] P := mfderiv IK IP π r
    let dj (r : L) : Kq →L[ℝ] E := mfderiv IK IE j r
    let β := actualBookProperOrderScalarLevelAlternatingRestriction z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    let η := actualBookProperOrderScalarLevelOrbitPairing z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    (∀ (r : L) (u : Kq), (∀ v : Kq, β r ![u,v] = 0) ↔ dπ r u = 0) ∧
    bookNativeTwoPullback (E:=Kq) (F:=P) π η = β ∧
    (∀ (r : L) (u v : P) (a b : Kq), dπ r a = u → dπ r b = v →
       η (π r) ![u,v] = Ω (j r) (dj r a) (dj r b)) ∧
    (∀ (y : Q) (u : P), (∀ v : P, η y ![u,v] = 0) → u = 0) ∧
    (∀ γ : BookNativeTwoForm P Q, bookNativeTwoPullback (E:=Kq) (F:=P) π γ = β → γ = η) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let Kq := NativeScalarHeightKernel (E:=K z m p) H q
  let τ : ℝ := 1/(m:ℝ)
  let P := ClockOrbitCommonModel Kq
  let Q := ClockOrbitQuotient (AddCircle τ) L
  letI := actualBookProperOrderScalarLevelOrbitChartedSpace z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let π : L → Q := clockOrbitProjection (AddCircle τ)
  let j : L → M := fun x => cyclicStratumComponentInclusion p (x:connectedComponent p)
  let IK := 𝓘(ℝ,Kq)
  let IP := 𝓘(ℝ,P)
  let dπ (r : L) : Kq →L[ℝ] P := mfderiv IK IP π r
  let dj (r : L) : Kq →L[ℝ] E := mfderiv IK IE j r
  let β := actualBookProperOrderScalarLevelAlternatingRestriction z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let η := actualBookProperOrderScalarLevelOrbitPairing z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  letI := clockOrbitBookTaggedChartedSpace (G:=AddCircle τ) (X:=L) (P:=P)
  let A := actualBookProperOrderScalarLevelOrbitProjectionData z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let W := actualBookProperOrderScalarLevelPairing z m hm hAct μ hμ Ω hHam hΩ hND p q
  have hPhase (a : Multiplicative (AddCircle τ)) :=
    actualBookProperOrderScalarLevelPhase_smooth_preserves_pairing
      z m hm hAct μ hμ Ω hHam hAlt hΩ hND hPres p q a.toAdd
  have hT (a : Multiplicative (AddCircle τ)) : ContMDiff IK IK ∞ (fun r : L => a • r) := (hPhase a).1
  have hInv (a : Multiplicative (AddCircle τ)) :
      bookNativeTwoPullback (E:=Kq) (F:=Kq) (fun r : L => a • r) β = β := by
    funext r
    apply ContinuousAlternatingMap.ext
    intro w
    let J : Kq →L[ℝ] Kq := mfderiv IK IK (fun x : L => a • x) r
    change W (a • r) (J (w 0)) (J (w 1)) = W r (w 0) (w 1)
    exact (hPhase a).2 r (w 0) (w 1)
  have hRad (r : L) (u : Kq) : (∀ v : Kq, β r ![u,v] = 0) ↔ dπ r u = 0 := by
    have h₁ := (actualBookProperOrderScalarLevelPairing_characteristic z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r).2.1
    have h₂ := actualBookProperOrderScalarLevelOrbitProjection_kernel z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
    have hK : (W r).ker = (dπ r).ker := h₁.trans h₂.symm
    constructor
    · intro ht
      have h₀ : W r u = 0 := by
        apply ContinuousLinearMap.ext
        intro v
        change W r u v = 0
        exact ht v
      have hu : u ∈ (W r).ker := LinearMap.mem_ker.mpr h₀
      rw [hK] at hu
      exact LinearMap.mem_ker.mp hu
    · intro ht v
      have hu : u ∈ (dπ r).ker := LinearMap.mem_ker.mpr ht
      rw [←hK] at hu
      have hz : W r u = 0 := LinearMap.mem_ker.mp hu
      exact congrArg (fun C : Kq →L[ℝ] ℝ => C v) hz
  have hPull : bookNativeTwoPullback (E:=Kq) (F:=P) π η = β :=
    book_actual_fixed_orbit_reduced_two_pullback A β hT hInv hRad
  refine ⟨hRad,hPull,?_,
    book_actual_fixed_orbit_reduced_two_nondegenerate A β hT hInv hRad,
    fun γ hγ => book_actual_fixed_orbit_reduced_two_unique A β hT hInv hRad γ hγ⟩
  intro r u v a b ha hb
  have hV := congrArg (fun α : BookNativeTwoForm Kq L => α r ![a,b]) hPull
  change ((η (π r)).compContinuousLinearMap (dπ r)) ![a,b] = β r ![a,b] at hV
  have hComp := book_actual_two_tensor_comp_pair (E:=P) (H:=Kq) (η (π r)) (dπ r) a b
  have hV' : η (π r) ![dπ r a,dπ r b] = W r a b := hComp.symm.trans hV
  have hα : dπ r a = u := ha
  have hβ : dπ r b = v := hb
  have hSwap := congrArg₂ (fun x y : P => η (π r) ![x,y]) hα hβ
  exact hSwap.symm.trans (hV'.trans
    (actualBookProperOrderScalarLevelPairing_apply z m hm hAct μ hμ Ω hHam hΩ hND p q r a b))

#print axioms actualBookProperOrderScalarLevelAlternatingRestriction
#print axioms actualBookProperOrderScalarLevelOrbitProjectionData
#print axioms actualBookProperOrderScalarLevelOrbitPairing
#print axioms actualBookProperOrderScalarLevelOrbitPairing_pointwise
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitPointwisePairing
