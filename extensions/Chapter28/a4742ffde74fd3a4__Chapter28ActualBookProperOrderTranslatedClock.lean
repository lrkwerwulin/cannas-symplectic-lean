import CannasHarness.Chapter28ActualBookProperOrderComponentGenerator

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderTranslatedClock
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookProperOrderComponentOrbitCurve
open CannasHarness.Chapter28ActualBookProperOrderComponentGenerator

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "K" => ActualBookProperOrderLinearModel (E:=E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- The same original real clock recentered at its actual displaced
point, now as an equality in the literal connected component. -/
theorem actualBookProperOrderComponentOrbitCurve_add (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (q : connectedComponent p) (s t : ℝ) :
    actualBookProperOrderComponentOrbitCurve z m hAct p q (s+t) =
      actualBookProperOrderComponentOrbitCurve z m hAct p
        (actualBookProperOrderComponentOrbitCurve z m hAct p q t) s :=
  Subtype.ext (Subtype.ext (actualBookUnitCircleRealAction_add z s t ((q:S z m):M)))

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M] [FiniteDimensional ℝ E]
  [T2Space M] [CompactSpace M]

/-- The whole native jet at real time t is the actual native
zero-time jet of the same positive clock started at its t-point. -/
theorem actualBookProperOrderComponentOrbitCurve_translated_mfderiv
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (q : connectedComponent p) (t : ℝ) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    let Γ := actualBookProperOrderComponentOrbitCurve z m hAct p
    let I := 𝓘(ℝ,K z m p)
    (show ℝ →L[ℝ] K z m p from mfderiv IR I (Γ q) t) =
      (show ℝ →L[ℝ] K z m p from mfderiv IR I (Γ (Γ q t)) 0) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let Γ := actualBookProperOrderComponentOrbitCurve z m hAct p
  let I := 𝓘(ℝ,K z m p)
  let G := Γ q
  let r := fun s : ℝ => s+t
  let L : ℝ →L[ℝ] K z m p := mfderiv IR I G t
  have hR : HasMFDerivAt IR IR r 0 (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜:=ℝ) (0:ℝ)).add_const t).hasMFDerivAt
  have hr : r 0 = t := zero_add _
  have hG : ContMDiff IR I ∞ G := actualBookProperOrderComponentOrbitCurve_contMDiff z m hm hAct p q
  have hD : HasMFDerivAt IR I G (r 0) L := by
    rw [hr]
    exact (hG.mdifferentiableAt (by simp)).hasMFDerivAt
  have hE : G ∘ r = Γ (G t) :=
    funext fun s => actualBookProperOrderComponentOrbitCurve_add z m hAct p q s t
  have hC := (hD.comp (0:ℝ) hR).mfderiv
  rw [hE] at hC
  exact hC.symm

/-- In particular the derivative on the positive real unit at any
time is the literal original component generator at the current point. -/
theorem actualBookProperOrderComponentOrbitCurve_velocity
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (q : connectedComponent p) (t : ℝ) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    let Γ := actualBookProperOrderComponentOrbitCurve z m hAct p
    (show ℝ →L[ℝ] K z m p from mfderiv IR 𝓘(ℝ,K z m p) (Γ q) t) 1 =
      actualBookProperOrderComponentGenerator z m hm hAct p (Γ q t) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  exact DFunLike.congr_fun (actualBookProperOrderComponentOrbitCurve_translated_mfderiv
    z m hm hAct p q t) (1:ℝ)

#print axioms actualBookProperOrderComponentOrbitCurve_add
#print axioms actualBookProperOrderComponentOrbitCurve_translated_mfderiv
#print axioms actualBookProperOrderComponentOrbitCurve_velocity
end CannasHarness.Chapter28ActualBookProperOrderTranslatedClock
