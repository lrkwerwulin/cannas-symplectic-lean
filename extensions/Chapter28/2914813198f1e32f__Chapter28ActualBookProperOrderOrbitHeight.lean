import CannasHarness.Chapter28ActualBookProperOrderTranslatedClock
import CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
import CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderOrbitHeight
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
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice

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

/-- The real derivative of the actual scalar height along the actual
original clock is zero at every real time by the signed original
Hamiltonian identity and alternation alone. -/
theorem actualBookProperOrderComponentOrbitHeight_hasDerivAt_zero
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) (t : ℝ) :
    HasDerivAt (actualBookProperOrderComponentHeight z m μ p ∘
      actualBookProperOrderComponentOrbitCurve z m hAct p q) 0 t := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let I := 𝓘(ℝ,K z m p)
  let Γ := actualBookProperOrderComponentOrbitCurve z m hAct p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let x := Γ t
  let X := actualBookProperOrderComponentGenerator z m hm hAct p x
  let A : ℝ →L[ℝ] K z m p := mfderiv IR I Γ t
  let F : K z m p →L[ℝ] ℝ := mfderiv I IR H x
  have hΓ : ContMDiff IR I ∞ Γ := actualBookProperOrderComponentOrbitCurve_contMDiff z m hm hAct p q
  have hH : ContMDiff I IR ∞ H := actualBookProperOrderComponentHeight_contMDiff z m hm hAct μ hμ p
  have hDH : HasMFDerivAt I IR H x F := (hH.mdifferentiableAt (by simp)).hasMFDerivAt
  have hDΓ : HasMFDerivAt IR I Γ t A := (hΓ.mdifferentiableAt (by simp)).hasMFDerivAt
  have hD := (hDH.comp t hDΓ).hasFDerivAt.hasDerivAt
  have hX : A 1 = X := actualBookProperOrderComponentOrbitCurve_velocity z m hm hAct p q t
  have hSigned : actualBookProperOrderComponentPairing z m hm hAct Ω p x X X = F X :=
    actualBookProperOrderComponentHamiltonian z m hm hAct μ hμ Ω hHam p x X
  have hW : F X = 0 := hSigned.symm.trans
    (actualBookProperOrderComponentPairing_alternating z m hm hAct Ω hAlt p x X)
  have hZ : (F.comp A) 1 = 0 := by
    change F (A 1) = 0
    rw [hX,hW]
  rw [hZ] at hD
  exact hD

/-- All times of the same original positive clock have the initial
literal scalar moment. No supplied moment-invariance hypothesis. -/
theorem actualBookProperOrderComponentOrbitHeight_constant
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) (t : ℝ) :
    actualBookProperOrderComponentHeight z m μ p (actualBookProperOrderComponentOrbitCurve z m hAct p q t) =
      actualBookProperOrderComponentHeight z m μ p q := by
  let H := actualBookProperOrderComponentHeight z m μ p
  let Γ := actualBookProperOrderComponentOrbitCurve z m hAct p q
  let g := H ∘ Γ
  have hD (s : ℝ) : HasDerivAt g 0 s :=
    actualBookProperOrderComponentOrbitHeight_hasDerivAt_zero z m hm hAct μ hμ Ω hHam hAlt p q s
  have hC := is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt)
    (fun x => (hD x).deriv) t 0
  have h0 : Γ 0 = q := actualBookProperOrderComponentOrbitCurve_zero z m hAct p q
  exact hC.trans (congrArg H h0)

/-- The literal old physical curve with its codomain restricted
to the very same scalar level containing its initial point. -/
def actualBookProperOrderComponentOrbitInHeightLevel
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p)
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) (t : ℝ) :
    nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q :=
  ⟨actualBookProperOrderComponentOrbitCurve z m hAct p r.1 t,
    (actualBookProperOrderComponentOrbitHeight_constant z m hm hAct μ hμ Ω hHam hAlt p r.1 t).trans
      r.property⟩

#print axioms actualBookProperOrderComponentOrbitHeight_hasDerivAt_zero
#print axioms actualBookProperOrderComponentOrbitHeight_constant
#print axioms actualBookProperOrderComponentOrbitInHeightLevel
end CannasHarness.Chapter28ActualBookProperOrderOrbitHeight
