import CannasHarness.Chapter28ActualBookProperOrderComponentGenerator
import CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookVertexExposingCircleFiber
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentGenerator

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (ActualBookUnitTorus n) M]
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

/-- The literal restriction of the original scalar moment in the
specified original integral direction, with no new moment choice. -/
def actualBookProperOrderComponentHeight (z : Fin n → ℤ) (m : ℕ)
    (μ : M → V) (p : S z m) : connectedComponent p → ℝ :=
  actualBookScalarMomentAlong μ z ∘ cyclicStratumComponentInclusion p

omit [MulAction T M] in
theorem actualBookScalarMomentAlong_native_contMDiff (z : Fin n → ℤ)
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) :
    ContMDiff IE IR ∞ (actualBookScalarMomentAlong μ z) := by
  let L : V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (actualBookIntegralLieEmbedding n z)
  exact L.contMDiff.comp hμ

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M] [FiniteDimensional ℝ E]
  [T2Space M] [CompactSpace M]

theorem actualBookProperOrderComponentHeight_contMDiff (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (p : S z m) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    ContMDiff 𝓘(ℝ,K z m p) IR ∞ (actualBookProperOrderComponentHeight z m μ p) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  exact (actualBookScalarMomentAlong_native_contMDiff z μ hμ).comp
    (actualBookCircleProperOrderComponent_native z m hm hAct p).2

/-- Actual signed scalar identity on the original component:
Ω_C(X_C,u)=d(μ⟨z⟩|_C)(u). X_C is the literal positive clock jet
and Ω_C the same native pullback from the preceding packet. -/
theorem actualBookProperOrderComponentHamiltonian (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (v : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) v =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) v)
    (p : S z m) (q : connectedComponent p) (u : K z m p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    actualBookProperOrderComponentPairing z m hm hAct Ω p q
        (actualBookProperOrderComponentGenerator z m hm hAct p q) u =
      (mfderiv 𝓘(ℝ,K z m p) IR (actualBookProperOrderComponentHeight z m μ p) q) u := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let I := 𝓘(ℝ,K z m p)
  let i := cyclicStratumComponentInclusion p
  let x := i q
  let J : K z m p →L[ℝ] E := mfderiv I IE i q
  let Y := actualBookProperOrderComponentGenerator z m hm hAct p q
  let H := actualBookScalarMomentAlong μ z
  have hX : J Y = actualBookRealOrbitPhysicalGenerator (E:=E) z x :=
    actualBookProperOrderComponentGenerator_pushforward z m hm hAct p q
  have hi : ContMDiff I IE ∞ i := (actualBookCircleProperOrderComponent_native z m hm hAct p).2
  have hH : ContMDiff IE IR ∞ H := actualBookScalarMomentAlong_native_contMDiff z μ hμ
  let dH : E →L[ℝ] ℝ := mfderiv IE IR H x
  let F : K z m p →L[ℝ] ℝ := mfderiv I IR (H ∘ i) q
  have hD : F = dH.comp J :=
    mfderiv_comp q (hH.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  change Ω x (J Y) (J u) = F u
  rw [hX,actualBookRealOrbitPhysicalGenerator_eq z x hAct]
  have hAt : Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x
      (actualBookIntegralLieEmbedding n z)) (J u) = dH (J u) :=
    hHam x (actualBookIntegralLieEmbedding n z) (J u)
  exact hAt.trans ((congrArg (fun Q : K z m p →L[ℝ] ℝ ↦ Q u) hD).symm)

/-- On the proper-order component the literal scalar moment
differential is nonzero and genuinely surjective onto ℝ. The
ambient action nonzero velocity was derived, not assumed. -/
theorem actualBookProperOrderComponentHeight_regular (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (v : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) v =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) v)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (p : S z m) (q : connectedComponent p)
    (hND : ∀ u, (∀ v, Ω ((q:S z m):M) u v = 0) → u = 0) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    let F : K z m p →L[ℝ] ℝ := mfderiv 𝓘(ℝ,K z m p) IR (actualBookProperOrderComponentHeight z m μ p) q
    F ≠ 0 ∧ Function.Surjective F := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let F : K z m p →L[ℝ] ℝ := mfderiv 𝓘(ℝ,K z m p) IR (actualBookProperOrderComponentHeight z m μ p) q
  let X := actualBookProperOrderComponentGenerator z m hm hAct p q
  have hEq (u : K z m p) : actualBookProperOrderComponentPairing z m hm hAct Ω p q X u = F u :=
    actualBookProperOrderComponentHamiltonian z m hm hAct μ hμ Ω hHam p q u
  have hF : F ≠ 0 := by
    intro hz
    apply actualBookProperOrderComponentGenerator_ne_zero z m hm hAct p q
    apply actualBookProperOrderComponentPairing_nondegenerate z m hm hAct Ω hΩ p q hND X
    intro u
    rw [hEq,hz]
    rfl
  obtain ⟨v,hv⟩ : ∃ v : K z m p, F v ≠ 0 := by
    by_contra! h
    exact hF (ContinuousLinearMap.ext (fun v ↦ h v))
  refine ⟨hF,fun b ↦ ⟨(b / F v) • v,?_⟩⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]

#print axioms actualBookScalarMomentAlong_native_contMDiff
#print axioms actualBookProperOrderComponentHeight_contMDiff
#print axioms actualBookProperOrderComponentHamiltonian
#print axioms actualBookProperOrderComponentHeight_regular
end CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
