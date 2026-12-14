import CannasHarness.Chapter28ActualBookProperOrderComponentOrbitCurve
import CannasHarness.Chapter28NativeCyclicStratumComponentTangent

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderComponentGenerator

open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookProperOrderComponentOrbitCurve

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "C" => ActualBookUnitCircle
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "K" => ActualBookProperOrderLinearModel (E:=E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n
local instance : ChartedSpace ℝ C := actualBookUnitCircleChartedSpace

/-- The physical positive period-one velocity in the original native
tangent, not a chosen nonzero vector on the order component. -/
def actualBookRealOrbitPhysicalGenerator (z : Fin n → ℤ) (x : M) : E :=
  (show ℝ →L[ℝ] E from mfderiv IR IE (fun t : ℝ ↦ actualBookUnitCircleRealAction z (t,x)) 0) 1

/-- Literal native time derivative of the same original clock; the
native real-to-phase derivative is id, so no sign or 2π is inserted. -/
theorem actualBookRealOrbit_hasMFDerivAt_zero (z : Fin n → ℤ) (x : M)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    HasMFDerivAt IR IE (fun t : ℝ ↦ actualBookUnitCircleRealAction z (t,x)) 0
      ((actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x).comp
        (actualBookUnitCircleAlongLinear z)) := by
  let g : C → M := fun a ↦ actualBookCircleRestrictedAction z (a,x)
  let J := (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x).comp
    (actualBookUnitCircleAlongLinear z)
  have hG : HasMFDerivAt IR IE g (actualBookUnitCircleClock 0) J :=
    actualBookUnitCircleClock_zero.symm ▸ actualBookCircleRestrictedOrbit_hasMFDerivAt z x hAct
  apply (hG.comp (0:ℝ) (actualBookUnitCircleClock_hasMFDerivAt 0)).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  rfl

theorem actualBookRealOrbitPhysicalGenerator_eq (z : Fin n → ℤ) (x : M)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    actualBookRealOrbitPhysicalGenerator (E:=E) z x =
      actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x (actualBookIntegralLieEmbedding n z) := by
  have he := (actualBookRealOrbit_hasMFDerivAt_zero z x hAct).mfderiv
  refine (congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) he).trans ?_
  simp only [ContinuousLinearMap.comp_apply,actualBookUnitCircleAlongLinear,
    ContinuousLinearMap.toSpanSingleton_apply_one]

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

/-- True nonzero original native velocity on the proper-order layer.
The verified short-time error would force a real return if it vanished;
that would make this point full-circle fixed, a contradiction. -/
theorem actualBookProperOrderPhysicalGenerator_ne_zero (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (q : S z m) : actualBookRealOrbitPhysicalGenerator (E:=E) z (q:M) ≠ 0 := by
  intro hZero
  let x := (q:M)
  let γ : ℝ → M := fun t ↦ actualBookUnitCircleRealAction z (t,x)
  let b := chartAt E x
  let g : ℝ → E := b ∘ γ
  have hγ : ContMDiff IR IE ∞ γ := actualBookRealOrbitCurve_contMDiff z x hAct
  have hγ0 : γ 0=x := actualBookUnitCircleRealAction_zero z x
  have hx : γ 0 ∈ b.source := by
    rw [hγ0]
    exact mem_chart_source E x
  have hB : ContMDiffAt IE IE ∞ b (γ 0) :=
    (contMDiffOn_chart (I:=IE) (n:=∞)).contMDiffAt (b.open_source.mem_nhds hx)
  have hJ := (hB.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0:ℝ)
    ((hγ.mdifferentiableAt (x:=(0:ℝ)) (by simp)).hasMFDerivAt)
  have hJet : deriv g 0 = 0 := by
    change deriv ((b : M → E) ∘ γ) 0 = 0
    rw [hJ.hasFDerivAt.hasDerivAt.deriv]
    change (mfderiv IE IE b (γ 0)) (actualBookRealOrbitPhysicalGenerator (E:=E) z x) = 0
    rw [hZero,map_zero]
  obtain ⟨ε,hε,U,_,hxU,_,hLocal⟩ :=
    exists_actualBookUnitCircle_short_returns_full_fixed z hAct x
  have hN : γ ⁻¹' b.source ∈ 𝓝 (0:ℝ) :=
    hγ.continuous.continuousAt.preimage_mem_nhds (b.open_source.mem_nhds hx)
  obtain ⟨δ,hδ,hδB⟩ := Metric.mem_nhds_iff.mp hN
  let t := min ε δ / 2
  have ht : 0<t := half_pos (lt_min hε hδ)
  have htε : t<ε := (half_lt_self (lt_min hε hδ)).trans_le (min_le_left _ _)
  have htδ : t<δ := (half_lt_self (lt_min hε hδ)).trans_le (min_le_right _ _)
  have htB : γ t ∈ b.source := hδB (by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht] using htδ)
  obtain ⟨hRet,hBnd⟩ := hLocal x hxU t ht htε
  change ‖g t - g 0 - t • deriv g 0‖ ≤ (1/2:ℝ) * ‖deriv g 0‖ * t at hBnd
  have hN0 : ‖g t - g 0‖ ≤ 0 := by
    simpa only [hJet,smul_zero,sub_zero,norm_zero,mul_zero,zero_mul] using hBnd
  have he : g t = g 0 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hN0 (norm_nonneg _)))
  have he' : γ t = x := (b.injOn htB hx he).trans hγ0
  exact q.property.1 (hRet.mp he')

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- The intrinsic velocity of the actual component curve at real
time zero, with the exact original native component structure. -/
def actualBookProperOrderComponentGenerator (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (q : connectedComponent p) : K z m p :=
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  (show ℝ →L[ℝ] K z m p from mfderiv IR 𝓘(ℝ,K z m p)
    (actualBookProperOrderComponentOrbitCurve z m hAct p q) 0) 1

theorem actualBookProperOrderComponentGenerator_pushforward (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    (mfderiv 𝓘(ℝ,K z m p) IE (cyclicStratumComponentInclusion p) q)
        (actualBookProperOrderComponentGenerator z m hm hAct p q) =
      actualBookRealOrbitPhysicalGenerator (E:=E) z ((q:S z m):M) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let I := 𝓘(ℝ,K z m p)
  let G := actualBookProperOrderComponentOrbitCurve z m hAct p q
  let i := cyclicStratumComponentInclusion p
  let J : K z m p →L[ℝ] E := mfderiv I IE i q
  let DJ : ℝ →L[ℝ] K z m p := mfderiv IR I G 0
  have hi : ContMDiff I IE ∞ i := (actualBookCircleProperOrderComponent_native z m hm hAct p).2
  have hG : ContMDiff IR I ∞ G := actualBookProperOrderComponentOrbitCurve_contMDiff z m hm hAct p q
  have hG0 : G 0 = q := actualBookProperOrderComponentOrbitCurve_zero z m hAct p q
  have hJ : HasMFDerivAt I IE i (G 0) J := by
    rw [hG0]
    exact (hi.mdifferentiableAt (by simp)).hasMFDerivAt
  have hD : HasMFDerivAt IR I G 0 DJ := (hG.mdifferentiableAt (by simp)).hasMFDerivAt
  have h := (hJ.comp (0:ℝ) hD).mfderiv
  exact (congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) h).symm

theorem actualBookProperOrderComponentGenerator_ne_zero (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (q : connectedComponent p) :
    actualBookProperOrderComponentGenerator z m hm hAct p q ≠ 0 := by
  intro hz
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let J : K z m p →L[ℝ] E := mfderiv 𝓘(ℝ,K z m p) IE (cyclicStratumComponentInclusion p) q
  have h : J (actualBookProperOrderComponentGenerator z m hm hAct p q) =
      actualBookRealOrbitPhysicalGenerator (E:=E) z ((q:S z m):M) :=
    actualBookProperOrderComponentGenerator_pushforward z m hm hAct p q
  rw [hz,map_zero] at h
  exact actualBookProperOrderPhysicalGenerator_ne_zero z m hAct q.1 h.symm

#print axioms actualBookRealOrbit_hasMFDerivAt_zero
#print axioms actualBookRealOrbitPhysicalGenerator_eq
#print axioms actualBookProperOrderPhysicalGenerator_ne_zero
#print axioms actualBookProperOrderComponentGenerator_pushforward
#print axioms actualBookProperOrderComponentGenerator_ne_zero
end CannasHarness.Chapter28ActualBookProperOrderComponentGenerator
