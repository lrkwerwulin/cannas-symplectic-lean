import CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
import CannasHarness.Chapter28NativeCyclicStratumComponentTangent
import CannasHarness.Chapter28NativeCyclicFixedPairing

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2550000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing

open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookCircleFiniteIsotropy
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookRationalPhaseJetRigidity
open CannasHarness.Chapter28NativeCyclicWeightedAverage
open CannasHarness.Chapter28NativeCyclicFixedProjection
open CannasHarness.Chapter28NativeCyclicFixedPairing
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "K" => ActualBookProperOrderLinearModel (E:=E)
local notation "OmegaFamily" => (M → E →L[ℝ] E →L[ℝ] ℝ)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- Native pointwise preservation of the actual ambient pairing by
the sole original rational phase 1/m, not an invariant model chosen
after taking the restricted tangent space. -/
def actualBookProperOrderPhasePreserves (z : Fin n → ℤ) (m : ℕ) (Ω : OmegaFamily) : Prop :=
  let f := actualBookRationalOrbitMap (M:=M) z 1 m
  ∀ q u v, Ω (f q) ((nativeCyclicJet (E:=E) f q) u) ((nativeCyclicJet (E:=E) f q) v) = Ω q u v

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

theorem actualBookProperOrder_rationalPhase_fixes (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (q : S z m) : actualBookRationalOrbitMap z 1 m (q:M) = (q:M) := by
  have h : (q:M) ∈ actualBookCircleOrderFixedSet z m :=
    (actualBookCircleOrderFixedSet_iff_dvd_card z m hm hAct q q.property.1).mpr
      (q.property.2.symm ▸ dvd_rfl)
  rw [←actualBookRationalOrbitMap_fixed_eq_orderFixedSet z m] at h
  exact h

/-- The derivative of the actual original fixing phase has period m,
and the actual native pullback hypothesis is exactly preservation
of the original pairing at the original fixed point q. -/
theorem actualBookProperOrderPhase_period_preserves (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (Ω : OmegaFamily) (hΩ : actualBookProperOrderPhasePreserves z m Ω) (q : S z m) :
    let A := nativeCyclicJet (E:=E) (actualBookRationalOrbitMap z 1 m) (q:M)
    A^m = 1 ∧ ∀ u v, Ω q (A u) (A v) = Ω q u v := by
  let f := actualBookRationalOrbitMap (M:=M) z 1 m
  have hq : f (q:M) = (q:M) := actualBookProperOrder_rationalPhase_fixes z m hm hAct q
  refine ⟨nativeCyclicJet_period f (actualBookRationalOrbitMap_contMDiff z 1 m hAct)
      m (actualBookRationalOrbitMap_iterate (M:=M) z 1 m hm) q hq,?_⟩
  intro u v
  have h := hΩ (q:M) u v
  change Ω (f q) _ _ = Ω q u v at h
  rw [hq] at h
  exact h

/-- Nondegeneracy of the original ambient form on the actual fixed
space at every point of the literal proper-order stratum. -/
theorem actualBookProperOrder_fixedModel_nondegenerate (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (Ω : OmegaFamily) (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (q : S z m) (hND : ∀ u, (∀ v, Ω q u v = 0) → u = 0)
    (u : K z m q) (hu : ∀ v : K z m q, Ω q (u:E) (v:E) = 0) : u = 0 := by
  let A := nativeCyclicJet (E:=E) (actualBookRationalOrbitMap z 1 m) (q:M)
  obtain ⟨hp,hP⟩ := actualBookProperOrderPhase_period_preserves z m hm hAct Ω hΩ q
  exact nativeCyclicFixed_restriction_nondegenerate A m hm hp (Ω q) hP hND u hu

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- Actual d(inclusion) on the installed book proper-order component:
an injection with image precisely the actual K at the original point. -/
theorem actualBookProperOrderComponent_inclusion_jet (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    let J : K z m p →L[ℝ] E := mfderiv 𝓘(ℝ,K z m p) IE (cyclicStratumComponentInclusion p) q
    Function.Injective J ∧ LinearMap.range J.toLinearMap = K z m q.1 := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let A := actualBookProperOrderCyclicCharts (E:=E) (M:=M) z m hm hAct
  let J : K z m p →L[ℝ] E := mfderiv 𝓘(ℝ,K z m p) IE (cyclicStratumComponentInclusion p) q
  change Function.Injective J ∧ LinearMap.range J.toLinearMap = K z m q.1
  have hJ : J = cyclicStratumComponentInclusionJet A p q :=
    cyclicStratumComponentInclusion_mfderiv A p q
  rw [hJ]
  exact ⟨cyclicStratumComponentInclusionJet_injective A p q,cyclicStratumComponentInclusionJet_range A p q⟩

/-- The literal pointwise pullback of the original pairing by the
actual inclusion differential, using the native component atlas. -/
def actualBookProperOrderComponentPairing (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (Ω : OmegaFamily) (p : S z m) (q : connectedComponent p) : K z m p →L[ℝ] K z m p →L[ℝ] ℝ :=
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  cyclicBilinearPullback (Ω ((q:S z m):M))
    (show K z m p →L[ℝ] E from mfderiv 𝓘(ℝ,K z m p) IE (cyclicStratumComponentInclusion p) q)

theorem actualBookProperOrderComponentPairing_alternating (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (Ω : OmegaFamily) (hAlt : ∀ q v, Ω q v v = 0)
    (p : S z m) (q : connectedComponent p) (u : K z m p) :
    actualBookProperOrderComponentPairing z m hm hAct Ω p q u u = 0 :=
  hAlt _ _

/-- The actual component tangent pullback has zero radical. Neither
smoothness of this tensor field nor a closed form structure is
claimed by this pointwise result. -/
theorem actualBookProperOrderComponentPairing_nondegenerate (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (Ω : OmegaFamily) (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (p : S z m) (q : connectedComponent p) (hND : ∀ u, (∀ v, Ω ((q:S z m):M) u v = 0) → u = 0)
    (u : K z m p) (hu : ∀ v, actualBookProperOrderComponentPairing z m hm hAct Ω p q u v = 0) : u = 0 := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let J : K z m p →L[ℝ] E := mfderiv 𝓘(ℝ,K z m p) IE (cyclicStratumComponentInclusion p) q
  have hJR := actualBookProperOrderComponent_inclusion_jet z m hm hAct p q
  have hJI : Function.Injective J := hJR.1
  have hJe : LinearMap.range J.toLinearMap = K z m q.1 := hJR.2
  have hJu : J u ∈ K z m q.1 := hJe ▸ ⟨u,rfl⟩
  let x : K z m q.1 := ⟨J u,hJu⟩
  have hx : x=0 := by
    apply actualBookProperOrder_fixedModel_nondegenerate z m hm hAct Ω hΩ q.1 hND
    intro y
    have hy : (y:E) ∈ LinearMap.range J.toLinearMap := hJe.symm ▸ y.property
    obtain ⟨v,hv⟩ := hy
    change J v = (y:E) at hv
    have h := hu v
    change Ω ((q:S z m):M) (J u) (J v) = 0 at h
    rw [hv] at h
    exact h
  apply hJI
  rw [map_zero]
  exact congrArg (fun w : K z m q.1 ↦ (w:E)) hx

#print axioms actualBookProperOrder_rationalPhase_fixes
#print axioms actualBookProperOrderPhase_period_preserves
#print axioms actualBookProperOrder_fixedModel_nondegenerate
#print axioms actualBookProperOrderComponent_inclusion_jet
#print axioms actualBookProperOrderComponentPairing_alternating
#print axioms actualBookProperOrderComponentPairing_nondegenerate
end CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
