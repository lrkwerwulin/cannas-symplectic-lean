import CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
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

/-- Order two: actual original curve, actual installed native component,
and nonzero literal time-zero derivative, even without effectiveness. -/
theorem raw_actual_book_order_two_native_orbit_nonzero (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z 2) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z 2 (by decide) hAct p
    ContMDiff IR 𝓘(ℝ,K z 2 p) ∞ (actualBookProperOrderComponentOrbitCurve z 2 hAct p q) ∧
      (show ℝ →L[ℝ] K z 2 p from
        mfderiv IR 𝓘(ℝ,K z 2 p) (actualBookProperOrderComponentOrbitCurve z 2 hAct p q) 0) (1:ℝ) ≠ 0 :=
  ⟨actualBookProperOrderComponentOrbitCurve_contMDiff z 2 (by decide) hAct p q,
    actualBookProperOrderComponentGenerator_ne_zero z 2 (by decide) hAct p q⟩

/-- Actual signed evaluation and true native scalar surjectivity at
the same original proper-order point. -/
theorem raw_actual_book_order_component_moment_signed_and_surjective (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (v : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) v =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) v)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (p : S z m) (q : connectedComponent p)
    (hND : ∀ u, (∀ v, Ω ((q:S z m):M) u v = 0) → u = 0) (u : K z m p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    let F : K z m p →L[ℝ] ℝ := mfderiv 𝓘(ℝ,K z m p) IR (actualBookProperOrderComponentHeight z m μ p) q
    actualBookProperOrderComponentPairing z m hm hAct Ω p q
        (actualBookProperOrderComponentGenerator z m hm hAct p q) u = F u ∧ Function.Surjective F :=
  ⟨actualBookProperOrderComponentHamiltonian z m hm hAct μ hμ Ω hHam p q u,
    (actualBookProperOrderComponentHeight_regular z m hm hAct μ hμ Ω hHam hΩ p q hND).2⟩

#print axioms raw_actual_book_order_two_native_orbit_nonzero
#print axioms raw_actual_book_order_component_moment_signed_and_surjective
