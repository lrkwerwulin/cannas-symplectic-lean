import CannasHarness.Chapter06DeRhamPullback
import CannasHarness.Chapter06CohomologyQuotientMap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06DeRhamFunctor
open Ch06DeRhamPullback Ch06LocalFormTransport
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
variable {k : ℕ}

/-- Pullback preserves the actual archived smooth-closed cocycles. -/
theorem pullback_mem_cycles (f : M → N) {V : Set M} {U : Set N}
    (hV : IsOpen V) (hU : IsOpen U) (hf : ContMDiffOn IE IF ∞ f V)
    (hImage : MapsTo f V U) (A : Form F N k) (hA : A∈deRhamCocycles F N U k) :
    Form.pullback (E := E) (F := F) f A∈deRhamCocycles E M V k := by
  obtain ⟨hs,hc⟩ := cocycle_properties hU A hA
  apply Submodule.subset_span
  refine ⟨pullback_smoothOn f hV hU hf hImage A hs,?_⟩
  intro p hp
  have h := exterior_pullback_local f hV hf A hU hs hImage p hp
  rw [hc _ (hImage hp)] at h
  exact h.trans (by ext vs; rfl)

/-- Actual exact forms pull back to actual exact forms; degree0
boundaries retain the archived zero-restriction meaning. -/
theorem boundaries_le_comap (f : M → N) {V : Set M} {U : Set N}
    (hV : IsOpen V) (hU : IsOpen U) (hf : ContMDiffOn IE IF ∞ f V)
    (hImage : MapsTo f V U) (k : ℕ) :
    deRhamBoundaries F N U k≤
      (deRhamBoundaries E M V k).comap (pullbackLinear f) := by
  cases k with
  | zero =>
    apply Submodule.span_le.mpr
    intro A hA
    change Form.pullback (E := E) (F := F) f A∈deRhamBoundaries E M V 0
    apply Submodule.subset_span
    intro p hp
    change (A (f p)).compContinuousLinearMap (mfderiv IE IF f p)=0
    rw [hA _ (hImage hp)]
    ext vs
    rfl
  | succ k =>
    apply Submodule.span_le.mpr
    rintro A ⟨B,hB,hAB⟩
    change Form.pullback (E := E) (F := F) f A∈deRhamBoundaries E M V (k+1)
    apply Submodule.subset_span
    refine ⟨Form.pullback (E := E) (F := F) f B,pullback_smoothOn f hV hU hf hImage B hB,?_⟩
    intro p hp
    have h := exterior_pullback_local f hV hf B hU hB hImage p hp
    change (A (f p)).compContinuousLinearMap (mfderiv IE IF f p)=_
    rw [hAB _ (hImage hp)]
    exact h.symm

/-- The genuine induced linear map on the concrete submodule of cycles. -/
def cyclesPullback (f : M → N) {V : Set M} {U : Set N}
    (hV : IsOpen V) (hU : IsOpen U) (hf : ContMDiffOn IE IF ∞ f V)
    (hImage : MapsTo f V U) (k : ℕ) :
    deRhamCocycles F N U k →ₗ[ℝ] deRhamCocycles E M V k where
  toFun A := ⟨Form.pullback (E := E) (F := F) f A.1,pullback_mem_cycles f hV hU hf hImage A.1 A.2⟩
  map_add' A B := by apply Subtype.ext; funext p; ext vs; rfl
  map_smul' r A := by apply Subtype.ext; funext p; ext vs; rfl

/-- Actual pullback descends to the literal archived de Rham quotient,
rather than an arbitrary abstract isomorphism between vector spaces. -/
def cohomologyPullback (f : M → N) {V : Set M} {U : Set N}
    (hV : IsOpen V) (hU : IsOpen U) (hf : ContMDiffOn IE IF ∞ f V)
    (hImage : MapsTo f V U) (k : ℕ) :
    DeRhamCohomology F N U k →ₗ[ℝ] DeRhamCohomology E M V k :=
  Ch06CohomologyQuotientMap.induced
    (deRhamCocycles F N U k) (deRhamBoundaries F N U k)
    (deRhamCocycles E M V k) (deRhamBoundaries E M V k)
    (cyclesPullback f hV hU hf hImage k) (by
      intro A hA
      change Form.pullback (E := E) (F := F) f A.1 ∈ deRhamBoundaries E M V k
      exact (boundaries_le_comap f hV hU hf hImage k) (x := A.1) hA)

theorem cohomologyPullback_class (f : M → N) {V : Set M} {U : Set N}
    (hV : IsOpen V) (hU : IsOpen U) (hf : ContMDiffOn IE IF ∞ f V)
    (hImage : MapsTo f V U) (A : deRhamCocycles F N U k) :
    cohomologyPullback f hV hU hf hImage k (deRhamClass A)=
      deRhamClass (cyclesPullback f hV hU hf hImage k A) := rfl

#print axioms pullback_mem_cycles
#print axioms boundaries_le_comap
#print axioms cohomologyPullback
#print axioms cohomologyPullback_class
end CannasHarness.Smooth.Ch06DeRhamFunctor
