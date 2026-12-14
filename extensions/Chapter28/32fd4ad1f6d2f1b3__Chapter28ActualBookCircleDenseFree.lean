import CannasHarness.Chapter28ActualBookCircleOrderStrata
import CannasHarness.Chapter28ActualBookRationalPhaseJetRigidity

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookCircleDenseFree
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookRationalPhaseJetRigidity
open CannasHarness.Chapter28NativeCyclicWindowFirstJetRigidity
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleOrderStrata

variable {n : ℕ} {M : Type*} [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "C" => ActualBookUnitCircle
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)

/-- Effectiveness is a condition on the very same restricted C
action, not a conclusion from the name of the source theorem. -/
def ActualBookCircleRestrictedEffective (z : Fin n → ℤ) : Prop :=
  ∀ a : C, (∀ q : M, actualBookCircleRestrictedAction z (a,q) = q) → a = 1

/-- A true ambient effectiveness witness and an actual primitive
cocharacter imply the required restricted effectiveness. -/
theorem actualBookCircleRestrictedEffective_of_primitive_ambient (z c : Fin n → ℤ)
    (hprim : c ⬝ᵥ z = 1) (hEff : ∀ g : T, (∀ q : M, g • q = q) → g = 1) :
    ActualBookCircleRestrictedEffective (M:=M) z := by
  intro a ha
  have hg : actualBookUnitCircleAlong z a = 1 := hEff _ ha
  exact (actualBookUnitCircleAlong_isClosedEmbedding z c hprim).injective
    (hg.trans (map_one (actualBookUnitCircleAlong z)).symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [CompleteSpace E] [T2Space M] [PreconnectedSpace M]
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- On the actual preconnected carrier, no genuine nonidentity
reciprocal phase has a nonempty open fixed patch under the explicit
restricted effectiveness assumption. No M compactness is needed here. -/
theorem actualBookCircleOrderFixedSet_interior_empty (z : Fin n → ℤ) (k : ℕ) (hk : 1 < k)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (hEff : ActualBookCircleRestrictedEffective (M:=M) z) :
    interior (actualBookCircleOrderFixedSet (M:=M) z k) = ∅ := by
  let f := actualBookRationalOrbitMap (M:=M) z 1 k
  have hf := actualBookRationalOrbitMap_contMDiff z 1 k hAct
  have hF := actualBookRationalOrbitMap_iterate (M:=M) z 1 k (Nat.zero_lt_of_lt hk)
  have he : nativeCyclicFixedSet f = actualBookCircleOrderFixedSet (M:=M) z k := by
    ext q
    simp only [nativeCyclicFixedSet,actualBookCircleOrderFixedSet,mem_setOf_eq,f,
      actualBookRationalOrbitMap,actualBookRationalPhase,actualBookRationalClock,
      actualBookCircleRestrictedAction,Int.cast_one]
  have hC : IsClosed (interior (actualBookCircleOrderFixedSet (M:=M) z k)) := he ▸
    nativeCyclicFixedInteriorClosed_via_actual_windows f hf k (Nat.zero_lt_of_lt hk) hF
  by_contra hn
  have hcl : IsClopen (interior (actualBookCircleOrderFixedSet (M:=M) z k)) := ⟨hC,isOpen_interior⟩
  have hU := hcl.eq_univ (Set.nonempty_iff_ne_empty.mpr hn)
  have hAll : ∀ q : M, actualBookCircleRestrictedAction z (actualBookUnitCircleClock (1/(k:ℝ)),q) = q := by
    intro q
    have hq : q ∈ interior (actualBookCircleOrderFixedSet (M:=M) z k) := by rw [hU]; exact mem_univ q
    exact (show q ∈ actualBookCircleOrderFixedSet (M:=M) z k from interior_subset hq)
  exact actualBookUnitReciprocalClock_ne_one k hk (hEff _ hAll)

variable [CompactSpace M]

/-- The true original free set is open and dense for the same
compact preconnected carrier, provided the actual restricted circle
is effective. The finite phase list comes from the proved compact
proper-isotropy bound, not an assumed locally free model. -/
theorem actualBookCircleFreeSet_open_dense (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (hEff : ActualBookCircleRestrictedEffective (M:=M) z) :
    IsOpen (actualBookCircleFreeSet (M:=M) z) ∧ Dense (actualBookCircleFreeSet (M:=M) z) := by
  have hDense (s : Finset ℕ) (hS : ∀ k ∈ s, 1 < k) :
      Dense (⋂ k ∈ s, (actualBookCircleOrderFixedSet (M:=M) z k)ᶜ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hNot ih =>
      have he : (⋂ j ∈ insert k s, (actualBookCircleOrderFixedSet (M:=M) z j)ᶜ) =
          (actualBookCircleOrderFixedSet (M:=M) z k)ᶜ ∩ ⋂ j ∈ s, (actualBookCircleOrderFixedSet (M:=M) z j)ᶜ := by
        ext q
        simp only [mem_iInter,mem_inter_iff,Finset.mem_insert]
        constructor
        · intro h
          exact ⟨h k (Or.inl rfl),fun j hj ↦ h j (Or.inr hj)⟩
        · rintro ⟨h₁,h₂⟩ j (h | h)
          · subst j
            exact h₁
          · exact h₂ j h
      rw [he]
      have hk : 1 < k := hS k (Finset.mem_insert_self _ _)
      have h₁ : Dense (actualBookCircleOrderFixedSet (M:=M) z k)ᶜ :=
        interior_eq_empty_iff_dense_compl.mp (actualBookCircleOrderFixedSet_interior_empty z k hk hAct hEff)
      have h₂ := ih (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
      exact h₁.inter_of_isOpen_left h₂ (actualBookCircleOrderFixedSet_closed z k hAct).isOpen_compl
  refine ⟨actualBookCircleFreeSet_open z hAct,?_⟩
  obtain ⟨N,_,hN⟩ := exists_actualBookCircleFreeSet_finite_phase_exclusion z hAct
  rw [hN]
  exact hDense _ (fun k hk ↦ (Finset.mem_filter.mp hk).2)

#print axioms actualBookCircleRestrictedEffective_of_primitive_ambient
#print axioms actualBookCircleOrderFixedSet_interior_empty
#print axioms actualBookCircleFreeSet_open_dense
end CannasHarness.Chapter28ActualBookCircleDenseFree
