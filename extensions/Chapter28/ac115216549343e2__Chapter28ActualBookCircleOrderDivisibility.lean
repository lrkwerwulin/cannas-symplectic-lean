import CannasHarness.Chapter28ActualBookCircleCompactIsotropyBound

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookCircleReturnLattice
open CannasHarness.Chapter28ActualBookCircleFiniteIsotropy
open CannasHarness.Chapter28ActualBookCircleCompactIsotropyBound

/-- Exact arithmetic of the actual normalized reciprocal ray in
its real return lattice; the positivity of both orders is explicit. -/
theorem reciprocal_mem_returnZmultiples_iff_dvd (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    (1/(k:ℝ)) ∈ AddSubgroup.zmultiples (1/(m:ℝ)) ↔ k ∣ m := by
  have hK : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hM : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨a,ha⟩
    have he : (a:ℝ)/(m:ℝ)=1/(k:ℝ) := by simpa only [zsmul_eq_mul,mul_one_div] using ha
    have hReal := (div_eq_div_iff hM hK).mp he
    rw [one_mul] at hReal
    have hI : a*(k:ℤ) = (m:ℤ) := by exact_mod_cast hReal
    exact Int.natCast_dvd_natCast.mp ⟨a,by rw [← hI,mul_comm]⟩
  · rintro ⟨a,hA⟩
    refine ⟨(a:ℤ),?_⟩
    rw [zsmul_eq_mul,Int.cast_natCast,mul_one_div]
    apply (div_eq_div_iff hM hK).mpr
    rw [one_mul,hA,Nat.cast_mul,mul_comm]

variable {n : ℕ} {M : Type*} [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "C" => ActualBookUnitCircle
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)

def actualBookCircleFullFixedSet (z : Fin n → ℤ) : Set M :=
  {q | ∀ a : C, actualBookCircleRestrictedAction z (a,q) = q}

def actualBookCircleOrderFixedSet (z : Fin n → ℤ) (k : ℕ) : Set M :=
  {q | actualBookCircleRestrictedAction z (actualBookUnitCircleClock (1/(k:ℝ)),q) = q}

def actualBookCircleProperOrderSet (z : Fin n → ℤ) (m : ℕ) : Set M :=
  {q | q ∉ actualBookCircleFullFixedSet z ∧ Nat.card (actualBookUnitPhaseStabilizer z q) = m}

def actualBookCircleFreeSet (z : Fin n → ℤ) : Set M :=
  {q | ∀ a : C, actualBookCircleRestrictedAction z (a,q) = q → a = 1}

def actualBookCircleOrderTestIndices (N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun k : ℕ ↦ 1 < k)

theorem actualBookUnitReciprocalClock_ne_one (k : ℕ) (hk : 1 < k) :
    actualBookUnitCircleClock (1/(k:ℝ)) ≠ 1 := by
  intro h
  have hO := actualBookUnitReciprocalClock_order k (Nat.zero_lt_of_lt hk)
  rw [h,orderOf_one] at hO
  omega

theorem actualBookCircleOrderFixedSet_iff_dvd_of_returnLattice (z : Fin n → ℤ) (q : M) (k m : ℕ)
    (hk : 0 < k) (hm : 0 < m)
    (hR : actualBookCircleRealReturnGroup z q = AddSubgroup.zmultiples (1/(m:ℝ))) :
    q ∈ actualBookCircleOrderFixedSet z k ↔ k ∣ m := by
  change (1/(k:ℝ)) ∈ actualBookCircleRealReturnGroup z q ↔ _
  rw [hR]
  exact reciprocal_mem_returnZmultiples_iff_dvd k m hk hm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

theorem actualBookCircleOrderFixedSet_iff_dvd_card (z : Fin n → ℤ) (k : ℕ) (hk : 0 < k)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (q : M) (hQ : q ∉ actualBookCircleFullFixedSet z) :
    q ∈ actualBookCircleOrderFixedSet z k ↔ k ∣ Nat.card (actualBookUnitPhaseStabilizer z q) := by
  obtain ⟨m,hm,hR,_,_,_,hC⟩ := actualBookUnitPhaseStabilizer_finite_cyclic_if_not_full z hAct q hQ
  rw [hC]
  exact actualBookCircleOrderFixedSet_iff_dvd_of_returnLattice z q k m hk hm hR

variable [CompactSpace M]

/-- The original failure of freeness is detected by one FINITE
list of literal nonidentity phases. Include N itself for the full
circle fixed case; all actual proper orders are strictly below N. -/
theorem exists_actualBookCircleFreeSet_finite_phase_exclusion (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    ∃ N : ℕ, 1 < N ∧
      actualBookCircleFreeSet (M:=M) z = ⋂ k ∈ actualBookCircleOrderTestIndices N, (actualBookCircleOrderFixedSet z k)ᶜ := by
  obtain ⟨N,hN,hB⟩ := exists_actualBookUnitPhaseStabilizer_compact_order_bound z hAct
  refine ⟨N,hN,?_⟩
  ext q
  simp only [mem_iInter,mem_compl_iff]
  constructor
  · intro h k hk ht
    have hk' : 1 < k := (Finset.mem_filter.mp hk).2
    exact actualBookUnitReciprocalClock_ne_one k hk' (h _ ht)
  · intro h
    rcases hB q with hf | ⟨m,hm,hmN,hR,hL,hS,_,_⟩
    · have hNN : N ∈ actualBookCircleOrderTestIndices N :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),hN⟩
      exact (h N hNN (hf _)).elim
    · by_cases hM : m = 1
      · have h1 : actualBookUnitCircleClock (1/(1:ℝ)) = 1 := by
          rw [div_one]
          exact AddCircle.coe_period (1:ℝ)
        have hBot : actualBookUnitPhaseStabilizer z q = ⊥ := by
          rw [hS,hM,Nat.cast_one,h1,Subgroup.zpowers_one_eq_bot]
        intro a ha
        have ha' := (actualBookUnitPhaseStabilizer_mem_iff z q a).mpr ha
        exact Subgroup.mem_bot.mp (hBot ▸ ha')
      · have hm' : 1 < m := lt_of_le_of_ne hm (fun he ↦ hM he.symm)
        have hmT : m ∈ actualBookCircleOrderTestIndices N := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (hmN.trans (Nat.lt_succ_self N)),hm'⟩
        have hFix : q ∈ actualBookCircleOrderFixedSet z m := hL.1.2
        exact (h m hmT hFix).elim

#print axioms reciprocal_mem_returnZmultiples_iff_dvd
#print axioms actualBookUnitReciprocalClock_ne_one
#print axioms actualBookCircleOrderFixedSet_iff_dvd_of_returnLattice
#print axioms actualBookCircleOrderFixedSet_iff_dvd_card
#print axioms exists_actualBookCircleFreeSet_finite_phase_exclusion
end CannasHarness.Chapter28ActualBookCircleOrderDivisibility
