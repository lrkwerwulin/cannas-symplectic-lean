import CannasHarness.Chapter28ActualBookCircleOrderDivisibility

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookCircleOrderStrata
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookCircleFiniteIsotropy
open CannasHarness.Chapter28ActualBookCircleCompactIsotropyBound
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "C" => ActualBookUnitCircle
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

theorem actualBookCircleFixedPhase_closed (z : Fin n → ℤ) (a : C)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    IsClosed {q : M | actualBookCircleRestrictedAction z (a,q) = q} := by
  have hSub : Continuous (fun q : M ↦ (actualBookUnitCircleAlong z a,q)) :=
    continuous_const.prodMk continuous_id
  exact isClosed_eq (hAct.continuous.comp hSub) continuous_id

theorem actualBookCircleOrderFixedSet_closed (z : Fin n → ℤ) (k : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    IsClosed (actualBookCircleOrderFixedSet (M:=M) z k) :=
  actualBookCircleFixedPhase_closed z (actualBookUnitCircleClock (1/(k:ℝ))) hAct

theorem actualBookCircleFullFixedSet_closed (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    IsClosed (actualBookCircleFullFixedSet (M:=M) z) := by
  have he : actualBookCircleFullFixedSet (M:=M) z = ⋂ a : C, {q : M | actualBookCircleRestrictedAction z (a,q) = q} := by
    ext q
    constructor
    · intro h
      exact mem_iInter.mpr (fun a ↦ h a)
    · intro h a
      exact mem_iInter.mp h a
  rw [he]
  exact isClosed_iInter fun a ↦ actualBookCircleFixedPhase_closed z a hAct

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

/-- The true proper m-order stratum can limit only to full fixed
points or to proper groups whose actual order is a multiple of m.
No reverse implication about closure of a possibly empty stratum. -/
theorem actualBookCircleProperOrderSet_frontier_divides (z : Fin n → ℤ) (m : ℕ) (hm : 0 < m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    closure (actualBookCircleProperOrderSet (M:=M) z m) ⊆ actualBookCircleOrderFixedSet (M:=M) z m ∧
      ∀ q ∈ closure (actualBookCircleProperOrderSet (M:=M) z m), q ∉ actualBookCircleFullFixedSet (M:=M) z →
        m ∣ Nat.card (actualBookUnitPhaseStabilizer z q) := by
  have hs : actualBookCircleProperOrderSet (M:=M) z m ⊆ actualBookCircleOrderFixedSet (M:=M) z m := by
    intro q hq
    apply (actualBookCircleOrderFixedSet_iff_dvd_card z m hm hAct q hq.1).mpr
    rw [hq.2]
  have hc := closure_minimal hs (actualBookCircleOrderFixedSet_closed z m hAct)
  exact ⟨hc,fun q hq hnf ↦ (actualBookCircleOrderFixedSet_iff_dvd_card z m hm hAct q hnf).mp (hc hq)⟩

variable [CompactSpace M]

/-- At an actual point of proper order m, remove the true full
fixed set and finitely many *strict multiple* fixed loci. On the
remaining genuine open original window, the order-m stratum is
exactly the single original reciprocal-phase fixed set. -/
theorem exists_actualBookCircleProperOrderSet_open_window (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    ∃ N : ℕ, 1 < N ∧ ∀ m : ℕ, 0 < m → ∀ q ∈ actualBookCircleProperOrderSet (M:=M) z m,
      ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ m < N ∧
        U ∩ actualBookCircleProperOrderSet (M:=M) z m = U ∩ actualBookCircleOrderFixedSet (M:=M) z m := by
  obtain ⟨N,hN,hB⟩ := exists_actualBookUnitPhaseStabilizer_compact_order_bound z hAct
  refine ⟨N,hN,fun m hm q hq ↦ ?_⟩
  let K := (Finset.range N).filter (fun k : ℕ ↦ m < k ∧ m ∣ k)
  let U := (actualBookCircleFullFixedSet (M:=M) z)ᶜ ∩ ⋂ k ∈ K, (actualBookCircleOrderFixedSet (M:=M) z k)ᶜ
  have hU : IsOpen U := (actualBookCircleFullFixedSet_closed z hAct).isOpen_compl.inter
    (isOpen_biInter_finset fun k _ ↦ (actualBookCircleOrderFixedSet_closed z k hAct).isOpen_compl)
  have hqU : q ∈ U := by
    refine ⟨hq.1,?_⟩
    simp only [mem_iInter,mem_compl_iff]
    intro k hk hFix
    have hmK : m < k := (Finset.mem_filter.mp hk).2.1
    have hd := (actualBookCircleOrderFixedSet_iff_dvd_card z k (hm.trans hmK) hAct q hq.1).mp hFix
    rw [hq.2] at hd
    exact hmK.not_ge (Nat.le_of_dvd hm hd)
  have hqN : m < N := by
    rcases hB q with hf | ⟨k,_,hk,_,_,_,_,hC⟩
    · exact (hq.1 hf).elim
    · exact (hq.2.symm.trans hC).symm ▸ hk
  refine ⟨U,hU,hqU,hqN,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hO⟩
    refine ⟨hx,(actualBookCircleOrderFixedSet_iff_dvd_card z m hm hAct x hO.1).mpr ?_⟩
    rw [hO.2]
  · rintro ⟨hx,hFix⟩
    have hnf : x ∉ actualBookCircleFullFixedSet (M:=M) z := hx.1
    rcases hB x with hf | ⟨k,hk,hkN,_,_,_,_,hC⟩
    · exact (hnf hf).elim
    have hD := (actualBookCircleOrderFixedSet_iff_dvd_card z m hm hAct x hnf).mp hFix
    rw [hC] at hD
    have he : k = m := by
      by_contra hne
      have hgt : m < k := lt_of_le_of_ne (Nat.le_of_dvd hk hD) (fun he ↦ hne he.symm)
      have hMem : k ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hgt,hD⟩
      have hkFix : x ∈ actualBookCircleOrderFixedSet (M:=M) z k :=
        (actualBookCircleOrderFixedSet_iff_dvd_card z k hk hAct x hnf).mpr (hC.symm ▸ dvd_refl k)
      exact ((mem_iInter.mp (mem_iInter.mp hx.2 k) hMem) hkFix)
    exact ⟨hx,hnf,hC.trans he⟩

/-- The actual rank-one free source is open, even before any
effectiveness or connectedness input. -/
theorem actualBookCircleFreeSet_open (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    IsOpen (actualBookCircleFreeSet (M:=M) z) := by
  obtain ⟨N,_,hN⟩ := exists_actualBookCircleFreeSet_finite_phase_exclusion z hAct
  rw [hN]
  exact isOpen_biInter_finset fun k _ ↦ (actualBookCircleOrderFixedSet_closed z k hAct).isOpen_compl

#print axioms actualBookCircleFixedPhase_closed
#print axioms actualBookCircleOrderFixedSet_closed
#print axioms actualBookCircleFullFixedSet_closed
#print axioms actualBookCircleProperOrderSet_frontier_divides
#print axioms exists_actualBookCircleProperOrderSet_open_window
#print axioms actualBookCircleFreeSet_open
end CannasHarness.Chapter28ActualBookCircleOrderStrata
