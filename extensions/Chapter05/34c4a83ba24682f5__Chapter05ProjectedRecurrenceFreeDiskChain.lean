import CannasHarness.Chapter05ActualPeriodicFreeDiskChain

/-! Actual small free lifted rectangles at nonfixed points; a return downstairs
from finite standard area gives a genuine integer deck return upstairs.
Overlapping projected opposite-sign disks then give a periodic free-disk
chain of the original lift, with no assumption of recurrent strip area. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology MeasureTheory
namespace CannasHarness.Ch05ProjectedRecurrenceFreeDiskChain
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics
  Ch05CanonicalClosedAnnulusIntersection Ch05ActualPeriodicFreeDiskChain

theorem native_free_disk_small_neighborhood {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) {p : ClosedStrip} (hp : p ∈ stripInterior) (hfix : F.toFun p ≠ p)
    {W : Set ClosedStrip} (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ U : Set ClosedStrip, p ∈ U ∧ U ⊆ W ∧ NativeFreeLiftDisk F U := by
  obtain ⟨A, B, hA, hB, hpA, hFB, hAB⟩ := t2_separation hfix.symm
  let S : Set ClosedStrip := (W ∩ A) ∩ F.toFun ⁻¹' B
  have hS : IsOpen S := (hW.inter hA).inter (hB.preimage F.continuous_toFun)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS p ⟨⟨hpW, hpA⟩, hFB⟩
  let r : ℝ := (p.2 : ℝ)
  have hr : r ∈ Ioo (-1) 1 := hp
  let w : ℝ := min (ε / 2) (min (1 / 4) (min ((r + 1) / 2) ((1 - r) / 2)))
  have hw : 0 < w := lt_min (by positivity) (lt_min (by norm_num)
    (lt_min (by linarith [hr.1]) (by linarith [hr.2])))
  have hwe : w ≤ ε / 2 := min_le_left _ _
  have hwq : w ≤ (1 / 4 : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hwr : w ≤ min ((r + 1) / 2) ((1 - r) / 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hlow : -1 ≤ r - w := by linarith [hwr.trans (min_le_left _ _), hr.1]
  have hhigh : r + w ≤ 1 := by linarith [hwr.trans (min_le_right _ _), hr.2]
  have hw' : p.1 + w - (p.1 - w) < 1 := by linarith
  let U := stripRectangle (p.1 - w) (p.1 + w) (r - w) (r + w)
  have hpU : p ∈ U :=
    ⟨⟨by linarith, by linarith⟩, show r ∈ Ioo (r - w) (r + w) from ⟨by linarith, by linarith⟩⟩
  have hUS : U ⊆ S := by
    intro q hq
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    have hqx : q.1 ∈ Ioo (p.1 - w) (p.1 + w) := hq.1
    have hqr : (q.2 : ℝ) ∈ Ioo (r - w) (r + w) := hq.2
    exact ⟨abs_lt.mpr ⟨by linarith [hqx.1], by linarith [hqx.2]⟩,
      abs_lt.mpr ⟨by linarith [hqr.1], by linarith [hqr.2]⟩⟩
  refine ⟨U, hpU, fun q hq => (hUS hq).1.1, isOpen_stripRectangle _ _ _ _,
    stripRectangle_interior hlow hhigh,
    ⟨stripRectangle_disk (by linarith) (by linarith) hlow hhigh⟩,
    fun k hk => stripRectangle_no_deck_overlap hw' hk, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ hFq
  exact Set.disjoint_left.mp hAB (hUS hFq).1.2 (hUS hq).2

theorem native_free_disk_cover_injOn {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {U : Set ClosedStrip} (hU : NativeFreeLiftDisk F U) :
    InjOn annulusCover U := by
  intro p hp q hq he
  obtain ⟨k, hk⟩ := (annulusCover_eq_iff_deck p q).mp he
  by_cases h : k = 0
  · simpa [h] using hk
  · exact False.elim (Set.disjoint_left.mp (hU.deck_disjoint k h) hp ⟨q, hq, hk.symm⟩)

/-- Nonwandering on the original annulus supplies some deck return in every
nonempty open lifted set. Its sign is not assumed. -/
theorem actual_deck_return_from_projected_area_recurrence
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (hμ : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    {U : Set ClosedStrip} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ n : ℕ, ∃ k : ℤ, 0 < n ∧ hasDeckReturn F U n k := by
  letI := closedAnnulusArea_finite
  letI := closedAnnulusArea_openPos
  let V := annulusCover '' U
  have hV : IsOpen V := isOpenMap_annulusCover _ hU
  have hVne : V.Nonempty := hne.image _
  obtain ⟨_, ⟨p, hp, rfl⟩, n, hn, hret⟩ :=
    hμ.exists_mem_iterate_mem hV.measurableSet.nullMeasurableSet (ne_of_gt (hV.measure_pos _ hVne))
  obtain ⟨q, hq, hqeq⟩ := hret
  have hsemi : Semiconj annulusCover F.toFun e := F.projects
  have hπ : annulusCover (F.toFun^[n] p) = annulusCover q :=
    (hsemi.iterate_right n p).trans hqeq.symm
  obtain ⟨k, hk⟩ := (annulusCover_eq_iff_deck (F.toFun^[n] p) q).mp hπ
  exact ⟨n, k, Nat.pos_of_ne_zero hn, F.toFun^[n] p, ⟨p, hp, rfl⟩, ⟨q, hq, hk.symm⟩⟩

theorem hasDeckReturn_mono {e : ClosedAnnulus → ClosedAnnulus} {F : ActualLift e}
    {U V : Set ClosedStrip} {n : ℕ} {k : ℤ} (h : hasDeckReturn F U n k) (hUV : U ⊆ V) :
    hasDeckReturn F V n k := h.mono (inter_subset_inter (image_mono hUV) (image_mono hUV))

theorem hasDeckReturn_translate {e : ClosedAnnulus → ClosedAnnulus} {F : ActualLift e}
    {U : Set ClosedStrip} {n : ℕ} {k : ℤ} (h : hasDeckReturn F U n k) (j : ℤ) :
    hasDeckReturn F (stripDeck j '' U) n k := by
  unfold hasDeckReturn
  rw [deck_image_image k j U, add_comm k j]
  exact actual_deck_return_shifted_hop h j

theorem actual_mixed_int_deck_returns_periodic_chain {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {U : Set ClosedStrip} (hU : NativeFreeLiftDisk F U)
    {m n : ℕ} {k j : ℤ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hj : j < 0)
    (hp : hasDeckReturn F U m k) (hn' : hasDeckReturn F U n j) :
    Nonempty (PeriodicNativeFreeDiskChain F) := by
  let K := k.toNat
  let L := (-j).toNat
  have hK : (K : ℤ) = k := Int.toNat_of_nonneg hk.le
  have hL : (L : ℤ) = -j := Int.toNat_of_nonneg (by omega)
  have hKpos : 0 < K := by omega
  have hLpos : 0 < L := by omega
  apply actual_mixed_deck_returns_periodic_disk_chain hU hm hn hKpos hLpos
  · rwa [hK]
  · rw [hL, neg_neg]
    exact hn'

/-- The substantive overlap step of the original-scale proof route. If the
projected positive and negative disks intersect, translate the latter to
share a genuine lift point. A small common free rectangle returns by the
actual projected area recurrence. Its sign makes one enclosing disk
return both ways, or a zero-deck return gives a closed one-disk chain. -/
theorem actual_opposite_return_disks_projected_overlap_gives_chain
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (hμ : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    {U V : Set ClosedStrip} (hU : IsLiftedReturningDisk F 1 U)
    (hV : IsLiftedReturningDisk F (-1) V)
    (hUV : ((annulusCover '' U) ∩ (annulusCover '' V)).Nonempty) :
    Nonempty (PeriodicNativeFreeDiskChain F) := by
  obtain ⟨_, ⟨p, hp, rfl⟩, ⟨q, hq, hqπ⟩⟩ := hUV
  obtain ⟨j, hj⟩ := (annulusCover_eq_iff_deck p q).mp hqπ.symm
  let V' := stripDeck j '' V
  have hV' := shifted_native_free_disk (returning_disk_is_native_free hV) j
  have hpV' : p ∈ V' := ⟨q, hq, hj.symm⟩
  have hpF : F.toFun p ≠ p := fun h =>
    Set.disjoint_left.mp hU.free ⟨p, hp, h⟩ hp
  obtain ⟨W, hpW, hsub, hW⟩ := native_free_disk_small_neighborhood F (hU.interior hp) hpF
    (hU.open_carrier.inter hV'.open_carrier) (show p ∈ U ∩ V' from ⟨hp, hpV'⟩)
  have WU : W ⊆ U := fun x hx => (hsub hx).1
  have WV' : W ⊆ V' := fun x hx => (hsub hx).2
  obtain ⟨n, k, hn, hret⟩ := actual_deck_return_from_projected_area_recurrence e F hμ hW.open_carrier ⟨p, hpW⟩
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨m, l, hm, hl, hr⟩ := hU.returns
    have hl' : 0 < l := by simpa using hl
    exact actual_mixed_int_deck_returns_periodic_chain (returning_disk_is_native_free hU)
      hm hn hl' hk hr (hasDeckReturn_mono hret WU)
  · exact actual_nondeck_return_periodic_disk_chain hW hn hret
  · obtain ⟨m, l, hm, hl, hr⟩ := hV.returns
    have hl' : l < 0 := by simpa using hl
    exact actual_mixed_int_deck_returns_periodic_chain hV' hn hm hk hl'
      (hasDeckReturn_mono hret WV') (hasDeckReturn_translate hr j)

#print axioms native_free_disk_small_neighborhood
#print axioms native_free_disk_cover_injOn
#print axioms actual_deck_return_from_projected_area_recurrence
#print axioms hasDeckReturn_translate
#print axioms actual_opposite_return_disks_projected_overlap_gives_chain
end CannasHarness.Ch05ProjectedRecurrenceFreeDiskChain
