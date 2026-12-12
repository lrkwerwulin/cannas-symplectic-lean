import CannasHarness.Chapter05ProjectedRecurrenceFreeDiskChain
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Convex.PathConnected

/-! Genuine pre-index reduction for the original classical twist theorem.
Under at most one base fixed point, the punctured open annulus is
path connected. If there were no periodic chain, projected recurrence
would cover it by the two open signed-return regions. Their overlap
gives a periodic free-disk chain of the actual lift. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology MeasureTheory
namespace CannasHarness.Ch05OriginalTwistPeriodicDiskChain
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics
  Ch05CanonicalClosedAnnulusIntersection Ch05ActualPeriodicFreeDiskChain
  Ch05ProjectedRecurrenceFreeDiskChain

def puncturedOpenAnnulus (z : ClosedAnnulus) : Set ClosedAnnulus :=
  {p | p ∈ annulusInterior ∧ p ≠ z}

private theorem exists_ne_angular (c : AddCircle (1 : ℝ)) : ∃ d, d ≠ c := by
  by_cases h : c = 0
  · refine ⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
    rw [h]
    exact fun he => (by norm_num : (1 / 2 : ℝ) ≠ 0)
      ((AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1)).mp he)
  · exact ⟨0, fun he => h he.symm⟩

private theorem exists_ne_inner_radius (r : Radius) : ∃ s : Radius, (s : ℝ) ∈ Ioo (-1) 1 ∧ s ≠ r := by
  let s : Radius := ⟨0, by norm_num, by norm_num⟩
  by_cases h : s = r
  · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, by norm_num, ?_⟩
    rw [← h]
    intro he
    have hy : (1 / 2 : ℝ) = 0 := congrArg (fun q : Radius => (q : ℝ)) he
    norm_num at hy
  · exact ⟨s, by norm_num [s], h⟩

private theorem punctured_horizontal_path (z : ClosedAnnulus) {r : Radius}
    (hr : (r : ℝ) ∈ Ioo (-1) 1) (hrz : r ≠ z.2) (c d : AddCircle (1 : ℝ)) :
    JoinedIn (puncturedOpenAnnulus z) ((c, r) : ClosedAnnulus) (d, r) := by
  have H := isPathConnected_univ.joinedIn c (mem_univ c) d (mem_univ d)
  let f : AddCircle (1 : ℝ) → ClosedAnnulus := fun a => (a, r)
  refine (H.map (show Continuous f from continuous_id.prodMk continuous_const)).mono ?_
  rintro _ ⟨a, _, rfl⟩
  exact ⟨hr, fun h => hrz (congrArg (fun p : ClosedAnnulus => p.2) h)⟩

private theorem punctured_vertical_path (z : ClosedAnnulus) {c : AddCircle (1 : ℝ)}
    (hcz : c ≠ z.1) {r s : Radius}
    (hr : (r : ℝ) ∈ Ioo (-1) 1) (hs : (s : ℝ) ∈ Ioo (-1) 1) :
    JoinedIn (puncturedOpenAnnulus z) ((c, r) : ClosedAnnulus) (c, s) := by
  have hI : IsPathConnected (Ioo (-1 : ℝ) 1) :=
    (convex_Ioo (-1 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩
  let f : ℝ → ClosedAnnulus := fun x =>
    (c, projIcc (-1) 1 (by norm_num : (-1 : ℝ) ≤ 1) x)
  have hf : Continuous f := continuous_const.prodMk continuous_projIcc
  have H := ((hI.joinedIn (r : ℝ) hr (s : ℝ) hs).map hf).mono
    (show f '' Ioo (-1 : ℝ) 1 ⊆ puncturedOpenAnnulus z from by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, fun h => hcz (congrArg (fun p : ClosedAnnulus => p.1) h)⟩
      change ((projIcc (-1) 1 (by norm_num : (-1 : ℝ) ≤ 1) x : Radius) : ℝ) ∈ Ioo (-1) 1
      rw [projIcc_of_mem _ (show x ∈ Icc (-1 : ℝ) 1 from ⟨hx.1.le, hx.2.le⟩)]
      exact hx)
  have hfr : f r = (c, r) := Prod.ext rfl (projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) r.2)
  have hfs : f s = (c, s) := Prod.ext rfl (projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) s.2)
  rw [hfr, hfs] at H
  exact H

/-- True path connectedness after deleting one original annulus point. On
the same radius as the deleted point, first go vertically at a different
angle; otherwise go horizontally and then vertically. -/
theorem puncturedOpenAnnulus_pathConnected (z : ClosedAnnulus) :
    IsPathConnected (puncturedOpenAnnulus z) := by
  obtain ⟨c, hc⟩ := exists_ne_angular z.1
  obtain ⟨r, hr, hrz⟩ := exists_ne_inner_radius z.2
  refine ⟨(c, r), ⟨hr, fun h => hc (congrArg (fun p : ClosedAnnulus => p.1) h)⟩, ?_⟩
  intro p hp
  have hpRad : (p.2 : ℝ) ∈ Ioo (-1) 1 := hp.1
  have hpz : p ≠ z := hp.2
  by_cases hpr : p.2 = z.2
  · have hpc : p.1 ≠ z.1 := fun h => hpz (Prod.ext h hpr)
    exact (punctured_horizontal_path z hr hrz c p.1).trans
      (punctured_vertical_path z hpc hr hpRad)
  · exact (punctured_vertical_path z hc hr hpRad).trans
      (punctured_horizontal_path z hpRad hpr c p.1)

def signedReturnRegion {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (s : ℤ) : Set ClosedAnnulus :=
  {p | ∃ U : Set ClosedStrip, IsLiftedReturningDisk F s U ∧ p ∈ annulusCover '' U}

theorem open_signedReturnRegion {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (s : ℤ) : IsOpen (signedReturnRegion F s) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨U, hU, hp⟩
  exact ⟨annulusCover '' U, (fun _ h => ⟨U, hU, h⟩),
    isOpenMap_annulusCover _ hU.open_carrier, hp⟩

private theorem signed_disk_projection_hits_punctured_annulus
    {e : ClosedAnnulus → ClosedAnnulus} {F : ActualLift e} (z : ClosedAnnulus)
    {s : ℤ} {U : Set ClosedStrip} (hU : IsLiftedReturningDisk F s U) :
    (puncturedOpenAnnulus z ∩ signedReturnRegion F s).Nonempty := by
  obtain ⟨H⟩ := hU.nativeDisk
  let p : U := H.symm (0, 0)
  let q : U := H.symm (1, 0)
  have hne : p ≠ q := by
    intro h
    have he := congrArg H h
    norm_num [p, q] at he
  have hπne : annulusCover p.1 ≠ annulusCover q.1 :=
    fun h => hne (Subtype.ext (native_free_disk_cover_injOn (returning_disk_is_native_free hU) p.2 q.2 h))
  have hex : ∃ w : U, annulusCover w.1 ≠ z := by
    by_cases hp : annulusCover p.1 = z
    · exact ⟨q, fun hq => hπne (hp.trans hq.symm)⟩
    · exact ⟨p, hp⟩
  obtain ⟨w, hw⟩ := hex
  exact ⟨annulusCover w.1, ⟨hU.interior w.2, hw⟩, ⟨U, hU, w.1, w.2, rfl⟩⟩

private theorem native_free_to_signed_disk {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {s k : ℤ} {U : Set ClosedStrip} {n : ℕ}
    (hU : NativeFreeLiftDisk F U) (hn : 0 < n) (hsk : 0 < s * k) (hr : hasDeckReturn F U n k) :
    IsLiftedReturningDisk F s U := by
  have hproj : IsOpenEmbedding (fun p : U => annulusCover p.1) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_annulusCover.comp continuous_subtype_val)
      (fun p q h => Subtype.ext (native_free_disk_cover_injOn hU p.2 q.2 h))
      (isOpenMap_annulusCover.comp hU.open_carrier.isOpenEmbedding_subtypeVal.isOpenMap)
  have hrange : range (fun p : U => annulusCover p.1) = annulusCover '' U := by ext p; simp
  let H := hproj.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  exact ⟨hU.open_carrier, hU.interior, hU.disk, hproj, hU.disk.elim (fun D => ⟨H.symm.trans D⟩),
    hU.deck_disjoint, hU.free, ⟨n, k, hn, hsk, hr⟩⟩

theorem actual_nonfixed_point_covered_by_signed_regions_or_chain
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (hμ : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    {x : ClosedAnnulus} (hx : x ∈ annulusInterior) (hf : e x ≠ x) :
    x ∈ signedReturnRegion F 1 ∪ signedReturnRegion F (-1) ∨
      Nonempty (PeriodicNativeFreeDiskChain F) := by
  obtain ⟨p, hp⟩ := annulusCover_surjective x
  have hpI : p ∈ stripInterior := by change annulusCover p ∈ annulusInterior; rwa [hp]
  have hpF : F.toFun p ≠ p := by
    intro h
    have h' : e (annulusCover p) = annulusCover p :=
      (F.projects p).symm.trans (congrArg annulusCover h)
    exact hf (hp ▸ h')
  obtain ⟨U, hpU, _, hU⟩ := native_free_disk_small_neighborhood F hpI hpF
    (W := univ) isOpen_univ (mem_univ p)
  obtain ⟨n, k, hn, hret⟩ := actual_deck_return_from_projected_area_recurrence e F hμ hU.open_carrier ⟨p, hpU⟩
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · exact Or.inl (Or.inr ⟨U, native_free_to_signed_disk hU hn (by simpa using hk) hret, p, hpU, hp⟩)
  · exact Or.inr (actual_nondeck_return_periodic_disk_chain hU hn hret)
  · exact Or.inl (Or.inl ⟨U, native_free_to_signed_disk hU hn (by simpa using hk) hret, p, hpU, hp⟩)

/-- The general original opposite-twist and standard-area hypotheses force
a genuine periodic free-disk chain of the original lift in the at-most-one
fixed point reduction. The input supplies no Brouwer index consequence. -/
theorem original_twist_at_most_one_fix_gives_periodic_disk_chain
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (he : PreservesBoundaryLevels e)
    (hμ : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    (ht : ((∀ x, (F.toFun (x, bottomRadius)).1 < x) ∧
            (∀ x, x < (F.toFun (x, topRadius)).1)) ∨
          ((∀ x, x < (F.toFun (x, bottomRadius)).1) ∧
            (∀ x, (F.toFun (x, topRadius)).1 < x)))
    (z : ClosedAnnulus) (huniq : ∀ p, e p = p → p = z) :
    Nonempty (PeriodicNativeFreeDiskChain F) := by
  by_contra hno
  obtain ⟨U, V, hU, hV⟩ := actual_either_opposite_twist_returning_disks F he ht
  have hcover : puncturedOpenAnnulus z ⊆ signedReturnRegion F 1 ∪ signedReturnRegion F (-1) := by
    intro x hx
    have hxf : e x ≠ x := fun h => hx.2 (huniq x h)
    exact (actual_nonfixed_point_covered_by_signed_regions_or_chain e F hμ hx.1 hxf).resolve_right hno
  obtain ⟨x, _, ⟨U', hU', hxU⟩, ⟨V', hV', hxV⟩⟩ :=
    (puncturedOpenAnnulus_pathConnected z).isConnected.isPreconnected
      (signedReturnRegion F 1) (signedReturnRegion F (-1)) (open_signedReturnRegion F 1)
      (open_signedReturnRegion F (-1)) hcover
      (signed_disk_projection_hits_punctured_annulus z hU)
      (signed_disk_projection_hits_punctured_annulus z hV)
  exact hno (actual_opposite_return_disks_projected_overlap_gives_chain e F hμ
    hU' hV' ⟨x, hxU, hxV⟩)

/-- The original at-most-one fixed point condition also gives isolated
fixed points of the actual lift, including when distinct deck translates
of the same base point are all fixed. -/
theorem fixed_points_of_actual_lift_are_isolated_of_at_most_one
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e) (z : ClosedAnnulus)
    (huniq : ∀ p, e p = p → p = z) {p : ClosedStrip} (hp : F.toFun p = p) :
    ∃ W : Set ClosedStrip, IsOpen W ∧ p ∈ W ∧
      ∀ q ∈ W, F.toFun q = q → q = p := by
  let W : Set ClosedStrip := {q | q.1 ∈ Ioo (p.1 - 1 / 2) (p.1 + 1 / 2)}
  refine ⟨W, isOpen_Ioo.preimage continuous_fst, ⟨by linarith, by linarith⟩, ?_⟩
  intro q hq hqf
  have hpπ : e (annulusCover p) = annulusCover p := (F.projects p).symm.trans (congrArg annulusCover hp)
  have hqπ : e (annulusCover q) = annulusCover q := (F.projects q).symm.trans (congrArg annulusCover hqf)
  have heq : annulusCover q = annulusCover p := (huniq _ hqπ).trans (huniq _ hpπ).symm
  have hq' : q.1 ∈ Ioo (p.1 - 1 / 2) (p.1 + 1 / 2) := hq
  have hq'' : q.1 ∈ Ico (p.1 - 1 / 2) ((p.1 - 1 / 2) + 1) := ⟨hq'.1.le, by linarith [hq'.2]⟩
  have hp' : p.1 ∈ Ico (p.1 - 1 / 2) ((p.1 - 1 / 2) + 1) := ⟨by linarith, by linarith⟩
  have hangular : (q.1 : AddCircle (1 : ℝ)) = (p.1 : AddCircle (1 : ℝ)) :=
    congrArg (fun q' : ClosedAnnulus => q'.1) heq
  exact Prod.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hq'' hp').mp hangular)
    (congrArg (fun q' : ClosedAnnulus => q'.2) heq)

#print axioms puncturedOpenAnnulus_pathConnected
#print axioms actual_nonfixed_point_covered_by_signed_regions_or_chain
#print axioms original_twist_at_most_one_fix_gives_periodic_disk_chain
#print axioms fixed_points_of_actual_lift_are_isolated_of_at_most_one
end CannasHarness.Ch05OriginalTwistPeriodicDiskChain
