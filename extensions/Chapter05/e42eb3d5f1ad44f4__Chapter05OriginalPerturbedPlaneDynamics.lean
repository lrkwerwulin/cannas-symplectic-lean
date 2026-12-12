import CannasHarness.Chapter05LiteralStripPlaneExtension
import CannasHarness.Chapter05OriginalTwistActualPerturbedOrbit

/-! The actual perturbed dynamics, original fixed set, and periodic orbit
on the full real plane. The comparison with closed-strip displacement is
literal because the extension uses unchanged Euclidean coordinates. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05OriginalPerturbedPlaneDynamics
open Set Function MeasureTheory
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05ActualReturningDisks
  Ch05NativeStripDisk Ch05ActualOpenAnnulusDynamics Ch05CanonicalClosedAnnulusIntersection
  Ch05ActualPeriodicFreeDiskChain Ch05OriginalTwistPeriodicDiskChain Ch05OriginalTwistActualPerturbedOrbit
  Ch05LiteralStripPlaneExtension

private theorem edges_of_same_action_on_edges (f g : ClosedStrip ≃ₜ ClosedStrip)
    (hf : EdgesPreserved f) (hg : ∀ p, p.2 = bottomRadius ∨ p.2 = topRadius → g p = f p) :
    EdgesPreserved g := by
  have hA (r : Radius) (hr : r = bottomRadius ∨ r = topRadius)
      (hfr : ∀ p, (f p).2 = r ↔ p.2 = r) (p : ClosedStrip) :
      (g p).2 = r ↔ p.2 = r := by
    constructor
    · intro hgp
      let q := f.symm (g p)
      have hq : q.2 = r := (hfr q).mp (by simpa only [q, f.apply_symm_apply] using hgp)
      have hqe : g q = f q := hg q (hq.symm ▸ hr)
      rw [show f q = g p from f.apply_symm_apply (g p)] at hqe
      exact (g.injective hqe) ▸ hq
    · intro hp
      rw [hg p (hp.symm ▸ hr)]
      exact (hfr p).mpr hp
  exact ⟨hA bottomRadius (Or.inl rfl) hf.1, hA topRadius (Or.inr rfl) hf.2⟩

private theorem boundary_radius_not_inter (p : ClosedStrip)
    (hp : p.2 = bottomRadius ∨ p.2 = topRadius) : p ∉ stripInterior := by
  rintro ⟨h₁, h₂⟩
  rcases hp with h | h
  · rw [h] at h₁
    exact (lt_irrefl (-1 : ℝ)) h₁
  · rw [h] at h₂
    exact (lt_irrefl (1 : ℝ)) h₂

private theorem clamp_interior_gives_identity (p : Plane) (hp : clampedStrip p ∈ stripInterior) :
    intoPlane (clampedStrip p) = p := by
  unfold clampedStrip intoPlane
  change (p.1, (projIcc (-1) 1 (by norm_num : (-1 : ℝ) ≤ 1) p.2 : ℝ)) = p
  have hlt : (-1 : ℝ) < p.2 := by
    by_contra hh
    have hr : (clampedStrip p).2 = bottomRadius :=
      projIcc_of_le_left (by norm_num : (-1 : ℝ) ≤ 1) (le_of_not_gt hh)
    exact boundary_radius_not_inter _ (Or.inl hr) hp
  have hgt : p.2 < 1 := by
    by_contra hh
    have hr : (clampedStrip p).2 = topRadius :=
      projIcc_of_right_le (by norm_num : (-1 : ℝ) ≤ 1) (le_of_not_gt hh)
    exact boundary_radius_not_inter _ (Or.inr hr) hp
  rw [projIcc_of_mem _ (show p.2 ∈ Icc (-1 : ℝ) 1 from ⟨hlt.le, hgt.le⟩)]

/-- In the literal extension of a twist lift there are no extraneous
fixed points in the complement of the actual open strip. -/
theorem actual_plane_fixed_witness_in_strip
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (he : PreservesBoundaryLevels e)
    (hn : ∀ p, p.2 = bottomRadius ∨ p.2 = topRadius → F.toFun p ≠ p)
    {x : Plane} (hx : planeExtend F.toFun x = x) :
    ∃ p ∈ stripInterior, intoPlane p = x ∧ F.toFun p = p := by
  let p := clampedStrip x
  have hf : F.toFun p = p := (planeExtend_fix_iff (actual_lift_edgesPreserved F he) x).mp hx
  have hp : p ∈ stripInterior := by
    refine ⟨lt_of_le_of_ne p.2.2.1 (fun h => hn _ (Or.inl (Subtype.ext h.symm)) hf),
      lt_of_le_of_ne p.2.2.2 (fun h => hn _ (Or.inr (Subtype.ext h)) hf)⟩
  exact ⟨p, hp, clamp_interior_gives_identity x hp, hf⟩

/-- A genuine perturbed orbit on the whole plane with the unmodified
plane lift's exact fixed set at all times. The compact modification
remains supported over the literal open strip in plane coordinates. -/
theorem actual_chain_realizes_plane_perturbed_periodic_orbit
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (he : PreservesBoundaryLevels e) (C : PeriodicNativeFreeDiskChain F) :
    ∃ (K : Set Plane) (G : ℝ → Plane ≃ₜ Plane) (x : Plane) (n : ℕ),
      IsCompact K ∧ K ⊆ intoPlane '' stripInterior ∧
      (Continuous (fun v : ℝ × Plane => G v.1 v.2)) ∧
      (Continuous (fun v : ℝ × Plane => (G v.1).symm v.2)) ∧
      (∀ y, G 0 y = planeExtend F.toFun y) ∧
      (∀ t y, planeExtend F.toFun y ∉ K → G t y = planeExtend F.toFun y) ∧
      (∀ t y, G t y = y ↔ planeExtend F.toFun y = y) ∧
      1 < n ∧ (G 1 : Plane → Plane)^[n] x = x ∧ G 1 x ≠ x := by
  obtain ⟨K, H, p, n, hK, hKi, hH, hHi, h0, hOff, hfix, hn, hper, hne⟩ :=
    actual_chain_realizes_interior_perturbed_periodic_orbit e F C
  let f := actualLiftHomeomorph e F
  have hf : EdgesPreserved f := actual_lift_edgesPreserved F he
  have hHE (t : ℝ) : EdgesPreserved (H t) :=
    edges_of_same_action_on_edges f (H t) hf fun q hq =>
      hOff t q (fun hk => boundary_radius_not_inter _ ((hq.imp
        (fun h => (hf.1 q).mpr h) (fun h => (hf.2 q).mpr h))) (hKi hk))
  let G : ℝ → Plane ≃ₜ Plane := fun t => planeExtendHomeomorph (H t) (hHE t)
  have hpembed : Injective intoPlane := fun a b h => by
    simpa only [clamp_intoPlane] using congrArg clampedStrip h
  have hs (t : ℝ) : Semiconj intoPlane (H t) (G t) :=
    fun q => (planeExtend_intoPlane (H t) q).symm
  refine ⟨intoPlane '' K, G, intoPlane p, n, hK.image continuous_intoPlane,
    image_mono hKi, continuous_planeExtend_family (fun t => H t) hH,
    continuous_planeExtend_family (fun t => (H t).symm) hHi, ?_, ?_, ?_, hn, ?_, ?_⟩
  · intro y
    change planeExtend (H 0) y = planeExtend F.toFun y
    rw [show (H 0 : ClosedStrip → ClosedStrip) = F.toFun from funext h0]
  · intro t y hy
    have hyK : F.toFun (clampedStrip y) ∉ K := by
      intro hk
      have hi := (actual_lift_preserves_interior_iff F he (clampedStrip y)).mpr (hKi hk)
      have hz := clamp_interior_gives_identity y hi
      have hEq : planeExtend F.toFun y = intoPlane (F.toFun (clampedStrip y)) :=
        (congrArg (planeExtend F.toFun) hz.symm).trans (planeExtend_intoPlane F.toFun (clampedStrip y))
      exact hy ⟨F.toFun (clampedStrip y), hk, hEq.symm⟩
    change planeExtend (H t) y = planeExtend F.toFun y
    unfold planeExtend
    rw [hOff t _ hyK]
  · intro t y
    change planeExtend (H t) y = y ↔ planeExtend F.toFun y = y
    exact (planeExtend_fix_iff (hHE t) y).trans
      ((hfix t _).trans ((planeExtend_fix_iff (actual_lift_edgesPreserved F he) y).symm))
  · exact ((hs 1).iterate_right n p).symm.trans (congrArg intoPlane hper)
  · exact fun h => hne (hpembed ((hs 1 p).trans h))

#print axioms actual_plane_fixed_witness_in_strip
#print axioms actual_chain_realizes_plane_perturbed_periodic_orbit
end CannasHarness.Ch05OriginalPerturbedPlaneDynamics
