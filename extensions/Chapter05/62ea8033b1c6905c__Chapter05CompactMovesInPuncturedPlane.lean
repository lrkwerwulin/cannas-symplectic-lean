import CannasHarness.Chapter05CountableActualPlaneFixedSet
import CannasHarness.Chapter05NativeDiskPerturbation
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Compactly supported homeomorphism transitivity in an open connected
part of the actual plane. The local assertion moves points in a native
ball; the global assertion follows because each transport class and its
complement are open, not from a supplied straightening theorem. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05CompactMovesInPuncturedPlane
open Set Function Metric
open Ch05LiteralStripPlaneExtension Ch05CountableActualPlaneFixedSet Ch05NativeDiskPerturbation

def CompactMove (U : Set Plane) (x y : Plane) : Prop :=
  ∃ (K : Set Plane) (H : Plane ≃ₜ Plane), IsCompact K ∧ K ⊆ U ∧ H x = y ∧ ∀ z, z ∉ K → H z = z

private theorem CompactMove.refl (U : Set Plane) (x : Plane) : CompactMove U x x :=
  ⟨∅, Homeomorph.refl _, isCompact_empty, empty_subset _, rfl, fun _ _ => rfl⟩

private theorem CompactMove.symm {U : Set Plane} {x y : Plane} (h : CompactMove U x y) :
    CompactMove U y x := by
  obtain ⟨K, H, hK, hs, hxy, hfix⟩ := h
  refine ⟨K, H.symm, hK, hs, ?_, ?_⟩
  · rw [← hxy, H.symm_apply_apply]
  · intro z hz
    apply H.injective
    rw [H.apply_symm_apply, hfix z hz]

private theorem CompactMove.trans {U : Set Plane} {x y z : Plane}
    (hxy : CompactMove U x y) (hyz : CompactMove U y z) : CompactMove U x z := by
  obtain ⟨K, A, hK, hKU, hA, hAf⟩ := hxy
  obtain ⟨L, B, hL, hLU, hB, hBf⟩ := hyz
  refine ⟨K ∪ L, A.trans B, hK.union hL, union_subset hKU hLU, ?_, ?_⟩
  · change B (A x) = z
    rw [hA, hB]
  · intro q hq
    change B (A q) = q
    rw [hAf q (fun h => hq (Or.inl h)), hBf q (fun h => hq (Or.inr h))]

private def native_ball_plane (x : Plane) {r : ℝ} (hr : 0 < r) : ball x r ≃ₜ Plane :=
  ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target x hr).symm).trans
    (OpenPartialHomeomorph.univBall x r).toHomeomorphSourceTarget.symm).trans
      ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source x r)).trans (Homeomorph.Set.univ Plane))

private theorem compactMove_local {U : Set Plane} (ho : IsOpen U) {x : Plane} (hx : x ∈ U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V, CompactMove U x y := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x hx
  have hxB : x ∈ ball x r := mem_ball_self hr
  refine ⟨ball x r, isOpen_ball, hxB, hsub, ?_⟩
  intro y hy
  obtain ⟨K, H, hK, hs, _, _, _, h1, hfix⟩ := open_disk_compact_point_isotopy
    isOpen_ball (native_ball_plane x hr) ⟨x, hxB⟩ ⟨y, hy⟩
  exact ⟨K, H 1, hK, hs.trans hsub, h1, hfix 1⟩

/-- A compactly supported ambient point move inside any open
preconnected subset of the native real plane. -/
theorem compact_move_open_preconnected (U : Set Plane) (ho : IsOpen U) (hc : IsPreconnected U)
    {x y : Plane} (hx : x ∈ U) (hy : y ∈ U) : CompactMove U x y := by
  let C := {p ∈ U | CompactMove U x p}
  let D := {p ∈ U | ¬ CompactMove U x p}
  have hC : IsOpen C := by
    rw [isOpen_iff_forall_mem_open]
    rintro p ⟨hp, hpC⟩
    obtain ⟨V, hV, hpV, hVU, hmove⟩ := compactMove_local ho hp
    exact ⟨V, (fun z hz => ⟨hVU hz, hpC.trans (hmove z hz)⟩), hV, hpV⟩
  have hD : IsOpen D := by
    rw [isOpen_iff_forall_mem_open]
    rintro p ⟨hp, hpD⟩
    obtain ⟨V, hV, hpV, hVU, hmove⟩ := compactMove_local ho hp
    exact ⟨V, (fun z hz => ⟨hVU hz, fun hzC => hpD (hzC.trans (hmove z hz).symm)⟩), hV, hpV⟩
  have hcover : U ⊆ C ∪ D := by
    intro p hp
    by_cases hpC : CompactMove U x p
    · exact Or.inl ⟨hp, hpC⟩
    · exact Or.inr ⟨hp, hpC⟩
  by_contra hn
  obtain ⟨_, _, ⟨_, h⟩, ⟨_, hh⟩⟩ := hc C D hC hD hcover
    ⟨x, hx, hx, CompactMove.refl U x⟩ ⟨y, hy, hy, hn⟩
  exact hh h

theorem compact_move_off_closed_countable {S : Set Plane} (hs : IsClosed S) (hsc : S.Countable)
    {x y : Plane} (hx : x ∉ S) (hy : y ∉ S) : CompactMove Sᶜ x y :=
  compact_move_open_preconnected Sᶜ hs.isOpen_compl
    (plane_countable_compl_pathConnected hsc).isConnected.isPreconnected hx hy

theorem conjugate_preserving_fix_iff (f A : Plane ≃ₜ Plane)
    (hA : ∀ x, f x = x → A x = x) (x : Plane) :
    A (f (A.symm x)) = x ↔ f x = x := by
  constructor
  · intro h
    have hF : f (A.symm x) = A.symm x := by
      apply A.injective
      rw [h, A.apply_symm_apply]
    have hx : A.symm x = x := (hA (A.symm x) hF).symm.trans (A.apply_symm_apply x)
    rwa [hx] at hF
  · intro h
    have hx : A.symm x = x := A.symm_apply_eq.mpr (hA x h).symm
    rw [hx, h, hA x h]

private theorem near_other_point (m : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ ball m r, y ≠ m := by
  let y : Plane := (m.1 + r / 2, m.2)
  refine ⟨y, ?_, ?_⟩
  · rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
    have he : y.1 - m.1 = r / 2 := by dsimp [y]; ring
    rw [he, abs_of_pos (by linarith : 0 < r / 2), max_eq_left (by linarith)]
    linarith
  · intro he
    have h := congrArg (fun q : Plane => q.1) he
    change m.1 + r / 2 = m.1 at h
    linarith

/-- The given nonfixed point is not moved; conjugate the dynamics so
its image lies in a small native disk containing no fixed point.
The conjugacy fixes every original fixed point individually. -/
theorem conjugate_image_into_no_fix_disk (f : Plane ≃ₜ Plane) (m : Plane)
    (hcount : (planeFixedSet f).Countable) (hm : f m ≠ m) :
    ∃ (A : Plane ≃ₜ Plane) (r : ℝ), 0 < r ∧ A m = m ∧
      (∀ x, f x = x → A x = x) ∧
      A (f (A.symm m)) ∈ ball m r ∧ Disjoint (closedBall m r) (planeFixedSet f) := by
  let S := planeFixedSet f ∪ {m}
  have hS : IsClosed S := (planeFixedSet_closed f.continuous).union isClosed_singleton
  have hSc : S.Countable := hcount.union (countable_singleton m)
  obtain ⟨R, hR, hRF⟩ := Metric.isOpen_iff.mp
    (planeFixedSet_closed f.continuous).isOpen_compl m hm
  let r : ℝ := R / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hcR : closedBall m r ⊆ (planeFixedSet f)ᶜ := by
    intro x hx
    have hd : dist x m ≤ r := mem_closedBall.mp hx
    apply hRF
    apply mem_ball.mpr
    dsimp [r] at hd
    linarith
  obtain ⟨y, hy, hyne⟩ := near_other_point m hr
  have hfmS : f m ∉ S := by
    rintro (h | h)
    · exact hm (f.injective h)
    · exact hm h
  have hyS : y ∉ S := by
    rintro (h | h)
    · exact hcR (ball_subset_closedBall hy) h
    · exact hyne h
  obtain ⟨K, A, _, hKS, hA, hAf⟩ := compact_move_off_closed_countable hS hSc hfmS hyS
  have hAm : A m = m := hAf m (fun h => hKS h (Or.inr rfl))
  have hAm' : A.symm m = m := A.symm_apply_eq.mpr hAm.symm
  refine ⟨A, r, hr, hAm, (fun x hx => hAf x (fun h => hKS h (Or.inl hx))), ?_, ?_⟩
  · rwa [hAm', hA]
  · exact Set.disjoint_left.mpr fun _ hx hy => hcR hx hy

#print axioms compact_move_open_preconnected
#print axioms compact_move_off_closed_countable
#print axioms conjugate_preserving_fix_iff
#print axioms conjugate_image_into_no_fix_disk
end CannasHarness.Ch05CompactMovesInPuncturedPlane
