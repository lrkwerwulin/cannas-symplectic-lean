import CannasHarness.Chapter05AxisChartSupportedArcSurgery

/-! First actual Brown crop for the given earliest contact and ordered
ambient chart. The free-supported uncropping is built, not supplied;
the original intermediate orbit arcs are retained point for point. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05ActualBrownFirstCrop
open Set Function Topology unitInterval
open Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05FirstContactTranslationArc Ch05IteratedTranslationArcIncidence Ch05NativeFirstContactJordanLoop
  Ch05BrownPrefixFreeNeighborhood Ch05BrownPrefixModificationConsequences
  Ch05NativeRadialArcStraightening Ch05AxisChartSupportedArcSurgery

structure FirstBrownCrop {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    (F : FirstArcContact g α) where
  cut : I
  cut_hits : α cut = firstContactPoint F
  cut_before_one : cut < 1
  support_open : Set Plane
  open_support : IsOpen support_open
  free_support : Disjoint support_open (g '' support_open)
  avoids_intermediate : Disjoint support_open (previousOrbitArcs α F.iterate)
  iso : ArcCutAmbientIsotopy support_open
  moves_cut : iso.family 1 (α cut) = p
  uncrops : iso.family 1 '' (α '' Icc cut 1) = range α

theorem actual_first_brown_crop_exists {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    (F : FirstArcContact g α) (A : OrderedAxisChart α) : Nonempty (FirstBrownCrop F) := by
  obtain ⟨s,U,hs,hs1,hU,hsub,hfree,havoid⟩ :=
    actual_firstContact_prefix_has_free_open_neighborhood hα h2 F
  obtain ⟨B,hmove,hImg⟩ := actual_ordered_arc_uncrop_in_prefix_open A hs1 hU hsub
  exact ⟨⟨s,hs,hs1,U,hU,hfree,havoid,B,hmove,hImg⟩⟩

namespace FirstBrownCrop
variable {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
variable {F : FirstArcContact g α} (B : FirstBrownCrop F)

def cropped : Set Plane := α '' Icc B.cut 1
def croppedPoint : Plane := α B.cut
def modified : Plane ≃ₜ Plane := (B.iso.family 1).trans g

theorem cropped_subset : B.cropped ⊆ range α := image_subset_range α _
theorem croppedPoint_mem : B.croppedPoint ∈ B.cropped :=
  mem_image_of_mem α ⟨le_rfl,unitInterval.le_one _⟩

theorem successor_mem_cropped : g p ∈ B.cropped := by
  exact ⟨1,⟨unitInterval.le_one _,le_rfl⟩,α.target⟩

theorem modified_croppedPoint : B.modified B.croppedPoint = g p := congrArg g B.moves_cut

theorem first_modification_preserves_fixed_points (t : I) (x : Plane) :
    g (B.iso.family t x) = x ↔ g x = x :=
  supported_free_precomposition_preserves_fixed_points g (B.iso.family t)
    B.support_open B.free_support (B.iso.fixed_off_open t) x

theorem first_original_intermediate_point_is_fixed_by_slide {i : ℕ} (hi : 1 ≤ i)
    (hiN : i < F.iterate) {z : Plane} (hz : z ∈ range (orbitArc g α i)) :
    B.iso.family 1 z = z := by
  apply B.iso.fixed_off_open
  intro h
  exact Set.disjoint_left.mp B.avoids_intermediate h
    (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨hi,hiN⟩,hz⟩⟩)

theorem first_modified_iterate_on_cropped {z : Plane} (hz : z ∈ B.cropped)
    {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ F.iterate) :
    (B.modified : Plane → Plane)^[i] z = (g : Plane → Plane)^[i] (B.iso.family 1 z) := by
  have hA : B.iso.family 1 z ∈ range α :=
    B.uncrops ▸ mem_image_of_mem (B.iso.family 1) hz
  induction i with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => rfl
    | succ k =>
      have hk := ih (by omega) (by omega)
      have hmem : (g : Plane → Plane)^[k + 1] (B.iso.family 1 z) ∈
          range (orbitArc g α (k + 1)) := by
        rw [orbitArc_range]
        exact mem_image_of_mem _ hA
      have he := B.first_original_intermediate_point_is_fixed_by_slide
        (by omega : 1 ≤ k+1) (by omega) hmem
      calc
        _ = B.modified ((B.modified : Plane → Plane)^[k + 1] z) :=
          Function.iterate_succ_apply' _ _ _
        _ = g ((g : Plane → Plane)^[k + 1] (B.iso.family 1 z)) := by
          rw [hk]
          change g (B.iso.family 1 ((g : Plane → Plane)^[k + 1] (B.iso.family 1 z))) = _
          rw [he]
        _ = _ := (Function.iterate_succ_apply' _ _ _).symm

theorem first_modified_iterate_image {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ F.iterate) :
    (B.modified : Plane → Plane)^[i] '' B.cropped = range (orbitArc g α i) := by
  rw [orbitArc_range]
  apply subset_antisymm
  · rintro w ⟨z,hz,rfl⟩
    rw [B.first_modified_iterate_on_cropped hz hi hiN]
    exact mem_image_of_mem _ (B.uncrops ▸ mem_image_of_mem (B.iso.family 1) hz)
  · rintro w ⟨z,hz,rfl⟩
    have hpre : z ∈ B.iso.family 1 '' B.cropped := B.uncrops.symm ▸ hz
    obtain ⟨y,hy,rfl⟩ := hpre
    exact ⟨y,hy,B.first_modified_iterate_on_cropped hy hi hiN⟩

theorem first_modified_iterate_croppedPoint {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ F.iterate) :
    (B.modified : Plane → Plane)^[i] B.croppedPoint = (g : Plane → Plane)^[i] p := by
  rw [B.first_modified_iterate_on_cropped B.croppedPoint_mem hi hiN]
  exact congrArg ((g : Plane → Plane)^[i]) B.moves_cut

theorem first_modified_iterate_successor {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ F.iterate) :
    (B.modified : Plane → Plane)^[i] (g p) = (g : Plane → Plane)^[i] (g p) := by
  rw [B.first_modified_iterate_on_cropped B.successor_mem_cropped hi hiN]
  have ho : g p ∈ range (orbitArc g α 1) := by
    rw [orbitArc_range,Function.iterate_one]
    exact ⟨p,⟨0,α.source⟩,rfl⟩
  rw [B.first_original_intermediate_point_is_fixed_by_slide le_rfl
    (by have hN := F.iterate_ge_two; omega) ho]

theorem first_modified_cropped_inter_first_image {m : Plane}
    (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p) :
    B.cropped ∩ (B.modified '' B.cropped) = {g p} := by
  have hN := F.iterate_ge_two
  have hI := B.first_modified_iterate_image (i := 1) le_rfl (by omega)
  rw [Function.iterate_one,orbitArc_range,Function.iterate_one] at hI
  rw [hI]
  apply subset_antisymm
  · rw [← adjacent_arc_inter_eq_successor hα h2]
    exact inter_subset_inter B.cropped_subset (Subset.refl _)
  · intro x hx
    have he := mem_singleton_iff.mp hx
    subst x
    exact ⟨B.successor_mem_cropped,⟨p,⟨0,α.source⟩,rfl⟩⟩

end FirstBrownCrop

#print axioms actual_first_brown_crop_exists
#print axioms FirstBrownCrop.first_modification_preserves_fixed_points
#print axioms FirstBrownCrop.first_modified_iterate_on_cropped
#print axioms FirstBrownCrop.first_modified_iterate_image
#print axioms FirstBrownCrop.first_modified_cropped_inter_first_image
end CannasHarness.Ch05ActualBrownFirstCrop
