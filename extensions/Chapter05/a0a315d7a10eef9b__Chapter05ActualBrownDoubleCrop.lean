import CannasHarness.Chapter05ActualBrownFinalCrop

/-! Both actual Brown cuts, with literal retained orbit arcs, exact
closure of the new cutoff endpoint, and equality of the displacement
variation for every loop in the fixed-point-free locus. This is
the arc normalization of Brown's lemma, not the remaining nonzero
index comparison with a disk-preserving homeomorphism. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness
open Set Function Topology unitInterval
open Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05FirstContactTranslationArc Ch05IteratedTranslationArcIncidence Ch05NativeFirstContactJordanLoop
  Ch05BrownPrefixFreeNeighborhood Ch05BrownPrefixModificationConsequences
  Ch05NativeRadialArcStraightening Ch05AxisChartSupportedArcSurgery
  Ch05ActualBrownFirstCrop Ch05ActualBrownFinalCrop Ch05NativeDiskPerturbation
  Ch05NativeWindingAndVariation Ch05OriginalLiftAllLoopWindingZero Ch05PerturbationGlobalWindingTransfer

namespace Ch05ActualBrownFinalCrop.FinalBrownCrop
variable {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
variable {F : FirstArcContact g α} {B : FirstBrownCrop F} (D : FinalBrownCrop B)

def doubleModified : Plane ≃ₜ Plane := B.modified.trans (D.iso.family 1)

theorem second_modification_preserves_fixed_points (t : I) (x : Plane) :
    D.iso.family t (B.modified x) = x ↔ B.modified x = x :=
  postcompose_supported_free_fix_iff B.modified (D.iso.family t) D.free_support.symm
    (D.iso.fixed_off_open t) x

theorem both_modifications_preserve_original_fixed_points (x : Plane) :
    D.doubleModified x = x ↔ g x = x :=
  (D.second_modification_preserves_fixed_points 1 x).trans
    (B.first_modification_preserves_fixed_points 1 x)

private theorem slide_is_identity_on_intermediate {i : ℕ} (hi : 1 ≤ i)
    (hiN : i < F.iterate) {z : Plane} (hz : z ∈ range (orbitArc g α i)) :
    D.iso.family 1 z = z := by
  apply D.iso.fixed_off_open
  intro h
  exact Set.disjoint_left.mp D.avoids_intermediate h
    (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨hi,hiN⟩,hz⟩⟩)

theorem double_modified_iterate_before_last {z : Plane} (hz : z ∈ B.cropped)
    {i : ℕ} (hi : i < F.iterate) :
    (D.doubleModified : Plane → Plane)^[i] z = (B.modified : Plane → Plane)^[i] z := by
  induction i with
  | zero => rfl
  | succ j ih =>
    have hp := ih (Nat.lt_of_succ_lt hi)
    have hmem : (B.modified : Plane → Plane)^[j+1] z ∈ range (orbitArc g α (j+1)) := by
      rw [← B.first_modified_iterate_image (by omega : 1 ≤ j + 1) hi.le]
      exact mem_image_of_mem _ hz
    calc
      _ = D.doubleModified ((D.doubleModified : Plane → Plane)^[j] z) :=
        Function.iterate_succ_apply' _ _ _
      _ = D.iso.family 1 ((B.modified : Plane → Plane)^[j+1] z) := by
        rw [hp,Function.iterate_succ_apply']
        rfl
      _ = _ := D.slide_is_identity_on_intermediate (by omega) hi hmem

theorem double_modified_retains_intermediate_images {i : ℕ} (hi : 1 ≤ i) (hiN : i < F.iterate) :
    (D.doubleModified : Plane → Plane)^[i] '' B.cropped = range (orbitArc g α i) := by
  rw [← B.first_modified_iterate_image hi hiN.le]
  exact Set.EqOn.image_eq (fun _ hz => D.double_modified_iterate_before_last hz hiN)

theorem double_modified_last_iterate_pointwise {z : Plane} (hz : z ∈ B.cropped) :
    (D.doubleModified : Plane → Plane)^[F.iterate] z =
      D.iso.family 1 ((B.modified : Plane → Plane)^[F.iterate] z) := by
  let j := F.iterate - 1
  have hN := F.iterate_ge_two
  have hj : j < F.iterate := by dsimp [j]; omega
  have hJ : j + 1 = F.iterate := by dsimp [j]; omega
  rw [← hJ,Function.iterate_succ_apply',Function.iterate_succ_apply',
    D.double_modified_iterate_before_last hz hj]
  rfl

theorem double_modified_last_iterate_recropped :
    (D.doubleModified : Plane → Plane)^[F.iterate] '' B.cropped = finalOrbitPrefix F := by
  have he : Set.EqOn ((D.doubleModified : Plane → Plane)^[F.iterate])
      (D.iso.family 1 ∘ (B.modified : Plane → Plane)^[F.iterate]) B.cropped :=
    fun _ hz => D.double_modified_last_iterate_pointwise hz
  rw [he.image_eq,Set.image_comp,
    B.first_modified_iterate_image (by have hN := F.iterate_ge_two; omega) le_rfl,
    D.recrops]

theorem double_modified_first_cut_endpoint :
    D.doubleModified B.croppedPoint = g p := by
  have hN := F.iterate_ge_two
  have h := D.double_modified_iterate_before_last B.croppedPoint_mem (by omega : 1 < F.iterate)
  rw [Function.iterate_one,Function.iterate_one,B.modified_croppedPoint] at h
  exact h

theorem double_modified_closed_cut_endpoint :
    (D.doubleModified : Plane → Plane)^[F.iterate+1] B.croppedPoint = B.croppedPoint := by
  have hN := F.iterate_ge_two
  rw [Function.iterate_succ_apply,D.double_modified_first_cut_endpoint,
    D.double_modified_last_iterate_pointwise B.successor_mem_cropped,
    B.first_modified_iterate_successor (by omega) le_rfl]
  have hp : (g : Plane → Plane)^[F.iterate] (g p) = orbitArc g α F.iterate 1 := by
    rw [orbitArc_apply,α.target]
  rw [hp,D.moves_final_endpoint]

/-- The modified dynamics retain the exact winding information of
the original plane map on every originally fixed-point-free loop.
No integer classification of the final Jordan loop is used here. -/
theorem both_modifications_preserve_every_loop_variation
    (L : C(I,Plane)) (hL : L 0 = L 1) (hN : ∀ s, g (L s) ≠ L s)
    (hp : ∀ s, D.doubleModified (L s) ≠ L s) :
    angularVariation (planeLoopAngle g g.continuous L hN) =
      angularVariation (planeLoopAngle D.doubleModified D.doubleModified.continuous L hp) := by
  have hB (s : I) : B.modified (L s) ≠ L s := fun h =>
    hN s ((B.first_modification_preserves_fixed_points 1 (L s)).mp h)
  have h₁ := supported_free_precomposition_preserves_plane_loop_variation g B.iso.family
    B.iso.forward_continuous B.iso.at_zero B.support_open B.free_support B.iso.fixed_off_open
    L hL hN hB
  let G : I × Plane → Plane := fun v => D.iso.family v.1 (B.modified v.2)
  have hG : Continuous G := D.iso.forward_continuous.comp
    (continuous_fst.prodMk (B.modified.continuous.comp continuous_snd))
  have hG₀ (x : Plane) : G (0,x) = B.modified x := D.iso.at_zero _
  have hG₁ (x : Plane) : G (1,x) = D.doubleModified x := rfl
  have hfree (t s : I) : G (t,L s) ≠ L s := fun h =>
    hB s ((D.second_modification_preserves_fixed_points t (L s)).mp h)
  have h₂ := planeLoopVariation_equal_of_avoiding_family B.modified D.doubleModified
    B.modified.continuous D.doubleModified.continuous G hG hG₀ hG₁ L hL hfree hB hp
  exact h₁.trans h₂

end Ch05ActualBrownFinalCrop.FinalBrownCrop

namespace Ch05ActualBrownDoubleCrop

/-- Genuine ambient homeomorphic realizations of both local cuts for
a real early contact with the actual ordered radial chart. -/
theorem actual_brown_both_crops_exist {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    (F : FirstArcContact g α) (A : OrderedAxisChart α) :
    ∃ B : FirstBrownCrop F, Nonempty (FinalBrownCrop B) := by
  obtain ⟨B⟩ := actual_first_brown_crop_exists hα h2 F A
  exact ⟨B,actual_final_brown_crop_exists hα h2 B A⟩

#print axioms actual_brown_both_crops_exist
#print axioms Ch05ActualBrownFinalCrop.FinalBrownCrop.both_modifications_preserve_original_fixed_points
#print axioms Ch05ActualBrownFinalCrop.FinalBrownCrop.double_modified_retains_intermediate_images
#print axioms Ch05ActualBrownFinalCrop.FinalBrownCrop.double_modified_last_iterate_recropped
#print axioms Ch05ActualBrownFinalCrop.FinalBrownCrop.double_modified_closed_cut_endpoint
#print axioms Ch05ActualBrownFinalCrop.FinalBrownCrop.both_modifications_preserve_every_loop_variation
end Ch05ActualBrownDoubleCrop
end CannasHarness
