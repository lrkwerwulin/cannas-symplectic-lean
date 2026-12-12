import CannasHarness.Chapter05NativeRectangleShrink

/-! The original full fundamental boundary and arbitrarily small rectangular
loops around the unique genuine lift zero have the same nonzero-vector
loop homotopy class. Throughout the comparison the endpoints are equal:
this is a homotopy through loops, not the vacuous homotopy of maps from an
interval without endpoint conditions. No winding integer is assumed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology unitInterval
namespace CannasHarness.Ch05SoleZeroLocalLoopComparison
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics
  Ch05PuncturedPlanePathCancellation Ch05ActualBoundaryDisplacementLoop
  Ch05DeckClassBoundaryNullhomotopy Ch05AnnulusUniqueLiftZero
  Ch05FundamentalRectangleBoundaryTrace Ch05NativeRectangleShrink

/-- The base vector may move, but at every time the map is a closed loop. -/
structure LoopHomotopy {X : Type*} [TopologicalSpace X] (f g : C(I, X)) where
  homotopy : f.Homotopy g
  ends_equal : ∀ t : I, homotopy (t, 0) = homotopy (t, 1)

namespace LoopHomotopy
variable {X : Type*} [TopologicalSpace X] {f g h : C(I, X)}

def symm (H : LoopHomotopy f g) : LoopHomotopy g f where
  homotopy := H.homotopy.symm
  ends_equal t := H.ends_equal (unitInterval.symm t)

def trans (H : LoopHomotopy f g) (K : LoopHomotopy g h) : LoopHomotopy f h where
  homotopy := H.homotopy.trans K.homotopy
  ends_equal t := by
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact H.ends_equal _
    · exact K.ends_equal _

def ofBased {x : X} {p q : Path x x} (H : p.Homotopy q) :
    LoopHomotopy p.toContinuousMap q.toContinuousMap where
  homotopy := H.toHomotopy
  ends_equal t := (H.source t).trans (H.target t).symm

end LoopHomotopy

private abbrev chosenLift {e : ClosedAnnulus → ClosedAnnulus} {F : ActualLift e}
    {z : ClosedAnnulus} (d : SoleFixedDeckRectangle F z) : ActualLift e :=
  integerShiftedLift F d.shift

theorem scaledTrace_stays_nonzero {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {z : ClosedAnnulus} (d : SoleFixedDeckRectangle F z)
    (s : I) (hs : 0 < (s : ℝ)) (t : I) :
    displacement (chosenLift d) (shrinkFrom d.center (s, fundamentalTrace d.seam t)) ≠ 0 := by
  have hc : d.center ∈ fundamentalRectangle d.seam := ⟨d.centerAngle.1.le, d.centerAngle.2.le⟩
  have htr : fundamentalTrace d.seam t ∈ fundamentalRectangle d.seam :=
    (fundamentalTrace_on_boundary d.seam t).1
  intro hzero
  have heq := d.sole_zero _ (shrinkFrom_in_fundamental hc htr s) hzero
  exact fundamentalTrace_avoids_interior_center d.centerAngle d.centerInterior t
    (shrinkFrom_eq_center_imp hs heq)

/-- Actual displacement on the scaled counterclockwise rectangular trace,
with a proved nonzero value at every point. -/
def scaledDisplacementLoop {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {z : ClosedAnnulus} (d : SoleFixedDeckRectangle F z)
    (s : I) (hs : 0 < (s : ℝ)) : C(I, PuncturedPlane) where
  toFun t := displacementPoint (chosenLift d) (shrinkFrom d.center (s, fundamentalTrace d.seam t))
    (scaledTrace_stays_nonzero d s hs t)
  continuous_toFun := ((continuous_displacement (chosenLift d)).comp
    ((continuous_shrinkFrom_fixed_scale d.center s).comp (fundamentalTrace d.seam).continuous)).subtype_mk _

theorem scaledDisplacementLoop_exact_small_rectangle {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {z : ClosedAnnulus} (d : SoleFixedDeckRectangle F z)
    (s : I) (hs : 0 < (s : ℝ)) (t : I) :
    (scaledDisplacementLoop d s hs t : ℝ × ℝ) =
      displacement (chosenLift d)
        (rectangleTrace (mixReal d.center.1 d.seam s) (mixReal d.center.1 (d.seam + 1) s)
          (mixRadius d.center.2 bottomRadius s) (mixRadius d.center.2 topRadius s) t) :=
  congrArg (displacement (chosenLift d)) (fundamentalTrace_shrink_exact d.center s d.seam t)

theorem unscaledDisplacementLoop_eq_original {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {z : ClosedAnnulus} (d : SoleFixedDeckRectangle F z) :
    scaledDisplacementLoop d 1 (by norm_num) =
      (fundamentalBoundaryDisplacementLoop (chosenLift d) d.seam
        d.bottom_nonzero d.top_nonzero d.seam_nonzero).toContinuousMap := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change displacement (chosenLift d) (shrinkFrom d.center (1, fundamentalTrace d.seam t)) = _
  rw [shrinkFrom_one]
  exact (fundamentalTrace_displacement_exact (chosenLift d) d.seam
    d.bottom_nonzero d.top_nonzero d.seam_nonzero t).symm

private def scaleTime (s t : I) : I :=
  ⟨mixReal 1 (s : ℝ) t, mixReal_bounds unitInterval.one_mem s.2 t⟩

private theorem scaleTime_positive {s : I} (hs : 0 < (s : ℝ)) (t : I) :
    0 < (scaleTime s t : ℝ) := by
  have h := mixReal_bounds (a := (s : ℝ)) (b := 1) (x := 1) (y := (s : ℝ))
    ⟨s.2.2, le_rfl⟩ ⟨le_rfl, s.2.2⟩ t
  exact hs.trans_le h.1

@[simp] private theorem scaleTime_zero (s : I) : scaleTime s 0 = 1 :=
  Subtype.ext (mixReal_zero _ _)

@[simp] private theorem scaleTime_one (s : I) : scaleTime s 1 = s :=
  Subtype.ext (mixReal_one _ _)

private theorem continuous_scaleTime (s : I) : Continuous (scaleTime s) :=
  (mixReal_continuous continuous_const continuous_const continuous_id).subtype_mk _

/-- The actual continued homotopy uses only positive scale factors and never
passes through a zero of the original lifted displacement. -/
def scaledDisplacementComparison {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {z : ClosedAnnulus} (d : SoleFixedDeckRectangle F z)
    (s : I) (hs : 0 < (s : ℝ)) :
    LoopHomotopy (scaledDisplacementLoop d 1 (by norm_num)) (scaledDisplacementLoop d s hs) where
  homotopy := {
    toFun p := scaledDisplacementLoop d (scaleTime s p.1) (scaleTime_positive hs p.1) p.2
    continuous_toFun := ((continuous_displacement (chosenLift d)).comp
      ((continuous_shrinkFrom d.center).comp (((continuous_scaleTime s).comp continuous_fst).prodMk
        ((fundamentalTrace d.seam).continuous.comp continuous_snd)))).subtype_mk _
    map_zero_left t := by
      apply Subtype.ext
      change displacement (chosenLift d)
        (shrinkFrom d.center (scaleTime s 0, fundamentalTrace d.seam t)) = _
      rw [scaleTime_zero]
      rfl
    map_one_left t := by
      apply Subtype.ext
      change displacement (chosenLift d)
        (shrinkFrom d.center (scaleTime s 1, fundamentalTrace d.seam t)) = _
      rw [scaleTime_one]
      rfl
  }
  ends_equal t := by
    apply Subtype.ext
    change displacement (chosenLift d) (shrinkFrom d.center (scaleTime s t, fundamentalTrace d.seam 0)) =
      displacement (chosenLift d) (shrinkFrom d.center (scaleTime s t, fundamentalTrace d.seam 1))
    rw [Path.source, Path.target]

def boundaryBaseVector {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {z : ClosedAnnulus} (d : SoleFixedDeckRectangle F z) : PuncturedPlane :=
  displacementPoint (chosenLift d) (d.seam, bottomRadius) (d.bottom_nonzero d.seam)

theorem scaled_displacement_loop_null {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {z : ClosedAnnulus} (d : SoleFixedDeckRectangle F z)
    (s : I) (hs : 0 < (s : ℝ)) :
    Nonempty (LoopHomotopy (scaledDisplacementLoop d s hs)
      (ContinuousMap.const I (boundaryBaseVector d))) := by
  obtain ⟨H⟩ := d.boundary_null
  have HB : LoopHomotopy (scaledDisplacementLoop d 1 (by norm_num))
      (ContinuousMap.const I (boundaryBaseVector d)) := by
    rw [unscaledDisplacementLoop_eq_original]
    exact LoopHomotopy.ofBased H
  exact ⟨(scaledDisplacementComparison d s hs).symm.trans HB⟩

/-- For every positive radius the *literal* smaller rectangular trace of the
correct deck class lies in the local open-strip neighborhood; its genuine
nonzero vector loop is null through closed loops. The two affine extents
strictly straddle the same unique zero in both coordinates. -/
theorem arbitrarily_small_local_null_loop {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {z : ClosedAnnulus} (d : SoleFixedDeckRectangle F z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : I) (hs : 0 < (s : ℝ)), (s : ℝ) < 1 ∧
      d.center.1 ∈ Ioo (mixReal d.center.1 d.seam s) (mixReal d.center.1 (d.seam + 1) s) ∧
      (d.center.2 : ℝ) ∈ Ioo (mixReal (d.center.2 : ℝ) (-1) s) (mixReal (d.center.2 : ℝ) 1 s) ∧
      (∀ t : I, shrinkFrom d.center (s, fundamentalTrace d.seam t) ∈
          Metric.ball d.center ε ∩ stripInterior) ∧
      Nonempty (LoopHomotopy (scaledDisplacementLoop d s hs)
        (ContinuousMap.const I (boundaryBaseVector d))) := by
  let s : I := ⟨min (ε / 4) (1 / 2), (lt_min (by positivity) (by norm_num)).le,
    (min_le_right _ _).trans (by norm_num)⟩
  have hs : 0 < (s : ℝ) := lt_min (by positivity) (by norm_num)
  have hs₁ : (s : ℝ) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hse : (s : ℝ) ≤ ε / 4 := min_le_left _ _
  refine ⟨s, hs, hs₁, shrunk_extent_contains_center d.centerAngle hs,
    shrunk_extent_contains_center d.centerInterior hs, ?_, scaled_displacement_loop_null d s hs⟩
  intro t
  have hd := shrinkFrom_fundamental_dist_bound
    (show d.center ∈ fundamentalRectangle d.seam from ⟨d.centerAngle.1.le, d.centerAngle.2.le⟩)
    (show fundamentalTrace d.seam t ∈ fundamentalRectangle d.seam from
      (fundamentalTrace_on_boundary d.seam t).1) s
  exact ⟨Metric.mem_ball.mpr (by linarith), shrinkFrom_stays_in_open_strip d.centerInterior _ hs₁⟩

/-- Original-map formulation: the sole interior fixed point provides the
actual lift class, a zero-free radial comparison, and arbitrarily small
null displacement loops at that same fixed point. -/
theorem original_unique_interior_fix_has_local_null_loops {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (he : PreservesBoundaryLevels e) {z : ClosedAnnulus}
    (hz : z ∈ annulusInterior) (hfix : e z = z) (huniq : ∀ p, e p = p → p = z) :
    ∃ d : SoleFixedDeckRectangle F z, ∀ ε : ℝ, 0 < ε →
      ∃ (s : I) (hs : 0 < (s : ℝ)), (s : ℝ) < 1 ∧
        (∀ t : I, shrinkFrom d.center (s, fundamentalTrace d.seam t) ∈
          Metric.ball d.center ε ∩ stripInterior) ∧
        Nonempty (LoopHomotopy (scaledDisplacementLoop d s hs)
          (ContinuousMap.const I (boundaryBaseVector d))) := by
  obtain ⟨d⟩ := exists_sole_fixed_deck_rectangle F he hz hfix huniq
  refine ⟨d, fun ε hε => ?_⟩
  obtain ⟨s, hs, hs₁, _, _, hnear, H⟩ := arbitrarily_small_local_null_loop d ε hε
  exact ⟨s, hs, hs₁, hnear, H⟩

#print axioms scaledTrace_stays_nonzero
#print axioms unscaledDisplacementLoop_eq_original
#print axioms scaledDisplacementComparison
#print axioms scaled_displacement_loop_null
#print axioms arbitrarily_small_local_null_loop
#print axioms original_unique_interior_fix_has_local_null_loops
end CannasHarness.Ch05SoleZeroLocalLoopComparison
