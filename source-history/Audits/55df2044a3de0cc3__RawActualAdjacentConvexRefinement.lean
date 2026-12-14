import CannasHarness.Chapter28ActualNativeAdjacentCalibrationTransfer

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Function
open scoped ContDiff Manifold Topology
namespace RawActualAdjacentConvexRefinement
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualReachedAdjacentCut
open CannasHarness.Chapter28ActualNativeFiniteBallRefinement
open CannasHarness.Chapter28ActualNativeCalibratedAdjacentExtension
open CannasHarness.Chapter28ActualNativeAdjacentCalibrationTransfer

/-- Two explicit convex open windows cover a literal compact convex
interval and have a positive Lebesgue number. Nonetheless, if the
available calibration is only on their overlap, no open cut that
adds the actual frontier value can place the whole seam closure
there in a compact carrier. -/
theorem raw_actualConvexCover_notFrontierCalibration :
    let P := Icc (-1 : ℝ) 1
    let L := Iio (0 : ℝ)
    let R := Ioi (-(1/2) : ℝ)
    IsCompact P ∧ Convex ℝ P ∧ IsOpen L ∧ Convex ℝ L ∧ IsOpen R ∧ Convex ℝ R ∧
      P ⊆ L ∪ R ∧
      (∃ r > 0, ∀ x ∈ P, ball x r ⊆ L ∨ ball x r ⊆ R) ∧
      ∀ B : Set ℝ, IsOpen B → (0:ℝ) ∈ B →
        ¬ ∃ K : Set ℝ, IsCompact K ∧ P ∩ (L ∩ B) ⊆ K ∧ K ⊆ L ∩ R := by
  intro P L R
  have hP : IsCompact P := isCompact_Icc
  have hL : IsOpen L := isOpen_Iio
  have hR : IsOpen R := isOpen_Ioi
  have hCov : P ⊆ L ∪ R := by
    intro x _
    by_cases hx : x < 0
    · exact Or.inl hx
    · exact Or.inr (show -(1/2:ℝ) < x by linarith only [le_of_not_gt hx])
  refine ⟨hP,convex_Icc _ _,hL,convex_Iio _,hR,convex_Ioi _,hCov,?_,?_⟩
  · refine ⟨1/8,by norm_num,?_⟩
    intro x _
    by_cases hx : x ≤ -(1/4:ℝ)
    · exact Or.inl (fun y hy ↦ by
        have h := (abs_lt.mp (show |y-x| < (1/8:ℝ) from Real.dist_eq y x ▸ mem_ball.mp hy)).2
        show y < 0
        linarith only [h,hx])
    · exact Or.inr (fun y hy ↦ by
        have h := (abs_lt.mp (show |y-x| < (1/8:ℝ) from Real.dist_eq y x ▸ mem_ball.mp hy)).1
        show -(1/2:ℝ) < y
        linarith only [h,lt_of_not_ge hx])
  · intro B hB h0 ⟨K,hK,hSK,hKW⟩
    have hCl : (0:ℝ) ∈ closure (P ∩ L) := by
      have hs : Ioo (-1:ℝ) 0 ⊆ P ∩ L := by
        intro x hx
        exact ⟨⟨hx.1.le,hx.2.le.trans (by norm_num)⟩,hx.2⟩
      apply closure_mono hs
      rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 0)]
      norm_num
    have hz : (0:ℝ) ∈ K := closure_minimal hSK hK.isClosed (actualFrontier_mem_closure_cut hCl hB h0)
    have hh := (hKW hz).1
    change (0:ℝ) < 0 at hh
    exact lt_irrefl (0:ℝ) hh

local notation "N" => Fin 3
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local instance stockAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance stockManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

variable {E F M P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P] [CompactSpace P]
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞

/-- A finite original cover supplies an actual forward inverse
witness over every original target point. The restricted map
there is exactly one of the original arrows. -/
theorem raw_rankThree_actualRefinement_reachesThroughParent {ι : Type}
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hν : IsMomentMap φ ζ ν) (hP : Convex ℝ (range ν))
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (A : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form)
    (hc : range ν ⊆ ⋃ i, A.windows i) :
    ∃ B : ActualNativeFiniteBallRefinement φ ζ ν A,
      ∀ y : P, ∃ (i : ↥B.centers) (x : M), x ∈ (B.atlas.arrows i).source ∧
        A.arrows (B.owner i) x = y ∧ μ x = ν y ∧
        closedBall ((i.val.val : V)) (3 * B.radius) ⊆ A.windows (B.owner i) := by
  obtain ⟨B⟩ := exists_actualNativeFiniteBallRefinement φ ζ ν hν hP A hc
  refine ⟨B,?_⟩
  intro y
  obtain ⟨i,hi⟩ := B.target_covers y
  let x := (B.atlas.arrows i).symm y
  have hx : x ∈ (B.atlas.arrows i).source := (B.atlas.arrows i).map_target hi
  exact ⟨i,x,hx,(B.same_forward i hx).symm.trans ((B.atlas.arrows i).right_inv hi),
    (B.atlas.checked i).inverse_moment y hi,B.larger i⟩

/-- The next seam really touches a newly acquired point. The
triangle condition is thus nonvacuous, and the two steps preserve
the same earlier map on that point as well as the old incumbent. -/
theorem raw_rankThree_actualTwoSteps_preserveNewCommonPoint
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2} {L R W R' : Set V} {q : V}
    (e f u : T) (he : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (hu : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form R' u)
    (J : ActualNativeCalibratedAdjacentExtension φ ζ ν a μ Ω e f L R W q)
    (q' : V) (hqP : q' ∈ range ν) (hqL : q' ∉ L ∪ ball q J.radius)
    (hqCl : q' ∈ closure (range ν ∩ (L ∪ ball q J.radius))) (hqR : q' ∈ R')
    (W' : Set V) (hW' : IsOpen W') (hqW : q' ∈ W')
    (p : V → ℝ) (C : G) (hp : ContDiffOn ℝ ∞ p (range ν ∩ W'))
    (hOld : EqOn (actualNativePhysicalGaugeMap φ ν (range ν ∩ W') p C ∘ e) u
      ((e.source ∩ u.source) ∩ μ ⁻¹' W'))
    (hTriangle : EqOn (actualNativePhysicalGaugeMap φ ν (range ν ∩ W') p C ∘ (J.gauge.gauge.symm ∘ f)) u
      (((J.cut.source \ e.source) ∩ u.source) ∩ μ ⁻¹' W'))
    (x : M) (hx : x ∈ ((J.cut.source \ e.source) ∩ u.source) ∩ μ ⁻¹' W') :
    ∃ K : ActualNativeCalibratedAdjacentExtension φ ζ ν a μ Ω J.result u (L ∪ ball q J.radius) R' W' q',
      EqOn K.result e e.source ∧ e.source ⊂ K.result.source ∧ e.target ⊂ K.result.target ∧
      x ∈ K.result.source ∧ K.result x = J.gauge.gauge.symm (f x) := by
  obtain ⟨K,hke,hkj,hs,ht⟩ := exists_actualNativeSecondCalibratedAdjacentExtension
    φ ζ ν hφ hν hP hi e f u he hu J q' hqP hqL hqCl hqR W' hW' hqW p C hp hOld hTriangle
  have hxJ : x ∈ J.result.source :=
    (J.checked.source_iff x).mpr (Or.inr ((J.cut_checked.source_iff x).mp hx.1.1.1))
  exact ⟨K,hke,hs,ht,K.bigger_source.le hxJ,(hkj hxJ).trans (J.corrected hx.1.1.1)⟩

#print axioms raw_actualConvexCover_notFrontierCalibration
#print axioms raw_rankThree_actualRefinement_reachesThroughParent
#print axioms raw_rankThree_actualTwoSteps_preserveNewCommonPoint
end RawActualAdjacentConvexRefinement
