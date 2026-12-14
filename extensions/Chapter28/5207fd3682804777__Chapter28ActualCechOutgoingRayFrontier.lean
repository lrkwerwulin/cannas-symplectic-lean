import CannasHarness.Chapter28ActualNativeSameCechFrontierChain
import CannasHarness.Chapter28ActualConvexPhysicalCutTopology

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualCechOutgoingRayFrontier
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeCalibratedAdjacentExtension
open CannasHarness.Chapter28ActualNativeSameCechFrontierChain

section Geometry
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An outgoing attained ray hits the actual next frontier at
the exact positive first radius. That point is a limit of the
newly reached ball itself, not merely of an enlarged model cone. -/
theorem exists_actualOutgoingRayFrontier {P L : Set V} (hP : Convex ℝ P)
    {q v : V} (hq : q ∈ P) (hv : v ∈ P) {r : ℝ} (hr : 0 < r) (hrv : r < dist v q)
    (hOut : ∀ s ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q v s ∉ L) :
    ∃ z ∈ P, dist z q = r ∧ z ∉ L ∪ ball q r ∧ z ∈ closure (P ∩ ball q r) := by
  let t := r / dist v q
  have hd : 0 < dist v q := hr.trans hrv
  have ht : 0 < t := div_pos hr hd
  have ht₁ : t < 1 := (div_lt_iff₀ hd).mpr (by simpa only [one_mul] using hrv)
  let z := AffineMap.lineMap q v t
  have hdist (s : ℝ) (hs : 0 ≤ s) : dist (AffineMap.lineMap q v s) q = s * dist v q := by
    rw [dist_eq_norm,AffineMap.lineMap_apply_module',add_sub_cancel_right,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,← dist_eq_norm]
  have hzt : dist z q = r := (hdist t ht.le).trans (div_mul_cancel₀ _ hd.ne')
  have hzP : z ∈ P := hP.segment_subset hq hv (lineMap_mem_segment ℝ q v ⟨ht.le,ht₁.le⟩)
  have hzU : z ∉ L ∪ ball q r := by
    rintro (hl | hb)
    · exact hOut t ⟨ht,ht₁.le⟩ hl
    · have h : dist z q < r := mem_ball.mp hb
      exact lt_irrefl _ (hzt ▸ h)
  let g : ℝ → V := AffineMap.lineMap q v
  have himg : g '' Ioo 0 t ⊆ P ∩ ball q r := by
    rintro _ ⟨s,hs,rfl⟩
    refine ⟨hP.segment_subset hq hv (lineMap_mem_segment ℝ q v ⟨hs.1.le,(hs.2.trans ht₁).le⟩),?_⟩
    apply mem_ball.mpr
    change dist (AffineMap.lineMap q v s) q < r
    rw [hdist s hs.1.le,← hzt,hdist t ht.le]
    exact mul_lt_mul_of_pos_right hs.2 hd
  have htcl : t ∈ closure (Ioo (0:ℝ) t) := by
    rw [closure_Ioo ht.ne]
    exact ⟨ht.le,le_rfl⟩
  have hg : Continuous g := AffineMap.lineMap_continuous
  exact ⟨z,hzP,hzt,hzU,closure_mono himg (image_closure_subset_closure_image hg ⟨t,htcl,rfl⟩)⟩

end Geometry

variable {ι N E F M P : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- A literal boundary case in which the second frontier is
constructed, not supplied: an attained outward ray longer than
the first cut gives a point of its closed carrier at exact radius,
still on the same proved Cech plateau. -/
theorem exists_actualCechRaySecondFrontier
    {φ : SmoothAction D G F P} {ζ : SymplecticForm F P} {ν : P → V}
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    {S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form} {i j k : ι}
    {q : V} {L : Set V} {e : T}
    (J : ActualNativeSameCechFrontierChain φ ζ ν S i j k q L e)
    (hP : Convex ℝ (range ν)) (hq : q ∈ range ν) (v : V) (hv : v ∈ range ν)
    (hLong : J.first.radius < dist v q)
    (hOut : ∀ s ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap q v s ∉ L) :
    ∃ q' ∈ range ν ∩ J.plateau.window, dist q' q = J.first.radius ∧
      ∃ K : ActualNativeCalibratedAdjacentExtension φ ζ ν a μ Ω J.first.result (S.arrows k)
        (L ∪ ball q J.first.radius) (S.windows k) (J.plateau.window ∪ J.plateau.second.physicalSupport) q',
      K.gauge = J.plateau.second ∧ EqOn K.result e e.source ∧
      EqOn K.result J.first.result J.first.result.source ∧
      e.source ⊂ K.result.source ∧ e.target ⊂ K.result.target := by
  obtain ⟨q',hqr,hd,hOut',hcl⟩ := exists_actualOutgoingRayFrontier hP hq hv J.first.radius_pos hLong hOut
  have hq' : q' ∈ range ν ∩ J.plateau.window := ⟨hqr,J.first_carrier (mem_closedBall.mpr hd.le)⟩
  have hcl' := closure_mono (show range ν ∩ ball q J.first.radius ⊆
    range ν ∩ (L ∪ ball q J.first.radius) from fun _ hs ↦ ⟨hs.1,Or.inr hs.2⟩) hcl
  obtain ⟨K,hKG,_,hK₀,hK₁,hKs,hKt⟩ := J.next q' hq' hOut' hcl'
  exact ⟨q',hq',hd,K,hKG,hK₀,hK₁,hKs,hKt⟩

/-- A genuine outgoing attained value beyond the original middle
parent is automatically farther away than the chosen first cut. -/
theorem actualCechFirstRadius_lt_of_outsideMiddle
    {φ : SmoothAction D G F P} {ζ : SymplecticForm F P} {ν : P → V}
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    {S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form} {i j k : ι}
    {q : V} {L : Set V} {e : T}
    (J : ActualNativeSameCechFrontierChain φ ζ ν S i j k q L e)
    {v : V} (hv : v ∉ S.windows j) :
    J.first.radius < dist v q := by
  by_contra! h
  exact hv (J.plateau.parent_windows (J.first_carrier (mem_closedBall.mpr h))).1.2

#print axioms exists_actualOutgoingRayFrontier
#print axioms exists_actualCechRaySecondFrontier
#print axioms actualCechFirstRadius_lt_of_outsideMiddle
end CannasHarness.Chapter28ActualCechOutgoingRayFrontier
