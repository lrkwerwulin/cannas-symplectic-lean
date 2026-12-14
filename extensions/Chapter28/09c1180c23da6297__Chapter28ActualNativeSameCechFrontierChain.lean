import CannasHarness.Chapter28ActualNativeFixedGaugeFrontier
import CannasHarness.Chapter28ActualNativeOriginalTriangleCancellation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeSameCechFrontierChain
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeOriginalTriangleCancellation
open CannasHarness.Chapter28ActualNativeCalibratedAdjacentExtension
open CannasHarness.Chapter28ActualNativeFixedGaugeFrontier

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

/-- The actual first gauge is retained and the two-step family
needs no new calibration on the second seam as long as the
second attained frontier lies on this very same proved plateau. -/
structure ActualNativeSameCechFrontierChain
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form)
    (i j k : ι) (q : V) (L : Set V) (e : T) where
  plateau : ActualNativeCommonCechPlateau S i j k q
  first : ActualNativeCalibratedAdjacentExtension φ ζ ν a μ Ω e (S.arrows j) L (S.windows j)
    (plateau.window ∪ plateau.first.physicalSupport) q
  first_is_original_gauge : first.gauge = plateau.first
  first_carrier : closedBall q first.radius ⊆ plateau.window
  first_same_parent : EqOn first.result (S.arrows i) (first.result.source ∩ μ ⁻¹' plateau.window)
  next : ∀ q' ∈ range ν ∩ plateau.window, q' ∉ L ∪ ball q first.radius →
    q' ∈ closure (range ν ∩ (L ∪ ball q first.radius)) →
    ∃ next : ActualNativeCalibratedAdjacentExtension φ ζ ν a μ Ω first.result (S.arrows k)
        (L ∪ ball q first.radius) (S.windows k) (plateau.window ∪ plateau.second.physicalSupport) q',
      next.gauge = plateau.second ∧ closedBall q' next.radius ⊆ plateau.window ∧
      EqOn next.result e e.source ∧ EqOn next.result first.result first.result.source ∧
      e.source ⊂ next.result.source ∧ e.target ⊂ next.result.target

/-- One original parent germ controls the old comparison at the
chosen plateau. The first actual inverse equals that same parent
throughout the acquired piece, so the exact original 02 signed
correction automatically calibrates the next reached seam. A
frontier outside this plateau is not covered by this result. -/
theorem exists_actualNativeSameCechFrontierChain [CompactSpace P]
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V) (hν : IsMomentMap φ ζ ν)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form) (i j k : ι)
    (q : V) (B : ActualNativeCommonCechPlateau S i j k q)
    {L : Set V} (e : T) (he : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (hq : q ∈ range ν) (hqL : q ∉ L) (hqCl : q ∈ closure (range ν ∩ L))
    (hParent : EqOn e (S.arrows i) (e.source ∩ μ ⁻¹' B.window)) :
    Nonempty (ActualNativeSameCechFrontierChain φ ζ ν S i j k q L e) := by
  have h₁ : EqOn (B.first.gauge ∘ e) (S.arrows j)
      ((e.source ∩ (S.arrows j).source) ∩ μ ⁻¹' B.window) := by
    intro x hx
    have hxi := ((S.checked i).source_iff x).mpr (B.parent_windows hx.2).1.1
    have hv : ν (S.arrows i x) ∈ B.window := ((S.checked i).physical_moment x hxi).symm ▸ hx.2
    exact (congrArg B.first.gauge (hParent ⟨hx.1.1,hx.2⟩)).trans
      ((B.first_eq hv).trans (S.transition_at_shared_source i j x hxi hx.1.2).2)
  obtain ⟨J,hG,hJW⟩ := exists_actualNativeFixedGaugeFrontier φ ζ ν hν e (S.arrows j) he (S.checked j)
    q hq hqL hqCl (B.parent_windows B.anchor).1.2 B.window B.open_window B.anchor B.first h₁
  have hSame : EqOn J.result (S.arrows i) (J.result.source ∩ μ ⁻¹' B.window) := by
    intro x hx
    by_cases hxE : x ∈ e.source
    · exact (J.preserves hxE).trans (hParent ⟨hxE,hx.2⟩)
    · have hxc : x ∈ J.cut.source := by
        apply (J.cut_checked.source_iff x).mpr
        rcases (J.checked.source_iff x).mp hx.1 with h | h
        · exact False.elim (hxE ((he.source_iff x).mpr h))
        · exact h
      have h := J.corrected hxc
      rw [hG] at h
      exact h.trans (B.corrected_pair hx.2).1
  refine ⟨⟨B,J,hG,hJW,hSame,?_⟩⟩
  intro q' hq' hq'L hq'Cl
  have h₂ : EqOn (B.second.gauge ∘ J.result) (S.arrows k)
      ((J.result.source ∩ (S.arrows k).source) ∩ μ ⁻¹' B.window) := by
    intro x hx
    have hxi := ((S.checked i).source_iff x).mpr (B.parent_windows hx.2).1.1
    have hv : ν (S.arrows i x) ∈ B.window := ((S.checked i).physical_moment x hxi).symm ▸ hx.2
    exact (congrArg B.second.gauge (hSame ⟨hx.1.1,hx.2⟩)).trans
      ((B.second_eq hv).trans (S.transition_at_shared_source i k x hxi hx.1.2).2)
  obtain ⟨K,hKG,hKW⟩ := exists_actualNativeFixedGaugeFrontier φ ζ ν hν J.result (S.arrows k) J.checked (S.checked k)
    q' hq'.1 hq'L hq'Cl (B.parent_windows hq'.2).2 B.window B.open_window hq'.2 B.second h₂
  exact ⟨K,hKG,hKW,fun x hx ↦ (K.preserves (J.bigger_source.le hx)).trans (J.preserves hx),K.preserves,
    J.bigger_source.trans K.bigger_source,J.bigger_target.trans K.bigger_target⟩

#print axioms exists_actualNativeSameCechFrontierChain
end CannasHarness.Chapter28ActualNativeSameCechFrontierChain
