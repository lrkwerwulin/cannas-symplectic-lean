import CannasHarness.Chapter28ActualNativeComparisonAtlas
import CannasHarness.Chapter28ActualNativeTargetSupportedComposition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeOriginalTriangleCancellation
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition

variable {ι G V E F M P : Type} [TopologicalSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
variable {a : G → M → M} {b : G → P → P} {μ : M → V} {ν : P → V}
  {Ω : Form E M 2} {Λ : Form F P 2}
local notation "A" => ActualNativeComparisonAtlas ι a b μ ν Ω Λ
local notation "B" => ActualNativeTargetSupportedGauge b ν Λ

/-- On the actual triple, correction by the genuine 02 transition
matches the third arrow on newly acquired points iff the first
gauge is still the real 01 transition there. This is cancellation
in the actual target, not an identity of freely chosen phases. -/
theorem actualNativeOriginalTriangle_cancellation
    (S : A) (i j k : ι) (H : B) (x : M)
    (hxi : x ∈ (S.arrows i).source) (hxj : x ∈ (S.arrows j).source)
    (hxk : x ∈ (S.arrows k).source) :
    S.transition i k (H.gauge.symm (S.arrows j x)) = S.arrows k x ↔
      H.gauge (S.arrows i x) = S.arrows j x := by
  have hi := S.transition_at_shared_source i k x hxi hxk
  have hV : ν (H.gauge.symm (S.arrows j x)) = μ x :=
    (H.actualInverse.moment _).trans ((S.checked j).physical_moment x hxj)
  have hY : H.gauge.symm (S.arrows j x) ∈ (S.transition i k).source :=
    ((S.transition_checked i k).source_iff _).mpr (hV.symm ▸
      ⟨((S.checked i).source_iff x).mp hxi,((S.checked k).source_iff x).mp hxk⟩)
  constructor
  · intro h
    have ht := (S.transition i k).injOn hY hi.1 (h.trans hi.2.symm)
    have hs : H.gauge (H.gauge.symm (S.arrows j x)) = S.arrows j x :=
      H.gauge.right_inv ((H.checked.target_iff _).mpr (mem_univ _))
    exact (congrArg H.gauge ht).symm.trans hs
  · intro h
    have ht : H.gauge.symm (S.arrows j x) = S.arrows i x :=
      (congrArg H.gauge.symm h).symm.trans (H.left_inverse _)
    exact (congrArg (S.transition i k) ht).trans hi.2

/-- Two genuine supported symplectic corrections available on
one common original triple window. The ambient window lies in
all three real parent windows; no current incumbent is assumed. -/
structure ActualNativeCommonCechPlateau (S : A) (i j k : ι) (q : V) where
  window : Set V
  open_window : IsOpen window
  anchor : q ∈ window
  parent_windows : window ⊆ (S.windows i ∩ S.windows j) ∩ S.windows k
  first : B
  second : B
  first_eq : EqOn first.gauge (S.transition i j) (ν ⁻¹' window)
  second_eq : EqOn second.gauge (S.transition i k) (ν ⁻¹' window)

/-- After the first actual adjustment the third arrow is recovered
by the second on the same physical plateau. Both inverse and
forward use the literal original maps. -/
theorem ActualNativeCommonCechPlateau.corrected_pair
    {S : A} {i j k : ι} {q : V} (J : ActualNativeCommonCechPlateau S i j k q)
    {x : M} (hx : μ x ∈ J.window) :
    J.first.gauge.symm (S.arrows j x) = S.arrows i x ∧
      J.second.gauge (J.first.gauge.symm (S.arrows j x)) = S.arrows k x := by
  have hW := J.parent_windows hx
  have hxi := ((S.checked i).source_iff x).mpr hW.1.1
  have hxj := ((S.checked j).source_iff x).mpr hW.1.2
  have hxk := ((S.checked k).source_iff x).mpr hW.2
  have hi : ν (S.arrows i x) ∈ J.window := ((S.checked i).physical_moment x hxi).symm ▸ hx
  have h₁ := (J.first_eq hi).trans (S.transition_at_shared_source i j x hxi hxj).2
  have r : J.first.gauge.symm (S.arrows j x) = S.arrows i x :=
    (congrArg J.first.gauge.symm h₁).symm.trans (J.first.left_inverse _)
  exact ⟨r,(congrArg J.second.gauge r).trans
    ((J.second_eq hi).trans (S.transition_at_shared_source i k x hxi hxk).2)⟩

#print axioms actualNativeOriginalTriangle_cancellation
#print axioms ActualNativeCommonCechPlateau.corrected_pair
end CannasHarness.Chapter28ActualNativeOriginalTriangleCancellation
