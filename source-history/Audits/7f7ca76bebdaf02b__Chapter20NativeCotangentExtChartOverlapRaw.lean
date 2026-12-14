import CannasHarness.Chapter20NativeCotangentExtChartOverlap

/- Literal audits on genuine native extended charts and the actual manifold
cotangent carrier, including a real chart-jet equality on the exact domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Bundle
open scoped ContDiff Manifold

namespace CannasHarness.RAW.Chapter20NativeCotangentExtChartOverlap

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20ActualOpenLegendreOverlap
open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,(E →L[ℝ] ℝ))

theorem raw_original_native_cotangent_ext_coordinates
    (p q : M) (z : NativeCot (E := E) (M := M))
    (hp : z.proj ∈ (chartAt E p).source) (hq : z.proj ∈ (chartAt E q).source) :
    (nativeBaseOverlap p q).cotangentPartial (extChartAt IP (zeroCot p) z) =
      extChartAt IP (zeroCot q) z := by
  change (nativeBaseOverlap p q).cotangentPartial (cotExtChart p z) = cotExtChart q z
  rw [cotExt_apply,cotExt_apply]
  exact actual_cotangent_atlas_fiber_change p q z hp hq

theorem raw_original_native_cotangent_ext_jet
    (p q : M) {w : E × (E →L[ℝ] ℝ)}
    (hp : w.1 ∈ (chartAt E p).target)
    (hq : (chartAt E p).symm w.1 ∈ (chartAt E q).source) :
    fderiv ℝ ((extChartAt IP (zeroCot (E := E) q) :
        NativeCot (E := E) (M := M) → (E × (E →L[ℝ] ℝ))) ∘
      (extChartAt IP (zeroCot (E := E) p)).symm) w =
      fderiv ℝ ((nativeBaseOverlap (E := E) p q).cotangentPartial :
        (E × (E →L[ℝ] ℝ)) → (E × (E →L[ℝ] ℝ))) w := by
  have hw : w ∈ (nativeCotTransition (E := E) p q).source := by
    rw [nativeCotTransition_source]
    change w ∈ (nativeBaseOverlap (E := E) p q).e.source ×ˢ univ
    rw [nativeBaseOverlap_source]
    exact ⟨⟨hp,hq⟩,trivial⟩
  exact actual_ext_cotangent_transition_fderiv p q hw

#print axioms raw_original_native_cotangent_ext_coordinates
#print axioms raw_original_native_cotangent_ext_jet

end CannasHarness.RAW.Chapter20NativeCotangentExtChartOverlap
