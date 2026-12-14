import CannasHarness.Chapter20NativeLegendrePartial

/- Literal native patch checks: same total spaces and actual base fibers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Bundle
open scoped ContDiff Manifold

namespace CannasHarness.RAW.Chapter20NativeLegendrePartial

open CannasHarness.Chapter20ActualLocalHamiltonian
open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Chapter20NativeFiberLegendre
open CannasHarness.Chapter20NativeLegendrePartial

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,(E →L[ℝ] ℝ))

theorem raw_actual_native_legendre_diffeomorphic_patch
    (p : M) (F : TangentBundle IE M → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (extChartAt IT (zeroTan (E := E) p)).source)
    (hb : FibersBijective (chartAt E p).target (F ∘ (extChartAt IT (zeroTan (E := E) p)).symm))
    (hn : FibersRegular (chartAt E p).target (F ∘ (extChartAt IT (zeroTan (E := E) p)).symm)) :
    let P : OpenPartialHomeomorph (TangentBundle IE M) (NativeCot (E := E) (M := M)) :=
      nativeLegendrePatch p F hf hb hn
    P.source = {z : TangentBundle IE M | z.proj ∈ (chartAt E p).source} ∧
    P.target = {w : NativeCot (E := E) (M := M) | w.proj ∈ (chartAt E p).source} ∧
    ContMDiffOn IT IC ∞ (nativeFiberDerivative F) P.source ∧
    ContMDiffOn IC IT ∞ P.symm P.target := by
  exact ⟨(nativeLegendrePatch_domains p F hf hb hn).1,
    (nativeLegendrePatch_domains p F hf hb hn).2,
    nativeLegendrePatch_smooth_maps p F hf hb hn⟩

theorem raw_original_physical_fiber_equation_has_exactly_one_vector
    (p : M) (F : TangentBundle IE M → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (extChartAt IT (zeroTan (E := E) p)).source)
    (hb : FibersBijective (chartAt E p).target (F ∘ (extChartAt IT (zeroTan (E := E) p)).symm))
    (hn : FibersRegular (chartAt E p).target (F ∘ (extChartAt IT (zeroTan (E := E) p)).symm))
    (w : NativeCot (E := E) (M := M)) (hw : w.proj ∈ (chartAt E p).source) :
    (∀ z : TangentBundle IE M, z.proj = w.proj →
      (nativeFiberDerivative F z = w ↔ z = (nativeLegendrePatch p F hf hb hn).symm w)) ∧
    ((nativeLegendrePatch p F hf hb hn).symm w).proj = w.proj := by
  let X := (nativeLegendrePatch p F hf hb hn).symm w
  have hx : X.proj = w.proj := nativeLegendrePatch_inverse_base p F hf hb hn w hw
  have hs : w ∈ (nativeLegendrePatch p F hf hb hn).target := by
    rw [(nativeLegendrePatch_domains p F hf hb hn).2]
    exact hw
  have hX := (nativeLegendrePatch p F hf hb hn).right_inv hs
  change nativeLegendrePatchEquiv p F hf hb hn X = w at hX
  rw [nativeLegendrePatchEquiv_eq_fiber p F hf hb hn X (hx.symm ▸ hw)] at hX
  refine ⟨?_,hx⟩
  obtain ⟨z0,h0,huniq⟩ := nativeLegendrePatch_unique_fiber_solution p F hf hb hn w hw
  intro z hz
  constructor
  · intro h
    exact (huniq z ⟨hz,h⟩).trans (huniq X ⟨hx,hX⟩).symm
  · intro he
    rw [he]
    exact hX

#print axioms raw_actual_native_legendre_diffeomorphic_patch
#print axioms raw_original_physical_fiber_equation_has_exactly_one_vector

end CannasHarness.RAW.Chapter20NativeLegendrePartial
