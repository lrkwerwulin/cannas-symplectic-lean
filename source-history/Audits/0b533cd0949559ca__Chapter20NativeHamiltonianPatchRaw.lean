import CannasHarness.Chapter20NativeHamiltonianPatch

/- Literal same-fiber native Hamiltonian and true smooth patch checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Bundle
open scoped ContDiff Manifold

namespace CannasHarness.RAW.Chapter20NativeHamiltonianPatch

open CannasHarness.Chapter20ActualLocalHamiltonian
open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Chapter20NativeFiberLegendre
open CannasHarness.Chapter20NativeLegendrePartial
open CannasHarness.Chapter20NativeHamiltonianPatch

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,(E →L[ℝ] ℝ))
local notation "TR" => TangentBundle IE M
local notation "CR" => NativeCot (E := E) (M := M)

theorem raw_actual_hamiltonian_is_smooth_with_literal_fiber_value
    (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (extChartAt IT (zeroTan (E := E) p)).source)
    (hb : FibersBijective (chartAt E p).target (F ∘ (extChartAt IT (zeroTan (E := E) p)).symm))
    (hn : FibersRegular (chartAt E p).target (F ∘ (extChartAt IT (zeroTan (E := E) p)).symm)) :
    ContMDiffOn IC 𝓘(ℝ,ℝ) ∞ (nativeHamiltonianPatch p F hf hb hn : CR → ℝ)
      {w : CR | w.proj ∈ (chartAt E p).source} ∧
    ∀ (w : CR) (hw : w.proj ∈ (chartAt E p).source),
      let z := (nativeLegendrePatch p F hf hb hn).symm w
      nativeHamiltonianPatch p F hf hb hn w =
        w.snd ((nativeLegendrePatch_inverse_base p F hf hb hn w hw) ▸ z.snd) - F z := by
  have h := nativeHamiltonianPatch_actual_smooth p F hf hb hn
  rw [(nativeLegendrePatch_domains p F hf hb hn).2] at h
  exact ⟨h,nativeHamiltonianPatch_value p F hf hb hn⟩

theorem raw_actual_hamiltonian_on_the_original_derivative
    (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (extChartAt IT (zeroTan (E := E) p)).source)
    (hb : FibersBijective (chartAt E p).target (F ∘ (extChartAt IT (zeroTan (E := E) p)).symm))
    (hn : FibersRegular (chartAt E p).target (F ∘ (extChartAt IT (zeroTan (E := E) p)).symm))
    (z : TR) (hz : z.proj ∈ (chartAt E p).source) :
    nativeHamiltonianPatch p F hf hb hn (nativeFiberDerivative F z) =
      (fderiv ℝ (fun v : E => F ⟨z.proj,v⟩) (show E from z.snd)) (show E from z.snd) - F z :=
  nativeHamiltonianPatch_at_native_momentum p F hf hb hn z hz

#print axioms raw_actual_hamiltonian_is_smooth_with_literal_fiber_value
#print axioms raw_actual_hamiltonian_on_the_original_derivative

end CannasHarness.RAW.Chapter20NativeHamiltonianPatch
