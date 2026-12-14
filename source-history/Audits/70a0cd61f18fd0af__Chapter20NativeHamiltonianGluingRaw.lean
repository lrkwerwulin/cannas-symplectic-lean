import CannasHarness.Chapter20NativeHamiltonianGluing

/- Literal covered fibers and physically exact chartwise restriction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.RAW.Chapter20NativeHamiltonianGluing

open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Chapter20NativeLegendrePartial
open CannasHarness.Chapter20NativeHamiltonianPatch
open CannasHarness.Chapter20NativeHamiltonianOverlap
open CannasHarness.Chapter20NativeHamiltonianGluing

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "D" => E →L[ℝ] ℝ
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,D)
local notation "TR" => TangentBundle IE M
local notation "CR" => NativeCot (E := E) (M := M)
local notation "PD" => PatchData (E := E) (M := M)

omit [CompleteSpace E] in
theorem raw_exact_native_covered_base_and_cotangent_fibers
    {F : TR → ℝ} (a : ι → PD F) :
    (coveredCotangent a : Set CR) =
      {w : CR | ∃ i, w.proj ∈ (chartAt E (a i).center).source} ∧
    Set.range (fun w : coveredCotangent a => (w : CR).proj) =
      ⋃ i, (chartAt E (a i).center).source := by
  constructor
  · rw [coveredCotangent_is_full_fibers_over_covered_base a]
    ext w
    change w.proj ∈ (⋃ i, (chartAt E (a i).center).source) ↔
      ∃ i, w.proj ∈ (chartAt E (a i).center).source
    exact mem_iUnion
  · exact proj_of_coveredCotangent_range a

theorem raw_glued_native_smooth_and_literal_original_pairing
    {F : TR → ℝ} (a : ι → PD F) (i : ι) :
    ContMDiff IC 𝓘(ℝ,ℝ) ∞ (gluedHamiltonian a : coveredCotangent a → ℝ) ∧
    ∀ (w : cotangentPatch (a i)),
      ∀ hw : (w : CR).proj ∈ (chartAt E (a i).center).source,
      let P := nativeLegendrePatch (a i).center F (a i).smoothOn
        (a i).fibersBijective (a i).fibersRegular
      let z := P.symm (w : CR)
      gluedHamiltonian a (patchInclusion a i w) =
        (w : CR).snd ((nativeLegendrePatch_inverse_base (a i).center F (a i).smoothOn
          (a i).fibersBijective (a i).fibersRegular (w : CR) hw) ▸ z.snd) - F z := by
  refine ⟨gluedHamiltonian_intrinsic_smooth a,?_⟩
  intro w hw
  exact (congrFun (gluedHamiltonian_exact_restriction a i) w).trans
    (nativeHamiltonianPatch_value (a i).center F (a i).smoothOn
      (a i).fibersBijective (a i).fibersRegular (w : CR) hw)

#print axioms raw_exact_native_covered_base_and_cotangent_fibers
#print axioms raw_glued_native_smooth_and_literal_original_pairing

end CannasHarness.RAW.Chapter20NativeHamiltonianGluing
