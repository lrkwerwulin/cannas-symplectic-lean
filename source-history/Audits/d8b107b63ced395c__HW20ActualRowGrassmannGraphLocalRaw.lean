import CannasHarness.HW20ActualRowGrassmannGraphLocalChart

/-! Independently expand the actual graph map as the matrix ratio
on original row representations, in both directions on true opens. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowGrassmannGraphLocalRaw

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannGraph
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphLocalChart

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "IW" => (𝓘(ℝ,W))
local instance quotientCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ

theorem literal_local_graph_and_inverse (A : Z) :
    ∃ C : OpenPartialHomeomorph Q W,
      actualRowOrbitProject A ∈ C.source ∧ C (actualRowOrbitProject A) = 0 ∧
      (0 : W) ∈ C.target ∧
      ContMDiffOn IW IW ∞ C C.source ∧ ContMDiffOn IW IW ∞ C.symm C.target ∧
      (∀ B : Z, actualRowOrbitProject B ∈ C.source →
        (B.val * A.valᴴ).det ≠ 0 ∧
          C (actualRowOrbitProject B) = (B.val * A.valᴴ)⁻¹ * (B.val * actualRowComplementColumns A)) ∧
      ∀ K ∈ C.target, ∃ B : Z,
        (B.val * A.valᴴ).det ≠ 0 ∧ actualRowOrbitProject B = C.symm K ∧
          K = (B.val * A.valᴴ)⁻¹ * (B.val * actualRowComplementColumns A) := by
  obtain ⟨C,hA,h0,ht,hg,hf,hi⟩ := actualRowGrassmannLocalGraphChart_exists A
  refine ⟨C,hA,h0,ht,hf,hi,?_,?_⟩
  · intro B hB
    obtain ⟨hQ,hEq⟩ := hg _ hB
    have he : B ∈ actualRowOrbitProject ⁻¹' actualRowGraphOrbitWindow A := hQ
    rw [actualRowGraphOrbitWindow_preimage] at he
    exact ⟨he,hEq.trans (actualRowGraphOrbitParameter_class A B he)⟩
  · intro K hK
    obtain ⟨hQ,hEq⟩ := hg (C.symm K) (C.map_target hK)
    let B := Classical.choose hQ
    have hB := (Classical.choose_spec hQ).1
    have hq := (Classical.choose_spec hQ).2
    have hSub : (⟨C.symm K,hQ⟩ : ↥(actualRowGraphOrbitWindow A)) =
        ⟨actualRowOrbitProject B,⟨B,hB,rfl⟩⟩ := Subtype.ext hq.symm
    exact ⟨B,hB,hq,(C.right_inv hK).symm.trans
      (hEq.trans ((congrArg (actualRowGraphOrbitParameter A) hSub).trans
        (actualRowGraphOrbitParameter_class A B hB)))⟩

#print axioms literal_local_graph_and_inverse
end CannasHarness.Smooth.HW20ActualRowGrassmannGraphLocalRaw
