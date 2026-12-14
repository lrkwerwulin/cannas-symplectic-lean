import CannasHarness.HW20ActualRowGrassmannColumnAtlasReal

/-! Independently audit the original carrier, column graph convention
and the stock real diffeomorphism which is literally the identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlasRaw

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannGraph
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphLocalChart
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlasReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "V" => Matrix (ActualRowComplementIndex ι κ) ι ℂ
local notation "IC" => (𝓘(ℂ,V))
local notation "IW" => (𝓘(ℝ,W))
local notation "IV" => (𝓘(ℝ,V))
local instance oldCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ
local instance columnCharted : ChartedSpace V Q := actualRowColumnChartedSpace ι κ

theorem literal_complex_atlas_and_unchanged_real_quotient :
    IsManifold IC ω Q ∧ IsManifold IV ∞ Q ∧
      ∃ f : Q ≃ₘ⟮IW, IV⟯ Q, (∀ q, f q = q) ∧ ∀ q, f.symm q = q :=
  ⟨actualRowColumnComplex_isManifold ι κ,actualRowColumnReal_isManifold ι κ,
    actualRowColumnRealDiffeomorph,actualRowColumnRealDiffeomorph_apply,
    actualRowColumnRealDiffeomorph_symm_apply⟩

theorem literal_column_graph_coordinate (s : ActualRowColumnAtlasSpec ι κ) (B : Z)
    (hB : actualRowOrbitProject B ∈ (actualRowColumnGraphChart s).source) :
    actualRowColumnGraphChart s (actualRowOrbitProject B) =
      (((B.val * s.center.valᴴ)⁻¹) * (B.val * actualRowComplementColumns s.center))ᴴ := by
  have hQ := actualRowGrassmannLocalGraphChart_source_subset s.graph hB
  have hD : B ∈ actualRowOrbitProject ⁻¹' actualRowGraphOrbitWindow s.center := hQ
  rw [actualRowGraphOrbitWindow_preimage] at hD
  exact (actualRowColumnGraphChart_apply s _ hB).trans
    (congrArg Matrix.conjTranspose (actualRowGraphOrbitParameter_class s.center B hD))

#print axioms literal_complex_atlas_and_unchanged_real_quotient
#print axioms literal_column_graph_coordinate
end CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlasRaw
