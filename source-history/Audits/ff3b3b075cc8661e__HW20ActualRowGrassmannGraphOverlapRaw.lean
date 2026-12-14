import CannasHarness.HW20ActualRowGrassmannGraphOverlapAnalytic

/-! Literal determinant and matrix-coordinate audit on the genuine
overlap of the same two #744 charts, in both directions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped Matrix Matrix.Norms.Elementwise

namespace CannasHarness.Smooth.HW20ActualRowGrassmannGraphOverlapRaw

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphInverse
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphLocalChart
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphOverlap
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphOverlapAnalytic

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Jidx" => ActualRowComplementIndex ι κ
local notation "W" => Matrix ι Jidx ℂ

variable {A : ActualRowZero ι κ} {C : ActualRowZero ι κ}
  {dA : ActualRowGaugeCoordinateChart (ι := ι) (κ := κ) A}
  {dC : ActualRowGaugeCoordinateChart (ι := ι) (κ := κ) C}
  {eA : ActualRowActionSliceCoordinateChart (ι := ι) (κ := κ) A dA}
  {eC : ActualRowActionSliceCoordinateChart (ι := ι) (κ := κ) C dC}
  {wA : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A dA eA}
  {wC : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) C dC eC}

theorem literal_local_graph_overlap (a : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wA)
    (c : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) wC) :
    let G := actualRowGrassmannLocalGraphChart a
    let H := actualRowGrassmannLocalGraphChart c
    let T := G.symm.trans H
    let JA := actualRowComplementColumns A
    let JC := actualRowComplementColumns C
    let f : W → W := fun K ↦ ((A.val + K * JAᴴ) * C.valᴴ)⁻¹ * ((A.val + K * JAᴴ) * JC)
    let g : W → W := fun K ↦ ((C.val + K * JCᴴ) * A.valᴴ)⁻¹ * ((C.val + K * JCᴴ) * JA)
    T.source = {K | K ∈ G.target ∧ ((A.val + K * JAᴴ) * C.valᴴ).det ≠ 0 ∧ f K ∈ H.target} ∧
    T.target = {K | K ∈ H.target ∧ ((C.val + K * JCᴴ) * A.valᴴ).det ≠ 0 ∧ g K ∈ G.target} ∧
    IsOpen T.source ∧ IsOpen T.target ∧
    AnalyticOnNhd ℂ (T : W → W) T.source ∧ AnalyticOnNhd ℂ (T.symm : W → W) T.target ∧
    (∀ K ∈ T.source, T K = f K ∧ g (f K) = K) ∧
    ∀ K ∈ T.target, T.symm K = g K ∧ f (g K) = K := by
  dsimp only
  let T := actualRowLocalGraphOverlap a c
  have hS := actualRowLocalGraphOverlap_source a c
  have hT := actualRowLocalGraphOverlap_target a c
  refine ⟨hS,hT,T.open_source,T.open_target,actualRowLocalGraphOverlap_analytic a c,
    actualRowLocalGraphOverlap_symm_analytic a c,?_,?_⟩
  · intro K hK
    have hd : K ∈ actualRowLocalGraphOverlapDomain a c := hS ▸ hK
    exact ⟨actualRowLocalGraphOverlap_apply a c K hK,actualRowLocalGraphOverlap_change_leftInv a c hd⟩
  · intro K hK
    have hd : K ∈ actualRowLocalGraphOverlapDomain c a := hT ▸ hK
    exact ⟨actualRowLocalGraphOverlap_symm_apply a c K hK,actualRowLocalGraphOverlap_change_leftInv c a hd⟩

#print axioms literal_local_graph_overlap
end CannasHarness.Smooth.HW20ActualRowGrassmannGraphOverlapRaw
