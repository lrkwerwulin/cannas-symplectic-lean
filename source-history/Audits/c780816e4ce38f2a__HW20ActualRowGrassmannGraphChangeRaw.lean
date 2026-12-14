import CannasHarness.HW20ActualRowGrassmannGraphChangeAnalytic

/-! Independently expand the true ordered row and column changes on
the existing original class overlap, along with both analytic bases. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped Matrix Matrix.Norms.Elementwise

namespace CannasHarness.Smooth.HW20ActualRowGrassmannGraphChangeRaw

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowGrassmannGraph
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphChange
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphChangeAnalytic

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "Jidx" => ActualRowComplementIndex ι κ
local notation "W" => Matrix ι Jidx ℂ
local notation "V" => Matrix Jidx ι ℂ

theorem literal_graph_change_and_analyticity (A C : Z) (q : Q)
    (hA : q ∈ actualRowGraphOrbitWindow A) (hC : q ∈ actualRowGraphOrbitWindow C) :
    let JA := actualRowComplementColumns A
    let JC := actualRowComplementColumns C
    let K := actualRowGraphOrbitParameter A ⟨q,hA⟩
    let L := Kᴴ
    let f : W → W := fun X ↦ ((A.val + X * JAᴴ) * C.valᴴ)⁻¹ * ((A.val + X * JAᴴ) * JC)
    let g : V → V := fun Y ↦ (JCᴴ * (A.valᴴ + JA * Y)) * (C.val * (A.valᴴ + JA * Y))⁻¹
    ((A.val + K * JAᴴ) * C.valᴴ).det ≠ 0 ∧
      (C.val * (A.valᴴ + JA * L)).det ≠ 0 ∧
      actualRowGraphOrbitParameter C ⟨q,hC⟩ = f K ∧
      (actualRowGraphOrbitParameter C ⟨q,hC⟩)ᴴ = g L ∧
      AnalyticAt ℂ f K ∧ AnalyticAt ℝ f K ∧
      AnalyticAt ℂ g L ∧ AnalyticAt ℝ g L := by
  dsimp only
  let K := actualRowGraphOrbitParameter A ⟨q,hA⟩
  have hK : K ∈ actualRowGraphChangeDomain A C :=
    (actualRowGraphOrbitWindow_change_iff A C q hA).mp hC
  have hL : Kᴴ ∈ actualColumnGraphChangeDomain A C :=
    (actualColumnGraphChangeDomain_adjoint A C K).mpr hK
  have hD : (C.val * (A.valᴴ + actualRowComplementColumns A * Kᴴ)).det ≠ 0 := by
    change (actualColumnChangePivot A C Kᴴ).det ≠ 0 at hL
    rwa [actualColumnChangePivot_formula] at hL
  have he : (actualColumnGraphChange A C : V → V) = fun Y ↦
      ((actualRowComplementColumns C)ᴴ * (A.valᴴ + actualRowComplementColumns A * Y)) *
        (C.val * (A.valᴴ + actualRowComplementColumns A * Y))⁻¹ := by
    funext Y
    rw [actualColumnGraphChange,actualColumnChangePivot_formula,actualColumnChangeNumerator_formula]
  refine ⟨hK,hD,actualRowGraphOrbitParameter_change A C q hA hC,?_,
    actualRowGraphChange_complexAnalytic A C K hK,
    actualRowGraphChange_realAnalytic A C K hK,?_,?_⟩
  · exact (actualColumnGraphOrbitParameter_change A C q hA hC).trans (congrFun he Kᴴ)
  · exact he ▸ (actualColumnGraphChange_complexAnalytic A C Kᴴ hL)
  · exact he ▸ (actualColumnGraphChange_realAnalytic A C Kᴴ hL)

#print axioms literal_graph_change_and_analyticity
end CannasHarness.Smooth.HW20ActualRowGrassmannGraphChangeRaw
