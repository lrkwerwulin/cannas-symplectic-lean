import CannasHarness.Chapter28ActualBookFiniteActiveCompactSection
import CannasHarness.Chapter28ActualBookVertexInActiveFace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14200000
noncomputable section

open Set Module
namespace CannasHarness.Chapter28ActualBookFiniteActiveExtremeDirection
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookVertexDirectionCone
open CannasHarness.Chapter28ActualBookVertexInActiveFace
open CannasHarness.Chapter28ActualBookFiniteActiveHeight
open CannasHarness.Chapter28ActualBookFiniteActiveCompactSection

variable {n : ℕ} {F : Type}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "C" => actualBookActiveDirectionCone
local notation "H" => actualBookFiniteActiveHeight
local notation "T" => actualBookFiniteActiveSection

/-- A strictly positive test on any actual active finite direction
is detected by a genuine extreme point of its compact height-one
section. Use the already verified square-max vertex proof on the
actual test-maximizing face, not Krein–Milman or a supplied ray list. -/
theorem exists_actualBookActiveSection_extreme_positive {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V)
    (hq : q ∈ bookQ.extremePoints ℝ) (f : V →L[ℝ] ℝ) (d : V)
    (hd : d ∈ C A q) (hfd : 0 < f d) :
    ∃ u ∈ (T A q).extremePoints ℝ, 0 < f u := by
  have hd0 : d ≠ 0 := by
    intro hn
    rw [hn,map_zero] at hfd
    exact (lt_irrefl _) hfd
  let v := (H A q d)⁻¹ • d
  have hv : v ∈ T A q := (actualBookFiniteActiveSection_normalize A q hq hd hd0).1
  have hv0 : 0 < f v := by
    change 0 < f ((H A q d)⁻¹ • d)
    rw [map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr (actualBookFiniteActiveHeight_pos A q hq hd hd0)) hfd
  have hC := actualBookFiniteActiveSection_compact A q hq
  obtain ⟨p,hp,hMax⟩ := hC.exists_isMaxOn ⟨v,hv⟩ f.continuous.continuousOn
  have hMaxPos : 0 < f p := hv0.trans_le ((isMaxOn_iff.mp hMax) v hv)
  let U : Set V := T A q ∩ {x | f x = f p}
  have hU : IsCompact U := hC.inter_right (isClosed_eq f.continuous continuous_const)
  have hEx : IsExtreme ℝ (T A q) U := by
    refine ⟨inter_subset_left,?_⟩
    rintro x hx y hy z hz ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨hx,?_⟩
    have h : f (a • x + b • y) = f p := hz.2
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    by_contra hn
    have hX := mul_lt_mul_of_pos_left (lt_of_le_of_ne ((isMaxOn_iff.mp hMax) x hx) hn) ha
    have hY := mul_le_mul_of_nonneg_left ((isMaxOn_iff.mp hMax) y hy) hb.le
    have hlt : a*f x + b*f y < f p := calc
      _ < a*f p + b*f p := add_lt_add_of_lt_of_le hX hY
      _ = _ := by rw [←add_mul,hab,one_mul]
    exact hlt.ne h
  obtain ⟨u,hu⟩ := exists_extremePoint_of_actualBookCompact U hU ⟨p,hp,rfl⟩
  exact ⟨u,hEx.extremePoints_subset_extremePoints hu, (extremePoints_subset hu).2.symm ▸ hMaxPos⟩

#print axioms exists_actualBookActiveSection_extreme_positive
end CannasHarness.Chapter28ActualBookFiniteActiveExtremeDirection
