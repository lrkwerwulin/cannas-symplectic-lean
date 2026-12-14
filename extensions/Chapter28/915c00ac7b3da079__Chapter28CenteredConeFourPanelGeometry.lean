import CannasHarness.Chapter28FinitePolyhedralUnionCone
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1050000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28CenteredConeFourPanelGeometry
open CannasHarness.Chapter28FinitePolyhedralUnionCone

abbrev Plane := ℝ × ℝ

inductive Panel where
  | top | lowerBand | upperBand | bottom
  deriving DecidableEq

instance : Fintype Panel where
  elems := {.top,.lowerBand,.upperBand,.bottom}
  complete i := by cases i <;> simp

inductive Tile where
  | left | middle | right
  deriving DecidableEq

instance : Fintype Tile where
  elems := {.left,.middle,.right}
  complete i := by cases i <;> simp

def rectangle (a b c d : ℝ) : Set Plane := Icc a b ×ˢ Icc c d

def square : Set Plane := rectangle (-1) 1 (-1) 1

def upper : Set Plane := rectangle (-1) 1 0 1

def lower : Set Plane := rectangle (-1) 1 (-1) 0

private def lowLeft := rectangle (-1) (-(1/2)) (-1) 0
private def lowMid := rectangle (-1) 1 (-1) (-(1/2))
private def lowRight := rectangle (1/2) 1 (-1) 0
private def upLeft := rectangle (-1) (-(1/2)) 0 1
private def upMid := rectangle (-1) 1 (1/2) 1
private def upRight := rectangle (1/2) 1 0 1

def panelBase : Panel → Set Plane
  | .top => upper
  | .lowerBand => (lowLeft ∪ lowMid) ∪ lowRight
  | .upperBand => (upLeft ∪ upMid) ∪ upRight
  | .bottom => lower

def tileBox : Panel → Tile → ℝ × ℝ × ℝ × ℝ
  | .top, _ => (-1,1,0,1)
  | .bottom, _ => (-1,1,-1,0)
  | .lowerBand, .left => (-1,-(1/2),-1,0)
  | .lowerBand, .middle => (-1,1,-1,-(1/2))
  | .lowerBand, .right => (1/2,1,-1,0)
  | .upperBand, .left => (-1,-(1/2),0,1)
  | .upperBand, .middle => (-1,1,1/2,1)
  | .upperBand, .right => (1/2,1,0,1)

def tileRectangle (i : Panel) (j : Tile) : Set Plane :=
  let b := tileBox i j
  rectangle b.1 b.2.1 b.2.2.1 b.2.2.2

private theorem exists_tiles (s : Tile → Prop) :
    (∃ j, s j) ↔ (s .left ∨ s .middle) ∨ s .right := by
  constructor
  · rintro ⟨j,hj⟩
    cases j with
    | left => exact Or.inl (Or.inl hj)
    | middle => exact Or.inl (Or.inr hj)
    | right => exact Or.inr hj
  · rintro ((hl | hm) | hr)
    · exact ⟨.left,hl⟩
    · exact ⟨.middle,hm⟩
    · exact ⟨.right,hr⟩

theorem panelBase_eq_tileUnion (i : Panel) : panelBase i = ⋃ j : Tile, tileRectangle i j := by
  ext p
  rw [mem_iUnion,exists_tiles]
  cases i <;> simp [panelBase,tileRectangle,tileBox,upper,lower,lowLeft,lowMid,lowRight,upLeft,upMid,upRight]

def rectangleNormal (i : Bool × Bool) : Plane →L[ℝ] ℝ :=
  if i.1 then (if i.2 then ContinuousLinearMap.fst ℝ ℝ ℝ else -ContinuousLinearMap.fst ℝ ℝ ℝ)
  else (if i.2 then ContinuousLinearMap.snd ℝ ℝ ℝ else -ContinuousLinearMap.snd ℝ ℝ ℝ)

def rectangleBound (a b c d : ℝ) (i : Bool × Bool) : ℝ :=
  if i.1 then (if i.2 then b else -a) else (if i.2 then d else -c)

theorem rectangle_eq_inequalities (a b c d : ℝ) :
    rectangle a b c d = panelHalfspaceCarrier rectangleNormal (rectangleBound a b c d) := by
  ext p
  change (p.1 ∈ Icc a b ∧ p.2 ∈ Icc c d) ↔
    ∀ i : Bool × Bool, rectangleNormal i p ≤ rectangleBound a b c d i
  constructor
  · rintro ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩ ⟨i,j⟩
    cases i <;> cases j
    · simpa [rectangleNormal,rectangleBound] using h₂
    · simpa [rectangleNormal,rectangleBound] using h₃
    · simpa [rectangleNormal,rectangleBound] using h₀
    · simpa [rectangleNormal,rectangleBound] using h₁
  · intro h
    exact ⟨⟨by simpa [rectangleNormal,rectangleBound] using h (true,false),
      by simpa [rectangleNormal,rectangleBound] using h (true,true)⟩,
      ⟨by simpa [rectangleNormal,rectangleBound] using h (false,false),
      by simpa [rectangleNormal,rectangleBound] using h (false,true)⟩⟩

theorem rectangle_compact (a b c d : ℝ) : IsCompact (rectangle a b c d) :=
  isCompact_Icc.prod isCompact_Icc

theorem rectangle_connected {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    IsConnected (rectangle a b c d) :=
  (isConnected_Icc hab).prod (isConnected_Icc hcd)

theorem rectangle_mono {a b c d a' b' c' d' : ℝ}
    (ha : a' ≤ a) (hb : b ≤ b') (hc : c' ≤ c) (hd : d ≤ d') :
    rectangle a b c d ⊆ rectangle a' b' c' d' := by
  rintro p ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩
  exact ⟨⟨ha.trans hx₀,hx₁.trans hb⟩,⟨hc.trans hy₀,hy₁.trans hd⟩⟩

theorem panelBase_compact (i : Panel) : IsCompact (panelBase i) := by
  rw [panelBase_eq_tileUnion]
  exact isCompact_iUnion fun _ => rectangle_compact _ _ _ _

theorem panelBase_connected (i : Panel) : IsConnected (panelBase i) := by
  cases i with
  | top => exact rectangle_connected (by norm_num) (by norm_num)
  | bottom => exact rectangle_connected (by norm_num) (by norm_num)
  | lowerBand =>
    have hL : IsConnected lowLeft := rectangle_connected (by norm_num) (by norm_num)
    have hM : IsConnected lowMid := rectangle_connected (by norm_num) (by norm_num)
    have hR : IsConnected lowRight := rectangle_connected (by norm_num) (by norm_num)
    have hLM : (lowLeft ∩ lowMid).Nonempty := ⟨(-1,-1),by
      norm_num [lowLeft,lowMid,rectangle]⟩
    have hLR : ((lowLeft ∪ lowMid) ∩ lowRight).Nonempty := ⟨(1,-1),by
      exact ⟨Or.inr (by norm_num [lowMid,rectangle]),by norm_num [lowRight,rectangle]⟩⟩
    exact IsConnected.union hLR (IsConnected.union hLM hL hM) hR
  | upperBand =>
    have hL : IsConnected upLeft := rectangle_connected (by norm_num) (by norm_num)
    have hM : IsConnected upMid := rectangle_connected (by norm_num) (by norm_num)
    have hR : IsConnected upRight := rectangle_connected (by norm_num) (by norm_num)
    have hLM : (upLeft ∩ upMid).Nonempty := ⟨(-1,1),by
      norm_num [upLeft,upMid,rectangle]⟩
    have hLR : ((upLeft ∪ upMid) ∩ upRight).Nonempty := ⟨(1,1),by
      exact ⟨Or.inr (by norm_num [upMid,rectangle]),by norm_num [upRight,rectangle]⟩⟩
    exact IsConnected.union hLR (IsConnected.union hLM hL hM) hR

theorem lowerBand_subset_lower : panelBase .lowerBand ⊆ lower :=
  union_subset (union_subset (rectangle_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rectangle_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
    (rectangle_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem upperBand_subset_upper : panelBase .upperBand ⊆ upper :=
  union_subset (union_subset (rectangle_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rectangle_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
    (rectangle_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num))

private theorem upper_subset_square : upper ⊆ square :=
  rectangle_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem lower_subset_square : lower ⊆ square :=
  rectangle_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem panelBase_union_eq_square : (⋃ i : Panel, panelBase i) = square := by
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    cases i with
    | top => exact upper_subset_square hi
    | lowerBand => exact lower_subset_square (lowerBand_subset_lower hi)
    | upperBand => exact upper_subset_square (upperBand_subset_upper hi)
    | bottom => exact lower_subset_square hi
  · rintro ⟨hx,hy⟩
    by_cases h : 0 ≤ p.2
    · exact ⟨.top,hx,h,hy.2⟩
    · exact ⟨.bottom,hx,hy.1,(lt_of_not_ge h).le⟩

theorem square_convex : Convex ℝ square :=
  (convex_Icc (-1:ℝ) 1).prod (convex_Icc (-1:ℝ) 1)

theorem lowerBand_axis {p : Plane} (h : p ∈ panelBase .lowerBand) (hy : p.2 = 0) :
    p.1 ≤ -(1/2) ∨ 1/2 ≤ p.1 := by
  obtain (hl | hm) | hr := h
  · exact Or.inl hl.1.2
  · have h := hm.2.2
    rw [hy] at h
    norm_num at h
  · exact Or.inr hr.1.1

theorem upperBand_axis {p : Plane} (h : p ∈ panelBase .upperBand) (hy : p.2 = 0) :
    p.1 ≤ -(1/2) ∨ 1/2 ≤ p.1 := by
  obtain (hl | hm) | hr := h
  · exact Or.inl hl.1.2
  · have h := hm.2.1
    rw [hy] at h
    norm_num at h
  · exact Or.inr hr.1.1

#print axioms panelBase_eq_tileUnion
#print axioms rectangle_eq_inequalities
#print axioms panelBase_compact
#print axioms panelBase_connected
#print axioms panelBase_union_eq_square
#print axioms square_convex
#print axioms lowerBand_axis
#print axioms upperBand_axis
end CannasHarness.Chapter28CenteredConeFourPanelGeometry
