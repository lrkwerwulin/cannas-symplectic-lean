import CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid
import CannasHarness.Chapter28ActualFiniteChartTransportRecursion
import CannasHarness.Chapter28ActualRelativePhaseConnectionSegmentTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence
open CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid
open CannasHarness.Chapter28ActualFiniteChartTransportRecursion
open CannasHarness.Chapter28ActualRelativePhaseConnectionSegmentTransport
open CannasHarness.Chapter28ActualRelativeMomentTorusConnection
variable {E I K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualRadialGridSegmentIn (S : Set E) (U : I→Set E) (p q : E) (m l : ℕ) (i : I) : Prop :=
  MapsTo (actualMomentRadialPath p q)
    (Icc (actualMomentGridTime m l) (actualMomentGridTime m (l+1))) (S∩U i)

theorem actualMomentGridTime_nondecreasing (m l : ℕ) :
    actualMomentGridTime m l≤actualMomentGridTime m (l+1) :=
  div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ l) (Nat.cast_nonneg m)

theorem actualMomentGridTime_zero (m : ℕ) : actualMomentGridTime m 0=0 := by
  simp [actualMomentGridTime]

theorem actualMomentGridTime_end (m : ℕ) (hm : 0<m) : actualMomentGridTime m m=1 := by
  exact div_self (by exact_mod_cast hm.ne')

theorem actualRadialGridPoint_zero (p q : E) (m : ℕ) :
    actualMomentRadialPath p q (actualMomentGridTime m 0)=p := by
  rw [actualMomentGridTime_zero]
  simp [actualMomentRadialPath]

theorem actualRadialGridPoint_end (p q : E) (m : ℕ) (hm : 0<m) :
    actualMomentRadialPath p q (actualMomentGridTime m m)=q := by
  rw [actualMomentGridTime_end m hm]
  simp [actualMomentRadialPath]

theorem actualRadialGridSegmentIn.left {S : Set E} {U : I→Set E} {p q : E} {m l : ℕ} {i : I}
    (h : actualRadialGridSegmentIn S U p q m l i) :
    actualMomentRadialPath p q (actualMomentGridTime m l)∈S∩U i :=
  h (left_mem_Icc.mpr (actualMomentGridTime_nondecreasing m l))

theorem actualRadialGridSegmentIn.right {S : Set E} {U : I→Set E} {p q : E} {m l : ℕ} {i : I}
    (h : actualRadialGridSegmentIn S U p q m l i) :
    actualMomentRadialPath p q (actualMomentGridTime m (l+1))∈S∩U i :=
  h (right_mem_Icc.mpr (actualMomentGridTime_nondecreasing m l))

/-- Actual period-one phase transported through the actual original
charts on the fixed literal radial grid. -/
def actualRadialConnectionPhase (g : I→I→E→K→Circle) (A : K→I→E→(E→L[ℝ]ℝ))
    (p q : E) (m : ℕ) (start : I) (L : ℕ→I) : K→Circle :=
  actualFiniteChartTransport (fun k i j=>g i j (actualMomentRadialPath p q (actualMomentGridTime m k)))
    (fun k i l=>actualRelativeConnectionTransport (A l i) p (q-p)
      (actualMomentGridTime m k) (actualMomentGridTime m (k+1))) start L m

/-- Apply the finite recursion to actual native relative forms.
Any rechoice of valid labels is covered, and the result changes by
exactly the original transition at the literal endpoint. -/
theorem actualRadialConnectionPhase_compare
    (S : Set E) (hS : UniqueDiffOn ℝ S) (U : I→Set E) (hU : ∀i,IsOpen (U i))
    (g : I→I→E→K→Circle)
    (hg : ∀ i j l,ContDiffOn ℝ ∞ (fun x=>(g i j x l:ℂ)) ((S∩U i)∩U j))
    (hG : ∀ k i j x,x∈S → x∈U k → x∈U i → x∈U j → g k i x*g i j x=g k j x)
    (A : K→I→E→(E→L[ℝ]ℝ))
    (hA : ∀ l i,ContDiffOn ℝ ∞ (A l i) (S∩U i))
    (hCh : ∀ l i j x,x∈(S∩U i)∩U j→A l j x-A l i x=actualPhaseTransitionDifferential S g l i j x)
    (p q : E) (m : ℕ) (hm : 0<m) (start : I) (hp : p∈S∩U start)
    (L L' : ℕ→I) (hL : ∀ k<m,actualRadialGridSegmentIn S U p q m k (L k))
    (hL' : ∀ k<m,actualRadialGridSegmentIn S U p q m k (L' k))
    (hEnd : q∈S∩U (L m)) (hEnd' : q∈S∩U (L' m)) :
    actualRadialConnectionPhase g A p q m start L'=
      g (L m) (L' m) q*actualRadialConnectionPhase g A p q m start L := by
  let P (k:ℕ) := actualMomentRadialPath p q (actualMomentGridTime m k)
  have hVert (Z:ℕ→I) (hZ:∀k<m,actualRadialGridSegmentIn S U p q m k (Z k))
      (hEndZ:q∈S∩U (Z m)) (k:ℕ) (hk:k≤m) : P k∈S∩U (Z k) := by
    rcases hk.eq_or_lt with he|hlt
    · subst k
      change actualMomentRadialPath p q (actualMomentGridTime m m)∈_
      rwa [actualRadialGridPoint_end p q m hm]
    · exact (hZ k hlt).left
  have hP0 : P 0=p := actualRadialGridPoint_zero p q m
  have hPm : P m=q := actualRadialGridPoint_end p q m hm
  have hL0 := (hL 0 hm).left
  have hL'0 := (hL' 0 hm).left
  change P 0∈S∩U (L 0) at hL0
  change P 0∈S∩U (L' 0) at hL'0
  unfold actualRadialConnectionPhase
  conv_rhs => arg 1; rw [←hPm]
  apply actualFiniteChartTransport_compare
  · change g start (L 0) (P 0)*g (L 0) (L' 0) (P 0)=g start (L' 0) (P 0)
    rw [hP0] at hL0 hL'0 ⊢
    exact hG start (L 0) (L' 0) p hp.1 hp.2 hL0.2 hL'0.2
  · intro k hk
    funext l
    let γ := actualMomentAffinePath p (q-p)
    have hSeg : MapsTo γ (Icc (actualMomentGridTime m k) (actualMomentGridTime m (k+1)))
        ((S∩U (L k))∩U (L' k)) := by
      intro t ht
      exact ⟨(hL k hk) ht,((hL' k hk) ht).2⟩
    exact actualRelativeConnectionTransport_change_chart S (U (L k)) (U (L' k)) hS
      (hU (L k)) (hU (L' k)) (fun x=>g (L k) (L' k) x l) (hg _ _ l)
      (A l (L k)) (A l (L' k)) (hA l (L k)) (hCh l (L k) (L' k)) p (q-p)
      (actualMomentGridTime_nondecreasing m k) hSeg
  · intro k hk
    have hA1 := (hL k hk).right
    have hB1 := (hL' k hk).right
    have hB2 := hVert L' hL' hEnd' (k+1) (Nat.succ_le_of_lt hk)
    exact hG (L k) (L' k) (L' (k+1)) (P (k+1)) hA1.1 hA1.2 hB1.2 hB2.2
  · intro k hk
    have hA1 := (hL k hk).right
    have hA2 := hVert L hL hEnd (k+1) (Nat.succ_le_of_lt hk)
    have hB2 := hVert L' hL' hEnd' (k+1) (Nat.succ_le_of_lt hk)
    exact hG (L k) (L (k+1)) (L' (k+1)) (P (k+1)) hA1.1 hA1.2 hA2.2 hB2.2

end CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence
