import CannasHarness.CodexAIGCChapter30CircleIntegralToTotal
import CannasHarness.CodexAIGCChapter30CircleGlobalTotalH2Group
import CannasHarness.CodexAIGCChapter30GlobalCechAddGroup

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
  {U : ι → Set B}

/-- On actual integral cocycles, realification respects coefficient addition. -/
theorem fixedIntegralToTotal_add (hU : ∀ i, IsOpen (U i)) (a b : FixedCoverCechClasses U) :
    fixedIntegralToTotal (E := E) hU (fixedCechAdd a b) =
      fixedIntegralToTotal hU a + fixedIntegralToTotal hU b := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      change Quotient.mk (totalTwoSetoid (E := E) hU) (integralCechTotal hU (addCocycle a b)) =
        Quotient.mk (totalTwoSetoid (E := E) hU) (integralCechTotal hU a) +
        Quotient.mk (totalTwoSetoid (E := E) hU) (integralCechTotal hU b)
      rw [fixedCoverTotalH2_add_mk]
      apply Quotient.sound
      apply TotalTwo.OverlapEq.rel hU
      refine ⟨?_,?_,?_⟩
      · intro i x
        change (0 : Form E B 2) x = (0 : Form E B 2) x + (0 : Form E B 2) x
        rw [Pi.zero_apply,zero_add]
      · intro i j x
        change (0 : Form E B 1) x = (0 : Form E B 1) x + (0 : Form E B 1) x
        rw [Pi.zero_apply,zero_add]
      · intro i j k x
        apply ContinuousAlternatingMap.ext
        intro v
        change ((↑(a.coeff i j k x + b.coeff i j k x) : ℝ)) =
          (↑(a.coeff i j k x) : ℝ) + ↑(b.coeff i j k x)
        exact Int.cast_add _ _

/-- The existing integral Čech global quotient map respects the independently
defined global addition, calculated on the genuine intersection cover. -/
theorem globalIntegralToTotal_add (x y : GlobalCechTwo B) :
    globalIntegralToTotal (E := E) (x+y) =
      globalIntegralToTotal x + globalIntegralToTotal y := by
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      let W := a.1.inter b.1
      let r := a.1.left b.1
      let s := a.1.right b.1
      change globalTotalH2OfCover W
        (fixedIntegralToTotal W.isOpen_opens (fixedCechAdd (r.classes a.2) (s.classes b.2))) =
        globalTotalH2Add
          (globalTotalH2OfCover a.1 (fixedIntegralToTotal a.1.isOpen_opens a.2))
          (globalTotalH2OfCover b.1 (fixedIntegralToTotal b.1.isOpen_opens b.2))
      rw [globalTotalH2Add_ofCover a.1 b.1 W (fun _ _ hx => hx.1) (fun _ _ hx => hx.2),
        fixedIntegralToTotal_add]
      change globalTotalH2OfCover W
        (fixedIntegralToTotal W.isOpen_opens (r.classes a.2) +
          fixedIntegralToTotal W.isOpen_opens (s.classes b.2)) =
        globalTotalH2OfCover W
          (r.totalH2 a.1.isOpen_opens W.isOpen_opens (fixedIntegralToTotal a.1.isOpen_opens a.2) +
            s.totalH2 b.1.isOpen_opens W.isOpen_opens (fixedIntegralToTotal b.1.isOpen_opens b.2))
      rw [fixedIntegralToTotal_refine, fixedIntegralToTotal_refine]

/-- Realification of actual integral Čech cohomology into actual total H², additively. -/
def globalIntegralToTotalAddHom : GlobalCechTwo B →+ GlobalTotalH2 (E := E) (B := B) where
  toFun := globalIntegralToTotal
  map_zero' := by
    have h := globalIntegralToTotal_add (E := E) (0 : GlobalCechTwo B) 0
    rw [zero_add] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  map_add' := globalIntegralToTotal_add

#print axioms fixedIntegralToTotal_add
#print axioms globalIntegralToTotal_add
#print axioms globalIntegralToTotalAddHom
end CannasHarness.Smooth.Ch30Chern
