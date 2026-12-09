import CannasHarness.CodexAIGCChapter30CircleGlobalTotalH2
import CannasHarness.CodexAIGCChapter30CircleCurvatureClosure

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
variable {U : ι → Set B} {V : κ → Set B}

theorem integralCechTotal_related (hU : ∀ i, IsOpen (U i))
    {c c' : IntegerCechTwo U} (h : FixedCoverCechRelation c c') :
    TotalTwo.Rel hU (integralCechTotal (E := E) hU c).val
      (integralCechTotal (E := E) hU c').val := by
  obtain ⟨b,hbs,hbd,hbc⟩ := FixedCoverCechRelation.cast_smooth_coboundary (E := E) hU h
  let w : TotalOne (E := E) U :=
    ⟨fun _ => OverlapForm.zero, fun i j => ⟨functionZeroForm (b i j),
      functionZeroForm_smoothOn (hbs i j)⟩⟩
  refine ⟨w, ?_, ?_, ?_⟩
  have hz := totalD1_zero_self hU (integralCechTotal (E := E) hU c).val
  · intro i x
    exact hz.1 i x
  · intro i j x
    change (0 : Form E B 1) x - 0 = 0 - 0 - (functionZeroForm (b i j)).exteriorDerivative x
    have hO := (hU i).inter (hU j)
    rw [exteriorDerivative_functionZeroForm_at (b i j) (x : B)
      (((hbs i j) x x.property).contMDiffAt (hO.mem_nhds x.property)), hbd i j x]
    simp
  · intro i j k x
    apply ContinuousAlternatingMap.ext
    intro v
    exact hbc i j k x

/-- Realification from integral Čech classes to the actual total complex. -/
def fixedIntegralToTotal (hU : ∀ i, IsOpen (U i)) :
    FixedCoverCechClasses U → FixedCoverTotalH2 (E := E) hU :=
  Quotient.map (integralCechTotal hU) (fun _ _ h => integralCechTotal_related hU h)

theorem fixedIntegralToTotal_refine (r : CechRefinement U V)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) (a : FixedCoverCechClasses U) :
    r.totalH2 hU hV (fixedIntegralToTotal (E := E) hU a) =
      fixedIntegralToTotal hV (r.classes a) := by
  induction a using Quotient.inductionOn with
  | h a => rfl

def globalIntegralToTotal : GlobalCechTwo B → GlobalTotalH2 (E := E) (B := B) :=
  Quotient.map (fun a => ⟨a.1,fixedIntegralToTotal a.1.isOpen_opens a.2⟩)
    (fun a b hab => by
      change GlobalTotalH2Related _ _
      obtain ⟨W,r,s,he⟩ := hab
      refine ⟨W,r,s,?_⟩
      exact (fixedIntegralToTotal_refine r a.1.isOpen_opens W.isOpen_opens a.2).trans
        ((congrArg (fixedIntegralToTotal W.isOpen_opens) he).trans
          (fixedIntegralToTotal_refine s b.1.isOpen_opens W.isOpen_opens b.2).symm))

#print axioms integralCechTotal_related
#print axioms fixedIntegralToTotal_refine
#print axioms globalIntegralToTotal

end CannasHarness.Smooth.Ch30Chern

