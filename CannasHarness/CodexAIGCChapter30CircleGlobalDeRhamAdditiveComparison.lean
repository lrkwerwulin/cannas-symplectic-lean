import CannasHarness.CodexAIGCChapter30CircleGlobalTotalH2Group
import CannasHarness.CodexAIGCChapter30CircleGlobalDeRhamComparison

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]

/-- The actual fixed-cover curvature representatives add componentwise,
modulo the true overlap relation. -/
theorem fixedCoverCurvature_add {ι : Type*} {U : ι → Set B}
    (hU : ∀ i, IsOpen (U i))
    (a b : Form E B 2) (ha : a.IsSmooth) (hb : b.IsSmooth) (hab : (a+b).IsSmooth)
    (hda : a.exteriorDerivative = 0) (hdb : b.exteriorDerivative = 0)
    (hdab : (a+b).exteriorDerivative = 0) :
    Quotient.mk (totalTwoSetoid (E := E) hU) (curvatureTotal hU (a+b) hab hdab) =
    Quotient.mk (totalTwoSetoid (E := E) hU) (curvatureTotal hU a ha hda) +
    Quotient.mk (totalTwoSetoid (E := E) hU) (curvatureTotal hU b hb hdb) := by
  rw [fixedCoverTotalH2_add_mk]
  apply Quotient.sound
  apply TotalTwo.OverlapEq.rel hU
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro i j x
    change (0 : Form E B 1) x = (0 : Form E B 1) x + (0 : Form E B 1) x
    rw [Pi.zero_apply,zero_add]
  · intro i j l x
    change (0 : Form E B 0) x = (0 : Form E B 0) x + (0 : Form E B 0) x
    rw [Pi.zero_apply,zero_add]

theorem globalCurvatureTotal_add
    (a b : Form E B 2) (ha : a.IsSmooth) (hb : b.IsSmooth) (hab : (a+b).IsSmooth)
    (hda : a.exteriorDerivative = 0) (hdb : b.exteriorDerivative = 0)
    (hdab : (a+b).exteriorDerivative = 0) :
    globalCurvatureTotal (a+b) hab hdab = globalCurvatureTotal a ha hda + globalCurvatureTotal b hb hdb := by
  let A : PointOpenCover B := ⟨fun _ => univ, fun _ => isOpen_univ, fun _ => mem_univ _⟩
  change globalTotalH2OfCover A (Quotient.mk _ (curvatureTotal A.isOpen_opens (a+b) hab hdab)) =
    globalTotalH2Add (globalTotalH2OfCover A (Quotient.mk _ (curvatureTotal A.isOpen_opens a ha hda)))
      (globalTotalH2OfCover A (Quotient.mk _ (curvatureTotal A.isOpen_opens b hb hdb)))
  rw [globalTotalH2Add_sameCover, fixedCoverCurvature_add A.isOpen_opens a b ha hb hab hda hdb hdab]

/-- The original ordinary augmentation, on its actual Submodule quotient, preserves addition. -/
theorem deRhamH2ToGlobalTotal_add (x y : DeRhamCohomology E B (univ : Set B) 2) :
    deRhamH2ToGlobalTotal (x+y) = deRhamH2ToGlobalTotal x + deRhamH2ToGlobalTotal y := by
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      have ha := (mem_globalDeRhamCocycles_iff a.val).mp a.property
      have hb := (mem_globalDeRhamCocycles_iff b.val).mp b.property
      have hab := (mem_globalDeRhamCocycles_iff (a+b).val).mp (a+b).property
      exact globalCurvatureTotal_add a.val b.val ha.1 hb.1 hab.1 ha.2 hb.2 hab.2

theorem deRhamH2ToGlobalTotal_zero :
    deRhamH2ToGlobalTotal (0 : DeRhamCohomology E B (univ : Set B) 2) = 0 := by
  have h := deRhamH2ToGlobalTotal_add (0 : DeRhamCohomology E B (univ : Set B) 2) 0
  rw [zero_add] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

def deRhamH2ToGlobalTotalAddHom :
    DeRhamCohomology E B (univ : Set B) 2 →+ GlobalTotalH2 (E := E) (B := B) where
  toFun := deRhamH2ToGlobalTotal
  map_zero' := deRhamH2ToGlobalTotal_zero
  map_add' := deRhamH2ToGlobalTotal_add

variable [FiniteDimensional ℝ E] [T2Space B] [SigmaCompactSpace B]

/-- Additive equivalence for the independently defined group operations of both quotients. -/
def deRhamH2AddEquivGlobalTotalH2 :
    DeRhamCohomology E B (univ : Set B) 2 ≃+ GlobalTotalH2 (E := E) (B := B) :=
  AddEquiv.ofBijective (deRhamH2ToGlobalTotalAddHom (E := E) (B := B))
    ⟨deRhamH2ToGlobalTotal_injective, deRhamH2ToGlobalTotal_surjective⟩

theorem deRhamH2AddEquivGlobalTotalH2_toEquiv :
    (deRhamH2AddEquivGlobalTotalH2 (E := E) (B := B)).toEquiv = deRhamH2EquivGlobalTotalH2 :=
  rfl

#print axioms fixedCoverCurvature_add
#print axioms globalCurvatureTotal_add
#print axioms deRhamH2ToGlobalTotal_add
#print axioms deRhamH2ToGlobalTotalAddHom
#print axioms deRhamH2AddEquivGlobalTotalH2
#print axioms deRhamH2AddEquivGlobalTotalH2_toEquiv
end CannasHarness.Smooth.Ch30Chern
