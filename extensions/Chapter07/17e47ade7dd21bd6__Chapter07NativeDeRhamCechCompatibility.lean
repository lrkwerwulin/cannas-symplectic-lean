import CannasHarness.Chapter07ActualSmoothOverlapCorrection
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Chapter07NativeDeRhamCechCompatibility
open Chapter07ActualFiniteCechPrimitiveChoice Chapter07ActualOverlapDifferentialObstruction
open Chapter07ActualPointwiseCechCompatibility Chapter07ActualSmoothOverlapCorrection
variable {ι E X : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/- The literal antisymmetrized Fréchet derivative of a native one-form.
This is not an abstract supplied cohomology relation. -/
def exteriorOne (a : E→E→L[ℝ]ℝ) (x u v : E) : ℝ :=
  fderiv ℝ a x u v-fderiv ℝ a x v u

/- Actual global exactness of the two-form, and actual local primitives on
convex chart domains, imply finite Čech compatibility. The local scalar
comparison potentials are constructed by the official Poincaré lemma.
Only pointwise global primitives are used; no smooth choice is assumed. -/
omit [Fintype ι] in
theorem exact_twoform_gives_comparison_potentials
    (U : ι→Set E) (hU : ∀i,IsOpen (U i)) (hCv : ∀i,Convex ℝ (U i))
    (A : ι→X×E→E→L[ℝ]ℝ) (s : Set X)
    (hA : ∀i,ContDiffOn ℝ ∞ (A i) (s×ˢU i))
    (Ω : X→E→E→E→ℝ)
    (hLocal : ∀t∈s,∀i x,x∈U i→∀u v,
      exteriorOne (fun y=>A i (t,y)) x u v=Ω t x u v)
    (hExact : ∀t∈s,∃L : E→E→L[ℝ]ℝ,
      DifferentiableOn ℝ L (⋃i,U i) ∧
      ∀x∈⋃i,U i,∀u v,exteriorOne L x u v=Ω t x u v) :
    ∀t∈s,∃ L : E→E→L[ℝ]ℝ,∃ h : ι→E→ℝ,
      ∀i x,x∈U i→HasFDerivAt (h i) (A i (t,x)-L x) x := by
  intro t ht
  obtain ⟨L,hLd,hLe⟩:=hExact t ht
  have hAi (i : ι) : ContDiffOn ℝ ∞ (fun y=>A i (t,y)) (U i) :=
    (hA i).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy=>⟨ht,hy⟩)
  have hPot (i : ι) : ∃h : E→ℝ,∀x∈U i,
      HasFDerivAt h (A i (t,x)-L x) x := by
    let a : E→E→L[ℝ]ℝ := fun x=>A i (t,x)-L x
    have hLdi : DifferentiableOn ℝ L (U i) := hLd.mono (subset_iUnion U i)
    have hAdi : DifferentiableOn ℝ (fun y=>A i (t,y)) (U i) :=
      (hAi i).differentiableOn (by simp)
    have hsym (x : E) (hx : x∈U i) (u v : E) :
        fderiv ℝ a x u v=fderiv ℝ a x v u := by
      have h := (hLocal t ht i x hx u v).trans (hLe x (mem_iUnion_of_mem i hx) u v).symm
      dsimp only [a]
      rw [fderiv_fun_sub (hAdi.differentiableAt ((hU i).mem_nhds hx))
        (hLdi.differentiableAt ((hU i).mem_nhds hx))]
      simp only [sub_apply]
      dsimp only [exteriorOne] at h
      linear_combination h
    exact (hCv i).exists_forall_hasFDerivAt_of_fderiv_symmetric (hU i)
      (hAdi.sub hLdi) hsym
  choose h hh using hPot
  exact ⟨L,h,hh⟩

/- Native de Rham-to-Čech half of parametric primitive descent on an actual
finite convex cover. This combines true spatial derivatives, original
pointwise exact two-forms, and constructed finite-dimensional smooth correction.
No compatibility constants, local scalar comparison potentials, or smooth
global primitive are inputs. The final global one-form is not yet claimed. -/
theorem smooth_overlap_correction_of_exact_twoform
    (U : ι→Set E) (hU : ∀i,IsOpen (U i)) (hCv : ∀i,Convex ℝ (U i))
    (F : ι→ι→X×E→ℝ) (A : ι→X×E→E→L[ℝ]ℝ)
    (hD : ∀i j t x,x∈U i∩U j→
      HasFDerivAt (fun y=>F i j (t,y)) (A j (t,x)-A i (t,x)) x)
    (s : Set X) (hF : ∀i j,ContDiffOn ℝ ∞ (F i j) (s×ˢ(U i∩U j)))
    (hA : ∀i,ContDiffOn ℝ ∞ (A i) (s×ˢU i))
    (Ω : X→E→E→E→ℝ)
    (hLocal : ∀t∈s,∀i x,x∈U i→∀u v,
      exteriorOne (fun y=>A i (t,y)) x u v=Ω t x u v)
    (hExact : ∀t∈s,∃L : E→E→L[ℝ]ℝ,
      DifferentiableOn ℝ L (⋃i,U i) ∧
      ∀x∈⋃i,U i,∀u v,exteriorOne L x u v=Ω t x u v) :
    (∀e : Edge U,ContDiffOn ℝ ∞ (correctedOverlap U F e) (s×ˢ(U e.1.1∩U e.1.2))) ∧
    ∀t∈s,∀q : Triangle U,∀x∈U q.1.1∩U q.1.2.1∩U q.1.2.2,
      correctedOverlap U F (face12 U q) (t,x)-correctedOverlap U F (face02 U q) (t,x)+
        correctedOverlap U F (face01 U q) (t,x)=0 :=
  smooth_corrected_overlaps U hU
    (fun e=>((hCv e.1.1).inter (hCv e.1.2)).isPreconnected)
    (fun q=>(((hCv q.1.1).inter (hCv q.1.2.1)).inter (hCv q.1.2.2)).isPreconnected)
    F A hD s hF (exact_twoform_gives_comparison_potentials U hU hCv A s hA Ω hLocal hExact)

#print axioms exact_twoform_gives_comparison_potentials
#print axioms smooth_overlap_correction_of_exact_twoform
end CannasHarness.Chapter07NativeDeRhamCechCompatibility
