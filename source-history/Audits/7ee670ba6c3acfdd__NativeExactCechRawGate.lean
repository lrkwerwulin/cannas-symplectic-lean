import CannasHarness.Chapter07NativeRelativeTimeOverlapDescent

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Chapter07NativeExactCechRawGate
open Chapter07ActualFiniteCechPrimitiveChoice Chapter07ActualSmoothOverlapCorrection
open Chapter07NativeDeRhamCechCompatibility Chapter07NativeRelativeTimeOverlapDescent
variable {ι E X : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/- Independent raw client expands the de Rham equations and retains only
pointwise existence of the global primitive. The constructed output has all
three simultaneously: joint smoothness, unchanged actual spatial derivative,
and exact original Čech equation. -/
theorem literal_native_exact_overlap_descent
    (U : ι→Set E) (hU : ∀i,IsOpen (U i)) (hCv : ∀i,Convex ℝ (U i))
    (s : Set X) (A : ι→X×E→E→L[ℝ]ℝ) (F : ι→ι→X×E→ℝ)
    (hA : ∀i,ContDiffOn ℝ ∞ (A i) (s×ˢU i))
    (hF : ∀i j,ContDiffOn ℝ ∞ (F i j) (s×ˢ(U i∩U j)))
    (hDF : ∀i j t,t∈s→∀x,x∈U i∩U j→
      HasFDerivAt (fun y=>F i j (t,y)) (A j (t,x)-A i (t,x)) x)
    (omega : X→E→E→E→ℝ)
    (hDA : ∀t∈s,∀i x,x∈U i→∀u v,
      fderiv ℝ (fun y=>A i (t,y)) x u v-
        fderiv ℝ (fun y=>A i (t,y)) x v u=omega t x u v)
    (hExact : ∀t∈s,∃L : E→E→L[ℝ]ℝ,
      DifferentiableOn ℝ L (⋃i,U i) ∧∀x∈⋃i,U i,∀u v,
      fderiv ℝ L x u v-fderiv ℝ L x v u=omega t x u v) :
    ∃G : Edge U→X×E→ℝ,
      (∀e : Edge U,ContDiffOn ℝ ∞ (G e) (s×ˢ(U e.1.1∩U e.1.2))) ∧
      (∀e : Edge U,∀t∈s,∀x∈U e.1.1∩U e.1.2,
        HasFDerivAt (fun y=>G e (t,y)) (A e.1.2 (t,x)-A e.1.1 (t,x)) x) ∧
      ∀t∈s,∀q : Triangle U,∀x∈U q.1.1∩U q.1.2.1∩U q.1.2.2,
        G (face12 U q) (t,x)-G (face02 U q) (t,x)+G (face01 U q) (t,x)=0 := by
  exact exists_jointly_smooth_overlap_descent U hU hCv s A F hA hF hDF omega hDA hExact

#print axioms literal_native_exact_overlap_descent
#print axioms CannasHarness.Chapter07ActualOverlapDifferentialObstruction.obstruction_eq_at
#print axioms CannasHarness.Chapter07ActualPointwiseCechCompatibility.actual_obstruction_compatible
#print axioms exists_jointly_smooth_overlap_descent
end CannasHarness.Chapter07NativeExactCechRawGate
