import CannasHarness.Chapter07ActualPointwiseCechCompatibility

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Chapter07ActualSmoothOverlapCorrection
open Chapter07ActualFiniteCechPrimitiveChoice Chapter07ActualOverlapDifferentialObstruction
open Chapter07ActualPointwiseCechCompatibility
variable {ι E X : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/- The explicit jointly smooth correction uses the fixed finite matrix,
never a time-dependent choice of the pointwise de Rham witnesses. -/
def correctedOverlap (U : ι→Set E) (F : ι→ι→X×E→ℝ) (e : Edge U) (p : X×E) : ℝ :=
  F e.1.1 e.1.2 p-correction U (obstruction U F p.1) e

/- Native spatial derivatives of the original overlap potentials are
unchanged by the constructed time-only corrections. -/
omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem correctedOverlap_spatial_derivative (U : ι→Set E) (F : ι→ι→X×E→ℝ)
    (A : ι→X×E→E→L[ℝ]ℝ)
    (hD : ∀i j t x,x∈U i∩U j→
      HasFDerivAt (fun y=>F i j (t,y)) (A j (t,x)-A i (t,x)) x)
    (t : X) (e : Edge U) (x : E) (hx : x∈U e.1.1∩U e.1.2) :
    HasFDerivAt (fun y=>correctedOverlap U F e (t,y))
      (A e.1.2 (t,x)-A e.1.1 (t,x)) x := by
  simpa only [correctedOverlap] using
    (hD e.1.1 e.1.2 t x hx).sub_const (correction U (obstruction U F t) e)

/- Genuine joint smooth overlap potentials with the SAME one-form differences
and exact triple cocycle, constructed from only pointwise comparison witnesses.
The output is not assumed and witness time-regularity is unnecessary. -/
theorem smooth_corrected_overlaps (U : ι→Set E) (hU : ∀i,IsOpen (U i))
    (hConnE : ∀e : Edge U,IsPreconnected (U e.1.1∩U e.1.2))
    (hConnT : ∀q : Triangle U,IsPreconnected (U q.1.1∩U q.1.2.1∩U q.1.2.2))
    (F : ι→ι→X×E→ℝ) (A : ι→X×E→E→L[ℝ]ℝ)
    (hD : ∀i j t x,x∈U i∩U j→
      HasFDerivAt (fun y=>F i j (t,y)) (A j (t,x)-A i (t,x)) x)
    (s : Set X) (hF : ∀i j,ContDiffOn ℝ ∞ (F i j) (s×ˢ(U i∩U j)))
    (hex : ∀t∈s,∃ L : E→E→L[ℝ]ℝ,∃ h : ι→E→ℝ,
      ∀i x,x∈U i→HasFDerivAt (h i) (A i (t,x)-L x) x) :
    (∀e : Edge U,ContDiffOn ℝ ∞ (correctedOverlap U F e) (s×ˢ(U e.1.1∩U e.1.2))) ∧
    ∀t∈s,∀q : Triangle U,∀x∈U q.1.1∩U q.1.2.1∩U q.1.2.2,
      correctedOverlap U F (face12 U q) (t,x)-correctedOverlap U F (face02 U q) (t,x)+
        correctedOverlap U F (face01 U q) (t,x)=0 := by
  have hs := smooth_correction_of_pointwise_exact U (obstruction U F)
    (obstruction_smooth U F s hF)
    (actual_obstruction_pointwise_exact U hU hConnE F A hD s hex)
  constructor
  · intro e
    exact (hF e.1.1 e.1.2).sub ((hs.1 e).comp contDiff_fst.contDiffOn (fun _ hp=>hp.1))
  · intro t ht q x hx
    have ho := obstruction_eq_at U hU hConnT F A hD t q x hx
    have hb := hs.2 t ht q
    change (F q.1.2.1 q.1.2.2 (t,x)-correction U (obstruction U F t) (face12 U q))-
      (F q.1.1 q.1.2.2 (t,x)-correction U (obstruction U F t) (face02 U q))+
      (F q.1.1 q.1.2.1 (t,x)-correction U (obstruction U F t) (face01 U q))=0
    linear_combination ho-hb

#print axioms correctedOverlap_spatial_derivative
#print axioms smooth_corrected_overlaps
end CannasHarness.Chapter07ActualSmoothOverlapCorrection
