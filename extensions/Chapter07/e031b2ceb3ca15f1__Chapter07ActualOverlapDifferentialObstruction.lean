import CannasHarness.Chapter07ActualFiniteCechPrimitiveChoice
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Chapter07ActualOverlapDifferentialObstruction
open Chapter07ActualFiniteCechPrimitiveChoice
variable {ι E X : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/- Fixed actual points of nonempty intersections, independent of time. -/
def edgePoint (U : ι→Set E) (e : Edge U) : E := e.2.choose
def trianglePoint (U : ι→Set E) (t : Triangle U) : E := t.2.choose

omit [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem edgePoint_mem (U : ι→Set E) (e : Edge U) :
    edgePoint U e∈U e.1.1∩U e.1.2 := e.2.choose_spec

omit [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem trianglePoint_mem (U : ι→Set E) (t : Triangle U) :
    trianglePoint U t∈U t.1.1∩U t.1.2.1∩U t.1.2.2 := t.2.choose_spec

/- The actual triple-overlap defect, evaluated at one fixed point. -/
def obstruction (U : ι→Set E) (F : ι→ι→X×E→ℝ) (t : X) (q : Triangle U) : ℝ :=
  F q.1.2.1 q.1.2.2 (t,trianglePoint U q)-
    F q.1.1 q.1.2.2 (t,trianglePoint U q)+F q.1.1 q.1.2.1 (t,trianglePoint U q)

/- Joint smoothness gives genuine smooth time-dependent obstruction constants.
The sampling points are chosen once from the actual fixed cover. -/
omit [Fintype ι] in
theorem obstruction_smooth (U : ι→Set E) (F : ι→ι→X×E→ℝ) (s : Set X)
    (hF : ∀i j,ContDiffOn ℝ ∞ (F i j) (s×ˢ(U i∩U j))) (q : Triangle U) :
    ContDiffOn ℝ ∞ (fun t=>obstruction U F t q) s := by
  have hq := trianglePoint_mem U q
  have hmap : ContDiff ℝ ∞ (fun t : X=>(t,trianglePoint U q)) :=
    contDiff_id.prodMk contDiff_const
  have h01 := (hF q.1.1 q.1.2.1).comp hmap.contDiffOn (fun t ht=>⟨ht,hq.1⟩)
  have h02 := (hF q.1.1 q.1.2.2).comp hmap.contDiffOn (fun t ht=>⟨ht,hq.1.1,hq.2⟩)
  have h12 := (hF q.1.2.1 q.1.2.2).comp hmap.contDiffOn (fun t ht=>⟨ht,hq.1.2,hq.2⟩)
  exact (h12.sub h02).add h01

/- Actual one-form differences force the triple defect to be constant
on each connected open triple intersection. This is derived from native
Fréchet derivatives, not supplied as a cocycle premise. -/
omit [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem obstruction_eq_at (U : ι→Set E) (hU : ∀i,IsOpen (U i))
    (hConn : ∀q : Triangle U,IsPreconnected (U q.1.1∩U q.1.2.1∩U q.1.2.2))
    (F : ι→ι→X×E→ℝ) (A : ι→X×E→E→L[ℝ]ℝ)
    (hD : ∀i j t x,x∈U i∩U j→
      HasFDerivAt (fun y=>F i j (t,y)) (A j (t,x)-A i (t,x)) x)
    (t : X) (q : Triangle U) (x : E) (hx : x∈U q.1.1∩U q.1.2.1∩U q.1.2.2) :
    F q.1.2.1 q.1.2.2 (t,x)-F q.1.1 q.1.2.2 (t,x)+F q.1.1 q.1.2.1 (t,x)=
      obstruction U F t q := by
  let D := U q.1.1∩U q.1.2.1∩U q.1.2.2
  let g : E→ℝ := fun y=>F q.1.2.1 q.1.2.2 (t,y)-
    F q.1.1 q.1.2.2 (t,y)+F q.1.1 q.1.2.1 (t,y)
  have hzero (y : E) (hy : y∈D) : HasFDerivAt g (0 : E→L[ℝ]ℝ) y := by
    have h01 := hD q.1.1 q.1.2.1 t y hy.1
    have h02 := hD q.1.1 q.1.2.2 t y ⟨hy.1.1,hy.2⟩
    have h12 := hD q.1.2.1 q.1.2.2 t y ⟨hy.1.2,hy.2⟩
    convert (h12.sub h02).add h01 using 1 <;> first | rfl | abel
  have hopen : IsOpen D := ((hU _).inter (hU _)).inter (hU _)
  exact hopen.is_const_of_fderiv_eq_zero (hConn q)
    (fun y hy=>(hzero y hy).differentiableAt.differentiableWithinAt)
    (fun y hy=>(hzero y hy).fderiv) hx (trianglePoint_mem U q)

#print axioms obstruction_smooth
#print axioms obstruction_eq_at
end CannasHarness.Chapter07ActualOverlapDifferentialObstruction
