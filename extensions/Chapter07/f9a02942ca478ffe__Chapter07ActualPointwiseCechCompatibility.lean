import CannasHarness.Chapter07ActualOverlapDifferentialObstruction

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Chapter07ActualPointwiseCechCompatibility
open Chapter07ActualFiniteCechPrimitiveChoice Chapter07ActualOverlapDifferentialObstruction
variable {ι E X : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/- A pointwise common one-form and local scalar primitives of its difference
from the local primitives imply the ORIGINAL finite Čech compatibility.
No time-regularity of that common form or of these witnesses is assumed. -/
omit [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem actual_obstruction_compatible (U : ι→Set E) (hU : ∀i,IsOpen (U i))
    (hConn : ∀e : Edge U,IsPreconnected (U e.1.1∩U e.1.2))
    (F : ι→ι→X×E→ℝ) (A : ι→X×E→E→L[ℝ]ℝ)
    (hD : ∀i j t x,x∈U i∩U j→
      HasFDerivAt (fun y=>F i j (t,y)) (A j (t,x)-A i (t,x)) x)
    (t : X) (L : E→E→L[ℝ]ℝ) (h : ι→E→ℝ)
    (hH : ∀i x,x∈U i→HasFDerivAt (h i) (A i (t,x)-L x) x) :
    ∃ b : Edge U→ℝ,∀q : Triangle U,
      b (face12 U q)-b (face02 U q)+b (face01 U q)=obstruction U F t q := by
  let g : Edge U→E→ℝ := fun e x=>F e.1.1 e.1.2 (t,x)-h e.1.2 x+h e.1.1 x
  let b : Edge U→ℝ := fun e=>g e (edgePoint U e)
  have hzero (e : Edge U) (x : E) (hx : x∈U e.1.1∩U e.1.2) :
      HasFDerivAt (g e) (0 : E→L[ℝ]ℝ) x := by
    convert ((hD e.1.1 e.1.2 t x hx).sub (hH e.1.2 x hx.2)).add
      (hH e.1.1 x hx.1) using 1 <;> first | rfl | abel
  have heq (e : Edge U) (x : E) (hx : x∈U e.1.1∩U e.1.2) : b e=g e x := by
    exact ((hU _).inter (hU _)).is_const_of_fderiv_eq_zero (hConn e)
      (fun y hy=>(hzero e y hy).differentiableAt.differentiableWithinAt)
      (fun y hy=>(hzero e y hy).fderiv) (edgePoint_mem U e) hx
  refine ⟨b,?_⟩
  intro q
  have hq := trianglePoint_mem U q
  rw [heq (face12 U q) (trianglePoint U q) ⟨hq.1.2,hq.2⟩,
    heq (face02 U q) (trianglePoint U q) ⟨hq.1.1,hq.2⟩,
    heq (face01 U q) (trianglePoint U q) hq.1]
  dsimp only [g,obstruction,face12,face02,face01]
  ring

/- Pointwise de Rham comparison witnesses give pointwise image membership,
even if every witness was selected discontinuously in the parameter. -/
omit [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem actual_obstruction_pointwise_exact (U : ι→Set E) (hU : ∀i,IsOpen (U i))
    (hConn : ∀e : Edge U,IsPreconnected (U e.1.1∩U e.1.2))
    (F : ι→ι→X×E→ℝ) (A : ι→X×E→E→L[ℝ]ℝ)
    (hD : ∀i j t x,x∈U i∩U j→
      HasFDerivAt (fun y=>F i j (t,y)) (A j (t,x)-A i (t,x)) x)
    (s : Set X)
    (hex : ∀t∈s,∃ L : E→E→L[ℝ]ℝ,∃ h : ι→E→ℝ,
      ∀i x,x∈U i→HasFDerivAt (h i) (A i (t,x)-L x) x) :
    ∀t∈s,∃ b : Edge U→ℝ,∀q : Triangle U,
      b (face12 U q)-b (face02 U q)+b (face01 U q)=obstruction U F t q := by
  intro t ht
  obtain ⟨L,h,hH⟩:=hex t ht
  exact actual_obstruction_compatible U hU hConn F A hD t L h hH

#print axioms actual_obstruction_compatible
#print axioms actual_obstruction_pointwise_exact
end CannasHarness.Chapter07ActualPointwiseCechCompatibility
