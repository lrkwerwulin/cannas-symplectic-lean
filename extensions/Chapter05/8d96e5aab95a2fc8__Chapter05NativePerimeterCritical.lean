import CannasHarness.CodexAIGCUnnumbered05Billiards
import CannasHarness.Chapter05NativeConvexFlight
import Mathlib.Analysis.Calculus.Deriv.Comp
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped ContDiff BigOperators RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05NativePerimeterCritical
open Ch05NativeConvexFlight
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The old original signed component is the ACTUAL unit-chord component. -/
theorem chordComponent_eq_direction (χ:ℝ→V) (x y:ℝ) (t:V) :
    ch05ChordComponent χ x y t=inner ℝ (unitDirection (χ x) (χ y)) t := by
  rw [ch05ChordComponent,unitDirection,real_inner_smul_left,norm_sub_rev]
  ring

/-- The ACTUAL finite cyclic negative perimeter is native smooth at every
noncolliding original polygon, not just differentiable along chosen lines. -/
theorem negative_perimeter_contDiffAt {ι:Type*} [Fintype ι]
    (succ:Equiv.Perm ι) (χ:ℝ→V) (hχ:ContDiff ℝ ∞ χ) (x:ι→ℝ)
    (hn:∀ i,χ (x i)≠χ (x (succ i))) :
    ContDiffAt ℝ ∞ (ch05NegativePerimeter succ χ) x := by
  apply ContDiffAt.sum
  intro i _
  have hc:ContDiff ℝ ∞ (fun y:ι→ℝ => χ (y i)-χ (y (succ i))) :=
    (hχ.comp (contDiff_apply ℝ ℝ i)).sub (hχ.comp (contDiff_apply ℝ ℝ (succ i)))
  exact (hc.contDiffAt.norm ℝ (sub_ne_zero.mpr (hn i))).neg

/-- Actual native Frechet criticality, not an assumed first variation. -/
theorem fderiv_zero_iff_all_lines {ι:Type*} [Fintype ι]
    (A:(ι→ℝ)→ℝ) (x:ι→ℝ) (hA:DifferentiableAt ℝ A x) :
    fderiv ℝ A x=0 ↔ ∀ r:ι→ℝ,
      HasDerivAt (fun τ:ℝ => A (fun i => x i+τ*r i)) 0 0 := by
  have hd (r:ι→ℝ) : HasDerivAt (fun τ:ℝ => A (fun i => x i+τ*r i)) ((fderiv ℝ A x) r) 0 := by
    have hg:HasDerivAt (fun τ:ℝ => x+τ • r) r 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const r).const_add x
    have ho:HasFDerivAt A (fderiv ℝ A x) ((fun τ:ℝ => x+τ • r) 0) := by
      simpa only [zero_smul,add_zero] using hA.hasFDerivAt
    exact ho.comp_hasDerivAt 0 hg
  constructor
  · intro h r
    simpa only [h,zero_apply] using hd r
  · intro h
    apply ContinuousLinearMap.ext
    intro r
    exact (hd r).unique (h r)

/-- The actual native Frechet critical point of the original corrected
negative perimeter has exactly the matching TRUE incoming/outgoing
unit tangential velocities. Old accepted variation is reused, not rederived. -/
theorem negative_perimeter_critical_iff_matching {ι:Type*} [Fintype ι]
    (succ:Equiv.Perm ι) (χ:ℝ→V) (hχ:ContDiff ℝ ∞ χ) (x:ι→ℝ) (t:ι→V)
    (hd:∀ i,HasDerivAt χ (t i) (x i)) (hn:∀ i,χ (x i)≠χ (x (succ i))) :
    fderiv ℝ (ch05NegativePerimeter succ χ) x=0 ↔
      ∀ i,inner ℝ (unitDirection (χ (x (succ.symm i))) (χ (x i))) (t i)=
        inner ℝ (unitDirection (χ (x i)) (χ (x (succ i)))) (t i) := by
  have hA:DifferentiableAt ℝ (ch05NegativePerimeter succ χ) x :=
    (negative_perimeter_contDiffAt succ χ hχ x hn).differentiableAt (by simp)
  rw [fderiv_zero_iff_all_lines _ x hA,
    ch05NegativePerimeter_stationary_iff_tangentMatching succ χ x t hd hn]
  simp only [ch05TangentMismatch,chordComponent_eq_direction,sub_eq_zero]
  exact forall_congr' (fun _ => eq_comm)

#print axioms chordComponent_eq_direction
#print axioms negative_perimeter_contDiffAt
#print axioms fderiv_zero_iff_all_lines
#print axioms negative_perimeter_critical_iff_matching
end CannasHarness.Smooth.Ch05NativePerimeterCritical
