import CannasHarness.NativeInvariantNeighborhood
import Mathlib.Analysis.Normed.Module.Convex
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Filter Function
namespace CannasHarness.Chapter28ActualInvariantConvexTubeCore
open CannasHarness.NativeInvariantNeighborhood

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
variable (R : G→* (E≃L[ℝ]E))(W : Submodule ℝ E)
  (hW : ∀ (g : G)(w : W),R g w.val∈W)

/-- Literal restriction of the original native derivative representation
to the prescribed original invariant transverse space. -/
@[implicit_reducible] def actualLinearTransverseAction : MulAction G W where
  smul g w := ⟨R g w.val,hW g w⟩
  one_smul w := by
    apply Subtype.ext
    change R 1 w.val=w.val
    rw [map_one]
    rfl
  mul_smul g h w := by
    apply Subtype.ext
    change R (g*h) w.val=R g (R h w.val)
    rw [map_mul]
    rfl

/-- Exact action on the real original coordinates. -/
theorem actualLinearTransverseAction_eval (g : G) (w : W) :
    letI := actualLinearTransverseAction R W hW
    (g•w : W).val=R g w.val := rfl

theorem actualLinearTransverseAction_zero (g : G) :
    letI := actualLinearTransverseAction R W hW
    g•(0:W)=0 := by
  apply Subtype.ext
  exact map_zero (R g)

variable [TopologicalSpace G]

/-- Joint continuity of the literal restricted representation in the
actual inherited norm; no alternate topology or invariant metric. -/
theorem actualLinearTransverseAction_continuous
    (hC : Continuous (fun g : G↦(R g).toContinuousLinearMap)) :
    letI := actualLinearTransverseAction R W hW
    Continuous (fun q : G×W↦q.1•q.2) := by
  letI := actualLinearTransverseAction R W hW
  have h : Continuous (fun q : G×W↦R q.1 q.2.val) :=
    (hC.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)
  exact h.subtype_mk (fun q↦hW q.1 q.2)

variable [CompactSpace G]

/-- Every genuine open transverse neighborhood of 0 has a genuine
full compact-stabilizer-invariant OPEN CONVEX smaller neighborhood,
for the true native linear representation. No supplied invariant
norm, abstract contraction or smooth partition is used. -/
theorem exists_actualInvariantConvexTransverseCore
    (hC : Continuous (fun g : G↦(R g).toContinuousLinearMap))
    (V : Set W) (hV : IsOpen V) (h0 : (0:W)∈V) :
    letI := actualLinearTransverseAction R W hW
    ∃ A : Set W,IsOpen A ∧ Convex ℝ A ∧ (0:W)∈A ∧ A⊆V ∧
      (∀ (g : G)(w : W),g•w∈A ↔ w∈A) ∧
      ∀ t : ℝ, t∈Icc (0:ℝ) 1 → MapsTo (fun w : W↦t•w) A A := by
  letI := actualLinearTransverseAction R W hW
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hV 0 h0
  let U : Set W := Metric.ball 0 r
  let A := invariantCore (G:=G) U
  have hU : IsOpen U := Metric.isOpen_ball
  have hA : IsOpen A := isOpen_invariantCore (actualLinearTransverseAction_continuous R W hW hC) hU
  have hz : (0:W)∈A := by
    intro g
    rw [actualLinearTransverseAction_zero R W hW g]
    exact Metric.mem_ball_self hr
  have hBall : Convex ℝ U := convex_ball 0 r
  have hConv : Convex ℝ A := by
    intro x hx y hy a b ha hb hab g
    have he : g•(a•x+b•y)=a•(g•x)+b•(g•y) := by
      apply Subtype.ext
      change R g (a•x.val+b•y.val)=a•R g x.val+b•R g y.val
      rw [map_add,map_smul,map_smul]
    change g•(a•x+b•y)∈U
    rw [he]
    exact hBall (hx g) (hy g) ha hb hab
  refine ⟨A,hA,hConv,hz,(invariantCore_subset U).trans hB,smul_mem_invariantCore_iff U,?_⟩
  intro t ht w hw
  have h := hConv hz hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel (1:ℝ) t)
  simpa using h

end CannasHarness.Chapter28ActualInvariantConvexTubeCore
