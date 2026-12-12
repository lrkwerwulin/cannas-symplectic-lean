import CannasHarness.CodexAIGCChapter13Triples
import Mathlib.Analysis.InnerProductSpace.PiL2
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open scoped InnerProductSpace
namespace CannasHarness.Smooth.Ch27MetricCopy
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A genuinely separate type carrying the positive metric. We never
change the normed/manifold structures on the original E. -/
@[ext] structure MetricCopy (g : PositiveInnerProduct E) where
  val : E

def copyEquiv (g : PositiveInnerProduct E) : MetricCopy g ≃ E where
  toFun := MetricCopy.val
  invFun := MetricCopy.mk
  left_inv _x := rfl
  right_inv _x := rfl

instance copyAddCommGroup (g : PositiveInnerProduct E) : AddCommGroup (MetricCopy g) :=
  (copyEquiv g).addCommGroup
instance copyModule (g : PositiveInnerProduct E) : Module ℝ (MetricCopy g) :=
  (copyEquiv g).module ℝ

def copyLinearEquiv (g : PositiveInnerProduct E) : MetricCopy g ≃ₗ[ℝ] E where
  __ := copyEquiv g
  map_add' _u _v := rfl
  map_smul' _r _u := rfl

instance copyInnerCore (g : PositiveInnerProduct E) : InnerProductSpace.Core ℝ (MetricCopy g) where
  inner u v := g.bilinear u.val v.val
  conj_inner_symm u v := g.symmetric v.val u.val
  re_inner_nonneg u := by
    change 0 ≤ g.bilinear u.val u.val
    by_cases hu : u.val = 0
    · rw [hu,map_zero]
    · exact le_of_lt (g.positive u.val hu)
  add_left u v z := g.bilinear.map_add₂ u.val v.val z.val
  smul_left u v r := by
    change g.bilinear (r • u.val) v.val = r * g.bilinear u.val v.val
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  definite u hu := by
    apply MetricCopy.ext
    change u.val = 0
    by_contra hne
    exact (ne_of_gt (g.positive u.val hne)) hu

instance copyNormedAddCommGroup (g : PositiveInnerProduct E) : NormedAddCommGroup (MetricCopy g) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := MetricCopy g)
instance copyInnerProductSpace (g : PositiveInnerProduct E) : InnerProductSpace ℝ (MetricCopy g) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (MetricCopy g))

@[simp] theorem copy_inner (g : PositiveInnerProduct E) (u v : MetricCopy g) :
    ⟪u,v⟫_ℝ = g.bilinear u.val v.val := rfl

instance copyFiniteDimensional [FiniteDimensional ℝ E] (g : PositiveInnerProduct E) :
    FiniteDimensional ℝ (MetricCopy g) := (copyLinearEquiv g).symm.finiteDimensional

theorem copy_finrank [FiniteDimensional ℝ E] (g : PositiveInnerProduct E) :
    Module.finrank ℝ (MetricCopy g) = Module.finrank ℝ E := (copyLinearEquiv g).finrank_eq

#print axioms copyEquiv
#print axioms copyLinearEquiv
#print axioms copy_inner
#print axioms copy_finrank
end CannasHarness.Smooth.Ch27MetricCopy
