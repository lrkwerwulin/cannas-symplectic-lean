import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Closure
import Mathlib.Topology.Maps.Basic

/-! The geometric selection step in the short-segment argument. The dense
direction set and its projection data are explicit inputs. -/
set_option autoImplicit false
open Set

namespace CannasHarness.DenseDirectionSlice

theorem exists_regular_slice_segment
    {E Z : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup Z] [Module ℝ Z]
    [TopologicalSpace E] [ContinuousAdd E] [TopologicalSpace Z]
    (D : Set E) (hD : Dense D) (P : E → E →ₗ[ℝ] Z) (Good : E → Set Z)
    (hkill : ∀ d ∈ D, P d d = 0)
    (hopen : ∀ d ∈ D, IsOpenMap (P d))
    (hdense : ∀ d ∈ D, Dense (Good d))
    (B O₀ O₁ : Set E) (hB : Convex ℝ B)
    (hO₀ : IsOpen O₀) (hO₁ : IsOpen O₁)
    (hn₀ : O₀.Nonempty) (hn₁ : O₁.Nonempty) (hb₀ : O₀ ⊆ B) (hb₁ : O₁ ⊆ B) :
    ∃ (d : E) (_ : d ∈ D) (b : Z) (_ : b ∈ Good d) (x y : E),
      x ∈ O₀ ∧ y ∈ O₁ ∧ segment ℝ x y ⊆ B ∩ (P d) ⁻¹' {b} := by
  obtain ⟨x₀, hx₀⟩ := hn₀
  obtain ⟨x₁, hx₁⟩ := hn₁
  have ho : IsOpen ((fun d : E ↦ x₀ + d) ⁻¹' O₁) :=
    hO₁.preimage (continuous_const.add continuous_id)
  have hn : ((fun d : E ↦ x₀ + d) ⁻¹' O₁).Nonempty := by
    refine ⟨x₁-x₀, ?_⟩
    change x₀ + (x₁-x₀) ∈ O₁
    rwa [add_comm x₀, sub_add_cancel]
  obtain ⟨d, hd, hy₁⟩ := hD.exists_mem_open ho hn
  have hs : ((P d '' O₀) ∩ (P d '' O₁)).Nonempty := by
    refine ⟨P d x₀, ⟨x₀,hx₀,rfl⟩, ⟨x₀+d,hy₁,?_⟩⟩
    rw [map_add,hkill d hd,add_zero]
  have hOp : IsOpen ((P d '' O₀) ∩ (P d '' O₁)) :=
    ((hopen d hd) _ hO₀).inter ((hopen d hd) _ hO₁)
  obtain ⟨b, hb, ⟨⟨x,hx,hxb⟩,⟨y,hy,hyb⟩⟩⟩ := (hdense d hd).exists_mem_open hOp hs
  refine ⟨d,hd,b,hb,x,y,hx,hy,subset_inter (hB.segment_subset (hb₀ hx) (hb₁ hy)) ?_⟩
  exact ((convex_singleton b).linear_preimage (P d)).segment_subset hxb hyb

end CannasHarness.DenseDirectionSlice
