import CannasHarness.Chapter28ActualRangeConeVertexFiniteness
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section

open Set InnerProductSpace
namespace CannasHarness.Chapter28ActualFiniteVertexStrictLieDirections
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "V" => (D →L[ℝ] ℝ)

/-- A direction of the actual Lie algebra strictly exposes the given
physical covector as the unique minimum on the given literal range. -/
def actualStrictVertexLieDirections (P : Set V) (p : V) : Set D :=
  {X | ∀ q ∈ P, q ≠ p → p X < q X}

private theorem convex_vertex_or_strict_side (p : V) (X : D) :
    Convex ℝ {q : V | q = p ∨ p X < q X} := by
  intro x hx y hy a b ha hb hab
  change x = p ∨ p X < x X at hx
  change y = p ∨ p X < y X at hy
  change a • x + b • y = p ∨ p X < (a • x + b • y) X
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa only [ha0,hb1,zero_smul,one_smul,zero_add] using hy
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    simpa only [ha1,hb0,zero_smul,one_smul,add_zero] using hx
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hp : a * p X + b * p X = p X := by rw [← add_mul,hab,one_mul]
  rcases hx with h | h
  · rcases hy with h' | h'
    · exact Or.inl (by rw [h,h',← add_smul,hab,one_smul])
    · right
      change p X < a * x X + b * y X
      rw [h]
      exact hp.symm.trans_lt (add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left h' hb'))
  · have hy' : p X ≤ y X := hy.elim (fun h' ↦ by rw [h']) le_of_lt
    right
    change p X < a * x X + b * y X
    rw [← hp]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha')
      (mul_le_mul_of_nonneg_left hy' hb)

theorem actualStrictVertexLieDirections_eq_finite_probe (A : Set V) (p : V) :
    actualStrictVertexLieDirections (convexHull ℝ A) p =
      ⋂ q ∈ A \ {p}, {X : D | p X < q X} := by
  ext X
  simp only [actualStrictVertexLieDirections,mem_setOf_eq,mem_iInter]
  constructor
  · intro h q hq
    exact h q (subset_convexHull ℝ A hq.1) hq.2
  · intro h q hq hne
    have hm : q ∈ {y : V | y = p ∨ p X < y X} :=
      convexHull_min (fun y hy ↦ by
        by_cases he : y = p
        · exact Or.inl he
        · exact Or.inr (h y ⟨hy,he⟩)) (convex_vertex_or_strict_side p X) hq
    exact hm.resolve_left hne

private theorem vertex_not_mem_other_hull (A : Set V) (p : V)
    (hp : p ∈ originalRangeExtremePoints (convexHull ℝ A)) :
    p ∉ convexHull ℝ (A \ {p}) := by
  have hC : Convex ℝ ((convexHull ℝ A) \ {p}) := by
    intro x hx y hy a b ha hb hab
    refine ⟨(convex_convexHull ℝ A) hx.1 hy.1 ha hb hab,?_⟩
    intro h
    change a • x + b • y = p at h
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      exact hy.2 (mem_singleton_iff.mpr (by simpa only [ha0,hb1,zero_smul,one_smul,zero_add] using h))
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      exact hx.2 (mem_singleton_iff.mpr (by simpa only [ha1,hb0,zero_smul,one_smul,add_zero] using h))
    exact hx.2 (hp.2 hx.1 hy.1
      ⟨a,b,lt_of_le_of_ne ha (Ne.symm ha0),lt_of_le_of_ne hb (Ne.symm hb0),hab,h⟩)
  intro he
  have hSub : A \ {p} ⊆ (convexHull ℝ A) \ {p} :=
    fun _ hx ↦ ⟨subset_convexHull ℝ A hx.1,hx.2⟩
  exact (convexHull_min hSub hC he).2 rfl

private theorem actual_strict_finite_vertex_probe_exists [FiniteDimensional ℝ D]
    (A : Set V) (hA : A.Finite) (p : V)
    (hp : p ∈ originalRangeExtremePoints (convexHull ℝ A)) :
    ∃ X : D, ∀ q ∈ A \ {p}, p X < q X := by
  by_cases hOther : (A \ {p}).Nonempty
  · let C : Set V := convexHull ℝ (A \ {p})
    have hC : Convex ℝ C := convex_convexHull ℝ _
    have hCComp : IsCompact C := hA.sdiff.isCompact_convexHull ℝ
    have hCp : p ∉ C := vertex_not_mem_other_hull A p hp
    let e₀ := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
    let e := e₀.trans (EuclideanSpace.equiv (Fin (Module.finrank ℝ V)) ℝ).symm
    have hEC : Convex ℝ (e '' C) := hC.linear_image e.toLinearEquiv.toLinearMap
    have hECcomp : IsCompact (e '' C) := hCComp.image e.continuous
    have hECne : (e '' C).Nonempty :=
      (hOther.mono (subset_convexHull ℝ (A \ {p}))).image e
    obtain ⟨r,hr,hNear⟩ := exists_norm_eq_iInf_of_complete_convex
      hECne hECcomp.isComplete hEC (e p)
    let L := innerSL ℝ (e p - r)
    let c : (D →ₗ[ℝ] ℝ) ≃ₗ[ℝ] V := LinearMap.toContinuousLinearMap
    let B : Module.Dual ℝ (Module.Dual ℝ D) :=
      (-(L.comp e.toContinuousLinearMap)).toLinearMap.comp c.toLinearMap
    let X := (Module.evalEquiv ℝ D).symm B
    have hEval (q : V) : q X = -L (e q) := by
      change q.toLinearMap ((Module.evalEquiv ℝ D).symm B) = _
      rw [Module.apply_evalEquiv_symm_apply]
      rfl
    have hPr := (norm_eq_iInf_iff_real_inner_le_zero hEC hr).mp hNear
    have hPos : 0 < L (e p-r) := by
      have hn : e p-r ≠ 0 := by
        intro hn
        obtain ⟨b,hb,he⟩ := hr
        exact hCp ((e.injective (he.trans (sub_eq_zero.mp hn).symm)) ▸ hb)
      change 0 < inner ℝ (e p-r) (e p-r)
      rw [real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr hn) 2
    refine ⟨X,fun q hq ↦ ?_⟩
    have hLev : L (e q-r) ≤ 0 := hPr (e q) (mem_image_of_mem e (subset_convexHull ℝ _ hq))
    rw [hEval,hEval]
    rw [map_sub] at hLev hPos
    linarith only [hLev,hPos]
  · exact ⟨0,fun q hq ↦ (hOther ⟨q,hq⟩).elim⟩

/-- The whole strict support chamber in the actual Lie space is open
and nonempty. In particular its existence does not need an orthant
germ, an integral mark or even full affine dimension of the range. -/
theorem actualFiniteVertexStrictLieDirections_open_nonempty [FiniteDimensional ℝ D]
    (P : Set V) (p : V) (hp : p ∈ originalRangeExtremePoints P)
    (A : Set V) (hA : A.Finite) (hP : P = convexHull ℝ A) :
    IsOpen (actualStrictVertexLieDirections P p) ∧
      (actualStrictVertexLieDirections P p).Nonempty := by
  rw [hP] at hp ⊢
  rw [actualStrictVertexLieDirections_eq_finite_probe]
  refine ⟨hA.sdiff.isOpen_biInter (fun q _ ↦ isOpen_lt p.continuous q.continuous),?_⟩
  obtain ⟨X,hX⟩ := actual_strict_finite_vertex_probe_exists A hA p hp
  exact ⟨X,by simpa only [mem_iInter,mem_setOf_eq] using hX⟩

#print axioms actualStrictVertexLieDirections_eq_finite_probe
#print axioms actualFiniteVertexStrictLieDirections_open_nonempty
end CannasHarness.Chapter28ActualFiniteVertexStrictLieDirections
