import CannasHarness.HW23ExteriorFibreGradeCommutation
import CannasHarness.HW23InvariantExterior

/-! Taking true ordinary homogeneous form-degree components preserves
the genuine local smooth exterior sections and genuine circle pullback. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 95000
noncomputable section
open Set Topology Manifold ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M]
local notation "IM" => 𝓘(ℝ,E)

def hw23ActualSectionGrade (n : ℕ) : Sections IM M →ₗ[ℝ] Sections IM M where
  toFun a p := hw23FibreGradePart (Module.Dual ℝ (TangentSpace IM p)) n (a p)
  map_add' a b := funext fun p => map_add _ (a p) (b p)
  map_smul' r a := funext fun p => map_smul _ r (a p)

private theorem hw23Scalar_grade_zero (p : M) (r : ℝ) :
    algebraMap ℝ (EA (Module.Dual ℝ (TangentSpace IM p))) r ∈ ⋀[ℝ]^0 _ := by
  unfold exteriorPower
  rw [pow_zero]
  exact Submodule.mem_one.mpr ⟨r,rfl⟩

private theorem hw23Generator_grade_one (p : M) (w : Module.Dual ℝ (TangentSpace IM p)) :
    ι ℝ w ∈ ⋀[ℝ]^1 (Module.Dual ℝ (TangentSpace IM p)) := by
  unfold exteriorPower
  rw [pow_one]
  exact LinearMap.mem_range_self _ w

private theorem hw23ActualSectionGrade_pure {n : ℕ} (a : Sections IM M)
    (ha : ∀ p, a p ∈ ⋀[ℝ]^n (Module.Dual ℝ (TangentSpace IM p))) :
    hw23ActualSectionGrade n a = a := funext fun p => hw23FibreGradePart_of_same (ha p)

private theorem hw23ActualSectionGrade_wrong {i n : ℕ} (a : Sections IM M) (h : i ≠ n)
    (ha : ∀ p, a p ∈ ⋀[ℝ]^i (Module.Dual ℝ (TangentSpace IM p))) :
    hw23ActualSectionGrade n a = 0 := funext fun p => hw23FibreGradePart_of_other (ha p) h

variable [IsManifold 𝓘(ℝ,E) 1 M]

theorem hw23ActualSectionGrade_germ (p : M) {a : Sections IM M} (ha : a ∈ germAlgebra IM M p) :
    ∀ n : ℕ, hw23ActualSectionGrade n a ∈ germAlgebra IM M p := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    intro n
    rcases ha with ⟨V,hV,h0⟩ | ⟨g,V,hV,hg,rfl⟩ | ⟨w,V,hV,hw,rfl⟩
    · apply Algebra.subset_adjoin
      refine Or.inl ⟨V,hV,fun q hq => ?_⟩
      change hw23FibreGradePart _ n (a q) = 0
      rw [h0 q hq,map_zero]
    · by_cases hn : n=0
      · subst n
        rw [hw23ActualSectionGrade_pure _ (fun q => hw23Scalar_grade_zero q (g q))]
        exact Algebra.subset_adjoin (Or.inr (Or.inl ⟨g,V,hV,hg,rfl⟩))
      · rw [hw23ActualSectionGrade_wrong _ (Ne.symm hn) (fun q => hw23Scalar_grade_zero q (g q))]
        exact (germAlgebra IM M p).zero_mem
    · by_cases hn : n=1
      · subst n
        rw [hw23ActualSectionGrade_pure _ (fun q => hw23Generator_grade_one q (w q))]
        exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨w,V,hV,hw,rfl⟩))
      · rw [hw23ActualSectionGrade_wrong _ (Ne.symm hn) (fun q => hw23Generator_grade_one q (w q))]
        exact (germAlgebra IM M p).zero_mem
  | algebraMap r =>
    intro n
    let c : Sections IM M := algebraMap ℝ (Sections IM M) r
    have hc (q : M) : c q ∈ ⋀[ℝ]^0 (Module.Dual ℝ (TangentSpace IM q)) :=
      hw23Scalar_grade_zero q r
    change hw23ActualSectionGrade n c ∈ germAlgebra IM M p
    by_cases hn : n=0
    · subst n
      rw [hw23ActualSectionGrade_pure c hc]
      exact (germAlgebra IM M p).algebraMap_mem r
    · rw [hw23ActualSectionGrade_wrong c (Ne.symm hn) hc]
      exact (germAlgebra IM M p).zero_mem
  | add a b _ _ ha hb =>
    intro n
    rw [map_add]
    exact (germAlgebra IM M p).add_mem (ha n) (hb n)
  | mul a b _ _ ha hb =>
    intro n
    have hm : hw23ActualSectionGrade n (a*b) =
      ∑ ij ∈ Finset.antidiagonal n, hw23ActualSectionGrade ij.1 a * hw23ActualSectionGrade ij.2 b := by
      funext q
      rw [Finset.sum_apply]
      exact hw23FibreGradePart_mul n (a q) (b q)
    rw [hm]
    exact (germAlgebra IM M p).sum_mem fun ij _ =>
      (germAlgebra IM M p).mul_mem (ha ij.1) (hb ij.2)

variable [MulAction Circle M]

def hw23ActualFormGrade (n : ℕ) : invariantForms IM M →ₗ[ℝ] invariantForms IM M where
  toFun a := ⟨hw23ActualSectionGrade n a.val,fun p => hw23ActualSectionGrade_germ p (a.property.1 p) n,
    fun g p => by
      unfold rotationPull
      change ExteriorAlgebra.map _ (hw23FibreGradePart _ n (a.val (g • p))) =
        hw23FibreGradePart _ n (a.val p)
      rw [← hw23FibreGradePart_exteriorMap]
      congr 1
      exact a.property.2 g p⟩
  map_add' a b := Subtype.ext (map_add (hw23ActualSectionGrade n) a.val b.val)
  map_smul' r a := Subtype.ext (map_smul (hw23ActualSectionGrade n) r a.val)

theorem hw23ActualFormGrade_mem (n : ℕ) (a : invariantForms IM M) :
    hw23ActualFormGrade n a ∈ formDegree IM M (invariantForms IM M) n :=
  fun p => hw23FibreGradePart_mem n (a.val p)

theorem hw23ActualFormGrade_of_same {n : ℕ} {a : invariantForms IM M}
    (ha : a ∈ formDegree IM M (invariantForms IM M) n) : hw23ActualFormGrade n a = a :=
  Subtype.ext (hw23ActualSectionGrade_pure a.val ha)

theorem hw23ActualFormGrade_of_other {i n : ℕ} {a : invariantForms IM M}
    (ha : a ∈ formDegree IM M (invariantForms IM M) i) (h : i ≠ n) :
    hw23ActualFormGrade n a = 0 :=
  Subtype.ext (hw23ActualSectionGrade_wrong a.val h ha)

#print axioms hw23ActualSectionGrade_germ
#print axioms hw23ActualFormGrade_mem
#print axioms hw23ActualFormGrade_of_same
#print axioms hw23ActualFormGrade_of_other
end CannasHarness.HW23
