import CannasHarness.CodexAIGCChapter26WhiteheadKilling
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! §26.3 PDF175:b003: the finite-dimensional trace argument for
nondegeneracy, under an explicit invariant positive scalar product. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped BigOperators InnerProductSpace ContDiff Manifold
namespace CannasHarness.Smooth.Ch26CEH1

section Inner
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
  [FiniteDimensional ℝ L]
variable (B : LinearMap.BilinForm ℝ L)

omit [FiniteDimensional ℝ L] in
/-- The exact negative sum of squared norms for the trace Killing diagonal. -/
theorem whiteheadTrace_diag_eq_neg_sum {i : Type*} [Fintype i]
    (b : Module.Basis i ℝ L)
    (hb : ∀ j v, b.repr v j = B (b j) v)
    (hskew : ∀ x y z : L, B ⁅x,y⁆ z + B y ⁅x,z⁆ = 0) (x : L) :
    whiteheadTraceKilling x x = -∑ j, B ⁅x,b j⁆ ⁅x,b j⁆ := by
  classical
  change LinearMap.trace ℝ L (whiteheadAd x * whiteheadAd x) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb]
  change B (b j) ⁅x,⁅x,b j⁆⁆ = _
  linarith [hskew x (b j) ⁅x,b j⁆]

/-- Perfectness forces nondegeneracy if the Lie algebra carries a positive
inner product for which all actual adjoint operators are skew. -/
theorem whiteheadTrace_nondegenerate_of_skew_ad_aux
    {i : Type*} [Fintype i] (b : Module.Basis i ℝ L)
    (hb : ∀ j v, b.repr v j = B (b j) v)
    (hnonneg : ∀ v, 0 ≤ B v v) (hzero : ∀ v, B v v = 0 → v = 0)
    (hskew : ∀ x y z : L, B ⁅x,y⁆ z + B y ⁅x,z⁆ = 0)
    (hperfect : Submodule.span ℝ (Set.range fun xy : L × L => ⁅xy.1,xy.2⁆) = ⊤) :
    (whiteheadTraceKilling (L := L)).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  classical
  have hsum : ∑ j, B ⁅x,b j⁆ ⁅x,b j⁆ = 0 := by
    have h := whiteheadTrace_diag_eq_neg_sum B b hb hskew x
    linarith [hx x]
  have hbj (j : i) : ⁅x,b j⁆ = 0 := by
    have hn : 0 ≤ B ⁅x,b j⁆ ⁅x,b j⁆ := hnonneg _
    have hle : B ⁅x,b j⁆ ⁅x,b j⁆ ≤ ∑ k, B ⁅x,b k⁆ ⁅x,b k⁆ :=
      Finset.single_le_sum (f := fun k => B ⁅x,b k⁆ ⁅x,b k⁆) (fun k _ => hnonneg _) (Finset.mem_univ j)
    rw [hsum] at hle
    exact hzero _ (le_antisymm hle hn)
  have hcentral (y : L) : ⁅x,y⁆ = 0 := by
    have h : whiteheadAd x = 0 := b.ext (fun j => hbj j)
    exact DFunLike.congr_fun h y
  let f : L →ₗ[ℝ] ℝ := B x
  have hle : Submodule.span ℝ (Set.range fun xy : L × L => ⁅xy.1,xy.2⁆) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨y,z⟩,rfl⟩
    change B x ⁅y,z⁆ = 0
    have h := hskew y x z
    rw [← lie_skew y x, hcentral y, neg_zero, map_zero, LinearMap.zero_apply, zero_add] at h
    exact h
  rw [hperfect] at hle
  have hm : x ∈ LinearMap.ker f := hle (by simp)
  change B x x = 0 at hm
  exact hzero x hm

/-- A positive invariant symmetric form suffices without a supplied basis. -/
theorem whiteheadTrace_nondegenerate_of_skew_ad
    (hs : B.IsSymm) (hp : ∀ v ≠ 0, 0 < B v v)
    (hskew : ∀ x y z : L, B ⁅x,y⁆ z + B y ⁅x,z⁆ = 0)
    (hperfect : Submodule.span ℝ (Set.range fun xy : L × L => ⁅xy.1,xy.2⁆) = ⊤) :
    (whiteheadTraceKilling (L := L)).Nondegenerate := by
  have hn (v : L) : 0 ≤ B v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hp v hv).le
  have hz (v : L) (h : B v v = 0) : v = 0 := by
    by_contra hv
    exact (ne_of_gt (hp v hv)) h
  let c : InnerProductSpace.Core ℝ L :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => by simpa using hs.eq y x
      re_inner_nonneg := hn
      add_left := fun x y z => DFunLike.congr_fun (B.map_add x y) z
      smul_left := fun x y r => by
        simp
      definite := hz }
  letI n := c.toNormedAddCommGroup
  letI ip := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℝ L
  apply whiteheadTrace_nondegenerate_of_skew_ad_aux B b.toBasis _ hn hz hskew hperfect
  intro j v
  rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]
  rfl

#print axioms whiteheadTrace_nondegenerate_of_skew_ad

#print axioms whiteheadTrace_diag_eq_neg_sum
#print axioms whiteheadTrace_nondegenerate_of_skew_ad_aux
end Inner

section Native
variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local instance ch26PerfectKillingLieGroup3 : LieGroup ID (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := (∞ : WithTop ℕ∞)) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)

/-- Nondegeneracy on the actual tangent algebra, given a positive invariant
scalar product. Constructing that product from compactness is separate. -/
theorem nativeTraceKilling_nondegenerate_of_positive_invariant
    (B : LinearMap.BilinForm ℝ D) (hs : B.IsSymm) (hp : ∀ v ≠ 0, 0 < B v v)
    (hi : ∀ x y z : D,
      B (lieBracketAtUnit (G := G) x y) z + B y (lieBracketAtUnit (G := G) x z) = 0)
    (hperfect : IsSemisimple (D := D) (G := G)) :
    (nativeTangentTraceKilling (D := D) (G := G)).Nondegenerate := by
  letI ch26PerfectKillingNativeFinite : FiniteDimensional ℝ (GroupLieAlgebra ID G) :=
    ‹FiniteDimensional ℝ D›
  exact whiteheadTrace_nondegenerate_of_skew_ad (L := GroupLieAlgebra ID G) B hs hp hi hperfect

#print axioms nativeTraceKilling_nondegenerate_of_positive_invariant
end Native
end CannasHarness.Smooth.Ch26CEH1
