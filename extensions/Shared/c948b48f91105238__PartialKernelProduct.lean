import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
open Function

namespace CannasHarness.Chapter27PartialKernelProduct

variable {K N W : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The actual tangent factor cut by the partial derivative inside the
zero-normal directions. -/
def tangentKernel (L : K × N →L[ℝ] W) : Submodule ℝ K :=
  (L.comp ((ContinuousLinearMap.id ℝ K).prod (0 : K →L[ℝ] N))).ker

/-- A right inverse of the tangent derivative gives genuine product coordinates
on the kernel of the full derivative. In particular the normal projection is
unchanged, not merely isomorphic as an abstract vector space. -/
theorem kernel_equiv_tangent_prod (L : K × N →L[ℝ] W)
    (B : W →L[ℝ] K) (hB : ∀ a, L (B a,0) = a) :
    ∃ e : (tangentKernel L × N) ≃L[ℝ] L.ker,
      (∀ x, (e x).val = (x.1.val - B (L (0,x.2)), x.2)) ∧
      (∀ x, (e x).val.2 = x.2) ∧
      ∀ y : L.ker, (e.symm y).2 = y.val.2 := by
  let T := tangentKernel L
  let S := L.ker
  let F : (T × N) →ₗ[ℝ] K × N :=
    ((T.subtype.comp (LinearMap.fst ℝ T N)) -
      (B.toLinearMap.comp (L.toLinearMap.comp
        ((LinearMap.inr ℝ K N).comp (LinearMap.snd ℝ T N))))).prod (LinearMap.snd ℝ T N)
  have hF (x : T × N) : F x = (x.1.val - B (L (0,x.2)), x.2) := rfl
  have ht (x : T) : L (x.val,0) = 0 := x.property
  have hl (k : K) (n : N) : L (k,n) = L (k,0) + L (0,n) := by
    rw [← map_add]
    congr 1; simp
  have hsub (k k' : K) : L (k-k',0) = L (k,0) - L (k',0) := by
    rw [← map_sub]
    congr 1; simp
  have hadd (k k' : K) : L (k+k',0) = L (k,0) + L (k',0) := by
    rw [← map_add]
    congr 1; simp
  have hmem (x : T × N) : F x ∈ S := by
    change L (F x) = 0
    rw [hF, hl, hsub, ht, hB]
    simp
  let G : (T × N) →ₗ[ℝ] S := F.codRestrict S hmem
  have hsur : Surjective G := by
    intro y
    let u : K := y.val.1 + B (L (0,y.val.2))
    have hu : u ∈ T := by
      change L (u,0) = 0
      rw [show u = y.val.1 + B (L (0,y.val.2)) from rfl, hadd, hB, ← hl]
      exact y.property
    refine ⟨(⟨u,hu⟩,y.val.2),Subtype.ext ?_⟩
    change F (⟨u,hu⟩,y.val.2) = y.val
    rw [hF]
    exact Prod.ext (add_sub_cancel_right _ _) rfl
  have hinj : Injective G := by
    intro x y h
    have he := congrArg Subtype.val h
    change F x = F y at he
    rw [hF,hF] at he
    have hN := congrArg Prod.snd he
    have hK := congrArg Prod.fst he
    change x.2 = y.2 at hN
    change x.1.val - B (L (0,x.2)) = y.1.val - B (L (0,y.2)) at hK
    rw [hN] at hK
    exact Prod.ext (Subtype.ext (sub_left_inj.mp hK)) hN
  let e := (LinearEquiv.ofBijective G ⟨hinj,hsur⟩).toContinuousLinearEquiv
  have he (x : T × N) : (e x).val = F x := rfl
  have heN (x : T × N) : (e x).val.2 = x.2 := congrArg Prod.snd (he x)
  refine ⟨e,fun x ↦ (he x).trans (hF x),heN,?_⟩
  intro y
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using (heN (e.symm y)).symm

end CannasHarness.Chapter27PartialKernelProduct
