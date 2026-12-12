import CannasHarness.Chapter27ActualRestrictedMomentMap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27IntegerSubtorus
section Lie
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- The ACTUAL native multiplication derivative at the genuine identity.
No additive Lie-chart or derivative formula is assumed. -/
theorem actual_mul_identity_derivative (u v : D) :
    (show D × D →L[ℝ] D from mfderiv (𝓘(ℝ,D).prod 𝓘(ℝ,D)) 𝓘(ℝ,D)
      (fun z : G × G => z.1*z.2) (1,1)) (u,v) = u+v := by
  have hm : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,D)) 𝓘(ℝ,D) ∞
      (fun z : G × G => z.1*z.2) := contMDiff_fst.mul contMDiff_snd
  have hh := mfderiv_prod_eq_add_apply (I := 𝓘(ℝ,D)) (I' := 𝓘(ℝ,D)) (I'' := 𝓘(ℝ,D))
    (p := ((1,1) : G × G)) (v := ((u,v) : D × D)) (hm.mdifferentiableAt (by simp))
  have hL : (fun z : G => z*1) = id := funext mul_one
  have hR : (fun z : G => 1*z) = id := funext one_mul
  have hLd := (congrArg (fun F : G → G =>
    (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) F 1)) hL).trans
      (show (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (id : G → G) 1) =
        ContinuousLinearMap.id ℝ D from mfderiv_id)
  have hRd := (congrArg (fun F : G → G =>
    (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) F 1)) hR).trans
      (show (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (id : G → G) 1) =
        ContinuousLinearMap.id ℝ D from mfderiv_id)
  exact hh.trans (congrArg₂ (fun a b : D => a+b)
    (congrArg (fun L : D →L[ℝ] D => L u) hLd)
    (congrArg (fun L : D →L[ℝ] D => L v) hRd))
end Lie

section Functions
variable {E M D G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace E M]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

theorem actual_product_derivative_at_unit (f g : M → G)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ f) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ g)
    (p : M) (hfp : f p = 1) (hgp : g p = 1) :
    (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) (fun q => f q*g q) p) =
      (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p) +
      (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) g p) := by
  let mulG : G × G → G := fun z => z.1*z.2
  have hm : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,D)) 𝓘(ℝ,D) ∞ mulG :=
    contMDiff_fst.mul contMDiff_snd
  have hpair : (show E →L[ℝ] D × D from
      mfderiv 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,D)) (fun q => (f q,g q)) p) =
      (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p).prod
        (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) g p) :=
    mfderiv_prodMk (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have hcomp : (show E →L[ℝ] D from
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) (mulG ∘ (fun q => (f q,g q))) p) =
      (show D × D →L[ℝ] D from
        mfderiv (𝓘(ℝ,D).prod 𝓘(ℝ,D)) 𝓘(ℝ,D) mulG (f p,g p)).comp
      (show E →L[ℝ] D × D from
        mfderiv 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,D)) (fun q => (f q,g q)) p) :=
    mfderiv_comp p (hm.mdifferentiableAt (by simp)) ((hf.prodMk hg).mdifferentiableAt (by simp))
  have hunit := congrArg (fun z : G × G =>
    (show D × D →L[ℝ] D from mfderiv (𝓘(ℝ,D).prod 𝓘(ℝ,D)) 𝓘(ℝ,D) mulG z))
    (show (f p,g p) = ((1,1) : G × G) from Prod.ext hfp hgp)
  have hh := hcomp.trans (congrArg₂ (fun A : D × D →L[ℝ] D => fun B : E →L[ℝ] D × D => A.comp B) hunit hpair)
  apply ContinuousLinearMap.ext
  intro X
  have h := congrArg (fun A : E →L[ℝ] D => A X) hh
  exact h.trans (actual_mul_identity_derivative
    ((show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p) X)
    ((show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) g p) X))

#print axioms actual_product_derivative_at_unit
end Functions
#print axioms actual_mul_identity_derivative
end CannasHarness.Smooth.Ch27IntegerSubtorus
