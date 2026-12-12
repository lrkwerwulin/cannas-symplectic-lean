import CannasHarness.Chapter28OpenProductFiberTransport

/-! Actual ambient inclusion of an original-G times open normed fiber,
and the true inverse jet of the constructed product equivalence. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OpenProductInclusion
open CannasHarness.Chapter28OpenLinearFiberTransport
open CannasHarness.Chapter28OpenProductFiberTransport
variable {D V W G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace G] [ChartedSpace D G]

/-- Actual original-G open-product inclusion. -/
def openProductInclusion (U : TopologicalSpace.Opens V) (z : G×U) : G×V := (z.1,z.2.val)

theorem openProductInclusion_smooth (U : TopologicalSpace.Opens V) :
    ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) ∞ (openProductInclusion (G := G) U) :=
  contMDiff_fst.prodMk ((contMDiff_subtype_val (U := U)).comp contMDiff_snd)

/-- The native derivative of the genuine open-product inclusion is
literally identity, not a supplied tangent identification. -/
theorem openProductInclusion_jet (U : TopologicalSpace.Opens V) (z : G×U) :
    (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,V))
      (openProductInclusion (G := G) U) z : (D×V) →L[ℝ] (D×V)) = ContinuousLinearMap.id ℝ (D×V) := by
  have hI : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) (id : G → G) z.1 :=
    (contMDiff_id (n := ∞)).mdifferentiableAt (by simp)
  have hV : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) (Subtype.val : U → V) z.2 :=
    (contMDiff_subtype_val (U := U) (n := ∞)).mdifferentiableAt (by simp)
  have h := mfderiv_prodMap hI hV
  change (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,V))
    (openProductInclusion (G := G) U) z : (D×V) →L[ℝ] (D×V)) =
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (id : G → G) z.1 : D →L[ℝ] D).prodMap
      (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (Subtype.val : U → V) z.2 : V →L[ℝ] V) at h
  have hIJet : (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (id : G → G) z.1 : D →L[ℝ] D) = ContinuousLinearMap.id ℝ D := mfderiv_id
  have hN := congrArg₂ (fun a : D →L[ℝ] D ↦ fun b : V →L[ℝ] V ↦ a.prodMap b) hIJet (nativeOpen_val_jet U z.2)
  have hId : (ContinuousLinearMap.id ℝ D).prodMap (ContinuousLinearMap.id ℝ V) = ContinuousLinearMap.id ℝ (D×V) := by apply ContinuousLinearMap.ext;intro x;rfl
  exact h.trans (hN.trans hId)

/-- Native inverse product derivative is the actual inverse of the
constructed full tangent equivalence. -/
theorem linearProductHomeomorph_inverse_jet (e : V ≃L[ℝ] W) (U : TopologicalSpace.Opens W) (z : G×U) :
    (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,V))
      (linearProductHomeomorph (G := G) e U).symm z : (D×W) →L[ℝ] (D×V)) =
        (linearProductTangent (D := D) e).symm.toContinuousLinearMap := by
  let f := linearProductHomeomorph (G := G) e U
  have h := mfderiv_comp z ((linearProductHomeomorph_smooth (D := D) (G := G) e U).mdifferentiableAt (by simp))
    ((linearProductHomeomorph_inverse_smooth (D := D) (G := G) e U).mdifferentiableAt (by simp))
  have he : (f ∘ f.symm) = (id : G×U → G×U) := funext f.apply_symm_apply
  have hF := linearProductHomeomorph_jet (D := D) (G := G) e U (f.symm z)
  apply ContinuousLinearMap.ext
  intro v
  apply (linearProductTangent (D := D) e).injective
  have hv := congrArg (fun A : (D×W) →L[ℝ] (D×W) ↦ A v) h
  change (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) (f ∘ f.symm) z : (D×W) →L[ℝ] (D×W)) v =
    (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) f (f.symm z) : (D×V) →L[ℝ] (D×W))
      (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) f.symm z v) at hv
  have hEq := congrArg (fun g : G×U → G×U ↦
    (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) g z : (D×W) →L[ℝ] (D×W)) v) he
  have hId : (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) (id : G×U → G×U) z : (D×W) →L[ℝ] (D×W)) v = v := by rw [mfderiv_id];rfl
  have hFv := congrArg (fun A : (D×V) →L[ℝ] (D×W) ↦
    A (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) f.symm z v)) hF
  exact (hFv.symm.trans (hv.symm.trans (hEq.trans hId))).trans
    ((linearProductTangent (D := D) e).apply_symm_apply v).symm

end CannasHarness.Chapter28OpenProductInclusion
