import CannasHarness.Chapter28OpenLinearFiberTransport
import CannasHarness.Chapter28NativeProductCoframePotential

/-! Actual original-G product transport of the true open linear fiber
sets, with native forward/inverse regularity and literal full derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OpenProductFiberTransport
open CannasHarness.Chapter28OpenLinearFiberTransport
variable {D V W G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace G] [ChartedSpace D G]

/-- Actual same-G product homeomorphism. -/
def linearProductHomeomorph (e : V ≃L[ℝ] W) (U : TopologicalSpace.Opens W) :
    (G × linearPreimageOpen e U) ≃ₜ G × U :=
  (Homeomorph.refl G).prodCongr (linearOpenHomeomorph e U)

/-- True native forward product smoothness. -/
theorem linearProductHomeomorph_smooth (e : V ≃L[ℝ] W) (U : TopologicalSpace.Opens W) :
    ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) ∞
      (linearProductHomeomorph (G := G) e U) :=
  contMDiff_fst.prodMk ((linearOpenHomeomorph_smooth e U).comp contMDiff_snd)

theorem linearProductHomeomorph_inverse_smooth (e : V ≃L[ℝ] W) (U : TopologicalSpace.Opens W) :
    ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,W)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) ∞
      (linearProductHomeomorph (G := G) e U).symm :=
  contMDiff_fst.prodMk ((linearOpenHomeomorph_inverse_smooth e U).comp contMDiff_snd)

/-- Native tangent equivalence leaves the actual original G-slot
unchanged and applies exactly the given actual fiber isomorphism. -/
def linearProductTangent (e : V ≃L[ℝ] W) : (D×V) ≃L[ℝ] (D×W) :=
  (ContinuousLinearEquiv.refl ℝ D).prodCongr e

/-- The entire actual product derivative, with no supplied chart jet. -/
theorem linearProductHomeomorph_jet (e : V ≃L[ℝ] W) (U : TopologicalSpace.Opens W)
    (x : G×linearPreimageOpen e U) :
    (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,W))
      (linearProductHomeomorph (G := G) e U) x : (D×V) →L[ℝ] (D×W)) =
        (linearProductTangent (D := D) e).toContinuousLinearMap := by
  have hFst : MDifferentiableAt ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) 𝓘(ℝ,D) (Prod.fst : G×linearPreimageOpen e U → G) x :=
    (contMDiff_fst (n := ∞)).mdifferentiableAt (by simp)
  have hSnd : MDifferentiableAt ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) (Prod.snd : G×linearPreimageOpen e U → linearPreimageOpen e U) x :=
    (contMDiff_snd (n := ∞)).mdifferentiableAt (by simp)
  have hOpen := (linearOpenHomeomorph_smooth e U).mdifferentiableAt (by simp) (x := x.2)
  have hComp := mfderiv_comp x hOpen hSnd
  have hBoth := mfderiv_prodMk hFst (hOpen.comp x hSnd)
  have hSndJet : (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) (Prod.snd : G×linearPreimageOpen e U → linearPreimageOpen e U) x : (D×V) →L[ℝ] V) =
      ContinuousLinearMap.snd ℝ D V := mfderiv_snd
  have hFstJet : (mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,V)) 𝓘(ℝ,D) (Prod.fst : G×linearPreimageOpen e U → G) x : (D×V) →L[ℝ] D) =
      ContinuousLinearMap.fst ℝ D V := mfderiv_fst
  rw [linearOpenHomeomorph_jet,hSndJet] at hComp
  rw [hFstJet,hComp] at hBoth
  exact hBoth

end CannasHarness.Chapter28OpenProductFiberTransport
