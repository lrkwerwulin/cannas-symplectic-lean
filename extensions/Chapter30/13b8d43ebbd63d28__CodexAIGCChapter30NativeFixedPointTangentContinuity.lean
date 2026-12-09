import CannasHarness.CodexAIGCChapter30NativeFixedPointInvariantCore
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The actual tangent representation is jointly continuous when
applied to a real tangent vector. Use the honest product tangent
bundle and its zero section, never an assumed coordinate derivative. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6200000
set_option maxSynthPendingDepth 7

noncomputable section
open scoped Manifold ContDiff Topology
open Metric Set Filter MeasureTheory Module Bundle
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Joint continuity of the literal derivative representation on
`Circle × E`, established by the actual bundled derivative of the
smooth action and a genuine fiber embedding at the fixed point. -/
theorem fixedPoint_tangent_apply_continuous (a : NativeCircleAction E M) {p : M}
    (hp : p ∈ a.fixedLocus) :
    Continuous (fun z : Circle × E => a.translateD z.1 p z.2) := by
  let I := 𝓡 1
  let J := 𝓘(ℝ,E)
  let f : Circle × M → M := fun z => a.act z.1 z.2
  let b : E → TangentBundle J M := fun v => ⟨p,v⟩
  let c : Circle → TangentBundle I Circle := Bundle.zeroSection (EuclideanSpace ℝ (Fin 1)) (TangentSpace I)
  let e := equivTangentBundleProd I Circle J M
  let u : Circle × E → TangentBundle (I.prod J) (Circle × M) := fun z => e.symm (c z.1,b z.2)
  let T := tangentMap (I.prod J) J f
  have hc : Continuous c := Bundle.Trivialization.continuous_zeroSection ℝ
  have hb : Topology.IsEmbedding b := FiberBundle.totalSpaceMk_isEmbedding E (TangentSpace J) p
  have he : Continuous e.symm :=
    (show ContMDiff (I.tangent.prod J.tangent) (I.prod J).tangent ∞ e.symm from
      contMDiff_equivTangentBundleProd_symm).continuous
  have hu : Continuous u :=
    he.comp ((hc.comp continuous_fst).prodMk (hb.continuous.comp continuous_snd))
  have hT : Continuous T := a.smooth.continuous_tangentMap (by simp)
  have hval (z : Circle × E) : T (u z) = b (a.translateD z.1 p z.2) := by
    let j : M → Circle × M := fun x => (z.1,x)
    have hj : ContMDiff J (I.prod J) ∞ j := contMDiff_const.prodMk contMDiff_id
    have h₁ : tangentMap J (I.prod J) j (b z.2) = u z := tangentMap_prod_right
    have h₂ := tangentMap_comp_at (b z.2)
      ((a.smooth (j p)).mdifferentiableAt (by simp)) ((hj p).mdifferentiableAt (by simp))
    change tangentMap J J (a.act z.1) (b z.2) = T (tangentMap J (I.prod J) j (b z.2)) at h₂
    rw [h₁] at h₂
    rw [← h₂]
    change (⟨a.act z.1 p,a.translateD z.1 p z.2⟩ : TangentBundle J M) =
      ⟨p,a.translateD z.1 p z.2⟩
    exact congrArg (fun q : M => (⟨q,a.translateD z.1 p z.2⟩ : TangentBundle J M)) (hp z.1)
  exact hb.continuous_iff.mpr ((hT.comp hu).congr hval)

end CannasHarness.Smooth.NativeCartanExcision
