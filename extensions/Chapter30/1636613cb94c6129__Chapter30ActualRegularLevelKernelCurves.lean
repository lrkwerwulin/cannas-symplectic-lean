import CannasHarness.Chapter30NativeFreeCircleRegularity
import CannasHarness.Chapter27ActualNativeFullProjectionChart

/-! Actual curves in the original scalar level with every prescribed
kernel tangent, derived by the native submersion IFT. This is a first
step toward Lemma 30.6; it does not postulate a level atlas or a tube. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16500000

noncomputable section
open Set Function Filter Topology ChartedSpace Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27ActualRegularLeaf

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual inverse extended chart has identity native derivative at
its center, in the same trivialized model used by original forms. -/
theorem actual_inverse_extChart_hasMFDerivAt_center (p : M) :
    let φ := extChartAt 𝓘(ℝ,E) p
    HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,E) φ.symm (φ p) (ContinuousLinearMap.id ℝ E) := by
  dsimp only
  let φ := extChartAt 𝓘(ℝ,E) p
  have hx : φ p∈φ.target := φ.map_source (mem_extChartAt_source p)
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ.symm (φ p) :=
    (contMDiffOn_extChartAt_symm p _ hx).contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hx)
  have hd := hc.mdifferentiableAt (by simp)
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ,E)) (x := p)
  change (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) φ.symm (range 𝓘(ℝ,E)) (φ p) : E →L[ℝ] E) =
    ContinuousLinearMap.id ℝ E at h
  rw [show range 𝓘(ℝ,E)=univ from ModelWithCorners.range_eq_univ 𝓘(ℝ,E),mfderivWithin_univ] at h
  exact h ▸ hd.hasMFDerivAt

variable [CompleteSpace E]

/-- Every real native kernel vector is the derivative of an actual
curve with values in the true original level in a neighborhood of
time zero. Neither a manifold structure on that level nor a
differentiable lifting witness is supplied by the hypotheses. -/
theorem actual_native_regular_level_has_all_kernel_curves
    (μ : M → ℝ) (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ) (p : M) (v : E)
    (hR : Surjective (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p))
    (hv : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p) v=0) :
    ∃ c : ℝ → M, c 0=p ∧
      HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight v) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), μ (c t)=μ p := by
  let φ := extChartAt 𝓘(ℝ,E) p
  let u := φ p
  let f : E → ℝ := μ ∘ φ.symm
  let D : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p
  let K := LinearMap.ker D.toLinearMap
  have hpC : p∈φ.source := mem_extChartAt_source p
  have hu : u∈φ.target := φ.map_source hpC
  have hInv : φ.symm u=p := φ.left_inv hpC
  have hf : ContDiffAt ℝ ∞ f u :=
    (hμ.contMDiffAt.comp u ((contMDiffOn_extChartAt_symm p u hu).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hu))).contDiffAt
  have hD : HasFDerivAt f D u := actual_extChart_inverse_derivative_at_center μ hμ p
  obtain ⟨L,hL⟩ := actual_full_projection_derivative_equiv D hR
  let B : E →L[ℝ] K := (ContinuousLinearMap.snd ℝ ℝ K).comp L.toContinuousLinearMap
  let T : E → ℝ × K := fun w => (f w-f u,B (w-u))
  have hT : ContDiffAt ℝ ∞ T u := (hf.sub contDiffAt_const).prodMk
    (B.contDiff.contDiffAt.comp u (contDiffAt_id.sub contDiffAt_const))
  have hB : HasFDerivAt (fun w => B (w-u)) B u := by
    simpa only [map_sub] using B.hasFDerivAt.sub_const (B u)
  have hLcom : D.prod B = L.toContinuousLinearMap :=
    ContinuousLinearMap.ext (fun w => Prod.ext (hL w).symm rfl)
  have hDT : HasFDerivAt T L.toContinuousLinearMap u := hLcom ▸ (hD.sub_const (f u)).prodMk hB
  have hStrict : HasStrictFDerivAt T L.toContinuousLinearMap u :=
    hT.hasStrictFDerivAt' hDT (by simp)
  let a := hStrict.toOpenPartialHomeomorph T
  have hau : u∈a.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hTu : T u=0 := by
    change (f u-f u,B (u-u))=0
    rw [sub_self,sub_self,map_zero]
    rfl
  have hA0 : (0 : ℝ × K)∈a.target := hTu ▸ a.map_source hau
  have hInvA : a.symm 0=u := hTu ▸ a.left_inv hau
  have hAder : HasFDerivAt a.symm L.symm.toContinuousLinearMap (0 : ℝ × K) :=
    hTu ▸ hStrict.to_localInverse.hasFDerivAt
  let Lline : ℝ →L[ℝ] ℝ × K := (ContinuousLinearMap.id ℝ ℝ).smulRight (L v)
  have hl0 : Lline 0=0 := map_zero Lline
  let c : ℝ → M := φ.symm ∘ a.symm ∘ Lline
  have hc0 : c 0=p := by
    change φ.symm (a.symm (Lline 0))=p
    rw [hl0,hInvA,hInv]
  have hA : HasMFDerivAt 𝓘(ℝ,ℝ × K) 𝓘(ℝ,E) a.symm (Lline 0)
      L.symm.toContinuousLinearMap := by
    rw [hl0]
    exact hAder.hasMFDerivAt
  have hF : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,E) φ.symm (a.symm (Lline 0))
      (ContinuousLinearMap.id ℝ E) := by
    rw [hl0,hInvA]
    exact actual_inverse_extChart_hasMFDerivAt_center p
  have hC : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0
      ((ContinuousLinearMap.id ℝ E).comp (L.symm.toContinuousLinearMap.comp Lline)) :=
    hF.comp 0 (hA.comp 0 Lline.hasFDerivAt.hasMFDerivAt)
  have hcDer : (ContinuousLinearMap.id ℝ E).comp (L.symm.toContinuousLinearMap.comp Lline) =
      (ContinuousLinearMap.id ℝ ℝ).smulRight v := by
    apply ContinuousLinearMap.ext
    intro t
    change L.symm (t • L v)=t • v
    rw [map_smul,L.symm_apply_apply]
  refine ⟨c,hc0,hcDer ▸ hC,?_⟩
  have hNear : ∀ᶠ t in 𝓝 (0:ℝ), Lline t∈a.target := by
    apply Lline.continuous.continuousAt
    exact a.open_target.mem_nhds (hl0.symm ▸ hA0)
  filter_upwards [hNear] with t ht
  have he : T (a.symm (Lline t))=Lline t := a.right_inv ht
  have hz : (Lline t).1=0 := by
    change t*(L v).1=0
    rw [hL v,hv,mul_zero]
  have hEq := (congrArg Prod.fst he).trans hz
  change f (a.symm (Lline t))-f u=0 at hEq
  change f (a.symm (Lline t))=μ p
  exact (sub_eq_zero.mp hEq).trans (congrArg μ hInv)

#print axioms actual_inverse_extChart_hasMFDerivAt_center
#print axioms actual_native_regular_level_has_all_kernel_curves
end CannasHarness.Smooth.Ch30ActualCircleCoupling
