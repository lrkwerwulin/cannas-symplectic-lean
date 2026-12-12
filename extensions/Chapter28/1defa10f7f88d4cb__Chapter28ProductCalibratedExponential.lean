import CannasHarness.Chapter28CalibratedExponential

/-! Ordinary-model presentation of the unchanged standard binary product
atlas, and actual product of calibrated exponentials. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ProductCalibratedExponential
open CannasHarness.Chapter28CalibratedExponential
variable {D E G H : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [CommGroup H] [TopologicalSpace H] [ChartedSpace E H]

/-- The standard product atlas itself; only ModelProd's type tag is unfolded. -/
@[implicit_reducible] def ordinaryProductChartedSpace : ChartedSpace (D × E) (G × H) :=
  prodChartedSpace D G E H

/-- The original standard product Lie structure, not a replacement atlas. -/
theorem ordinaryProduct_lieGroup [LieGroup 𝓘(ℝ,D) ∞ G] [LieGroup 𝓘(ℝ,E) ∞ H] :
    letI : ChartedSpace (D × E) (G × H) := ordinaryProductChartedSpace
    LieGroup 𝓘(ℝ,D × E) ∞ (G × H) := by
  letI : ChartedSpace (D × E) (G × H) := ordinaryProductChartedSpace
  rw [modelWithCornersSelf_prod]
  exact Prod.instLieGroup

/-- Actual product exponential in the actual standard product atlas. -/
def productCalibratedExponential (e : CalibratedExponential D G) (f : CalibratedExponential E H) :
    letI : ChartedSpace (D × E) (G × H) := ordinaryProductChartedSpace
    CalibratedExponential (D × E) (G × H) := by
  letI : ChartedSpace (D × E) (G × H) := ordinaryProductChartedSpace
  let exp : D × E → G × H := fun x ↦ (e.exp x.1,f.exp x.2)
  have hd : ContMDiff 𝓘(ℝ,D × E) 𝓘(ℝ,D) ∞ (Prod.fst : D × E → D) := contDiff_fst.contMDiff
  have he : ContMDiff 𝓘(ℝ,D × E) 𝓘(ℝ,E) ∞ (Prod.snd : D × E → E) := contDiff_snd.contMDiff
  have hs : ContMDiff 𝓘(ℝ,D × E) 𝓘(ℝ,D × E) ∞ exp := by
    have h : ContMDiff 𝓘(ℝ,D × E) (𝓘(ℝ,D).prod 𝓘(ℝ,E)) ∞ exp :=
      (e.smooth.comp hd).prodMk (f.smooth.comp he)
    rw [← modelWithCornersSelf_prod] at h
    exact h
  have hm : (show (D × E) →L[ℝ] (D × E) from
      mfderiv 𝓘(ℝ,D × E) 𝓘(ℝ,D × E) exp 0) = ContinuousLinearMap.id ℝ (D × E) := by
    have h1 := mfderiv_comp (f := Prod.fst) (g := e.exp) (0 : D × E)
      (e.smooth.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
    have h2 := mfderiv_comp (f := Prod.snd) (g := f.exp) (0 : D × E)
      (f.smooth.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,fderiv_fst] at h1
    rw [mfderiv_eq_fderiv,fderiv_snd] at h2
    change (show (D × E) →L[ℝ] D from
      mfderiv 𝓘(ℝ,D × E) 𝓘(ℝ,D) (e.exp ∘ (Prod.fst : D × E → D)) (0 : D × E)) =
      (exponentialDifferential e 0).comp (ContinuousLinearMap.fst ℝ D E) at h1
    change (show (D × E) →L[ℝ] E from
      mfderiv 𝓘(ℝ,D × E) 𝓘(ℝ,E) (f.exp ∘ (Prod.snd : D × E → E)) (0 : D × E)) =
      (exponentialDifferential f 0).comp (ContinuousLinearMap.snd ℝ D E) at h2
    have he0 : exponentialDifferential e 0 = ContinuousLinearMap.id ℝ D := e.derivative_zero
    have hf0 : exponentialDifferential f 0 = ContinuousLinearMap.id ℝ E := f.derivative_zero
    rw [he0] at h1
    rw [hf0] at h2
    have hp := mfderiv_prodMk (x := (0 : D × E)) ((e.smooth.comp hd).mdifferentiableAt (by simp))
      ((f.smooth.comp he).mdifferentiableAt (by simp))
    rw [← modelWithCornersSelf_prod] at hp
    let d1 : (D × E) →L[ℝ] D := mfderiv 𝓘(ℝ,D × E) 𝓘(ℝ,D) (e.exp ∘ (Prod.fst : D × E → D)) (0 : D × E)
    let d2 : (D × E) →L[ℝ] E := mfderiv 𝓘(ℝ,D × E) 𝓘(ℝ,E) (f.exp ∘ (Prod.snd : D × E → E)) (0 : D × E)
    have hd1 : d1 = (ContinuousLinearMap.id ℝ D).comp (ContinuousLinearMap.fst ℝ D E) := h1
    have hd2 : d2 = (ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.snd ℝ D E) := h2
    change (show (D × E) →L[ℝ] (D × E) from
      mfderiv 𝓘(ℝ,D × E) 𝓘(ℝ,D × E) exp 0) = d1.prod d2 at hp
    rw [hp,hd1,hd2]
    ext x <;> rfl
  refine ⟨exp,?_,?_,hs,hm⟩
  · exact Prod.ext e.zero f.zero
  · intro x y
    exact Prod.ext (e.add x.1 y.1) (f.add x.2 y.2)

end CannasHarness.Chapter28ProductCalibratedExponential
