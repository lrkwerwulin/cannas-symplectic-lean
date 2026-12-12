import CannasHarness.Chapter06RiemannianSmoothLocalIFT
import CannasHarness.Chapter30ActualFiniteSurjectiveSplitChart
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! §18.4: a genuine smooth projection chart of a regular joint map in
the original ambient manifold. The chart uses a uniform model of the
correct dimension, rather than a supplied chart or a merely continuous
inverse. The two old general IFT/splitting suppliers are reused. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function ContinuousLinearMap Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch18JointRegular
open Ch06RiemannianCoordinates Ch30BookCircle

variable {E M F Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- The exact nonlinear chart of the named map, on its actual original
source. Its first coordinate equals the map at every source point. -/
theorem actualJointMap_projectionChart (f : M → F)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (p : M)
    (hr : Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + Module.finrank ℝ Q) :
    ∃ A : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F × Q) M (F × Q) ∞,
      p ∈ A.source ∧ ∀ q ∈ A.source, (A q).1 = f q := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let e := real_chart_partialDiffeomorph (F := E) p
  have hps : p ∈ e.source := mem_extChartAt_source p
  let x := e p
  have hx : x ∈ e.target := e.toPartialEquiv.map_source hps
  have hxp : e.symm x = p := e.toPartialEquiv.left_inv hps
  let g : E → F := f ∘ e.symm
  let D : E →L[ℝ] F := fderiv ℝ g x
  have hG : ContDiffOn ℝ ∞ g e.target := (hf.comp_contMDiffOn e.symm.contMDiffOn).contDiffOn
  have hinv :=
    (e.symm.contMDiffOn x hx).contMDiffAt (e.open_target.mem_nhds hx)
  have hD : Surjective D := by
    have hE := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ,E)) hx
    rw [show Set.range (𝓘(ℝ,E)) = (univ : Set E) by simp,mfderivWithin_univ] at hE
    have hCh := mfderiv_comp x (hf.mdifferentiableAt (by simp)) (hinv.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,hxp] at hCh
    change D = _ at hCh
    rw [hCh]
    exact hr.comp hE.surjective
  let K := LinearMap.ker D.toLinearMap
  obtain ⟨L,hL⟩ := exists_actual_surjection_functional_split D hD
  have hK : Module.finrank ℝ K = Module.finrank ℝ Q := by
    have h := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
    rw [LinearMap.range_eq_top.mpr hD,finrank_top,hdim] at h
    exact Nat.add_left_cancel h
  let L₁ : E ≃L[ℝ] F × Q :=
    L.trans ((ContinuousLinearEquiv.refl ℝ F).prodCongr
      (LinearEquiv.ofFinrankEq K Q hK).toContinuousLinearEquiv)
  have hL₁ (z : E) : (L₁ z).1 = D z := hL z
  let b : E →L[ℝ] Q := (ContinuousLinearMap.snd ℝ F Q).comp L₁.toContinuousLinearMap
  let P : E → F × Q := fun u => (g u,b u)
  have hP : ContDiffOn ℝ ∞ P e.target := hG.prodMk b.contDiff.contDiffOn
  have hgD : HasFDerivAt g D x :=
    ((hG.contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hDP : HasFDerivAt P L₁.toContinuousLinearMap x := by
    have hd := hgD.prodMk b.hasFDerivAt
    have he : D.prod b = L₁.toContinuousLinearMap :=
      ContinuousLinearMap.ext (fun z => Prod.ext (hL₁ z).symm rfl)
    exact he ▸ hd
  have hIs : (fderiv ℝ P x).IsInvertible := ⟨L₁,hDP.fderiv.symm⟩
  obtain ⟨A,hA,_,hP_eq⟩ := real_smooth_ift_on_open e.open_target hP hx hIs
  refine ⟨e.trans A,⟨hps,hA⟩,?_⟩
  intro q hq
  change (A (e q)).1 = f q
  rw [show A (e q) = P (e q) from congrFun hP_eq (e q)]
  change f (e.symm (e q)) = f q
  exact congrArg f (show e.symm (e q) = q from e.toPartialEquiv.left_inv hq.1)

#print axioms actualJointMap_projectionChart
end CannasHarness.Smooth.Ch18JointRegular
