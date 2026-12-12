import CannasHarness.Chapter30ActualSmoothNativeMomentProjection
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! True local smooth tangent lift of any fixed target direction
through the original real finite-dimensional moment. Smoothness is
bundled in the actual native tangent bundle. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold Bundle
namespace CannasHarness.Smooth.Ch30BookCircle

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- The actual smooth native inverse projection chart lifts constant
(η,0) to the original declared target direction η on a true open
physical neighborhood. No metric or chosen smooth lift is a premise. -/
theorem actual_native_local_transverse_moment_section
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (p : M)
    (hp : Surjective (mfderiv IE IF f p)) (η : F) :
    ∃ (U : Set M) (V : (q : M)→TangentSpace IE q),
      IsOpen U ∧ p∈U ∧
      ContMDiffOn IE (IE).tangent ∞ (fun q => (⟨q,V q⟩ : TangentBundle IE M)) U ∧
      ∀ q∈U, (mfderiv IE IF f q) (V q)=η := by
  obtain ⟨c,hpc,_hc0,hcs,hci,hClock⟩ := actual_smooth_native_moment_projection f hf p hp
  let D : E→L[ℝ]F := mfderiv IE IF f p
  let K := LinearMap.ker D.toLinearMap
  let H := F×K
  let e : H := (η,0)
  let P : H → TangentBundle 𝓘(ℝ,H) H := fun y => ⟨y,e⟩
  let Q : H → ModelProd H H := fun y => (y,e)
  have hQ : ContMDiff 𝓘(ℝ,H) (𝓘(ℝ,H)).tangent ∞ Q := by
    change ContMDiff 𝓘(ℝ,H) ((𝓘(ℝ,H)).prod 𝓘(ℝ,H)) ∞ Q
    rw [← modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk contDiff_const).contMDiff
  have hH : ContMDiff (𝓘(ℝ,H)).tangent (𝓘(ℝ,H)).tangent ∞
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,H)).symm : ModelProd H H→TangentBundle 𝓘(ℝ,H) H) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  have hP : ContMDiff 𝓘(ℝ,H) (𝓘(ℝ,H)).tangent ∞ P := hH.comp hQ
  let T := tangentMapWithin 𝓘(ℝ,H) IE c.symm c.target
  have hT : ContMDiffOn (𝓘(ℝ,H)).tangent (IE).tangent ∞ T
      (Bundle.TotalSpace.proj ⁻¹' c.target) :=
    hci.contMDiffOn_tangentMapWithin (by simp) c.open_target.uniqueMDiffOn
  let V : (q : M)→TangentSpace IE q := fun q =>
    (show H→L[ℝ]E from mfderiv 𝓘(ℝ,H) IE c.symm (c q)) e
  have hV : ContMDiffOn IE (IE).tangent ∞ (fun q => (⟨q,V q⟩ : TangentBundle IE M)) c.source := by
    have h := hT.comp (hP.comp_contMDiffOn hcs)
      (show MapsTo (P ∘ c) c.source (Bundle.TotalSpace.proj ⁻¹' c.target) from
        fun _ hq => c.map_source hq)
    refine h.congr ?_
    intro q hq
    have hy : c q∈c.target := c.map_source hq
    have hD := ((hci (c q) hy).contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
    have hEq : c.symm (c q)=q := c.left_inv hq
    change (⟨q,V q⟩ : TangentBundle IE M)=T (P (c q))
    dsimp only [T]
    have hD' : UniqueMDiffWithinAt 𝓘(ℝ,H) c.target (c q) := c.open_target.uniqueMDiffOn _ hy
    rw [tangentMapWithin_eq_tangentMap hD' hD]
    exact Bundle.TotalSpace.ext hEq.symm HEq.rfl
  refine ⟨c.source,V,c.open_source,hpc,hV,fun q hq => ?_⟩
  let y := c q
  have hy : y∈c.target := c.map_source hq
  have hq' : c.symm y=q := c.left_inv hq
  have hci' := (hci _ hy).contMDiffAt (c.open_target.mem_nhds hy)
  let g : H→F := f ∘ c.symm
  let J : H→L[ℝ]F := ContinuousLinearMap.fst ℝ F K
  have hg : g=ᶠ[𝓝 y] (fun u => f p+J u) := by
    filter_upwards [c.open_target.mem_nhds hy] with u hu
    change f (c.symm u)=f p+u.1
    rw [hClock _ (c.map_target hu),c.right_inv hu]
  have hFD : HasFDerivAt (fun u => f p+J u) J y := J.hasFDerivAt.const_add (f p)
  let A : H→L[ℝ]E := mfderiv 𝓘(ℝ,H) IE c.symm y
  let B : E→L[ℝ]F := mfderiv IE IF f (c.symm y)
  have hG : (show H→L[ℝ]F from mfderiv 𝓘(ℝ,H) IF g y)=J :=
    hg.mfderiv_eq.trans hFD.hasMFDerivAt.mfderiv
  have hChain : B.comp A=J :=
    (mfderiv_comp y (hf.mdifferentiableAt (by simp)) (hci'.mdifferentiableAt (by simp))).symm.trans hG
  let d : M→E→L[ℝ]F := fun z => mfderiv IE IF f z
  have hEval : d (c.symm y) (A e)=η :=
    congrArg (fun L : H→L[ℝ]F => L e) hChain
  change d q (A e)=η
  rw [← hq']
  exact hEval

#print axioms actual_native_local_transverse_moment_section
end CannasHarness.Smooth.Ch30BookCircle
