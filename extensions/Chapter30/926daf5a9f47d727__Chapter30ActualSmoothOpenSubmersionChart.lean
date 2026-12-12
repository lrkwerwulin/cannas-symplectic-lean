import CannasHarness.Chapter30ActualFiniteSurjectiveSplitChart

/-! Upgrade the actual C¹ null-set projection to a genuine C∞
partial diffeomorphism between open sets. Smoothness is proved at
every point of a common true derivative-invertibility window. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch30BookCircle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem actual_submersion_Cinfty_open_product_projection
    (f : E→F) (U : Set E) (hU : IsOpen U) (x : E) (hx : x∈U)
    (hF : ContDiffOn ℝ ∞ f U) (hN : Surjective (fderiv ℝ f x)) :
    let D := fderiv ℝ f x
    ∃ a : OpenPartialHomeomorph E (F×LinearMap.ker D.toLinearMap),
      x∈a.source ∧ a x=(0,0) ∧ a.source⊆U ∧
      ContDiffOn ℝ ∞ a a.source ∧ ContDiffOn ℝ ∞ a.symm a.target ∧
      ∀ y∈a.source, f y=f x+(a y).1 := by
  let D := fderiv ℝ f x
  let K := LinearMap.ker D.toLinearMap
  obtain ⟨L,hL⟩ := exists_actual_surjection_functional_split D hN
  let B : E→L[ℝ]K := (ContinuousLinearMap.snd ℝ F K).comp L.toContinuousLinearMap
  let T : E→F×K := fun y => (f y-f x,B (y-x))
  have hB : ContDiff ℝ ∞ (fun y : E => B (y-x)) := by
    simpa only [map_sub] using B.contDiff.sub (contDiff_const (c:=B x))
  have hTOn : ContDiffOn ℝ ∞ T U := (hF.sub contDiffOn_const).prodMk hB.contDiffOn
  have hTx : ContDiffAt ℝ ∞ T x := hTOn.contDiffAt (hU.mem_nhds hx)
  have hFD : HasFDerivAt f D x :=
    ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hBD : HasFDerivAt (fun y => B (y-x)) B x := by
    simpa only [map_sub] using B.hasFDerivAt.sub_const (B x)
  have hDL : D.prod B=L.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    exact Prod.ext (hL u).symm rfl
  have hDx : HasFDerivAt T L.toContinuousLinearMap x :=
    hDL ▸ (hFD.sub_const (f x)).prodMk hBD
  let a₀ := hTx.toOpenPartialHomeomorph T hDx (by simp)
  have hx₀ : x∈a₀.source := hTx.mem_toOpenPartialHomeomorph_source hDx (by simp)
  let W : Set (E→L[ℝ]F×K) := {A | ∃ H : E ≃L[ℝ] F×K, H.toContinuousLinearMap=A}
  have hDLn : W∈𝓝 L.toContinuousLinearMap := L.nhds
  have hDn : ContinuousAt (fderiv ℝ T) x :=
    ((hTOn.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hx))
  have hNhd : U∩(fderiv ℝ T ⁻¹' W)∈𝓝 x :=
    inter_mem (hU.mem_nhds hx) (by
      apply hDn
      rwa [hDx.fderiv])
  obtain ⟨V,hVU,hV,hxV⟩ := mem_nhds_iff.mp hNhd
  let a := a₀.restrOpen V hV
  have haV : a.source⊆V := by
    change (a₀.restrOpen V hV).source⊆V
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_right
  have haU : a.source⊆U := haV.trans (hVU.trans inter_subset_left)
  have hxA : x∈a.source := by
    change x∈(a₀.restrOpen V hV).source
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hx₀,hxV⟩
  have ha : ContDiffOn ℝ ∞ a a.source := hTOn.mono haU
  have haInv : ContDiffOn ℝ ∞ a.symm a.target := by
    intro y hy
    have hys := a.map_target hy
    have hz := hVU (haV hys)
    obtain ⟨J,hJ⟩ := hz.2
    have hAt : ContDiffAt ℝ ∞ a (a.symm y) := ha.contDiffAt (a.open_source.mem_nhds hys)
    have hDer : HasFDerivAt a J.toContinuousLinearMap (a.symm y) := by
      rw [hJ]
      exact ((hTOn.contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
    exact (a.contDiffAt_symm hy hDer hAt).contDiffWithinAt
  refine ⟨a,hxA,?_,haU,ha,haInv,?_⟩
  · change T x=(0,0)
    simp [T]
  · intro y _hy
    change f y=f x+(f y-f x)
    abel

#print axioms actual_submersion_Cinfty_open_product_projection
end CannasHarness.Smooth.Ch30BookCircle
