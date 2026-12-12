import CannasHarness.Chapter30ActualFiniteSurjectiveSplitChart
import CannasHarness.Chapter30ActualNativeChartHaarRegular
import CannasHarness.Chapter30ActualCoverAdaptedNativeAtlas

/-! Native smooth submersion charts without importing a missing
manifold submersion theorem. Build the real inverse-function chart
and restrict it to an open neighborhood of invertible derivatives,
obtaining actual C∞ forward and inverse maps on the whole chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceLevelAtlas
open Ch30BookCircle Ch30DirectRegularSource Ch30ActualCoverLiouville

variable {E F K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,F×K)
local notation "RK" => Module.finrank ℝ K

/-- Use the literal submersion map as first coordinate. The fixed
second model can be any finite-dimensional normed space of the
correct dimension, which is essential to glue all level charts. -/
theorem exists_actual_CInfinity_split_projection_chart
    (g : E→F) (U : Set E) (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (x : E) (hx : x∈U) (hR : Surjective (fderiv ℝ g x))
    (hDim : Module.finrank ℝ E=Module.finrank ℝ F+RK) :
    ∃ a : PartialDiffeomorph IE IP E (F×K) ∞,
      x∈a.source ∧ a.source⊆U ∧ ∀ y∈a.source,(a y).1=g y := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let D : E→L[ℝ]F := fderiv ℝ g x
  let Lker := D.toLinearMap.ker
  obtain ⟨L,hL⟩ := exists_actual_surjection_functional_split D hR
  have hDimK : Module.finrank ℝ Lker=RK := by
    have hd := D.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hR,finrank_top] at hd
    change Module.finrank ℝ F+Module.finrank ℝ Lker=Module.finrank ℝ E at hd
    exact Nat.add_left_cancel (hd.trans hDim)
  let eK : Lker≃L[ℝ]K := (LinearEquiv.ofFinrankEq Lker K hDimK).toContinuousLinearEquiv
  let L₁ : E≃L[ℝ](F×K) := L.trans ((ContinuousLinearEquiv.refl ℝ F).prodCongr eK)
  let B : E→L[ℝ]K := (ContinuousLinearMap.snd ℝ F K).comp L₁.toContinuousLinearMap
  let t : E→F×K := fun y=>(g y,B (y-x))
  have hB : ContDiff ℝ ∞ (fun y : E=>B (y-x)) := by
    simpa only [map_sub] using B.contDiff.sub (contDiff_const (c:=B x))
  have ht : ContDiffOn ℝ ∞ t U := hg.prodMk hB.contDiffOn
  have hta : ContDiffAt ℝ ∞ t x := ht.contDiffAt (hU.mem_nhds hx)
  have hD : HasFDerivAt g D x := ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hBD : HasFDerivAt (fun y : E=>B (y-x)) B x := by
    simpa only [map_sub] using B.hasFDerivAt.sub_const (B x)
  have hDL : D.prod B=L₁.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    exact Prod.ext (hL u).symm rfl
  have htD : HasFDerivAt t L₁.toContinuousLinearMap x := hDL ▸ hD.prodMk hBD
  let a₀ := hta.toOpenPartialHomeomorph t htD (by simp)
  let Ieq : Set (E→L[ℝ](F×K)) := range ((↑) : (E≃L[ℝ](F×K))→E→L[ℝ](F×K))
  let V := U∩(fderiv ℝ t)⁻¹' Ieq
  have hV : IsOpen V := (ht.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage
    hU ContinuousLinearEquiv.isOpen
  have hxV : x∈V := ⟨hx,⟨L₁,htD.fderiv.symm⟩⟩
  let a := a₀.restrOpen V hV
  have haX : x∈a.source := ⟨hta.mem_toOpenPartialHomeomorph_source htD (by simp),hxV⟩
  have haU : a.source⊆U := fun _ hy=>hy.2.1
  have hsa : ContDiffOn ℝ ∞ (a : E→F×K) a.source := ht.mono haU
  have hia : ContDiffOn ℝ ∞ (a.symm : F×K→E) a.target := by
    intro y hy
    have hz : a.symm y∈a.source := a.map_target hy
    obtain ⟨L₂,h₂⟩ := hz.2.2
    have ha : ContDiffAt ℝ ∞ (a : E→F×K) (a.symm y) :=
      ht.contDiffAt (hU.mem_nhds (haU hz))
    have hd : HasFDerivAt a L₂.toContinuousLinearMap (a.symm y) := by
      rw [h₂]
      exact (ha.differentiableAt (by simp)).hasFDerivAt
    exact (a.contDiffAt_symm hy hd ha).contDiffWithinAt
  let P : PartialDiffeomorph IE IP E (F×K) ∞ :=
    { toPartialEquiv := a.toPartialEquiv
      open_source := a.open_source
      open_target := a.open_target
      contMDiffOn_toFun := hsa.contMDiffOn
      contMDiffOn_invFun := hia.contMDiffOn }
  exact ⟨P,haX,haU,fun _ _=>rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual native split chart of the original smooth map. In this
chart the first coordinate is the literal original value, not a
replacement coordinate or value modulo a change of basis. -/
theorem exists_actual_native_CInfinity_split_projection_chart
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (p : M)
    (hR : Surjective (mfderiv IE IF f p : E→L[ℝ]F))
    (hDim : Module.finrank ℝ E=Module.finrank ℝ F+RK) :
    ∃ a : PartialDiffeomorph IE IP M (F×K) ∞,
      p∈a.source ∧ ∀ y∈a.source,(a y).1=f y := by
  let c := actualCoverTargetChart (E:=E) p
  let g : E→F := f∘c.symm
  have hc : p∈c.source := mem_chart_source E p
  have hg : ContDiffOn ℝ ∞ g c.target := (hf.comp_contMDiffOn c.contMDiffOn_invFun).contDiffOn
  have hD : fderiv ℝ g (c p)=mfderiv IE IF f p := actual_written_native_fderiv_center f hf p
  have hRg : Surjective (fderiv ℝ g (c p)) := hD.symm ▸ hR
  obtain ⟨a,ha,_,hFirst⟩ :=
    exists_actual_CInfinity_split_projection_chart (K:=K) g c.target c.open_target hg (c p)
      (c.map_source hc) hRg hDim
  refine ⟨c.trans a,⟨hc,ha⟩,fun y hy=>?_⟩
  have h := hFirst (c y) hy.2
  change (a (c y)).1=f (c.symm (c y)) at h
  exact h.trans (congrArg f (c.left_inv hy.1))

#print axioms exists_actual_CInfinity_split_projection_chart
#print axioms exists_actual_native_CInfinity_split_projection_chart
end CannasHarness.Smooth.Ch30ActualSliceLevelAtlas
