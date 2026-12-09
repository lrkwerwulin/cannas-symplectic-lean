import CannasHarness.Ch22CompactCoadjointStabilizer
import CannasHarness.Ch23ConstRankLocalGraph
import CannasHarness.Ch23NativeOrbitRank

/-! Cannas HW17(3), printed p.139/PDF147:b003, without compactness.
Use an exact local graph of the actual orbit evaluation in a chart
of the unit. Projection to the chart's derivative range has a
genuine local smooth section, and on that same local graph its
fibers are exactly the actual coadjoint fibers. The regular fiber
of that projection is therefore the original stabilizer near the
unit. No global orbit subset is assumed smooth or locally embedded. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Filter Function Topology ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch22CoadjointStabilizerLocalRank
open Ch22NativeCoadjointAction Ch22NativeRegularFiber Ch22CompactCoadjointStabilizer
  Ch23ConstRankLocalGraph Ch23NativeOrbitRank Ch22NativeAdjointBracket

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- The original stabilizer near the unit has a genuine smooth
relative chart modeled on the actual infinitesimal coadjoint
kernel, for every finite-dimensional real Lie group. -/
theorem actual_stabilizer_patch_from_local_rank (ξ : DualModel D) :
    Nonempty (LocalFiberPatch (coadjointEval (G := G) ξ) 1 (coadjointKernel (G := G) ξ)) := by
  letI : MulAction G (DualModel D) := coadjointAction
  let c := chartAt D (1 : G)
  let F : G → DualModel D := coadjointEval (G := G) ξ
  let f : D → DualModel D := F ∘ c.symm
  let x := c (1 : G)
  have hc := mem_chart_source D (1 : G)
  have hx : x ∈ c.target := c.map_source hc
  have hcx : c.symm x = (1 : G) := c.left_inv hc
  have hF : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,DualModel D) ∞ F := coadjointEval_smooth ξ
  have hcOn : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c.symm c.target :=
    contMDiffOn_chart_symm
  have hf : ContDiffOn ℝ ∞ f c.target := (hF.comp_contMDiffOn hcOn).contDiffOn
  have hcD : c.MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,D) := mdifferentiable_chart (1 : G)
  let B (y : D) (hy : y ∈ c.target) : D ≃L[ℝ] D := hcD.symm.mfderiv hy
  let N (g : G) : D →L[ℝ] DualModel D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,DualModel D) F g
  have hderiv (y : D) (hy : y ∈ c.target) :
      fderiv ℝ f y = (N (c.symm y)).comp (B y hy).toContinuousLinearMap := by
    have h := mfderiv_comp y (hF.mdifferentiableAt (x := c.symm y) (by simp))
      (hcD.mdifferentiableAt_symm hy)
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hrange (y : D) (hy : y ∈ c.target) :
      (fderiv ℝ f y).range = (N (c.symm y)).range := by
    rw [hderiv y hy]
    change ((N (c.symm y)).toLinearMap.comp (B y hy).toLinearEquiv.toLinearMap).range =
      (N (c.symm y)).range
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  have hAct : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,DualModel D)) 𝓘(ℝ,DualModel D) ∞
      (fun a : G × DualModel D => a.1 • a.2) := coadjoint_contMDiff
  have hrank (y : D) (hy : y ∈ c.target) :
      Module.finrank ℝ (fderiv ℝ f y).range = Module.finrank ℝ (fderiv ℝ f x).range := by
    rw [hrange y hy,hrange x hx,hcx]
    exact orbitDifferential_constantRank hAct ξ (c.symm y)
  obtain ⟨P⟩ := exists_constRank_local_graph f c.open_target x hx hf hrank
  let R := (fderiv ℝ f x).range
  let Q : DualModel D →L[ℝ] R := P.project
  let u₀ : R := Q (f x)
  let w : G → R := Q ∘ F
  let lift : R → G := c.symm ∘ P.liftParam
  have hu₀ : u₀ ∈ P.paramDomain := P.param_center
  have hl₀ : lift u₀ = (1 : G) := by
    change c.symm (P.liftParam (P.project (f x))) = 1
    rw [P.lift_center,hcx]
  have hw₀ : w (1 : G) = u₀ := by
    change Q (F 1) = Q (F (c.symm x))
    rw [hcx]
  have hQcd : ContDiff ℝ ∞ (Q : DualModel D → R) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := DualModel D) (F := R) Q
  have hQ : ContMDiff 𝓘(ℝ,DualModel D) 𝓘(ℝ,R) ∞ Q := hQcd.contMDiff
  have hw : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ w := hQ.comp hF
  have hl : ContMDiffOn 𝓘(ℝ,R) 𝓘(ℝ,D) ∞ lift P.paramDomain :=
    hcOn.comp P.lift_smooth.contMDiffOn (fun a ha => P.domain_subset (P.lift_mem ha))
  have hlAt := (hl u₀ hu₀).contMDiffAt (P.param_open.mem_nhds hu₀)
  have hread (a : R) (ha : a ∈ P.paramDomain) : w (lift a) = a := P.readout_lift a ha
  have hre : w ∘ lift =ᶠ[𝓝 u₀] (id : R → R) :=
    Filter.eventuallyEq_of_mem (P.param_open.mem_nhds hu₀) hread
  let L : D →L[ℝ] DualModel D := N (1 : G)
  let T : D →L[ℝ] R := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) w (1 : G)
  have hsT : Surjective T := by
    have H := mfderiv_comp u₀ (hw.mdifferentiableAt (x := lift u₀) (by simp))
      (hlAt.mdifferentiableAt (by simp))
    rw [hre.mfderiv_eq,mfderiv_id,hl₀] at H
    have hright := congrArg (fun S : R →L[ℝ] R => S) H
    intro a
    refine ⟨mfderiv 𝓘(ℝ,R) 𝓘(ℝ,D) lift u₀ a,?_⟩
    exact (congrArg (fun S : R →L[ℝ] R => S a) hright).symm
  let U := c.source ∩ c ⁻¹' P.localDomain
  have hU : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source P.domain_open
  have hU₀ : (1 : G) ∈ U := ⟨hc,P.domain_center⟩
  have hfactor (g : G) (hg : g ∈ U) : F g = F (lift (w g)) := by
    have hfg : f (c g) = F g := congrArg F (c.left_inv hg.1)
    have hm : F g ∈ f '' P.localDomain := ⟨c g,hg.2,hfg⟩
    rw [P.range_eq] at hm
    obtain ⟨a,ha,hea⟩ := hm
    have hea' : F (lift a) = F g := hea
    have ha' : w g = a := by
      change Q (F g) = a
      rw [← hea']
      exact hread a ha
    rw [ha']
    exact hea'.symm
  have hFEq : F =ᶠ[𝓝 (1 : G)] ((F ∘ lift) ∘ w) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hU₀) hfactor
  have hE : T = Q.comp L := by
    have H := mfderiv_comp (1 : G) (hQ.mdifferentiableAt (x := F 1) (by simp))
      (hF.mdifferentiableAt (by simp))
    change T = (mfderiv 𝓘(ℝ,DualModel D) 𝓘(ℝ,R) Q (F 1)).comp L at H
    have hDQ₀ : HasFDerivAt (Q : DualModel D → R) Q (F 1) :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := DualModel D) (F := R) Q
    have hDQ : mfderiv 𝓘(ℝ,DualModel D) 𝓘(ℝ,R) Q (F 1) = Q :=
      hDQ₀.hasMFDerivAt.mfderiv
    exact H.trans (congrArg (fun S : DualModel D →L[ℝ] R => S.comp L) hDQ)
  have hLfact : L =
      (mfderiv 𝓘(ℝ,R) 𝓘(ℝ,DualModel D) (F ∘ lift) (w 1)).comp T := by
    have hFlift := (hF.contMDiffAt (x := lift u₀)).comp u₀ hlAt
    have hFlift' : ContMDiffAt 𝓘(ℝ,R) 𝓘(ℝ,DualModel D) ∞ (F ∘ lift) (w 1) :=
      hw₀.symm ▸ hFlift
    exact (hFEq.mfderiv_eq).trans (mfderiv_comp (1 : G)
      (hFlift'.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp)))
  have hKer : T.ker = coadjointKernel (G := G) ξ := by
    ext v
    change T v = 0 ↔ L v = 0
    constructor
    · intro hv
      have H := congrArg (fun S : D →L[ℝ] DualModel D => S v) hLfact
      change L v = mfderiv 𝓘(ℝ,R) 𝓘(ℝ,DualModel D) (F ∘ lift) (w 1) (T v) at H
      rw [hv,map_zero] at H
      exact H
    · intro hv
      rw [hE]
      change Q (L v) = 0
      rw [hv,map_zero]
  obtain ⟨B₀⟩ := exists_localFiberPatch w (1 : G) Set.univ isOpen_univ (by simp)
    hw.contMDiffOn hsT
  let K := coadjointKernel (G := G) ξ
  let B₁ : LocalFiberPatch w 1 K := cast (congrArg (LocalFiberPatch w (1 : G)) hKer) B₀
  let S := B₁.ambient ∩ U
  let W := B₁.parameters ∩ B₁.sectionMap ⁻¹' U
  have hW : IsOpen W := B₁.section_smooth.continuousOn.isOpen_inter_preimage
    B₁.parameters_open hU
  have hW₀ : (0 : K) ∈ W := by
    refine ⟨B₁.parameters_zero,?_⟩
    change B₁.sectionMap 0 ∈ U
    rw [B₁.section_zero]
    exact hU₀
  have hSame (g : G) (hg : g ∈ U) : w g = w 1 ↔ F g = F 1 := by
    constructor
    · intro hwg
      rw [hfactor g hg,hfactor 1 hU₀,hwg]
    · exact congrArg Q
  refine ⟨⟨S,W,B₁.sectionMap,B₁.readout,B₁.ambient_open.inter hU,
    ⟨B₁.ambient_center,hU₀⟩,hW,hW₀,B₁.section_zero,B₁.readout_zero,
    B₁.section_smooth.mono inter_subset_left,B₁.readout_smooth.mono inter_subset_left,
    (fun v hv => B₁.readout_section v hv.1),?_,B₁.section_derivative⟩⟩
  ext g
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hx' : B₁.sectionMap v ∈ B₁.sectionMap '' B₁.parameters := ⟨v,hv.1,rfl⟩
    rw [B₁.section_image] at hx'
    exact ⟨(hSame _ hv.2).mp hx'.1,⟨hx'.2,hv.2⟩⟩
  · rintro ⟨hg,hgS⟩
    have hi : g ∈ {y | w y = w 1} ∩ B₁.ambient := ⟨(hSame g hgS.2).mpr hg,hgS.1⟩
    rw [← B₁.section_image] at hi
    obtain ⟨v,hv,rfl⟩ := hi
    exact ⟨v,⟨hv,hgS.2⟩,rfl⟩

/-- The exact printed pairing radical is the actual smooth-curve
tangent of the native stabilizer, without any compactness premise. -/
theorem stabilizer_tangent_eq_printed_radical (ξ : DualModel D) (X : D) :
    HasStabilizerVelocity (G := G) ξ X ↔
      ∀ Y : D, ξ (tangentBracket (G := G) X Y) = 0 := by
  obtain ⟨P⟩ := actual_stabilizer_patch_from_local_rank (G := G) ξ
  exact ⟨fun h => (coadjointKernel_mem_iff_pairing ξ X).mp (stabilizerVelocity_mem_kernel ξ X h),
    fun h => stabilizerVelocity_of_patch ξ P X ((coadjointKernel_mem_iff_pairing ξ X).mpr h)⟩

end CannasHarness.Smooth.Ch22CoadjointStabilizerLocalRank
