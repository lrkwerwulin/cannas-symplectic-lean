import CannasHarness.Chapter30ActualNativeSliceLevelAtlas

/-! The derivative of the literal level inclusion is injective and
its image is exactly the actual native moment kernel. This compares
actual tangent models, not just vector spaces with equal dimension. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceLevelAtlas
open Ch30ActualCoverLiouville

variable {E F K M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => 𝓘(ℝ,F×K)

theorem actual_native_fixed_level_inclusion_jet_range
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (c : F)
    (hRank : ∀ p : ActualNativeFixedLevel f c,Surjective (mfderiv IE IF f p.val : E→L[ℝ]F))
    (hDim : ∀ _p : ActualNativeFixedLevel f c,
      Module.finrank ℝ E=Module.finrank ℝ F+Module.finrank ℝ K)
    (p : ActualNativeFixedLevel f c) :
    letI := actualNativeFixedLevelChartedSpace f hf c hRank hDim
    let j := (mfderiv IK IE (Subtype.val : ActualNativeFixedLevel f c→M) p : K→L[ℝ]E)
    Injective j ∧ j.toLinearMap.range=(mfderiv IE IF f p.val : E→L[ℝ]F).toLinearMap.ker := by
  letI := actualNativeFixedLevelChartedSpace f hf c hRank hDim
  letI : IsManifold IK ∞ (ActualNativeFixedLevel f c) :=
    actual_native_fixed_level_isManifold f hf c hRank hDim
  let i : ActualNativeFixedLevel f c→M := Subtype.val
  let J : K→L[ℝ]E := mfderiv IK IE i p
  let R : E→L[ℝ]F := mfderiv IE IF f p.val
  let a := actualNativeFixedLevelAmbientSplit f hf c hRank hDim p
  let b := actualCoverTargetChart (E:=K) p
  have hA0 := actual_native_fixed_level_ambient_split_spec f hf c hRank hDim p
  have ha : p.val∈a.source := hA0.1
  have hb : p∈b.source := mem_chart_source K p
  have hLa : IsLocalDiffeomorphAt IE IP ∞ (a : M→F×K) p.val := ⟨a,ha,fun _ _=>rfl⟩
  have hLb : IsLocalDiffeomorphAt IK IK ∞ (b : ActualNativeFixedLevel f c→K) p :=
    ⟨b,hb,fun _ _=>rfl⟩
  let A : E≃L[ℝ](F×K) := hLa.mfderivToContinuousLinearEquiv (by simp)
  let C : K≃L[ℝ]K := hLb.mfderivToContinuousLinearEquiv (by simp)
  have hi : ContMDiff IK IE ∞ i := actual_native_fixed_level_inclusion_smooth f hf c hRank hDim
  have hj : HasMFDerivAt IK IE i p J := (hi.mdifferentiableAt (by simp)).hasMFDerivAt
  have hda : HasMFDerivAt IE IP a p.val A.toContinuousLinearMap :=
    (hLa.mdifferentiableAt (by simp)).hasMFDerivAt
  have hdb : HasMFDerivAt IK IK b p C.toContinuousLinearMap :=
    (hLb.mdifferentiableAt (by simp)).hasMFDerivAt
  let axis : K→F×K := actualFixedLevelAxis c
  let B : K→L[ℝ](F×K) := (0 : K→L[ℝ]F).prod (ContinuousLinearMap.id ℝ K)
  have hAxis : HasMFDerivAt IK IP axis (b p) B :=
    ((hasFDerivAt_const (𝕜:=ℝ) c (b p)).prodMk (hasFDerivAt_id (𝕜:=ℝ) (b p))).hasMFDerivAt
  have hLoc : (a : M→F×K)∘i=ᶠ[𝓝 p] axis∘b := by
    refine Filter.eventuallyEq_of_mem (b.open_source.mem_nhds hb) (fun x hx=>?_ )
    have hxA : x.val∈a.source := hx
    change a x.val=(c,(a x.val).2)
    exact Prod.ext ((hA0.2 x.val hxA).trans x.property) rfl
  have hd := (hda.comp p hj).mfderiv.symm.trans
    ((hLoc.mfderiv_eq (I:=IK) (I':=IP)).trans (hAxis.comp p hdb).mfderiv)
  have hSplit (u : K) : A (J u)=(0,C u) := DFunLike.congr_fun hd u
  let F₁ : F×K→L[ℝ]F := ContinuousLinearMap.fst ℝ F K
  have hFLoc : f=ᶠ[𝓝 p.val] F₁∘a := by
    refine Filter.eventuallyEq_of_mem (a.open_source.mem_nhds ha) (fun x hx=>?_ )
    exact (hA0.2 x hx).symm
  have hDF : HasMFDerivAt IP IF F₁ (a p.val) F₁ := F₁.hasFDerivAt.hasMFDerivAt
  have hProj (u : E) : R u=(A u).1 :=
    DFunLike.congr_fun ((hFLoc.mfderiv_eq (I:=IE) (I':=IF)).trans (hDF.comp p.val hda).mfderiv) u
  change Injective J ∧ J.toLinearMap.range=R.toLinearMap.ker
  constructor
  · intro u v h
    apply C.injective
    exact congrArg Prod.snd ((hSplit u).symm.trans ((congrArg A h).trans (hSplit v)))
  · ext u
    constructor
    · rintro ⟨v,rfl⟩
      exact (hProj (J v)).trans (congrArg Prod.fst (hSplit v))
    · intro hv
      change R u=0 at hv
      let v := C.symm (A u).2
      refine ⟨v,A.injective ?_⟩
      change A (J v)=A u
      rw [hSplit]
      exact Prod.ext ((hProj u).symm.trans hv).symm (C.apply_symm_apply (A u).2)

/-- The identifiable vector space is the same native tangent of the
constructed level, through its actual differential of inclusion. -/
def actualNativeFixedLevelInclusionJetKernelEquiv
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (c : F)
    (hRank : ∀ p : ActualNativeFixedLevel f c,Surjective (mfderiv IE IF f p.val : E→L[ℝ]F))
    (hDim : ∀ _p : ActualNativeFixedLevel f c,
      Module.finrank ℝ E=Module.finrank ℝ F+Module.finrank ℝ K)
    (p : ActualNativeFixedLevel f c) :
    letI := actualNativeFixedLevelChartedSpace f hf c hRank hDim
    K≃L[ℝ] (mfderiv IE IF f p.val : E→L[ℝ]F).toLinearMap.ker := by
  letI := actualNativeFixedLevelChartedSpace f hf c hRank hDim
  let j : K→L[ℝ]E := mfderiv IK IE (Subtype.val : ActualNativeFixedLevel f c→M) p
  let V := (mfderiv IE IF f p.val : E→L[ℝ]F).toLinearMap.ker
  have h := actual_native_fixed_level_inclusion_jet_range f hf c hRank hDim p
  have hIn : Injective j := h.1
  have hR : j.toLinearMap.range=V := h.2
  let j₀ : K→L[ℝ]V := j.codRestrict V
    (fun k=>hR ▸ (show j k∈j.toLinearMap.range from ⟨k,rfl⟩))
  have hBij : Bijective j₀.toLinearMap := by
    constructor
    · intro u v h
      exact hIn (congrArg Subtype.val h)
    · intro x
      have hx : x.val∈j.toLinearMap.range := hR.symm ▸ x.property
      obtain ⟨u,hu⟩ := hx
      exact ⟨u,Subtype.ext hu⟩
  exact (LinearEquiv.ofBijective j₀.toLinearMap hBij).toContinuousLinearEquiv

theorem actual_native_fixed_level_inclusion_jet_kernel_equiv_apply
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (c : F)
    (hRank : ∀ p : ActualNativeFixedLevel f c,Surjective (mfderiv IE IF f p.val : E→L[ℝ]F))
    (hDim : ∀ _p : ActualNativeFixedLevel f c,
      Module.finrank ℝ E=Module.finrank ℝ F+Module.finrank ℝ K)
    (p : ActualNativeFixedLevel f c) (u : K) :
    letI := actualNativeFixedLevelChartedSpace f hf c hRank hDim
    ((actualNativeFixedLevelInclusionJetKernelEquiv f hf c hRank hDim p u).val : E) =
      (mfderiv IK IE (Subtype.val : ActualNativeFixedLevel f c→M) p : K→L[ℝ]E) u := rfl

#print axioms actual_native_fixed_level_inclusion_jet_range
#print axioms actualNativeFixedLevelInclusionJetKernelEquiv
#print axioms actual_native_fixed_level_inclusion_jet_kernel_equiv_apply
end CannasHarness.Smooth.Ch30ActualSliceLevelAtlas
