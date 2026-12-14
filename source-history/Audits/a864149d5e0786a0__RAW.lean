import CannasHarness.Chapter30ActualKernelNativeTripleBaseCocycle

namespace Cannas.ActualMovingKernel.TripleBaseRaw

open Set
open scoped ContDiff Manifold

section Literal

variable {B X E₀ E₁ E₂ : Type*} {V : B → Type*}
  [TopologicalSpace B] [NormedAddCommGroup X] [NormedSpace ℝ X] [ChartedSpace X B]
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  (c₀ c₁ c₂ : OpenPartialHomeomorph B X)
  (f₀ : ∀ p, V p ≃L[ℝ] E₀) (f₁ : ∀ p, V p ≃L[ℝ] E₁) (f₂ : ∀ p, V p ≃L[ℝ] E₂)
  (Q : ∀ p, V p →L[ℝ] V p) (a₀ a₁ a₂ : X)
  (hc₀ : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) ∞ B)
  (hc₁ : c₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) ∞ B)
  (hc₂ : c₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) ∞ B)
  (hP₀ : ContDiffOn ℝ ∞ (actualProjectionInBaseChart c₀ f₀ Q) c₀.target)
  (hP₁ : ContDiffOn ℝ ∞ (actualProjectionInBaseChart c₁ f₁ Q) c₁.target)
  (hP₂ : ContDiffOn ℝ ∞ (actualProjectionInBaseChart c₂ f₂ Q) c₂.target)
  (hA₀₁ : ContDiffOn ℝ ∞ (fun x => (actualCrossBaseFrameChange c₀ f₀ f₁ x : E₀ →L[ℝ] E₁))
    (actualKernelBaseChange c₀ c₁).source)
  (hA₁₂ : ContDiffOn ℝ ∞ (fun x => (actualCrossBaseFrameChange c₁ f₁ f₂ x : E₁ →L[ℝ] E₂))
    (actualKernelBaseChange c₁ c₂).source)
  (ha₀ : a₀ ∈ c₀.target) (ha₁ : a₁ ∈ c₁.target) (ha₂ : a₂ ∈ c₂.target)
  (idem : ∀ p ∈ (c₀.source ∪ c₁.source) ∪ c₂.source, Q p * Q p = Q p)

local notation "K₀" => (LinearMap.ker (ContinuousLinearMap.toLinearMap
  (actualProjectionInBaseChart c₀ f₀ Q a₀)))
local notation "K₂" => (LinearMap.ker (ContinuousLinearMap.toLinearMap
  (actualProjectionInBaseChart c₂ f₂ Q a₂)))
local notation "b₀₁" => (actualKernelBaseChange c₀ c₁)
local notation "b₀₂" => (actualKernelBaseChange c₀ c₂)
local notation "W₀" => (crossBaseKernelWindow c₀ f₀ Q a₀)
local notation "W₁" => (crossBaseKernelWindow c₁ f₁ Q a₁)
local notation "W₂" => (crossBaseKernelWindow c₂ f₂ Q a₂)
local notation "D₀₁" => (crossBaseKernelDomain c₀ c₁ f₀ f₁ Q a₀ a₁)
local notation "D₁₂" => (crossBaseKernelDomain c₁ c₂ f₁ f₂ Q a₁ a₂)
local notation "T₀" => (crossBaseTripleKernelDomain c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂)
local notation "T₂" => (crossBaseTripleKernelDomain c₂ c₁ c₀ f₂ f₁ f₀ Q a₂ a₁ a₀)
local notation "C₀₂" => (crossBaseKernelProduct c₀ c₂ f₀ f₂ Q a₀ a₂
  (idem _ (Or.inr (OpenPartialHomeomorph.map_target c₂ ha₂))))
local notation "C₂₀" => (crossBaseKernelProduct c₂ c₀ f₂ f₀ Q a₂ a₀
  (idem _ (Or.inl (Or.inl (OpenPartialHomeomorph.map_target c₀ ha₀)))))
local notation "g" => (nativeTripleBaseKernelComposition c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂
  hc₀ hc₁ hc₂ hP₀ hP₁ hP₂ hA₀₁ hA₁₂ ha₀ ha₁ ha₂ idem)

example (x : X) (h₀₁ : x ∈ (c₀.symm.trans c₁).source)
    (h₁₂ : c₁ (c₀.symm x) ∈ (c₁.symm.trans c₂).source) :
    x ∈ (c₀.symm.trans c₂).source ∧ c₂ (c₁.symm (c₁ (c₀.symm x))) = c₂ (c₀.symm x) :=
  actualKernelBaseChange_chain c₀ c₁ c₂ h₀₁ h₁₂

example (x : X) :
    x ∈ D₀₁ ∩ b₀₁ ⁻¹' D₁₂ ↔
      x ∈ (c₀.symm.trans c₁).source ∧ x ∈ (c₀.symm.trans c₂).source ∧
      x ∈ W₀ ∧ c₁ (c₀.symm x) ∈ W₁ ∧ c₂ (c₀.symm x) ∈ W₂ :=
  crossBaseTripleKernelDomain_mem c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂

example : (c₂ ∘ c₀.symm) '' (D₀₁ ∩ b₀₁ ⁻¹' D₁₂) = T₂ :=
  crossBaseTripleKernelDomain_image c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂

example : InjOn (actualKernelBaseChartDecode c₂ f₂ Q a₂) ((Prod.fst : X × K₂ → X) ⁻¹' W₂) :=
  actualKernelBaseChartDecode_injOn c₂ f₂ Q a₂

example : (g).source = (Prod.fst : X × K₀ → X) ⁻¹' (D₀₁ ∩ b₀₁ ⁻¹' D₁₂) ∧
    (g).target = (Prod.fst : X × K₂ → X) ⁻¹' T₂ :=
  nativeTripleBaseKernelComposition_domains c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂
    hc₀ hc₁ hc₂ hP₀ hP₁ hP₂ hA₀₁ hA₁₂ ha₀ ha₁ ha₂ idem

example (w : X × K₀) (hw : w ∈ (g).source) :
    g w = C₀₂ w ∧ (g w).1 = c₂ (c₀.symm w.1) := by
  have h := (nativeTripleBaseKernelComposition_direct c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂
    hc₀ hc₁ hc₂ hP₀ hP₁ hP₂ hA₀₁ hA₁₂ ha₀ ha₁ ha₂ idem).1 hw
  exact ⟨h,congrArg Prod.fst h⟩

example (w : X × K₂) (hw : w ∈ (g).target) :
    (g).symm w = C₂₀ w :=
  (nativeTripleBaseKernelComposition_direct c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂
    hc₀ hc₁ hc₂ hP₀ hP₁ hP₂ hA₀₁ hA₁₂ ha₀ ha₁ ha₂ idem).2 hw

example : ContDiffOn ℝ ∞ C₀₂ (g).source ∧ ContDiffOn ℝ ∞ C₂₀ (g).target :=
  nativeTripleBaseKernel_direct_contDiffOn c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂
    hc₀ hc₁ hc₂ hP₀ hP₁ hP₂ hA₀₁ hA₁₂ ha₀ ha₁ ha₂ idem

end Literal

section ThreeChangingRealCharts

private noncomputable def shifted (s : ℝ) (U : Set ℝ) (hU : IsOpen U) :
    OpenPartialHomeomorph ℝ ℝ where
  toFun := fun x => x+s
  invFun := fun y => y-s
  source := U
  target := (fun y => y-s) ⁻¹' U
  map_source' := fun x hx => by
    change x+s-s ∈ U
    have h : x+s-s=x := by ring
    rwa [h]
  map_target' := fun _ hy => hy
  left_inv' := fun _ _ => by ring
  right_inv' := fun _ _ => by ring
  open_source := hU
  open_target := hU.preimage (continuous_id.sub continuous_const)
  continuousOn_toFun := (continuous_id.add continuous_const).continuousOn
  continuousOn_invFun := (continuous_id.sub continuous_const).continuousOn

private theorem realGroupoid (c : OpenPartialHomeomorph ℝ ℝ) (h : ContDiff ℝ ∞ c)
    (hi : ContDiff ℝ ∞ c.symm) : c ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℝ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  exact ⟨h.contDiffOn,hi.contDiffOn⟩

private theorem shiftedNative (s : ℝ) (U : Set ℝ) (hU : IsOpen U) :
    shifted s U hU ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ ℝ := by
  rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
  intro e he
  have he' : e = OpenPartialHomeomorph.refl ℝ := chartedSpaceSelf_atlas.mp he
  subst e
  have h : ContDiff ℝ ∞ (shifted s U hU) := contDiff_id.add contDiff_const
  have hi : ContDiff ℝ ∞ (shifted s U hU).symm := contDiff_id.sub contDiff_const
  simpa only [OpenPartialHomeomorph.trans_refl, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_trans] using
    And.intro (realGroupoid (shifted s U hU).symm hi h) (realGroupoid (shifted s U hU) h hi)

private noncomputable def cL : OpenPartialHomeomorph ℝ ℝ := shifted 0 (Iio 3) isOpen_Iio
private noncomputable def cM : OpenPartialHomeomorph ℝ ℝ := shifted 3 (Ioi 0) isOpen_Ioi
private noncomputable def cR : OpenPartialHomeomorph ℝ ℝ := shifted 6 (Iio 2) isOpen_Iio
private noncomputable def frame (_ : ℝ) : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
private def field (_ : ℝ) : ℝ →L[ℝ] ℝ := 0

private theorem projectionZero (c : OpenPartialHomeomorph ℝ ℝ) :
    actualProjectionInBaseChart (V := fun _ => ℝ) c frame field = fun _ => 0 := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem smoothP (c : OpenPartialHomeomorph ℝ ℝ) :
    ContDiffOn ℝ ∞ (actualProjectionInBaseChart (V := fun _ => ℝ) c frame field) c.target := by
  rw [projectionZero]
  exact contDiffOn_const

private theorem smoothA (c d : OpenPartialHomeomorph ℝ ℝ) :
    ContDiffOn ℝ ∞ (fun x => (actualCrossBaseFrameChange (V := fun _ => ℝ) c frame frame x :
      ℝ →L[ℝ] ℝ)) (actualKernelBaseChange c d).source := by
  apply (contDiffOn_const (c := (1 : ℝ →L[ℝ] ℝ))).congr
  intro x _
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem windowOfTarget (c : OpenPartialHomeomorph ℝ ℝ) (a x : ℝ) (hx : x ∈ c.target) :
    x ∈ crossBaseKernelWindow (V := fun _ => ℝ) c frame field a := by
  refine ⟨hx,?_⟩
  change IsUnit (kernelTransport (actualProjectionInBaseChart (V := fun _ => ℝ) c frame field) a x)
  rw [projectionZero]
  simp [kernelTransport, projectionTransport]

private theorem leftCentre : (-2 : ℝ) ∈ cL.target := by change (-2:ℝ)-0<3; norm_num
private theorem midCentre : (7 : ℝ) ∈ cM.target := by change (0:ℝ)<7-3; norm_num
private theorem rightCentre : (5 : ℝ) ∈ cR.target := by change (5:ℝ)-6<2; norm_num

private noncomputable def realG :=
  nativeTripleBaseKernelComposition (V := fun _ => ℝ) cL cM cR frame frame frame field (-2) 7 5
    (shiftedNative 0 (Iio 3) isOpen_Iio) (shiftedNative 3 (Ioi 0) isOpen_Ioi)
    (shiftedNative 6 (Iio 2) isOpen_Iio) (smoothP cL) (smoothP cM) (smoothP cR)
    (smoothA cL cM) (smoothA cM cR) leftCentre midCentre rightCentre (fun _ _ => mul_zero _)

private noncomputable def realPoint :
    ℝ × (actualProjectionInBaseChart (V := fun _ => ℝ) cL frame field (-2)).ker :=
  (1,⟨2,by change actualProjectionInBaseChart (V := fun _ => ℝ) cL frame field (-2) 2 = 0
           simp [projectionZero]⟩)

private theorem realTripleMembership : realPoint ∈ realG.source := by
  change (1:ℝ) ∈ crossBaseTripleKernelDomain (V := fun _ => ℝ) cL cM cR frame frame frame field (-2) 7 5
  rw [crossBaseTripleKernelDomain_mem]
  refine ⟨?_,?_,windowOfTarget cL (-2) 1 ?_, windowOfTarget cM 7 _ ?_,windowOfTarget cR 5 _ ?_⟩
  · rw [actualKernelBaseChange, OpenPartialHomeomorph.trans_source]
    exact ⟨by change (1:ℝ)-0<3; norm_num,by change (0:ℝ)<1-0; norm_num⟩
  · rw [actualKernelBaseChange, OpenPartialHomeomorph.trans_source]
    exact ⟨by change (1:ℝ)-0<3; norm_num,by change (1:ℝ)-0<2; norm_num⟩
  · change (1:ℝ)-0<3
    norm_num
  · change (0:ℝ)<((1:ℝ)-0+3)-3
    norm_num
  · change ((1:ℝ)-0+6)-6<2
    norm_num

example : actualKernelBaseChange cL cM 1 = 4 ∧
    actualKernelBaseChange cM cR 4 = 7 ∧ (realG realPoint).1 = 7 ∧
    realG.symm (realG realPoint) = realPoint := by
  refine ⟨?_,?_,?_,realG.left_inv realTripleMembership⟩
  · change (1:ℝ)-0+3=4
    norm_num
  · change (4:ℝ)-3+6=7
    norm_num
  · change (((1:ℝ)-0+3)-3+6)=7
    norm_num

example : (-2:ℝ) ∉ (actualKernelBaseChange cL cM).source ∧
    (7:ℝ) ∉ (actualKernelBaseChange cM cR).source ∧
    (5:ℝ) ∉ (actualKernelBaseChange cR cM).source := by
  simp only [actualKernelBaseChange, OpenPartialHomeomorph.trans_source]
  change ¬((-2 : ℝ)-0<3 ∧ (0:ℝ)<(-2:ℝ)-0) ∧
    ¬((0:ℝ)<7-3 ∧ (7:ℝ)-3<2) ∧ ¬((5:ℝ)-6<2 ∧ (0:ℝ)<5-6)
  norm_num

end ThreeChangingRealCharts

#print axioms actualKernelBaseChange_chain
#print axioms actualKernelBaseChange_chain_canFollow
#print axioms crossBaseTripleKernelDomain_mem
#print axioms crossBaseTripleKernelDomain_direct
#print axioms crossBaseTripleKernelDomain_mid
#print axioms crossBaseTripleKernelDomain_mapsTo
#print axioms crossBaseTripleKernelDomain_image
#print axioms crossBaseTripleKernelDomain_isOpen
#print axioms actualKernelBaseChartDecode_injOn
#print axioms crossBaseKernelProduct_cocycle
#print axioms nativeTripleBaseKernelComposition
#print axioms nativeTripleBaseKernelComposition_domains
#print axioms nativeTripleBaseKernelComposition_direct
#print axioms nativeTripleBaseKernelComposition_contDiffOn
#print axioms nativeTripleBaseKernel_direct_contDiffOn
#print axioms nativeTripleBaseKernelComposition_eqOnSource_restrict
#print axioms shiftedNative
#print axioms realTripleMembership

end Cannas.ActualMovingKernel.TripleBaseRaw
