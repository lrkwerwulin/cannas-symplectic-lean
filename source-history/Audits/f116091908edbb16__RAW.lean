import CannasHarness.Chapter30ActualKernelCrossBaseCharts

namespace Cannas.ActualMovingKernel.CrossBaseRaw

open Set
open scoped ContDiff Manifold Ring

section Literal

variable {B X E₀ E₁ : Type*} {V : B → Type*}
  [TopologicalSpace B] [NormedAddCommGroup X] [NormedSpace ℝ X] [ChartedSpace X B]
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  (c₀ c₁ : OpenPartialHomeomorph B X)
  (f₀ : ∀ p, V p ≃L[ℝ] E₀) (f₁ : ∀ p, V p ≃L[ℝ] E₁)
  (Q : ∀ p, V p →L[ℝ] V p) (a₀ a₁ : X)
  (hc₀ : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) ∞ B)
  (hc₁ : c₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) ∞ B)

local notation "P₀" => (actualProjectionInBaseChart c₀ f₀ Q)
local notation "P₁" => (actualProjectionInBaseChart c₁ f₁ Q)
local notation "K₀" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (P₀ a₀)))
local notation "K₁" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (P₁ a₁)))
local notation "S₀" => (kernelTransport P₀ a₀)
local notation "S₁" => (kernelTransport P₁ a₁)
local notation "b" => (actualKernelBaseChange c₀ c₁)
local notation "b'" => (actualKernelBaseChange c₁ c₀)
local notation "A" => (actualCrossBaseFrameChange c₀ f₀ f₁)
local notation "D₀" => (crossBaseKernelDomain c₀ c₁ f₀ f₁ Q a₀ a₁)
local notation "D₁" => (crossBaseKernelDomain c₁ c₀ f₁ f₀ Q a₁ a₀)

variable
  (hP₀ : ContDiffOn ℝ ∞ (actualProjectionInBaseChart c₀ f₀ Q) c₀.target)
  (hP₁ : ContDiffOn ℝ ∞ (actualProjectionInBaseChart c₁ f₁ Q) c₁.target)
  (hA : ContDiffOn ℝ ∞ (fun x => (actualCrossBaseFrameChange c₀ f₀ f₁ x : E₀ →L[ℝ] E₁))
    (actualKernelBaseChange c₀ c₁).source)
  (ha₀ : a₀ ∈ c₀.target) (ha₁ : a₁ ∈ c₁.target)
  (idem : ∀ p ∈ c₀.source ∪ c₁.source, Q p * Q p = Q p)

local notation "e" => (crossBaseKernelPartialHomeomorph c₀ c₁ f₀ f₁ Q a₀ a₁
  hc₀ hc₁ hP₀ hP₁ hA ha₀ ha₁ idem)

example (x : X) (hx : x ∈ (c₀.symm.trans c₁).source) :
    c₁.symm (c₁ (c₀.symm x)) = c₀.symm x :=
  actualKernelBaseChange_same_intrinsic c₀ c₁ hx

example : ContDiffOn ℝ ∞ (c₀.symm.trans c₁) (c₀.symm.trans c₁).source ∧
    ContDiffOn ℝ ∞ (c₁.symm.trans c₀) (c₁.symm.trans c₀).source :=
  ⟨actualKernelBaseChange_contDiffOn c₀ c₁ hc₀ hc₁,
    actualKernelBaseChange_contDiffOn c₁ c₀ hc₁ hc₀⟩

example : ContDiffOn ℝ ∞ (fun y => (actualCrossBaseFrameChange c₁ f₁ f₀ y : E₁ →L[ℝ] E₀))
    (b').source :=
  actualCrossBaseFrameChange_reverse_contDiffOn c₀ c₁ f₀ f₁
    (actualKernelBaseChange_contDiffOn c₁ c₀ hc₁ hc₀) hA

example : (e).source = (Prod.fst : X × K₀ → X) ⁻¹' D₀ ∧
    (e).target = (Prod.fst : X × K₁ → X) ⁻¹' D₁ :=
  ⟨rfl,rfl⟩

example : ContDiffOn ℝ ∞ (e) (e).source ∧ ContDiffOn ℝ ∞ (e).symm (e).target :=
  crossBaseKernelPartialHomeomorph_contDiffOn c₀ c₁ f₀ f₁ Q a₀ a₁ hc₀ hc₁
    hP₀ hP₁ hA ha₀ ha₁ idem

example (w : X × K₀) (hw : w ∈ (e).source) :
    ((e w).1 = c₁ (c₀.symm w.1)) ∧
      ((e w).2 : E₁) = (S₁ (c₁ (c₀.symm w.1)))⁻¹ʳ
        (f₁ (c₀.symm w.1) ((f₀ (c₀.symm w.1)).symm (S₀ w.1 w.2))) :=
  ⟨rfl,crossBaseKernelCoefficient_value c₀ c₁ f₀ f₁ Q a₀ a₁ ha₀ ha₁ idem hw w.2⟩

example (w : X × K₁) (hw : w ∈ (e).target) :
    (((e).symm w).1 = c₀ (c₁.symm w.1)) ∧
      (((e).symm w).2 : E₀) = (S₀ (c₀ (c₁.symm w.1)))⁻¹ʳ
        (f₀ (c₁.symm w.1) ((f₁ (c₁.symm w.1)).symm (S₁ w.1 w.2))) :=
  ⟨rfl,crossBaseKernelCoefficient_value c₁ c₀ f₁ f₀ Q a₁ a₀ ha₁ ha₀
    (fun p hp => idem p (Or.symm hp)) hw w.2⟩

example (w : X × K₀) (hw : w ∈ (e).source) :
    actualKernelBaseChartDecode c₁ f₁ Q a₁ (e w) =
      actualKernelBaseChartDecode c₀ f₀ Q a₀ w :=
  crossBaseKernelPartialHomeomorph_decodes_same c₀ c₁ f₀ f₁ Q a₀ a₁ hc₀ hc₁
    hP₀ hP₁ hA ha₀ ha₁ idem w hw

end Literal

section RealWindows

private noncomputable def cL : OpenPartialHomeomorph ℝ ℝ :=
  OpenPartialHomeomorph.ofSet (Iio 3) isOpen_Iio

private noncomputable def cR : OpenPartialHomeomorph ℝ ℝ where
  toFun := fun x => x+3
  invFun := fun y => y-3
  source := Ioi 0
  target := Ioi 3
  map_source' := fun x hx => by
    change 3 < x+3
    calc
      (3 : ℝ) = 3 + 0 := (add_zero _).symm
      _ < 3 + x := add_lt_add_right (show 0 < x from hx) 3
      _ = x + 3 := add_comm _ _
  map_target' := fun y hy => by change 0 < y-3; exact sub_pos.mpr hy
  left_inv' := fun _ _ => by ring
  right_inv' := fun _ _ => by ring
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  continuousOn_toFun := (continuous_id.add continuous_const).continuousOn
  continuousOn_invFun := (continuous_id.sub continuous_const).continuousOn

private theorem realGroupoid (c : OpenPartialHomeomorph ℝ ℝ) (h : ContDiff ℝ ∞ c)
    (hi : ContDiff ℝ ∞ c.symm) : c ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℝ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  exact ⟨h.contDiffOn,hi.contDiffOn⟩

private theorem realNative (c : OpenPartialHomeomorph ℝ ℝ) (h : ContDiff ℝ ∞ c)
    (hi : ContDiff ℝ ∞ c.symm) : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ ℝ := by
  rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
  intro e he
  have he' : e = OpenPartialHomeomorph.refl ℝ := chartedSpaceSelf_atlas.mp he
  subst e
  simpa only [OpenPartialHomeomorph.trans_refl, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_trans] using
    And.intro (realGroupoid c.symm hi h) (realGroupoid c h hi)

private noncomputable def frame (_ : ℝ) : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ

private def field (_ : ℝ) : ℝ →L[ℝ] ℝ := 0

private theorem projectionZero (c : OpenPartialHomeomorph ℝ ℝ) :
    actualProjectionInBaseChart (V := fun _ => ℝ) c frame field = fun _ => 0 := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem transportOne (c : OpenPartialHomeomorph ℝ ℝ) (a x : ℝ) :
    kernelTransport (actualProjectionInBaseChart (V := fun _ => ℝ) c frame field) a x = 1 := by
  rw [projectionZero]
  simp [kernelTransport, projectionTransport]

private theorem centreL : (-1 : ℝ) ∈ cL.target := by change (-1:ℝ) < 3; norm_num
private theorem centreR : (7 : ℝ) ∈ cR.target := by change (3:ℝ) < 7; norm_num

private noncomputable def realOverlap :=
  crossBaseKernelPartialHomeomorph (V := fun _ => ℝ) cL cR frame frame field (-1) 7
    (realNative cL contDiff_id contDiff_id)
    (realNative cR (contDiff_id.add contDiff_const) (contDiff_id.sub contDiff_const))
    (by rw [projectionZero]; exact contDiffOn_const)
    (by rw [projectionZero]; exact contDiffOn_const)
    (by
      apply (contDiffOn_const (c := (1 : ℝ →L[ℝ] ℝ))).congr
      intro x _
      apply ContinuousLinearMap.ext
      intro v
      rfl)
    centreL centreR (fun _ _ => mul_zero _)

private noncomputable def testPoint :
    ℝ × (actualProjectionInBaseChart (V := fun _ => ℝ) cL frame field (-1)).ker :=
  (1, ⟨2, by change actualProjectionInBaseChart (V := fun _ => ℝ) cL frame field (-1) 2 = 0
             simp [projectionZero]⟩)

private theorem realPoint_mem : testPoint ∈ realOverlap.source := by
  change (1:ℝ) ∈ crossBaseKernelDomain (V := fun _ => ℝ) cL cR frame frame field (-1) 7
  have hw₀ : (1:ℝ) ∈ crossBaseKernelWindow (V := fun _ => ℝ) cL frame field (-1) := by
    refine ⟨by change (1:ℝ) < 3; norm_num, ?_⟩
    change IsUnit (kernelTransport (actualProjectionInBaseChart (V := fun _ => ℝ) cL frame field) (-1) 1)
    rw [transportOne]
    exact isUnit_one
  have hb : (1:ℝ) ∈ (actualKernelBaseChange cL cR).source := by
    rw [actualKernelBaseChange, OpenPartialHomeomorph.trans_source]
    exact ⟨by change (1:ℝ) < 3; norm_num,by change (0:ℝ) < 1; norm_num⟩
  refine ⟨⟨hb,hw₀⟩, ⟨by change (3:ℝ) < 1+3; norm_num, ?_⟩⟩
  change IsUnit (kernelTransport (actualProjectionInBaseChart (V := fun _ => ℝ) cR frame field)
    7 ((1:ℝ)+3))
  rw [transportOne]
  exact isUnit_one

example : (realOverlap testPoint).1 = 4 ∧
    realOverlap.symm (realOverlap testPoint) = testPoint := by
  exact ⟨by change (1:ℝ)+3=4; norm_num, realOverlap.left_inv realPoint_mem⟩

example : (-1 : ℝ) ∉ (actualKernelBaseChange cL cR).source ∧
    (7 : ℝ) ∉ (actualKernelBaseChange cL cR).target := by
  rw [actualKernelBaseChange, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target]
  constructor
  · intro h
    have h' : 0 < (-1:ℝ) := h.2
    norm_num at h'
  · intro h
    have h' : (7:ℝ)-3 < 3 := h.2
    norm_num at h'

end RealWindows

#print axioms actualKernelBaseChange_same_intrinsic
#print axioms crossBasePairWindow_mapsTo
#print axioms crossBasePairWindow_isOpen
#print axioms actualKernelBaseChange_contDiffOn
#print axioms actualCrossBaseFrameChange_reverse_at
#print axioms actualCrossBaseProjections_intertwine
#print axioms crossBaseKernelDomain_mapsTo
#print axioms crossBaseKernelCoefficient_value
#print axioms crossBaseKernelProduct_leftInv
#print axioms actualCrossBaseFrameChange_reverse_contDiffOn
#print axioms crossBaseKernelProduct_contDiffOn
#print axioms actualKernelBaseChartDecode_kernel
#print axioms actualKernelBaseChartDecode_uses_kernelChart
#print axioms crossBaseKernelProduct_decodes_same
#print axioms crossBaseKernelPartialHomeomorph
#print axioms crossBaseKernelPartialHomeomorph_contDiffOn
#print axioms crossBaseKernelPartialHomeomorph_decodes_same
#print axioms realNative
#print axioms realPoint_mem

end Cannas.ActualMovingKernel.CrossBaseRaw
