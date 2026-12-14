import CannasHarness.Chapter30ActualKernelTripleFrameCharts

namespace Cannas.ActualMovingKernel.TripleFrameRaw

open Set
open scoped ContDiff Ring

section Literal

variable {X E₀ E₁ E₂ : Type*} {V : X → Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  (f₀ : ∀ x, V x ≃L[ℝ] E₀) (f₁ : ∀ x, V x ≃L[ℝ] E₁)
  (f₂ : ∀ x, V x ≃L[ℝ] E₂)
  (Q : ∀ x, V x →L[ℝ] V x) (U : Set X) (a₀ a₁ a₂ : X)
  (hA₀₁ : ContDiffOn ℝ ∞ (fun x => (actualAmbientFrameChange f₀ f₁ x : E₀ →L[ℝ] E₁)) U)
  (hA₁₂ : ContDiffOn ℝ ∞ (fun x => (actualAmbientFrameChange f₁ f₂ x : E₁ →L[ℝ] E₂)) U)
  (hP₀ : ContDiffOn ℝ ∞ (actualProjectionInFrame f₀ Q) U)
  (ha₀ : a₀ ∈ U) (ha₁ : a₁ ∈ U) (ha₂ : a₂ ∈ U) (idem : ∀ x ∈ U, Q x * Q x = Q x)

local notation "K₀" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (actualProjectionInFrame f₀ Q a₀)))
local notation "K₁" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (actualProjectionInFrame f₁ Q a₁)))
local notation "K₂" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (actualProjectionInFrame f₂ Q a₂)))
local notation "W₀" => (kernelWindow (actualProjectionInFrame f₀ Q) U a₀)
local notation "W₁" => (kernelWindow (actualProjectionInFrame f₁ Q) U a₁)
local notation "W₂" => (kernelWindow (actualProjectionInFrame f₂ Q) U a₂)
local notation "T" => (crossFrameTripleWindow f₀ f₁ f₂ Q U a₀ a₁ a₂)
local notation "pairs" => (crossFrameTripleWindow_pairs f₀ f₁ f₂ Q U a₀ a₁ a₂)
local notation "E01" => (crossFrameKernelHomeomorphWithin f₀ f₁ Q U a₀ a₁
  hA₀₁ hP₀ ha₀ ha₁ idem T (And.left pairs))
local notation "E12" => (crossFrameKernelHomeomorphWithin f₁ f₂ Q U a₁ a₂
  hA₁₂ (actualProjectionSecondFrame_contDiffOn f₀ f₁ Q hA₀₁ hP₀) ha₁ ha₂ idem T
  (And.left (And.right pairs)))
local notation "E02" => (crossFrameKernelHomeomorphWithin f₀ f₂ Q U a₀ a₂
  (actualAmbientFrameChange_chain_contDiffOn f₀ f₁ f₂ U hA₀₁ hA₁₂)
  hP₀ ha₀ ha₂ idem T (And.right (And.right pairs)))

example (x : X) (v : E₀) :
    f₂ x ((f₁ x).symm (f₁ x ((f₀ x).symm v))) = f₂ x ((f₀ x).symm v) :=
  actualAmbientFrameChange_chain_apply f₀ f₁ f₂ x v

example : ContDiffOn ℝ ∞ (fun x => ((f₀ x).symm.trans (f₂ x) : E₀ →L[ℝ] E₂)) U :=
  actualAmbientFrameChange_chain_contDiffOn f₀ f₁ f₂ U hA₀₁ hA₁₂

example (hU : IsOpen U) : IsOpen ((W₀ ∩ W₁) ∩ W₂) :=
  crossFrameTripleWindow_isOpen f₀ f₁ f₂ Q U a₀ a₁ a₂ hA₀₁ hA₁₂ hP₀ hU

example (x : X) (hx₀ : x ∈ W₀) (hx₁ : x ∈ W₁) (hx₂ : x ∈ W₂) :
    (crossFrameKernelCoefficient f₁ f₂ Q a₁ a₂ (idem a₂ ha₂) x).comp
      (crossFrameKernelCoefficient f₀ f₁ Q a₀ a₁ (idem a₁ ha₁) x) =
    crossFrameKernelCoefficient f₀ f₂ Q a₀ a₂ (idem a₂ ha₂) x :=
  crossFrameKernelCoefficient_cocycle f₀ f₁ f₂ Q U a₀ a₁ a₂ ha₀ ha₁ ha₂ idem
    ⟨⟨hx₀,hx₁⟩,hx₂⟩

example (w : T × K₀) : E12 (E01 w) = E02 w := by
  have h : (E01).trans E12 = E02 :=
    crossFrameKernelHomeomorph_cocycle f₀ f₁ f₂ Q U a₀ a₁ a₂ hA₀₁ hA₁₂ hP₀ ha₀ ha₁ ha₂ idem
  exact DFunLike.congr_fun h w

example (w : T × K₂) : (E01).symm ((E12).symm w) = (E02).symm w := by
  have h : (E01).trans E12 = E02 :=
    crossFrameKernelHomeomorph_cocycle f₀ f₁ f₂ Q U a₀ a₁ a₂ hA₀₁ hA₁₂ hP₀ ha₀ ha₁ ha₂ idem
  exact congrArg (fun e : (T × K₀) ≃ₜ (T × K₂) => e.symm w) h

example (w : T × K₁) :
    E12 w =
      (w.1, (crossFrameKernelHomeomorph f₁ f₂ Q U a₁ a₂ hA₁₂
        (actualProjectionSecondFrame_contDiffOn f₀ f₁ Q hA₀₁ hP₀) ha₁ ha₂ idem
        (⟨w.1.1,⟨w.1.2.1.2,w.1.2.2⟩⟩,w.2)).2) :=
  crossFrameKernelHomeomorphWithin_apply f₁ f₂ Q U a₁ a₂ hA₁₂
    (actualProjectionSecondFrame_contDiffOn f₀ f₁ Q hA₀₁ hP₀) ha₁ ha₂ idem T
    (fun _ hx => ⟨hx.1.2,hx.2⟩) w

example :
    ContDiffOn ℝ ∞
      ((crossFrameKernelProduct f₁ f₂ Q a₁ a₂ (idem a₂ ha₂)) ∘
        (crossFrameKernelProduct f₀ f₁ Q a₀ a₁ (idem a₁ ha₁)))
      ((Prod.fst : X × K₀ → X) ⁻¹' T) := by
  have hd := crossFrameKernelProduct_contDiffOn f₀ f₂ Q U a₀ a₂
    (actualAmbientFrameChange_chain_contDiffOn f₀ f₁ f₂ U hA₀₁ hA₁₂)
    hP₀ (idem a₂ ha₂)
  have ht := hd.mono (t := (Prod.fst : X × K₀ → X) ⁻¹' T)
    (fun _ hw => ⟨hw.1.1,hw.2⟩)
  exact ht.congr (fun w hw =>
    crossFrameKernelProduct_cocycle f₀ f₁ f₂ Q U a₀ a₁ a₂ ha₀ ha₁ ha₂ idem w hw)

end Literal

section RealShears

private abbrev R2 := ℝ × ℝ

private noncomputable def sh (t : ℝ) : R2 →L[ℝ] R2 :=
  1 + t • (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem sh_apply (t : ℝ) (v : R2) : sh t v = (v.1+t*v.2,v.2) := by
  rcases v with ⟨u,v⟩
  simp [sh, smul_eq_mul]

private noncomputable def shUnit (t : ℝ) : (R2 →L[ℝ] R2)ˣ where
  val := sh t
  inv := sh (-t)
  val_inv := by
    apply ContinuousLinearMap.ext
    intro v
    change sh t (sh (-t) v) = v
    simp [sh_apply]
  inv_val := by
    apply ContinuousLinearMap.ext
    intro v
    change sh (-t) (sh t v) = v
    simp [sh_apply]

private noncomputable def frame (s t : ℝ) : R2 ≃L[ℝ] R2 :=
  ContinuousLinearEquiv.ofUnit (shUnit (s*t))

private theorem frame_apply (s t : ℝ) (v : R2) : frame s t v = (v.1+s*t*v.2,v.2) :=
  sh_apply _ _

private theorem frame_symm_apply (s t : ℝ) (v : R2) :
    (frame s t).symm v = (v.1+(-(s*t))*v.2,v.2) :=
  sh_apply _ _

private noncomputable def field (_ : ℝ) : R2 →L[ℝ] R2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0

private theorem field_apply (t : ℝ) (v : R2) : field t v = (v.1,0) := by
  simp [field]

private theorem idemReal : ∀ t ∈ (univ : Set ℝ), field t * field t = field t := by
  intro t _
  apply ContinuousLinearMap.ext
  intro v
  change field t (field t v) = field t v
  simp [field_apply]

private noncomputable def proj (s : ℝ) : ℝ → R2 →L[ℝ] R2 :=
  actualProjectionInFrame (V := fun _ => R2) (frame s) field

private theorem proj_apply (s t : ℝ) (v : R2) :
    proj s t v = (v.1-s*t*v.2,0) := by
  change actualProjectionInFrame (V := fun _ => R2) (frame s) field t v = _
  rw [actualProjectionInFrame_apply, frame_symm_apply, field_apply, frame_apply]
  exact Prod.ext (by simp [sub_eq_add_neg, neg_mul]) (by simp)

private theorem transport_eq (s a t : ℝ) : kernelTransport (proj s) a t = sh (s*(t-a)) := by
  apply ContinuousLinearMap.ext
  intro v
  change (proj s t (proj s a v) + ((1 : R2 →L[ℝ] R2) - proj s t)
    (((1 : R2 →L[ℝ] R2) - proj s a) v)) = _
  apply Prod.ext
  · simp [ContinuousLinearMap.one_def, proj_apply, sh_apply]
    ring
  · simp [ContinuousLinearMap.one_def, proj_apply, sh_apply]

private theorem unitWindow (s a t : ℝ) : t ∈ kernelWindow (proj s) univ a := by
  refine ⟨mem_univ _,?_⟩
  change IsUnit (kernelTransport (proj s) a t)
  rw [transport_eq]
  exact (shUnit _).isUnit

private theorem realTriple (t : ℝ) :
    t ∈ crossFrameTripleWindow (V := fun _ => R2) (frame 0) (frame 1) (frame 2) field
      univ 0 1 2 :=
  ⟨⟨unitWindow 0 0 t,unitWindow 1 1 t⟩,unitWindow 2 2 t⟩

example : crossFrameTripleWindow (V := fun _ => R2) (frame 0) (frame 1) (frame 2) field
    univ 0 1 2 = univ :=
  eq_univ_of_forall realTriple

private noncomputable def v₀ : (proj 0 0).ker := ⟨(0,1), by
  change proj 0 0 (0,1) = 0
  norm_num [proj_apply]⟩

private theorem directReal :
    (crossFrameKernelCoefficient (V := fun _ => R2) (frame 0) (frame 2) field
      0 2 (idemReal 2 (mem_univ _)) 1 v₀ : R2) = (4,1) := by
  have hx : (1 : ℝ) ∈ crossFrameWindow (V := fun _ => R2) (frame 0) (frame 2)
      field univ 0 2 := ⟨(realTriple 1).1.1,(realTriple 1).2⟩
  have hv : actualAmbientFrameChange (V := fun _ => R2) (frame 0) (frame 2) 1
      (kernelTransport (proj 0) 0 1 v₀) = (2,1) := by
    rw [transport_eq, actualAmbientFrameChange_apply, sh_apply, frame_symm_apply, frame_apply]
    norm_num [v₀]
  have ht : kernelTransport (proj 2) 2 1 (4,1) = (2,1) := by
    rw [transport_eq, sh_apply]
    norm_num
  rw [crossFrameKernelCoefficient_value (frame 0) (frame 2) field univ 0 2
    (mem_univ _) (mem_univ _) idemReal hx v₀]
  change (kernelTransport (proj 2) 2 1)⁻¹ʳ
    (actualAmbientFrameChange (V := fun _ => R2) (frame 0) (frame 2) 1
      (kernelTransport (proj 0) 0 1 v₀)) = _
  rw [hv, ← ht, operator_inverse_apply_apply _ (unitWindow 2 2 1).2]

example :
    (crossFrameKernelCoefficient (V := fun _ => R2) (frame 1) (frame 2) field
      1 2 (idemReal 2 (mem_univ _)) 1
      (crossFrameKernelCoefficient (V := fun _ => R2) (frame 0) (frame 1) field
        0 1 (idemReal 1 (mem_univ _)) 1 v₀) : R2) = (4,1) := by
  have h := DFunLike.congr_fun
    (crossFrameKernelCoefficient_cocycle (V := fun _ => R2) (frame 0) (frame 1) (frame 2)
      field univ 0 1 2 (mem_univ _) (mem_univ _) (mem_univ _) idemReal (realTriple 1)) v₀
  rw [← directReal]
  exact congrArg Subtype.val h

end RealShears

#print axioms actualAmbientFrameChange_chain_apply
#print axioms actualAmbientFrameChange_chain
#print axioms crossFrameTripleWindow_pairs
#print axioms crossFrameKernelCoefficient_cocycle
#print axioms crossFrameKernelProduct_cocycle
#print axioms actualAmbientFrameChange_chain_contDiffOn
#print axioms crossFrameTripleWindow_isOpen
#print axioms crossFrameKernelHomeomorphWithin
#print axioms crossFrameKernelHomeomorphWithin_apply
#print axioms crossFrameKernelHomeomorphWithin_symm_apply
#print axioms crossFrameKernelHomeomorph_cocycle
#print axioms realTriple
#print axioms directReal

end Cannas.ActualMovingKernel.TripleFrameRaw
