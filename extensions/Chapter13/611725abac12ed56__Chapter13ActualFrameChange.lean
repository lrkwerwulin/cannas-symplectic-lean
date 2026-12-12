import CannasHarness.Chapter13SymplecticAtlasToForm

/-! # Actual bundle trivializations from varying invertible model operators
The source and target are genuine open sets in the original total space.
No assumed new frame chart or assumed smooth-atlas compatibility is used. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch13ActualFrameChange
open Ch13Bundle Ch13SymplecticAtlasToForm
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
variable (B : M → Type*) [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℝ (B x)]
  [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℝ F B]
local notation "IE" => 𝓘(ℝ,E)

/-- The literal changed trivialization, defined on the prescribed open subset
of an existing original atlas chart. -/
def changeFrame (a : M) (U : Set M) (hU : IsOpen U)
    (hsub : U ⊆ (trivializationAt F B a).baseSet) (A : M → F ≃L[ℝ] F)
    (hA : ContinuousOn (fun x => (A x : F →L[ℝ] F)) U)
    (hAi : ContinuousOn (fun x => ((A x).symm : F →L[ℝ] F)) U) : Trivialization F (π F B) := by
  let e := trivializationAt F B a
  let forward (z : TotalSpace F B) : M × F :=
    (z.proj,A z.proj (e.continuousLinearMapAt ℝ z.proj z.snd))
  let backward (p : M × F) : TotalSpace F B :=
    ⟨p.1,e.symmL ℝ p.1 ((A p.1).symm p.2)⟩
  have hF : ContinuousOn forward ((π F B) ⁻¹' U) := by
    have hp : ContinuousOn (fun z : TotalSpace F B => z.proj) ((π F B) ⁻¹' U) :=
      (FiberBundle.continuous_proj F B).continuousOn
    have hcoord : ContinuousOn (fun z : TotalSpace F B => (e z).2) ((π F B) ⁻¹' U) :=
      (e.continuousOn.mono (fun z hz => e.mem_source.mpr (hsub hz))).snd
    have hAf : ContinuousOn (fun z : TotalSpace F B => (A z.proj : F →L[ℝ] F)) ((π F B) ⁻¹' U) :=
      hA.comp hp (fun _ hz => hz)
    apply (hp.prodMk (hAf.clm_apply hcoord)).congr
    intro z hz
    change (z.proj,A z.proj (e.continuousLinearMapAt ℝ z.proj z.snd)) =
      (z.proj,A z.proj ((e z).2))
    rw [e.continuousLinearMapAt_apply_of_mem (R := ℝ) (hsub hz) z.snd]
  have hB : ContinuousOn backward (U ×ˢ univ) := by
    have hp : ContinuousOn (Prod.fst : M × F → M) (U ×ˢ univ) := continuous_fst.continuousOn
    have hv : ContinuousOn (Prod.snd : M × F → F) (U ×ˢ univ) := continuous_snd.continuousOn
    have hAif : ContinuousOn (fun p : M × F => ((A p.1).symm : F →L[ℝ] F)) (U ×ˢ univ) :=
      hAi.comp hp (fun _ hx => hx.1)
    have hPsi : ContinuousOn (fun p : M × F => (p.1,(A p.1).symm p.2)) (U ×ˢ univ) :=
      hp.prodMk (hAif.clm_apply hv)
    have hm : MapsTo (fun p : M × F => (p.1,(A p.1).symm p.2)) (U ×ˢ univ) (e.baseSet ×ˢ univ) :=
      fun _ hp => ⟨hsub hp.1,mem_univ _⟩
    apply (e.continuousOn_symm.comp hPsi hm).congr
    intro p hp
    rfl
  exact {
    toOpenPartialHomeomorph := {
      toFun := forward
      invFun := backward
      source := (π F B) ⁻¹' U
      target := U ×ˢ univ
      map_source' := fun _ hz => ⟨hz,mem_univ _⟩
      map_target' := fun _ hp => hp.1
      left_inv' := by
        rintro ⟨x,u⟩ hx
        change (⟨x,e.symmL ℝ x ((A x).symm (A x (e.continuousLinearMapAt ℝ x u)))⟩ : TotalSpace F B) = ⟨x,u⟩
        rw [(A x).symm_apply_apply,e.symmL_continuousLinearMapAt (hsub hx)]
      right_inv' := by
        rintro ⟨x,u⟩ hx
        change (x,A x (e.continuousLinearMapAt ℝ x (e.symmL ℝ x ((A x).symm u)))) = (x,u)
        rw [e.continuousLinearMapAt_symmL (hsub hx.1),(A x).apply_symm_apply]
      open_source := hU.preimage (FiberBundle.continuous_proj F B)
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := hF
      continuousOn_invFun := hB }
    baseSet := U
    open_baseSet := hU
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }

instance changeFrame_linear (a : M) (U : Set M) (hU : IsOpen U)
    (hsub : U ⊆ (trivializationAt F B a).baseSet) (A : M → F ≃L[ℝ] F)
    (hA : ContinuousOn (fun x => (A x : F →L[ℝ] F)) U)
    (hAi : ContinuousOn (fun x => ((A x).symm : F →L[ℝ] F)) U) :
    (changeFrame B a U hU hsub A hA hAi).IsLinear ℝ where
  linear x _ := ⟨fun u v => by simp [changeFrame,map_add],fun c u => by simp [changeFrame,map_smul]⟩

theorem changeFrame_forward (a : M) (U : Set M) (hU : IsOpen U)
    (hsub : U ⊆ (trivializationAt F B a).baseSet) (A : M → F ≃L[ℝ] F)
    (hA : ContinuousOn (fun x => (A x : F →L[ℝ] F)) U)
    (hAi : ContinuousOn (fun x => ((A x).symm : F →L[ℝ] F)) U) (x : M) (hx : x ∈ U) (v : B x) :
    (changeFrame B a U hU hsub A hA hAi).continuousLinearMapAt ℝ x v =
      A x ((trivializationAt F B a).continuousLinearMapAt ℝ x v) := by
  rw [(changeFrame B a U hU hsub A hA hAi).continuousLinearMapAt_apply_of_mem (R := ℝ) hx v]
  rfl

theorem changeFrame_inverse (a : M) (U : Set M) (hU : IsOpen U)
    (hsub : U ⊆ (trivializationAt F B a).baseSet) (A : M → F ≃L[ℝ] F)
    (hA : ContinuousOn (fun x => (A x : F →L[ℝ] F)) U)
    (hAi : ContinuousOn (fun x => ((A x).symm : F →L[ℝ] F)) U) (x : M) (hx : x ∈ U) (v : F) :
    (changeFrame B a U hU hsub A hA hAi).symmL ℝ x v =
      (trivializationAt F B a).symmL ℝ x ((A x).symm v) := by
  let e := trivializationAt F B a
  let e' := changeFrame B a U hU hsub A hA hAi
  have hinj : Function.Injective (e'.continuousLinearMapAt ℝ x) := by
    rw [← e'.coe_continuousLinearEquivAt_eq hx]
    exact (e'.continuousLinearEquivAt ℝ x hx).injective
  apply hinj
  rw [e'.continuousLinearMapAt_symmL hx,changeFrame_forward B a U hU hsub A hA hAi x hx,
    e.continuousLinearMapAt_symmL (hsub hx),(A x).apply_symm_apply]

end CannasHarness.Smooth.Ch13ActualFrameChange
