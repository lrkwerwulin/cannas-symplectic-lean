import CannasHarness.Chapter06ActualNormalQuotientPatches

/-! The base-preserving quotient charts glue on the literal dependent
family of linear quotient spaces. The fiber topology is the genuine
quotient topology, and the resulting native vector bundle is smooth. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Ch06NormalQuotient
variable {E F X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℝ,F) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Y]
local notation "IX" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,E)
local notation "Q" => QuotientModel E F

abbrev ActualNormalTotal (i : X→Y) :=
  TotalSpace Q (ActualNormalFiber (F:=F) (E:=E) i)

variable {i : X→Y} (h : NativeImmersion (F:=F) (E:=E) i)
local notation "NB" => ActualNormalTotal (F:=F) (E:=E) i
attribute [local instance] Classical.propDecidable

def normalPretrivForward (p : X) (z : NB) : X×Q :=
  (z.proj, if hx : z.proj∈normalQuotientPatch h p then actualNormalFiberChart h p z.proj hx z.snd else 0)

def normalPretrivBackward (p : X) (z : X×Q) : NB :=
  ⟨z.1, if hx : z.1∈normalQuotientPatch h p then (actualNormalFiberChart h p z.1 hx).symm z.2 else 0⟩

def normalPretrivialization (p : X) :
    Pretrivialization Q (π Q (ActualNormalFiber (F:=F) (E:=E) i)) where
  toFun := normalPretrivForward h p
  invFun := normalPretrivBackward h p
  source := (π Q (ActualNormalFiber (F:=F) (E:=E) i)) ⁻¹' normalQuotientPatch h p
  target := normalQuotientPatch h p ×ˢ univ
  map_source' := fun z hz => ⟨hz,mem_univ _⟩
  map_target' := fun z hz => hz.1
  left_inv' := by
    rintro ⟨x,u⟩ hx
    change x∈normalQuotientPatch h p at hx
    simp only [normalPretrivForward,normalPretrivBackward,dif_pos hx]
    let C := actualNormalFiberChart h p x hx
    change (⟨x,C.symm (C u)⟩ : NB)=⟨x,u⟩
    exact congrArg (TotalSpace.mk x) (C.symm_apply_apply u)
  right_inv' := by
    rintro ⟨x,a⟩ ⟨hx,_⟩
    change x∈normalQuotientPatch h p at hx
    simp only [normalPretrivForward,normalPretrivBackward,dif_pos hx]
    let C := actualNormalFiberChart h p x hx
    change (x,C (C.symm a))=(x,a)
    exact Prod.ext rfl (C.apply_symm_apply a)
  open_target := (normalQuotientPatch_open h p).prod isOpen_univ
  baseSet := normalQuotientPatch h p
  open_baseSet := normalQuotientPatch_open h p
  source_eq := rfl
  target_eq := rfl
  proj_toFun := fun _ _ => rfl

theorem normalPretrivialization_fiber (p x : X) (hx : x∈normalQuotientPatch h p)
    (u : ActualNormalFiber (F:=F) (E:=E) i x) :
    (normalPretrivialization h p ⟨x,u⟩).2=actualNormalFiberChart h p x hx u := by
  change (if hh : x∈normalQuotientPatch h p then actualNormalFiberChart h p x hh u else 0)=_
  rw [dif_pos hx]

theorem normalPretrivialization_symm_fiber (p x : X) (hx : x∈normalQuotientPatch h p)
    (a : Q) :
    (normalPretrivialization h p).symm x a=(actualNormalFiberChart h p x hx).symm a := by
  let C := actualNormalFiberChart h p x hx
  have H := (normalPretrivialization h p).symm_apply_apply_mk hx (C.symm a)
  rw [normalPretrivialization_fiber h p x hx,ContinuousLinearEquiv.apply_symm_apply] at H
  exact H

theorem normalPretrivialization_isLinear (p : X) : (normalPretrivialization h p).IsLinear ℝ := by
  refine ⟨fun x hx=>?_⟩
  have he : (fun u : ActualNormalFiber (F:=F) (E:=E) i x =>
    (normalPretrivialization h p ⟨x,u⟩).2)=actualNormalFiberChart h p x hx :=
    funext (normalPretrivialization_fiber h p x hx)
  rw [he]
  exact (actualNormalFiberChart h p x hx).toLinearEquiv.toLinearMap.isLinear

theorem normalPretrivialization_transition (p q x : X)
    (hx : x∈normalQuotientPatch h p ∩ normalQuotientPatch h q) (a : Q) :
    normalQuotientTransition h p q x a =
      (normalPretrivialization h q ⟨x,(normalPretrivialization h p).symm x a⟩).2 := by
  rw [normalPretrivialization_symm_fiber h p x hx.1,normalPretrivialization_fiber h q x hx.2]
  exact normalQuotientTransition_apply h p q x hx a

def actualNormalPrebundle : VectorPrebundle ℝ Q (ActualNormalFiber (F:=F) (E:=E) i) where
  pretrivializationAtlas := range (normalPretrivialization h)
  pretrivialization_linear' := by
    rintro _ ⟨p,rfl⟩
    exact normalPretrivialization_isLinear h p
  pretrivializationAt := normalPretrivialization h
  mem_base_pretrivializationAt := normalQuotientPatch_center h
  pretrivialization_mem_atlas := fun p=>mem_range_self p
  exists_coordChange := by
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    exact ⟨normalQuotientTransition h p q,(normalQuotientTransition_smooth h p q).continuousOn,
      fun x hx a=>normalPretrivialization_transition h p q x hx a⟩
  totalSpaceMk_isInducing := by
    intro x
    let H := actualNormalFiberChart h x x (normalQuotientPatch_center h x)
    have he : normalPretrivialization h x ∘ (TotalSpace.mk x : ActualNormalFiber (F:=F) (E:=E) i x→NB) =
        (Prod.mk x : Q→X×Q) ∘ H := by
      funext u
      exact Prod.ext rfl (normalPretrivialization_fiber h x x (normalQuotientPatch_center h x) u)
    rw [he]
    exact (isInducing_prodMkRight x).comp H.toHomeomorph.isInducing

theorem actualNormalPrebundle_isContMDiff :
    (actualNormalPrebundle h).IsContMDiff IX ∞ := by
  refine ⟨?_⟩
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
  exact ⟨normalQuotientTransition h p q,normalQuotientTransition_smooth h p q,
    fun x hx a=>normalPretrivialization_transition h p q x hx a⟩

theorem actualNormal_smoothVectorBundle :
    let A := actualNormalPrebundle h
    letI := A.totalSpaceTopology
    letI := A.toFiberBundle
    letI := A.toVectorBundle
    ContMDiffVectorBundle ∞ Q (ActualNormalFiber (F:=F) (E:=E) i) IX := by
  letI := actualNormalPrebundle_isContMDiff h
  exact (actualNormalPrebundle h).contMDiffVectorBundle IX

#print axioms normalPretrivialization_transition
#print axioms actualNormalPrebundle
#print axioms actualNormal_smoothVectorBundle
end CannasHarness.Ch06NormalQuotient
