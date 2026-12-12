import Mathlib.Geometry.Manifold.Diffeomorph

/-! Actual native open-subtype transport by a continuous linear
isomorphism, preserving the genuine preimage open set and its jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OpenLinearFiberTransport
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Actual native derivative of an open normed-set inclusion. -/
theorem nativeOpen_val_jet (U : TopologicalSpace.Opens V) (x : U) :
    (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (Subtype.val : U → V) x : V →L[ℝ] V) = ContinuousLinearMap.id ℝ V := by
  have h : (extChartAt 𝓘(ℝ,V) x : U → V) = Subtype.val := by
    funext y
    rfl
  have hj := mfderiv_extChartAt_self (I := 𝓘(ℝ,V)) (x := x)
  rw [h] at hj
  exact hj

/-- The preimage open set is constructed, not a common-source witness. -/
def linearPreimageOpen (e : V ≃L[ℝ] W) (U : TopologicalSpace.Opens W) : TopologicalSpace.Opens V :=
  ⟨{v | e v ∈ U},U.isOpen.preimage e.continuous⟩

/-- Same actual open-subtype transport, no topology replaced. -/
def linearOpenHomeomorph (e : V ≃L[ℝ] W) (U : TopologicalSpace.Opens W) :
    linearPreimageOpen e U ≃ₜ U := by
  let f : linearPreimageOpen e U → U := fun v ↦ ⟨e v.val,v.property⟩
  let g : U → linearPreimageOpen e U := fun w ↦ ⟨e.symm w.val,by
    change e (e.symm w.val) ∈ U
    rw [e.apply_symm_apply]
    exact w.property⟩
  have hf : Continuous f := (e.continuous.comp continuous_subtype_val).subtype_mk (fun v ↦ v.property)
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    exact e.symm.continuous.comp continuous_subtype_val
  exact {
    toFun := f
    invFun := g
    left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.val)
    right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val)
    continuous_toFun := hf
    continuous_invFun := hg }

/-- Genuine native smoothness on both actual open sets. -/
theorem linearOpenHomeomorph_smooth (e : V ≃L[ℝ] W) (U : TopologicalSpace.Opens W) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ (linearOpenHomeomorph e U) := by
  apply (ContMDiff.subtypeVal_comp_iff U _).mp
  have he := ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := V) (F := W) (n := ∞) e
  exact he.contMDiff.comp (contMDiff_subtype_val (U := linearPreimageOpen e U))

theorem linearOpenHomeomorph_inverse_smooth (e : V ≃L[ℝ] W) (U : TopologicalSpace.Opens W) :
    ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ (linearOpenHomeomorph e U).symm := by
  apply (ContMDiff.subtypeVal_comp_iff (linearPreimageOpen e U) _).mp
  have he := ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := W) (F := V) (n := ∞) e.symm
  exact he.contMDiff.comp (contMDiff_subtype_val (U := U))

/-- The native differential is the literal original continuous-linear
map, not an arbitrary tangent comparison. -/
theorem linearOpenHomeomorph_jet (e : V ≃L[ℝ] W) (U : TopologicalSpace.Opens W)
    (x : linearPreimageOpen e U) :
    (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) (linearOpenHomeomorph e U) x : V →L[ℝ] W) = e.toContinuousLinearMap := by
  let f := linearOpenHomeomorph e U
  have hf := (linearOpenHomeomorph_smooth e U).mdifferentiableAt (by simp) (x := x)
  have hVal := (contMDiff_subtype_val (I := 𝓘(ℝ,W)) (U := U) (n := ∞)).mdifferentiableAt (by simp) (x := f x)
  have hLeft := mfderiv_comp x hVal hf
  have hRight := mfderiv_comp x
    (show MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,W) e x.val from
      (ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := V) (F := W) (n := ∞) e).contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓘(ℝ,V)) (U := linearPreimageOpen e U) (n := ∞)).mdifferentiableAt (by simp))
  have hEq : (Subtype.val : U → W) ∘ f = e ∘ (Subtype.val : linearPreimageOpen e U → V) := rfl
  change (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) ((Subtype.val : U → W) ∘ f) x : V →L[ℝ] W) =
    (mfderiv 𝓘(ℝ,W) 𝓘(ℝ,W) (Subtype.val : U → W) (f x) : W →L[ℝ] W).comp
      (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) f x : V →L[ℝ] W) at hLeft
  change (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) (e ∘ (Subtype.val : linearPreimageOpen e U → V)) x : V →L[ℝ] W) =
    (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) e x.val : V →L[ℝ] W).comp
      (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (Subtype.val : linearPreimageOpen e U → V) x : V →L[ℝ] V) at hRight
  have heJ : (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) e x.val : V →L[ℝ] W) = e.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.fderiv (𝕜 := ℝ) (E := V) (F := W) e.toContinuousLinearMap
  apply ContinuousLinearMap.ext
  intro v
  have hL := congrArg (fun A : V →L[ℝ] W ↦ A v) hLeft
  change mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) ((Subtype.val : U → W) ∘ f) x v =
    mfderiv 𝓘(ℝ,W) 𝓘(ℝ,W) (Subtype.val : U → W) (f x)
      (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) f x v) at hL
  have hLI := congrArg (fun A : W →L[ℝ] W ↦ A (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) f x v))
    (nativeOpen_val_jet U (f x))
  have hR := congrArg (fun A : V →L[ℝ] W ↦ A v) hRight
  change mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) (e ∘ (Subtype.val : linearPreimageOpen e U → V)) x v =
    mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) e x.val
      (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (Subtype.val : linearPreimageOpen e U → V) x v) at hR
  have hRI := congrArg (fun A : V →L[ℝ] V ↦ A v) (nativeOpen_val_jet (linearPreimageOpen e U) x)
  have hRV := congrArg (fun w : V ↦ mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) e x.val w) hRI
  have hE := congrArg (fun A : V →L[ℝ] W ↦ A v) heJ
  have hEqV := congrArg (fun g : linearPreimageOpen e U → W ↦
    (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) g x : V →L[ℝ] W) v) hEq
  exact (hL.trans hLI).symm.trans (hEqV.trans (hR.trans (hRV.trans hE)))

end CannasHarness.Chapter28OpenLinearFiberTransport
