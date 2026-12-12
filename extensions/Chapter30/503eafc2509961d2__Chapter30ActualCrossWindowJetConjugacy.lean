import CannasHarness.Chapter30ActualCrossWindowFixedPointJets

/-! Differentiate the actual finite-equivariant restriction on
its true open domain. The differential of the genuine local
inverse branch intertwines the original two point jets; hence
their full (possibly nontrivial) derivative kernel subgroups
inside the same group are equal. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30ActualNativeOrbitWindow

section Open
variable {V L : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace L] [ChartedSpace V L]

private theorem actual_native_open_subtype_local_diffeomorph (U : Opens L) :
    IsLocalDiffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (Subtype.val : U→L) := by
  intro x
  let Q := actualNativeOpenInclusionPartial (E:=V) U x
  have hx : x∈Q.source := by
    rw [actual_native_open_inclusion_partial_source (E:=V)]
    exact mem_univ _
  exact ⟨Q,hx,fun _ _=>rfl⟩

end Open

variable {G H D E K₁ K₂ L₁ L₂ M : Type*} [CommGroup G] [Group H]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [TopologicalSpace L₁] [ChartedSpace K₁ L₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂] [TopologicalSpace L₂] [ChartedSpace K₂ L₂]
  [MulAction H L₁] [MulAction H L₂]
local notation "IK₁" => 𝓘(ℝ,K₁)
local notation "IK₂" => 𝓘(ℝ,K₂)
variable {ψ : SmoothAction D G E M} {a₁ : L₁→M} {a₂ : L₂→M}
  {g : G} {u : L₁} {v : L₂}
  (A : ActualCrossWindowPhaseLift (K₁:=K₁) (K₂:=K₂) ψ a₁ a₂ g u v)

theorem actual_cross_window_jet_conjugacy_and_kernel
    (U : ActualCrossWindowFiniteInvariantLift (H:=H) A)
    (hA : IsLocalDiffeomorph IK₁ IK₂ ∞ A.lift)
    (hs₁ : ∀ k : H,ContMDiff IK₁ IK₁ ∞ (fun x : L₁=>k•x))
    (hs₂ : ∀ k : H,ContMDiff IK₂ IK₂ ∞ (fun x : L₂=>k•x))
    (hu : ∀ k : H,k•u=u) (hv : ∀ k : H,k•v=v) :
    ∃ J : K₁≃L[ℝ]K₂,
      (J : K₁→L[ℝ]K₂).comp
          (mfderiv IK₁ IK₁ (Subtype.val : A.domain→L₁) ⟨u,A.center_mem⟩) =
        mfderiv IK₁ IK₂ A.lift ⟨u,A.center_mem⟩ ∧
      (∀ (k : H) (x : K₁),J (actualCrossWindowPointJet (V:=K₁) u k x)=
        actualCrossWindowPointJet (V:=K₂) v k (J x)) ∧
      actualCrossWindowPointJetKernel u hs₁ hu=actualCrossWindowPointJetKernel v hs₂ hv := by
  let V : Opens A.domain := ⟨(Subtype.val : A.domain→L₁)⁻¹'(U.carrier:Set L₁),
    U.carrier.isOpen.preimage continuous_subtype_val⟩
  let y₀ : A.domain := ⟨u,A.center_mem⟩
  let p : V := ⟨y₀,U.center_mem⟩
  let e : V→A.domain := Subtype.val
  let i₀ : A.domain→L₁ := Subtype.val
  let i : V→L₁ := i₀∘e
  let f : V→L₂ := A.lift∘e
  have he : IsLocalDiffeomorph IK₁ IK₁ ∞ e := actual_native_open_subtype_local_diffeomorph V
  have hi₀ : IsLocalDiffeomorph IK₁ IK₁ ∞ i₀ := actual_native_open_subtype_local_diffeomorph A.domain
  have hi : IsLocalDiffeomorph IK₁ IK₁ ∞ i := fun z=>(he z).comp IK₁ L₁ (hi₀ (e z))
  have hf : IsLocalDiffeomorph IK₁ IK₂ ∞ f := fun z=>(he z).comp IK₂ L₂ (hA (e z))
  have hp : f p=v := A.lift_center
  let α (k : H) (z : V) : V :=
    let hz := (U.invariant k z.val.val).mpr z.property
    ⟨⟨k•z.val.val,U.subset_domain hz⟩,hz⟩
  have hα (k : H) : ContMDiff IK₁ IK₁ ∞ (α k) := by
    apply (ContMDiff.subtypeVal_comp_iff V (α k)).mp
    apply (ContMDiff.subtypeVal_comp_iff A.domain (e∘α k)).mp
    exact (hs₁ k).comp hi.contMDiff
  have hFix (k : H) : α k p=p := Subtype.ext (Subtype.ext (hu k))
  have hFi (k : H) : i∘α k=(fun z : L₁=>k•z)∘i := rfl
  have hFf (k : H) : f∘α k=(fun z : L₂=>k•z)∘f :=
    funext fun z=>(U.agrees k z.val.val z.property).2
  let I : K₁≃L[ℝ]K₁ := hi.mfderivToContinuousLinearEquiv (by simp) p
  let F : K₁≃L[ℝ]K₂ := hf.mfderivToContinuousLinearEquiv (by simp) p
  let J := I.symm.trans F
  have hIₖ (k : H) (x : K₁) : I ((mfderiv IK₁ IK₁ (α k) p : K₁→L[ℝ]K₁) x)=
      actualCrossWindowPointJet (V:=K₁) u k (I x) := by
    have hl := mfderiv_comp p (hi.mdifferentiable (by simp) (α k p))
      ((hα k).mdifferentiableAt (by simp))
    have hr := mfderiv_comp p ((hs₁ k).mdifferentiableAt (by simp))
      (hi.mdifferentiable (by simp) p)
    rw [hFi k,hFix k] at hl
    exact DFunLike.congr_fun (hl.symm.trans hr) x
  have hFₖ (k : H) (x : K₁) : F ((mfderiv IK₁ IK₁ (α k) p : K₁→L[ℝ]K₁) x)=
      actualCrossWindowPointJet (V:=K₂) v k (F x) := by
    have hl := mfderiv_comp p (hf.mdifferentiable (by simp) (α k p))
      ((hα k).mdifferentiableAt (by simp))
    have hr := mfderiv_comp p ((hs₂ k).mdifferentiableAt (by simp))
      (hf.mdifferentiable (by simp) p)
    rw [hFf k,hFix k] at hl
    rw [hp] at hr
    exact DFunLike.congr_fun (hl.symm.trans hr) x
  have hInter (k : H) (x : K₁) : J (actualCrossWindowPointJet (V:=K₁) u k x)=
      actualCrossWindowPointJet (V:=K₂) v k (J x) := by
    have hh := hIₖ k (I.symm x)
    rw [I.apply_symm_apply] at hh
    change F (I.symm (actualCrossWindowPointJet (V:=K₁) u k x)) =
      actualCrossWindowPointJet (V:=K₂) v k (F (I.symm x))
    rw [←hh,I.symm_apply_apply]
    exact hFₖ k (I.symm x)
  have hNative : (J : K₁→L[ℝ]K₂).comp (mfderiv IK₁ IK₁ i₀ y₀) =
      mfderiv IK₁ IK₂ A.lift y₀ := by
    let T : K₁≃L[ℝ]K₁ := he.mfderivToContinuousLinearEquiv (by simp) p
    have h₁ := mfderiv_comp p (hi₀.mdifferentiable (by simp) y₀) (he.mdifferentiable (by simp) p)
    have h₂ := mfderiv_comp p (hA.mdifferentiable (by simp) y₀) (he.mdifferentiable (by simp) p)
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := T.surjective x
    have hl : I z=(mfderiv IK₁ IK₁ i₀ y₀ : K₁→L[ℝ]K₁) (T z) := DFunLike.congr_fun h₁ z
    have hr : F z=(mfderiv IK₁ IK₂ A.lift y₀ : K₁→L[ℝ]K₂) (T z) := DFunLike.congr_fun h₂ z
    change F (I.symm ((mfderiv IK₁ IK₁ i₀ y₀ : K₁→L[ℝ]K₁) (T z))) =
      (mfderiv IK₁ IK₂ A.lift y₀ : K₁→L[ℝ]K₂) (T z)
    rw [←hl,I.symm_apply_apply]
    exact hr
  refine ⟨J,hNative,hInter,?_⟩
  ext k
  change actualCrossWindowPointJet (V:=K₁) u k=ContinuousLinearMap.id ℝ K₁ ↔
    actualCrossWindowPointJet (V:=K₂) v k=ContinuousLinearMap.id ℝ K₂
  constructor
  · intro hh
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := J.surjective y
    have h := hInter k x
    rw [hh] at h
    exact h.symm
  · intro hh
    apply ContinuousLinearMap.ext
    intro x
    apply J.injective
    have h := hInter k x
    rw [hh] at h
    exact h

#print axioms actual_cross_window_jet_conjugacy_and_kernel
end CannasHarness.Smooth.Ch30ActualCrossWindow
