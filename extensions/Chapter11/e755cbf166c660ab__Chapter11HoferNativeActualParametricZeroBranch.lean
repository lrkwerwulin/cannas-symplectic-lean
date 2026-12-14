import CannasHarness.Chapter11HoferNativeActualCommonTargetDifference

/-! A genuine smooth implicit zero branch from the resident
native inverse theorem, applied to (t,x) ↦ (t, Δ(t,x)).
No separate stock implicit-function modules are needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 900000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch30NativeOpenInverse

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ X]

theorem native_hofer_actual_parametric_block_triangular_equiv
    (A : ℝ×X→L[ℝ]V) (L : X≃L[ℝ]V)
    (hL : ∀ x : X,A (0,x)=L x) :
    ∃ e : (ℝ×X)≃L[ℝ](ℝ×V),e.toContinuousLinearMap=(ContinuousLinearMap.fst ℝ ℝ X).prod A := by
  let D := (ContinuousLinearMap.fst ℝ ℝ X).prod A
  have hA (t : ℝ) (x : X) : A (t,x)=A (t,0)+L x := by
    calc
      A (t,x)=A ((t,0)+(0,x)) := by simp
      _=A (t,0)+L x := (map_add _ _ _).trans (by rw [hL])
  have hI : Injective D := by
    rintro ⟨t,x⟩ ⟨s,y⟩ h
    have ht : t=s := congrArg Prod.fst h
    subst s
    have hE : A (t,x)=A (t,y) := congrArg Prod.snd h
    rw [hA t x,hA t y] at hE
    exact Prod.ext rfl (L.injective (add_left_cancel hE))
  have hS : Surjective D := by
    rintro ⟨t,v⟩
    refine ⟨(t,L.symm (v-A (t,0))),Prod.ext rfl ?_⟩
    change A (t,L.symm (v-A (t,0)))=v
    rw [hA,L.apply_symm_apply]
    abel
  let e := (LinearEquiv.ofBijective D.toLinearMap ⟨hI,hS⟩).toContinuousLinearEquiv
  exact ⟨e,rfl⟩

theorem native_hofer_actual_parametric_zero_unique_smooth_branch
    {t₀ : ℝ} {x₀ : X} {O : Set (ℝ×X)} {Δ : ℝ×X→V}
    (hO : IsOpen O) (hPoint : (t₀,x₀)∈O) (hs : ContDiffOn ℝ ∞ Δ O)
    {A : ℝ×X→L[ℝ]V} (hA : HasFDerivAt Δ A (t₀,x₀))
    (L : X≃L[ℝ]V) (hL : ∀ x : X,A (0,x)=L x) (hZero : Δ (t₀,x₀)=0) :
    ∃ (I : Set ℝ) (U : Set X) (γ : ℝ→X),IsOpen I ∧ t₀∈I ∧ IsOpen U ∧ x₀∈U ∧
      I×ˢU⊆O ∧ ContDiffOn ℝ ∞ γ I ∧ γ t₀=x₀ ∧
      ∀ t∈I,γ t∈U ∧ ∀ x∈U,(Δ (t,x)=0↔x=γ t) := by
  letI : CompleteSpace (ℝ×X) := FiniteDimensional.complete ℝ (ℝ×X)
  let h : ℝ×X→ℝ×V := fun p=>(p.1,Δ p)
  have hd : ContDiffOn ℝ ∞ h O := contDiffOn_fst.prodMk hs
  obtain ⟨D,hD⟩ := native_hofer_actual_parametric_block_triangular_equiv A L hL
  have hDf : HasFDerivAt h D.toContinuousLinearMap (t₀,x₀) := by
    rw [hD]
    exact hasFDerivAt_fst.prodMk hA
  obtain ⟨e,he₀,heO,he⟩ := exists_actual_open_partial_inverse h hO hPoint hd D hDf
  have hVal : e (t₀,x₀)=(t₀,(0:V)) := by rw [congrFun he _,show h (t₀,x₀)=(t₀,Δ (t₀,x₀)) from rfl,hZero]
  have hTarget : (t₀,(0:V))∈e.target := hVal ▸ e.toPartialEquiv.map_source he₀
  let τ : ℝ→ℝ×V := fun t=>(t,0)
  let Z : Set ℝ := τ ⁻¹' e.target
  let γ : ℝ→X := fun t=>(e.symm (τ t)).2
  have hτ : ContDiffOn ℝ ∞ τ univ := contDiffOn_id.prodMk contDiffOn_const
  have hZo : IsOpen Z := e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hZ₀ : t₀∈Z := hTarget
  have hg : ContDiffOn ℝ ∞ γ Z :=
    contDiffOn_snd.comp (e.contMDiffOn_invFun.contDiffOn.comp (hτ.mono (subset_univ Z)) (fun _ ht=>ht))
      (fun _ _=>mem_univ _)
  have hγ₀ : γ t₀=x₀ := by
    change (e.symm (t₀,(0:V))).2=x₀
    rw [←hVal]
    exact congrArg (Prod.snd : ℝ×X→X) (e.toPartialEquiv.left_inv he₀)
  have hSrc : e.source∈𝓝 (t₀,x₀) := e.open_source.mem_nhds he₀
  obtain ⟨I,U,hIo,hI₀,hUo,hU₀,hIU⟩ := mem_nhds_prod_iff'.mp hSrc
  let J := I∩(Z∩γ ⁻¹' U)
  have hJo : IsOpen J := hIo.inter (hg.continuousOn.isOpen_inter_preimage hZo hUo)
  have hJ₀ : t₀∈J := ⟨hI₀,hZ₀,by rw [show t₀∈γ ⁻¹' U ↔ γ t₀∈U from Iff.rfl,hγ₀]; exact hU₀⟩
  refine ⟨J,U,γ,hJo,hJ₀,hUo,hU₀,(fun p hp=>heO (hIU ⟨hp.1.1,hp.2⟩)),
    hg.mono (fun _ hp=>hp.2.1),hγ₀,?_⟩
  intro t ht
  have hG : γ t∈U := ht.2.2
  have hS : (t,γ t)∈e.source := hIU ⟨ht.1,hG⟩
  have hR : h (e.symm (τ t))=τ t :=
    (congrFun he _).symm.trans (e.toPartialEquiv.right_inv ht.2.1)
  have hTime : (e.symm (τ t)).1=t :=
    congrArg (Prod.fst : ℝ×V→ℝ) hR
  have hPair : e.symm (τ t)=(t,γ t) := Prod.ext hTime rfl
  have hRoot : Δ (t,γ t)=0 := by
    rw [hPair] at hR
    exact congrArg Prod.snd hR
  refine ⟨hG,?_⟩
  intro x hx
  constructor
  · intro hX
    have hxS : (t,x)∈e.source := hIU ⟨ht.1,hx⟩
    have hEq : e (t,x)=e (t,γ t) := by
      rw [congrFun he (t,x),congrFun he (t,γ t)]
      exact Prod.ext rfl (hX.trans hRoot.symm)
    exact congrArg Prod.snd (e.toPartialEquiv.injOn hxS hS hEq)
  · intro hxγ
    exact hxγ.symm ▸ hRoot

#print axioms native_hofer_actual_parametric_block_triangular_equiv
#print axioms native_hofer_actual_parametric_zero_unique_smooth_branch
end CannasHarness.Smooth.Ch11HoferNativeIntersection
