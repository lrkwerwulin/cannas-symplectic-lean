import CannasHarness.Chapter11HoferNativeActualMixedFourVolumeContinuity
import CannasHarness.Chapter11HoferNativeActualMixedDeformationStability

/-! Positive mixed intersection orientation along the exact
same continued original pairs. Nearby curves need not be CR:
continuity of the true four-volume replaces any CR assertion
away from the base. No generalized intersection index. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Function Filter Manifold Topology Module
open scoped ContDiff Manifold Topology Filter
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferNativeBoundary Ch30ActualTopWedge
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "P" => CylinderModel
local notation "V" => (ℝ×E)
local notation "S₄" => (Fin 2×Bool)
local notation "IP" => 𝓘(ℝ,P)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ITP" => 𝓘(ℝ,ℝ×P)
local notation "IV" => ModelWithCorners.prod IR IE

theorem native_hofer_actual_positive_four_volume_gives_basis_and_positive_determinant
    (hDim : Module.finrank ℝ E=3) (H : LinearMap.BilinForm ℝ V) (F : S₄→V)
    (hPos : 0<actualNormalizedPairedTopWedge H F) :
    (∃ b₀ : Basis S₄ ℝ V,⇑b₀=F) ∧
    ∀ b₀ : Basis S₄ ℝ V,0<actualNormalizedPairedTopWedge H b₀→
      0<Matrix.det (b₀.toMatrix F) ∧ nativeHoferRealOrientationSign (Matrix.det (b₀.toMatrix F))=1 := by
  have hIndependent : LinearIndependent ℝ F := by
    by_contra h
    exact hPos.ne' ((actualNormalizedPairedTopWedge H).map_linearDependent F h)
  have hCard : Fintype.card S₄=Module.finrank ℝ V := by
    simp [Module.finrank_prod,hDim,Fintype.card_prod]
  refine ⟨⟨basisOfLinearIndependentOfCardEqFinrank' F hIndependent hCard,
    coe_basisOfLinearIndependentOfCardEqFinrank' F hIndependent hCard⟩,?_⟩
  intro b₀ hb₀
  have hB := actual_normalized_paired_top_wedge_change_basis H b₀ F
  have hD : 0<Matrix.det (b₀.toMatrix F) := pos_of_mul_pos_right (hB ▸ hPos) hb₀.le
  exact ⟨hD,if_pos hD⟩

theorem actual_native_hofer_two_moving_closed_disks_transverse_positive_orientation_persists
    (hDim : Module.finrank ℝ E=3)
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)= -w)
    (hSym : ∀ p v w,Form.eval₁ α p v=0→Form.eval₁ α p w=0→
      Form.eval₂ (Form.exteriorDerivative α) p v (J p w)=
        Form.eval₂ (Form.exteriorDerivative α) p w (J p v))
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    {t₀ r s : ℝ} (hr : 0<r) (hs : 0<s) {I : Set ℝ} {A B : Set P}
    (hI : IsOpen I) (ht₀ : t₀∈I) (hA : IsOpen A) (hB : IsOpen B)
    (hKA : nativeHoferRoundClosedDisk r⊆A) (hLB : nativeHoferRoundClosedDisk s⊆B)
    (a b : ℝ×P→ℝ) (u v : ℝ×P→M) (height : ℝ→ℝ)
    (ha : ContDiffOn ℝ ∞ a (I×ˢA)) (hb : ContDiffOn ℝ ∞ b (I×ˢB))
    (hu : ContMDiffOn ITP IE ∞ u (I×ˢA)) (hv : ContMDiffOn ITP IE ∞ v (I×ˢB))
    (hCRu : ∀ z∈nativeHoferRoundDisk r,
      CylindricalCRAt α R (J (u (t₀,z))) (fun x=>u (t₀,x)) (fun x=>a (t₀,x)) z)
    (hCRv : ∀ z∈nativeHoferRoundDisk s,
      CylindricalCRAt α R (J (v (t₀,z))) (fun x=>v (t₀,x)) (fun x=>b (t₀,x)) z)
    (hBa : ∀ t∈I,∀ z∈nativeRoundBoundary r,a (t,z)=height t)
    (hBb : ∀ t∈I,∀ z∈nativeRoundBoundary s,b (t,z)=height t)
    (hSep : Disjoint ((fun z=>u (t₀,z)) '' nativeRoundBoundary r) ((fun z=>v (t₀,z)) '' nativeRoundBoundary s))
    (hU : ∀ x∈nativeHoferRoundClosedDisk r,Injective (mfderiv IP IV (fun z=>(a (t₀,z),u (t₀,z))) x))
    (hV : ∀ y∈nativeHoferRoundClosedDisk s,Injective (mfderiv IP IV (fun z=>(b (t₀,z),v (t₀,z))) y))
    (hT : ∀ x∈nativeHoferRoundDisk r,∀ y∈nativeHoferRoundDisk s,
      (a (t₀,x),u (t₀,x))=(b (t₀,y),v (t₀,y))→
      Disjoint (mfderiv IP IV (fun z=>(a (t₀,z),u (t₀,z))) x).toLinearMap.range
        (mfderiv IP IV (fun z=>(b (t₀,z),v (t₀,z))) y).toLinearMap.range) :
    let S := nativeHoferActualTimeLiftMixedPairs r s a b u v
    ∃ (N : Set ℝ) (γ : S t₀→ℝ→P×P),IsOpen N ∧ t₀∈N ∧ N⊆I ∧
      (∀ p,ContinuousOn (γ p) N ∧ γ p t₀=p.val) ∧
      ∀ t∈N,
        Disjoint ((fun z=>u (t,z)) '' nativeRoundBoundary r) ((fun z=>v (t,z)) '' nativeRoundBoundary s) ∧
        S t⊆nativeHoferRoundDisk r×ˢnativeHoferRoundDisk s ∧
        (∃ e : S t₀ ≃ S t,(∀ p,(e p).val=γ p t) ∧ (S t).Finite ∧ Nat.card (S t)=Nat.card (S t₀)) ∧
        ∀ q∈S t,
          let F := nativeHoferActualMixedTimeFrame a b u v t q
          let H := nativeHoferActualSymplectizationTangentPairing α (a (t,q.1)) (u (t,q.1))
          0<actualNormalizedPairedTopWedge H F ∧
          (∃ b₀ : Basis S₄ ℝ V,⇑b₀=F) ∧
          ∀ b₀ : Basis S₄ ℝ V,0<actualNormalizedPairedTopWedge H b₀→
            0<Matrix.det (b₀.toMatrix F) ∧ nativeHoferRealOrientationSign (Matrix.det (b₀.toMatrix F))=1 := by
  let S := nativeHoferActualTimeLiftMixedPairs r s a b u v
  obtain ⟨N,γ,hNo,hN₀,hNI,hγ,hStable⟩ :=
    actual_native_hofer_two_moving_closed_disks_transverse_coincidences_locally_stable hDim α R J
      hα hR hJ hJ₂ hSym hPos hr hs hI ht₀ hA hB hKA hLB a b u v height ha hb hu hv hCRu hCRv hBa hBb hSep hU hV hT
  obtain ⟨_,_,_,_,hFin,_⟩ := hStable t₀ hN₀
  letI : Finite (S t₀) := hFin.to_subtype
  have hPath (p : S t₀) (t : ℝ) (ht : t∈N) : γ p t∈S t := by
    obtain ⟨_,_,e,he,_,_⟩ := hStable t ht
    have h := (e p).prop
    rw [he] at h
    exact h
  obtain ⟨ha₀,hu₀⟩ := native_hofer_actual_fixed_time_smooth_lift_slices ht₀ a u ha hu
  obtain ⟨hb₀,hv₀⟩ := native_hofer_actual_fixed_time_smooth_lift_slices ht₀ b v hb hv
  have hStart (p : S t₀) : 0<nativeHoferActualMixedTimeFourVolume α a b u v t₀ (γ p t₀) := by
    rw [(hγ p).2]
    obtain ⟨hx,hy⟩ := (hStable t₀ hN₀).2.1 p.prop
    have hNA := hA.mem_nhds (hKA p.prop.1.1)
    have hNB := hB.mem_nhds (hLB p.prop.1.2)
    exact (actual_native_hofer_transverse_two_lifted_CR_disks_have_positive_orientation hDim α R J
      hR hJ hJ₂ hSym hPos (fun z=>a (t₀,z)) (fun z=>b (t₀,z)) (fun z=>u (t₀,z)) (fun z=>v (t₀,z))
      p.val.1 p.val.2
      ((ha₀.contDiffAt hNA).differentiableAt (by simp)) ((hb₀.contDiffAt hNB).differentiableAt (by simp))
      ((hu₀.contMDiffAt hNA).mdifferentiableAt (by simp)) ((hv₀.contMDiffAt hNB).mdifferentiableAt (by simp))
      (hCRu p.val.1 hx) (hCRv p.val.2 hy) p.prop.2 (hU p.val.1 p.prop.1.1) (hV p.val.2 p.prop.1.2)
      (hT p.val.1 hx p.val.2 hy p.prop.2)).1
  have hCont (p : S t₀) :
      ContinuousOn (fun t=>nativeHoferActualMixedTimeFourVolume α a b u v t (γ p t)) N :=
    native_hofer_actual_moving_collision_four_volume_continuousOn α hα (hI.prod hA) (hI.prod hB)
      a b u v ha hb hu hv (γ p) (hγ p).1
      (fun t ht=>⟨hNI ht,hKA (hPath p t ht).1.1⟩) (fun t ht=>⟨hNI ht,hLB (hPath p t ht).1.2⟩)
      (fun t ht=>(hPath p t ht).2)
  have hEvery : ∀ᶠ t in 𝓝 t₀,∀ p : S t₀,0<nativeHoferActualMixedTimeFourVolume α a b u v t (γ p t) :=
    eventually_all.2 (fun p=>by
      have hOpen := (hCont p).isOpen_inter_preimage hNo (isOpen_Ioi (a:=(0:ℝ)))
      have hMem := hOpen.mem_nhds (show t₀∈N∩
        (fun t=>nativeHoferActualMixedTimeFourVolume α a b u v t (γ p t)) ⁻¹' Ioi 0 from ⟨hN₀,hStart p⟩)
      have hEv : ∀ᶠ t in 𝓝 t₀,t∈N∩
        (fun t=>nativeHoferActualMixedTimeFourVolume α a b u v t (γ p t)) ⁻¹' Ioi 0 := hMem
      exact hEv.mono (fun _ ht=>ht.2))
  obtain ⟨W,hW,hWo,hW₀⟩ := mem_nhds_iff.mp hEvery
  refine ⟨N∩W,γ,hNo.inter hWo,⟨hN₀,hW₀⟩,inter_subset_left.trans hNI,
    (fun p=>⟨(hγ p).1.mono inter_subset_left,(hγ p).2⟩),?_⟩
  intro t ht
  have hS := hStable t ht.1
  refine ⟨hS.1,hS.2.1,hS.2.2,?_⟩
  intro q hq
  obtain ⟨e,he,_,_⟩ := hS.2.2
  obtain ⟨p,hp⟩ := e.surjective (⟨q,hq⟩ : S t)
  have hEq : γ p t=q := (he p).symm.trans (congrArg Subtype.val hp)
  have hVq : 0<nativeHoferActualMixedTimeFourVolume α a b u v t q := by
    rw [←hEq]
    exact hW ht.2 p
  exact ⟨hVq,native_hofer_actual_positive_four_volume_gives_basis_and_positive_determinant hDim _ _ hVq⟩

#print axioms native_hofer_actual_positive_four_volume_gives_basis_and_positive_determinant
#print axioms actual_native_hofer_two_moving_closed_disks_transverse_positive_orientation_persists
end CannasHarness.Smooth.Ch11HoferNativeIntersection
