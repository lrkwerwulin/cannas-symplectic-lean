import CannasHarness.Chapter11HoferNativeActualMixedCompactCoincidence
import CannasHarness.Chapter11HoferNativeActualCommonTargetDifference
import CannasHarness.Chapter11HoferNativeActualTransverseIntersectionOrientation

/-! Two actual compact signed-CR disks with disjoint boundary
traces at a common boundary height. This establishes closedness,
finiteness and the transverse orientation of their real mixed
parameter coincidences without a generalized intersection index. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology Filter
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferNativeBoundary Ch30ActualTopWedge
local notation "P" => CylinderModel

theorem native_hofer_actual_strict_interior_compact_pairs_have_joint_radius_square_clearance
    {r s : ℝ} {S : Set (P×P)} (hS : IsCompact S)
    (hInt : S⊆nativeHoferRoundDisk r×ˢnativeHoferRoundDisk s) :
    ∃ δ>0,∀ p∈S,nativeHoferRadiusSq p.1+δ≤r^2 ∧ nativeHoferRadiusSq p.2+δ≤s^2 := by
  by_cases hNon : S.Nonempty
  · obtain ⟨x,hx,hMx⟩ := hS.exists_isMaxOn hNon
      (native_hofer_radius_sq_continuous.comp continuous_fst).continuousOn
    obtain ⟨y,hy,hMy⟩ := hS.exists_isMaxOn hNon
      (native_hofer_radius_sq_continuous.comp continuous_snd).continuousOn
    have hx' : nativeHoferRadiusSq x.1<r^2 := (hInt hx).1
    have hy' : nativeHoferRadiusSq y.2<s^2 := (hInt hy).2
    let d₁ := r^2-nativeHoferRadiusSq x.1
    let d₂ := s^2-nativeHoferRadiusSq y.2
    have hd₁ : 0<d₁ := sub_pos.mpr hx'
    have hd₂ : 0<d₂ := sub_pos.mpr hy'
    refine ⟨min d₁ d₂,lt_min hd₁ hd₂,?_⟩
    intro p hp
    have hxM : nativeHoferRadiusSq p.1≤nativeHoferRadiusSq x.1 := hMx hp
    have hyM : nativeHoferRadiusSq p.2≤nativeHoferRadiusSq y.2 := hMy hp
    have h₁ := min_le_left d₁ d₂
    have h₂ := min_le_right d₁ d₂
    dsimp [d₁,d₂] at h₁ h₂ ⊢
    exact ⟨by linarith only [h₁,hxM],by linarith only [h₂,hyM]⟩
  · exact ⟨1,zero_lt_one,fun p hp=>False.elim (hNon ⟨p,hp⟩)⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IP" => 𝓘(ℝ,P)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => ModelWithCorners.prod IR IE

omit [IsManifold IE ∞ M] in
theorem native_hofer_actual_closed_disk_lift_immersed_at_origin_is_nonconstant
    {r : ℝ} (hr : 0<r) (a : P→ℝ) (u : P→M)
    (hI : Injective (mfderiv IP IV (fun p=>(a p,u p)) 0)) :
    ∃ x∈nativeHoferRoundClosedDisk r,∃ y∈nativeHoferRoundClosedDisk r,
      (a x,u x)≠(a y,u y) := by
  classical
  by_contra! hConst
  have h0 : (0:P)∈nativeHoferRoundDisk r := by
    change nativeHoferRadiusSq (0:P)<r^2
    simp [nativeHoferRadiusSq,sq_pos_of_pos hr]
  have hN : ∀ᶠ p in 𝓝 (0:P),p∈nativeHoferRoundDisk r :=
    (native_hofer_round_disk_isOpen r).mem_nhds h0
  have he : (fun p=>(a p,u p))=ᶠ[𝓝 (0:P)] (fun _=>(a 0,u 0)) :=
    hN.mono (fun p hp=>hConst p
      (native_hofer_round_disk_subset_closed r hp) 0 (native_hofer_round_disk_subset_closed r h0))
  have hZ : mfderiv IP IV (fun p=>(a p,u p)) (0:P)=0 := by rw [he.mfderiv_eq,mfderiv_const]
  have hEqual := hI (show mfderiv IP IV (fun p=>(a p,u p)) (0:P) domainS=
    mfderiv IP IV (fun p=>(a p,u p)) (0:P) 0 by rw [hZ,zero_apply,zero_apply])
  exact one_ne_zero (show (1:ℝ)=0 from congrArg Prod.fst hEqual)

theorem actual_native_hofer_two_closed_signed_CR_disks_compact_finite_transverse_coincidences
    [T2Space M] [FiniteDimensional ℝ E] (hDim : Module.finrank ℝ E=3)
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)= -w)
    (hSym : ∀ p v w,Form.eval₁ α p v=0→Form.eval₁ α p w=0→
      Form.eval₂ (Form.exteriorDerivative α) p v (J p w)=
        Form.eval₂ (Form.exteriorDerivative α) p w (J p v))
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    {r s : ℝ} (hr : 0<r) (hs : 0<s)
    {U W : Set P} (hU : IsOpen U) (hW : IsOpen W)
    (hDU : nativeHoferRoundClosedDisk r⊆U) (hDW : nativeHoferRoundClosedDisk s⊆W)
    (a b : P→ℝ) (u v : P→M) (height : ℝ)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b W)
    (hu : ContMDiffOn IP IE ∞ u U) (hv : ContMDiffOn IP IE ∞ v W)
    (hCRu : ∀ z∈nativeHoferRoundDisk r,CylindricalCRAt α R (J (u z)) u a z)
    (hCRv : ∀ z∈nativeHoferRoundDisk s,CylindricalCRAt α R (J (v z)) v b z)
    (hBa : ∀ z∈nativeRoundBoundary r,a z=height)
    (hBb : ∀ z∈nativeRoundBoundary s,b z=height)
    (hSep : Disjoint (u '' nativeRoundBoundary r) (v '' nativeRoundBoundary s))
    (hIu : ∀ p∈nativeHoferRoundClosedDisk r,Injective (mfderiv IP IV (fun z=>(a z,u z)) p))
    (hIv : ∀ q∈nativeHoferRoundClosedDisk s,Injective (mfderiv IP IV (fun z=>(b z,v z)) q))
    (hTrans : ∀ p∈nativeHoferRoundDisk r,∀ q∈nativeHoferRoundDisk s,
      (a p,u p)=(b q,v q)→ Disjoint (mfderiv IP IV (fun z=>(a z,u z)) p).toLinearMap.range
        (mfderiv IP IV (fun z=>(b z,v z)) q).toLinearMap.range) :
    let f : P→ℝ×M := fun z=>(a z,u z)
    let g : P→ℝ×M := fun z=>(b z,v z)
    let K := nativeHoferRoundClosedDisk r
    let L := nativeHoferRoundClosedDisk s
    let S := nativeHoferActualMixedCoincidence K L f g
    let T := f '' K∩g '' L
    IsCompact S ∧ IsClosed S ∧ S.Finite ∧ S⊆nativeHoferRoundDisk r×ˢnativeHoferRoundDisk s ∧
      (∃ δ>0,∀ p∈S,nativeHoferRadiusSq p.1+δ≤r^2 ∧ nativeHoferRadiusSq p.2+δ≤s^2) ∧
      (fun p : P×P=>f p.1) '' S=T ∧ IsCompact T ∧ IsClosed T ∧ T.Finite ∧
      ∀ p∈S,
        let D := nativeHoferActualTwoLiftedDiskTangentFrame (E:=E) a u p.1 b v p.2
        let B := nativeHoferActualSymplectizationTangentPairing α (a p.1) (u p.1)
        0<actualNormalizedPairedTopWedge B D ∧
          nativeHoferRealOrientationSign (actualNormalizedPairedTopWedge B D)=1 := by
  let f : P→ℝ×M := fun z=>(a z,u z)
  let g : P→ℝ×M := fun z=>(b z,v z)
  let K := nativeHoferRoundClosedDisk r
  let L := nativeHoferRoundClosedDisk s
  let S := nativeHoferActualMixedCoincidence K L f g
  let T := f '' K∩g '' L
  have h0r : (0:P)∈K := by
    change nativeHoferRadiusSq (0:P)≤r^2
    simp [nativeHoferRadiusSq]
    exact sq_nonneg r
  have h0s : (0:P)∈L := by
    change nativeHoferRadiusSq (0:P)≤s^2
    simp [nativeHoferRadiusSq]
    exact sq_nonneg s
  have hai := (actual_native_hofer_lemma19_single_round_disk_signed_contact_and_immersion hr hα hR hPos
    u a height hU hDU hu ha hCRu hBa
    (native_hofer_actual_closed_disk_lift_immersed_at_origin_is_nonconstant hr a u (hIu 0 h0r))).2.1
  have hbi := (actual_native_hofer_lemma19_single_round_disk_signed_contact_and_immersion hs hα hR hPos
    v b height hW hDW hv hb hCRv hBb
    (native_hofer_actual_closed_disk_lift_immersed_at_origin_is_nonconstant hs b v (hIv 0 h0s))).2.1
  have hInside : S⊆nativeHoferRoundDisk r×ˢnativeHoferRoundDisk s :=
    native_hofer_actual_mixed_round_collision_common_height_excludes_boundary hBa hBb hai hbi hSep
  have hf : ContinuousOn f K := (ha.continuousOn.mono hDU).prodMk (hu.continuousOn.mono hDU)
  have hg : ContinuousOn g L := (hb.continuousOn.mono hDW).prodMk (hv.continuousOn.mono hDW)
  obtain ⟨hS,hT⟩ := native_hofer_actual_mixed_coincidence_and_common_values_compact
    (native_hofer_round_closed_disk_isCompact hr.le) (native_hofer_round_closed_disk_isCompact hs.le) hf hg
  have hUr := (native_hofer_round_disk_subset_closed r).trans hDU
  have hWs := (native_hofer_round_disk_subset_closed s).trans hDW
  have hIso (p : P×P) (hp : p∈S) : ∃ V : Set (P×P),IsOpen V ∧ p∈V ∧
      ∀ q∈V,q∈S→q=p := by
    obtain ⟨hp₁,hp₂⟩ := hInside hp
    obtain ⟨e,heP,_,_,_,_,heq⟩ :=
      actual_native_hofer_two_transverse_lifted_disks_unique_real_local_intersection hDim
        (native_hofer_round_disk_isOpen r) (native_hofer_round_disk_isOpen s)
        a b u v p.1 p.2 hp₁ hp₂ (ha.mono hUr) (hb.mono hWs) (hu.mono hUr) (hv.mono hWs) hp.2.2
        (hIu p.1 hp.1) (hIv p.2 hp.2.1) (hTrans p.1 hp₁ p.2 hp₂ hp.2.2)
    exact ⟨e.source,e.open_source,heP,fun q hqV hqS=>((heq q hqV).2).mp hqS.2.2⟩
  have hSF : S.Finite := native_hofer_actual_mixed_coincidence_finite_of_local_isolation hS hIso
  have hET : (fun p : P×P=>f p.1) '' S=T := native_hofer_mixed_coincidence_exact_common_image K L f g
  have hTF : T.Finite := by
    rw [← hET]
    exact hSF.image (fun p=>f p.1)
  refine ⟨hS,hS.isClosed,hSF,hInside,
    native_hofer_actual_strict_interior_compact_pairs_have_joint_radius_square_clearance hS hInside,
    hET,hT,hT.isClosed,hTF,?_⟩
  intro p hp
  obtain ⟨hp₁,hp₂⟩ := hInside hp
  have hNU := hU.mem_nhds (hDU hp.1)
  have hNW := hW.mem_nhds (hDW hp.2.1)
  have hOri := actual_native_hofer_transverse_two_lifted_CR_disks_have_positive_orientation hDim α R J
    hR hJ hJ₂ hSym hPos a b u v p.1 p.2
    ((ha.contDiffAt hNU).differentiableAt (by simp)) ((hb.contDiffAt hNW).differentiableAt (by simp))
    ((hu.contMDiffAt hNU).mdifferentiableAt (by simp)) ((hv.contMDiffAt hNW).mdifferentiableAt (by simp))
    (hCRu p.1 hp₁) (hCRv p.2 hp₂) hp.2.2
    (hIu p.1 hp.1) (hIv p.2 hp.2.1) (hTrans p.1 hp₁ p.2 hp₂ hp.2.2)
  exact ⟨hOri.1,hOri.2.2.2⟩

#print axioms native_hofer_actual_strict_interior_compact_pairs_have_joint_radius_square_clearance
#print axioms native_hofer_actual_closed_disk_lift_immersed_at_origin_is_nonconstant
#print axioms actual_native_hofer_two_closed_signed_CR_disks_compact_finite_transverse_coincidences
end CannasHarness.Smooth.Ch11HoferNativeIntersection
