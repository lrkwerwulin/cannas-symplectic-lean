import CannasHarness.Chapter11HoferNativeActualMixedCompactDeformationTube
import CannasHarness.Chapter11HoferNativeActualMixedDeformationLocalBranch
import CannasHarness.Chapter11HoferNativeActualTwoClosedDisksTransverseCoincidence

/-! Local stability of the actual mixed coincidence parameter
set under a genuine smooth real family of two fixed closed disks.
This does not define a deformation-invariant intersection index. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferNativeBoundary
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ITP" => 𝓘(ℝ,ℝ×P)
local notation "IV" => ModelWithCorners.prod IR IE

def nativeHoferActualTimeLiftMixedPairs (r s : ℝ)
    (a b : ℝ×P→ℝ) (u v : ℝ×P→M) (t : ℝ) : Set (P×P) :=
  nativeHoferMixedTimeCoincidence (nativeHoferRoundClosedDisk r×ˢnativeHoferRoundClosedDisk s)
    (fun p=>(a (p.1,p.2.1),u (p.1,p.2.1))) (fun p=>(b (p.1,p.2.2),v (p.1,p.2.2))) t

theorem native_hofer_actual_round_boundary_isCompact {r : ℝ} (hr : 0≤r) :
    IsCompact (nativeRoundBoundary r) :=
  (native_hofer_round_closed_disk_isCompact hr).of_isClosed_subset
    (isClosed_eq native_hofer_radius_sq_continuous continuous_const)
    (fun z h=>le_of_eq (show nativeHoferRadiusSq z=r^2 from h))

theorem actual_native_hofer_two_moving_closed_disks_transverse_coincidences_locally_stable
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
        ∃ e : S t₀ ≃ S t,(∀ p,(e p).val=γ p t) ∧ (S t).Finite ∧ Nat.card (S t)=Nat.card (S t₀) := by
  let K := nativeHoferRoundClosedDisk r×ˢnativeHoferRoundClosedDisk s
  let S := nativeHoferActualTimeLiftMixedPairs r s a b u v
  let f : ℝ×(P×P)→ℝ×M := fun p=>(a (p.1,p.2.1),u (p.1,p.2.1))
  let g : ℝ×(P×P)→ℝ×M := fun p=>(b (p.1,p.2.2),v (p.1,p.2.2))
  let Q := nativeHoferRoundDisk r×ˢnativeHoferRoundDisk s
  obtain ⟨ha₀,hu₀⟩ := native_hofer_actual_fixed_time_smooth_lift_slices ht₀ a u ha hu
  obtain ⟨hb₀,hv₀⟩ := native_hofer_actual_fixed_time_smooth_lift_slices ht₀ b v hb hv
  have hBase := actual_native_hofer_two_closed_signed_CR_disks_compact_finite_transverse_coincidences hDim α R J
    hα hR hJ hJ₂ hSym hPos hr hs hA hB hKA hLB (fun z=>a (t₀,z)) (fun z=>b (t₀,z))
    (fun z=>u (t₀,z)) (fun z=>v (t₀,z)) (height t₀) ha₀ hb₀ hu₀ hv₀ hCRu hCRv
    (hBa t₀ ht₀) (hBb t₀ ht₀) hSep hU hV hT
  have hEq : S t₀=nativeHoferActualMixedCoincidence
      (nativeHoferRoundClosedDisk r) (nativeHoferRoundClosedDisk s)
      (fun z=>(a (t₀,z),u (t₀,z))) (fun z=>(b (t₀,z),v (t₀,z))) := by
    ext p
    constructor
    · intro h
      exact ⟨h.1.1,h.1.2,h.2⟩
    · intro h
      exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  have hFin : (S t₀).Finite := by rw [hEq]; exact hBase.2.2.1
  have hIn : S t₀⊆Q := by rw [hEq]; exact hBase.2.2.2.1
  have hK : IsCompact K := (native_hofer_round_closed_disk_isCompact hr.le).prod
    (native_hofer_round_closed_disk_isCompact hs.le)
  let π₁ : ℝ×(P×P)→ℝ×P := fun p=>(p.1,p.2.1)
  let π₂ : ℝ×(P×P)→ℝ×P := fun p=>(p.1,p.2.2)
  have hπ₁ : Continuous π₁ := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hπ₂ : Continuous π₂ := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hf : ContinuousOn f (I×ˢK) := (ha.continuousOn.prodMk hu.continuousOn).comp hπ₁.continuousOn
    (fun _ h=>⟨h.1,hKA h.2.1⟩)
  have hg : ContinuousOn g (I×ˢK) := (hb.continuousOn.prodMk hv.continuousOn).comp hπ₂.continuousOn
    (fun _ h=>⟨h.1,hLB h.2.2⟩)
  have hQr := (native_hofer_round_disk_subset_closed r).trans hKA
  have hQs := (native_hofer_round_disk_subset_closed s).trans hLB
  have hOr := native_hofer_round_disk_isOpen r
  have hOs := native_hofer_round_disk_isOpen s
  have hLocal (p : S t₀) :
      ∃ (V : Set ℝ) (W : Set (P×P)) (γ : ℝ→P×P),IsOpen V ∧ t₀∈V ∧ IsOpen W ∧ p.val∈W ∧
        ContinuousOn γ V ∧ γ t₀=p.val ∧
        ∀ t∈V,γ t∈W ∧ ∀ q∈W,(q∈S t↔q=γ t) := by
    have hp := p.prop
    obtain ⟨hp₁,hp₂⟩ := hIn hp
    have hmA : I×ˢnativeHoferRoundDisk r⊆I×ˢA := fun _ h=>⟨h.1,hQr h.2⟩
    have hmB : I×ˢnativeHoferRoundDisk s⊆I×ˢB := fun _ h=>⟨h.1,hQs h.2⟩
    obtain ⟨V,W,γ,hVo,hV₀,hWo,hW₀,_,hWQ,hγ,hγ₀,hBr⟩ :=
      actual_native_hofer_two_moving_lifts_transverse_pair_unique_smooth_continuation hDim
        hI hOr hOs ht₀ a b u v p.val.1 p.val.2 hp₁ hp₂ (ha.mono hmA) (hb.mono hmB)
        (hu.mono hmA) (hv.mono hmB) hp.2 (hU p.val.1 hp.1.1) (hV p.val.2 hp.1.2)
        (hT p.val.1 hp₁ p.val.2 hp₂ hp.2)
    refine ⟨V,W,γ,hVo,hV₀,hWo,hW₀,hγ.continuousOn,hγ₀,?_⟩
    intro t ht
    refine ⟨(hBr t ht).1,?_⟩
    intro q hq
    have hq₁ := native_hofer_round_disk_subset_closed r (hWQ hq).1
    have hq₂ := native_hofer_round_disk_subset_closed s (hWQ hq).2
    exact ⟨fun he=>((hBr t ht).2 q hq).mp he.2,
      fun he=>⟨⟨hq₁,hq₂⟩,((hBr t ht).2 q hq).mpr he⟩⟩
  obtain ⟨N,γ,hNo,hN₀,hNI,hγ,hStable⟩ := native_hofer_actual_finite_local_branches_glue_without_new_mixed_pairs
    hI ht₀ hK hf hg hFin hLocal
  obtain ⟨C,hCo,hC₀,_,hCInside⟩ := native_hofer_actual_no_new_mixed_pairs_outside_original_open_windows
    hI ht₀ hK (hOr.prod hOs) hf hg hIn
  have hKr : nativeRoundBoundary r⊆nativeHoferRoundClosedDisk r :=
    fun z h=>le_of_eq (show nativeHoferRadiusSq z=r^2 from h)
  have hKs : nativeRoundBoundary s⊆nativeHoferRoundClosedDisk s :=
    fun z h=>le_of_eq (show nativeHoferRadiusSq z=s^2 from h)
  let Kb := nativeRoundBoundary r×ˢnativeRoundBoundary s
  have hKb : IsCompact Kb := (native_hofer_actual_round_boundary_isCompact hr.le).prod
    (native_hofer_actual_round_boundary_isCompact hs.le)
  have hfu : ContinuousOn (u∘π₁) (I×ˢKb) := hu.continuousOn.comp hπ₁.continuousOn
    (fun _ h=>⟨h.1,hKA (hKr h.2.1)⟩)
  have hgv : ContinuousOn (v∘π₂) (I×ˢKb) := hv.continuousOn.comp hπ₂.continuousOn
    (fun _ h=>⟨h.1,hLB (hKs h.2.2)⟩)
  have hSb (q : P×P) (hq : q∈Kb) : (u∘π₁) (t₀,q)≠(v∘π₂) (t₀,q) := by
    intro he
    exact Set.disjoint_left.mp hSep ⟨q.1,hq.1,rfl⟩ ⟨q.2,hq.2,he.symm⟩
  obtain ⟨D,hDo,hD₀,_,hDSep⟩ := native_hofer_actual_uniform_nearby_time_separation_of_compact_source
    hI ht₀ hKb hfu hgv hSb
  refine ⟨N∩(C∩D),γ,hNo.inter (hCo.inter hDo),⟨hN₀,hC₀,hD₀⟩,inter_subset_left.trans hNI,
    (fun p=>⟨(hγ p).1.mono inter_subset_left,(hγ p).2⟩),?_⟩
  intro t ht
  refine ⟨Set.disjoint_left.mpr ?_,hCInside t ht.2.1,hStable t ht.1⟩
  rintro w ⟨x,hx,hxw⟩ ⟨y,hy,hyw⟩
  exact hDSep t ht.2.2 (x,y) ⟨hx,hy⟩ (hxw.trans hyw.symm)

#print axioms native_hofer_actual_round_boundary_isCompact
#print axioms actual_native_hofer_two_moving_closed_disks_transverse_coincidences_locally_stable
end CannasHarness.Smooth.Ch11HoferNativeIntersection
