import CannasHarness.Chapter30ActualIsotropyChartEquivariantHomeomorph
import CannasHarness.Chapter30ActualIsotropyOpenOrbitPatch

/-! True open portion of the original quotient obtained from THIS
separated chart, and a homeomorphism to the quotient of its actual
open linear target by the identical point stabilizer. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualOneLinearOrbitChart
open Ch30ActualLiteralSliceIsotropy Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualLevelIsotropyLinearization

variable {H E L : Type*} [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
local notation "IE" => 𝓘(ℝ,E)
variable {x : L} (C : ActualSeparatedIsotropyLinearization H E x)

theorem actual_isotropy_source_target_orbit_homeomorph
    (hs : ∀ a : MulAction.stabilizer H x,ContMDiff IE IE ∞ (fun u : L=>a.val•u)) :
    let K := MulAction.stabilizer H x
    letI := actualIsotropyNeighborhoodAction C.neighborhood
    letI := actualIsotropyLinearTargetAction C hs
    ∃ e : ActualNativeOrbitQuotient K C.neighborhood.carrier ≃ₜ
        ActualNativeOrbitQuotient K (actualIsotropyLinearTarget C),
      (∀ u : C.neighborhood.carrier,e (actualNativeOrbitClass (G:=K) u)=
        actualNativeOrbitClass (G:=K) (actualIsotropyChartHomeomorph C u)) ∧
      ∀ v : actualIsotropyLinearTarget C,e.symm (actualNativeOrbitClass (G:=K) v)=
        actualNativeOrbitClass (G:=K) ((actualIsotropyChartHomeomorph C).symm v) := by
  let K := MulAction.stabilizer H x
  let U := C.neighborhood.carrier
  let V := actualIsotropyLinearTarget C
  letI := actualIsotropyNeighborhoodAction C.neighborhood
  letI := actualIsotropyLinearTargetAction C hs
  let A : U≃ₜV := actualIsotropyChartHomeomorph C
  let qU : U→ActualNativeOrbitQuotient K U := actualNativeOrbitClass (G:=K)
  let qV : V→ActualNativeOrbitQuotient K V := actualNativeOrbitClass (G:=K)
  have hU : IsQuotientMap qU := isQuotientMap_quotient_mk'
  have hV : IsQuotientMap qV := isQuotientMap_quotient_mk'
  have hF (u v : U) : qU u=qU v ↔ qV (A u)=qV (A v) := by
    refine (actual_native_orbit_class_eq_iff (G:=K) u v).trans ?_
    refine Iff.trans ?_ (actual_native_orbit_class_eq_iff (G:=K) (A u) (A v)).symm
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,(actual_isotropy_chart_homeomorph_equivariant C hs a v).symm.trans (congrArg A ha)⟩
    · rintro ⟨a,ha⟩
      refine ⟨a,A.injective ?_⟩
      exact (actual_isotropy_chart_homeomorph_equivariant C hs a v).trans ha
  obtain ⟨e,he,he'⟩ := actual_same_fiber_quotient_homeomorph qU (qV∘A) hU
    (hV.comp A.isQuotientMap) hF
  refine ⟨e,he,fun v=>?_⟩
  have h := he' (A.symm v)
  change e.symm (qV (A (A.symm v)))=qU (A.symm v) at h
  simpa only [A.apply_symm_apply] using h

variable {Y : Type*} [TopologicalSpace Y]

def ActualIsotropyChartOriginalQuotientModel
    (hs : ∀ a : MulAction.stabilizer H x,ContMDiff IE IE ∞ (fun u : L=>a.val•u)) (anchor : L→Y) : Prop :=
  let K := MulAction.stabilizer H x
  letI := actualIsotropyLinearTargetAction C hs
  ∃ O : Opens Y,
    (O:Set Y)=Set.range (fun u : C.neighborhood.carrier=>anchor u.val) ∧ anchor x∈O ∧
    ∃ e : O ≃ₜ ActualNativeOrbitQuotient K (actualIsotropyLinearTarget C),
      (∀ (u : C.neighborhood.carrier) (z : O),z.val=anchor u.val →
        e z=actualNativeOrbitClass (G:=K) (actualIsotropyChartHomeomorph C u)) ∧
      ∀ v : actualIsotropyLinearTarget C,
        (e.symm (actualNativeOrbitClass (G:=K) v)).val=anchor ((actualIsotropyChartHomeomorph C).symm v).val

theorem actual_isotropy_chart_model_to_original_patch [ContinuousConstSMul H L]
    (hs : ∀ a : MulAction.stabilizer H x,ContMDiff IE IE ∞ (fun u : L=>a.val•u))
    (χ : Y≃ₜActualNativeOrbitQuotient H L) :
    ActualIsotropyChartOriginalQuotientModel C hs (fun u : L=>χ.symm (actualNativeOrbitClass (G:=H) u)) := by
  let K := MulAction.stabilizer H x
  let U := C.neighborhood.carrier
  let V := actualIsotropyLinearTarget C
  letI := actualIsotropyNeighborhoodAction C.neighborhood
  letI := actualIsotropyLinearTargetAction C hs
  let A : U≃ₜV := actualIsotropyChartHomeomorph C
  let a : L→Y := fun u=>χ.symm (actualNativeOrbitClass (G:=H) u)
  let f : U→Y := a∘Subtype.val
  have hR : IsOpenQuotientMap (actualNativeOrbitClass (G:=H) : L→ActualNativeOrbitQuotient H L) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hf : IsOpenMap f := χ.symm.isOpenMap.comp (hR.isOpenMap.comp U.isOpen.isOpenMap_subtype_val)
  have hf' : Continuous f := χ.symm.continuous.comp (hR.continuous.comp continuous_subtype_val)
  let O : Opens Y := ⟨range f,hf.isOpen_range⟩
  have hMem (u : U) : f u∈O := mem_range_self u
  let b : U→O := fun u=>⟨f u,hMem u⟩
  let q : U→ActualNativeOrbitQuotient K U := actualNativeOrbitClass (G:=K)
  have hb : IsOpenQuotientMap b := by
    refine ⟨?_,hf'.subtype_mk hMem,hf.subtype_mk hMem⟩
    rintro ⟨y,hy⟩
    obtain ⟨u,hu⟩ := hy
    exact ⟨u,Subtype.ext hu⟩
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hF (u v : U) : q u=q v ↔ b u=b v := by
    refine (actual_native_orbit_class_eq_iff (G:=K) u v).trans ?_
    refine (actual_isotropy_neighborhood_orbits_iff C.neighborhood u v).symm.trans ?_
    refine (actual_native_orbit_class_eq_iff (G:=H) u.val v.val).symm.trans ?_
    exact ⟨fun h=>Subtype.ext (congrArg χ.symm h),
      fun h=>χ.symm.injective (congrArg (fun y : O=>y.val) h)⟩
  obtain ⟨B,hB,hB'⟩ := actual_same_fiber_quotient_homeomorph q b hq hb.isQuotientMap hF
  obtain ⟨D,hD,hD'⟩ := actual_isotropy_source_target_orbit_homeomorph C hs
  let e := B.symm.trans D
  refine ⟨O,rfl,hMem ⟨x,C.neighborhood.center_mem⟩,e,?_,?_⟩
  · intro u z hz
    have hzb : z=b u := Subtype.ext hz
    change D (B.symm z)=_
    exact (congrArg (D∘B.symm) hzb).trans ((congrArg D (hB' u)).trans (hD u))
  · intro v
    change (B (D.symm (actualNativeOrbitClass (G:=K) v))).val=a (A.symm v).val
    exact congrArg (fun y : O=>y.val) ((congrArg B (hD' v)).trans (hB (A.symm v)))

#print axioms actual_isotropy_source_target_orbit_homeomorph
#print axioms actual_isotropy_chart_model_to_original_patch
end CannasHarness.Smooth.Ch30ActualOneLinearOrbitChart
