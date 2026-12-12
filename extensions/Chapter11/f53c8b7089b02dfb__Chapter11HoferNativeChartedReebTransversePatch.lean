import CannasHarness.Chapter11HoferNativeBishopSameCayleySeamFillingHorizontal

/-! Complete the two true charted disk columns by the charted Reeb
vector. The old compact-unit coercivity applied at one point and
continuity give an actual uniform lower bound on a source ball.
The separation is measured in this same one target chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter Function Metric Manifold
open scoped ContDiff Topology Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "Z" => ℝ×P
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def nativeHoferChartedReebDiskAugment (D : P→L[ℝ]E) (R : E) : Z→L[ℝ]E :=
  (ContinuousLinearMap.fst ℝ ℝ P).smulRight R+D.comp (ContinuousLinearMap.snd ℝ ℝ P)

theorem native_hofer_charted_reeb_disk_augment_apply (D : P→L[ℝ]E) (R : E) (v : Z) :
    nativeHoferChartedReebDiskAugment D R v=v.1 • R+D v.2 := rfl

private theorem native_hofer_charted_reeb_transverse_augment_injective (D : P→L[ℝ]E) (R : E)
    (hD : Injective D) (hR : R∉D.toLinearMap.range) :
    Injective (nativeHoferChartedReebDiskAugment D R) := by
  let A := nativeHoferChartedReebDiskAugment D R
  have hZero (v : Z) (hv : A v=0) : v=0 := by
    change v.1 • R+D v.2=0 at hv
    have ht : v.1=0 := by
      by_contra ht'
      have he : v.1 • R= -D v.2 := eq_neg_iff_add_eq_zero.mpr hv
      have hL : v.1 • R∈D.toLinearMap.range := by
        exact ⟨-v.2,(D.map_neg v.2).trans he.symm⟩
      have h := D.toLinearMap.range.smul_mem v.1⁻¹ hL
      exact hR (by simpa only [smul_smul,inv_mul_cancel₀ ht',one_smul] using h)
    have hw : D v.2=0 := by simpa only [ht,zero_smul,zero_add] using hv
    exact Prod.ext ht (hD (hw.trans D.map_zero.symm))
  intro v w he
  have h : A (v-w)=0 := by rw [map_sub,he,sub_self]
  exact sub_eq_zero.mp (hZero (v-w) h)

theorem native_hofer_charted_reeb_disk_uniform_separation_near_transverse_center
    (D : P→P→L[ℝ]E) (R : P→E) {U : Set P} (hU : IsOpen U)
    (hD : ContinuousOn D U) (hR : ContinuousOn R U)
    (p : P) (hp : p∈U) (hInj : Injective (D p)) (hTrans : R p∉(D p).toLinearMap.range) :
    ∃ ε c : ℝ,0<ε ∧ 0<c ∧ ball p ε⊆U ∧
      ∀ x∈ball p ε,
        (∀ v : Z,c*‖v‖≤‖nativeHoferChartedReebDiskAugment (D x) (R x) v‖) ∧
        (∀ w : P,c≤‖R x-D x w‖) := by
  let A := fun x=>nativeHoferChartedReebDiskAugment (D x) (R x)
  let L := ContinuousLinearMap.smulRightL ℝ Z E (ContinuousLinearMap.fst ℝ ℝ P)
  have hAc : ContinuousOn A U := (L.continuous.comp_continuousOn hR).add (hD.clm_comp continuousOn_const)
  have hSub : ({p}:Set P)⊆U := singleton_subset_iff.mpr hp
  obtain ⟨b,hb,hLower⟩ := native_compact_continuous_injective_family_coercive isCompact_singleton
    A (hAc.mono hSub) (fun x hx=>by
      have he : x=p := mem_singleton_iff.mp hx
      rw [he]
      exact native_hofer_charted_reeb_transverse_augment_injective (D p) (R p) hInj hTrans)
  have hc : ContinuousAt A p := (hAc p hp).continuousAt (hU.mem_nhds hp)
  have hNear : A⁻¹' ball (A p) (b/2)∈𝓝 p :=
    hc.preimage_mem_nhds (ball_mem_nhds _ (half_pos hb))
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hp) hNear)
  refine ⟨ε,b/2,hε,half_pos hb,fun _ hx=>(hεU hx).1,?_⟩
  intro x hx
  have hOp : ‖A x-A p‖≤b/2 := (mem_ball_iff_norm.mp (hεU hx).2).le
  have hLo (v : Z) : (b/2)*‖v‖≤‖A x v‖ := by
    have hSub' := ((A x-A p).le_opNorm v).trans (mul_le_mul_of_nonneg_right hOp (norm_nonneg v))
    have hTri := norm_sub_le (A x v) ((A x-A p) v)
    change ‖A x v-A p v‖≤b/2*‖v‖ at hSub'
    change ‖A x v-(A x v-A p v)‖≤‖A x v‖+‖A x v-A p v‖ at hTri
    rw [sub_sub_cancel] at hTri
    linarith [hLower p (mem_singleton p) v,hSub',hTri]
  refine ⟨hLo,?_⟩
  intro w
  have hNorm : (1:ℝ)≤‖((1:ℝ),-w)‖ := by rw [Prod.norm_mk,norm_one]; exact le_max_left _ _
  have h := (mul_le_mul_of_nonneg_left hNorm (half_pos hb).le).trans (hLo (1,-w))
  simpa only [mul_one,A,native_hofer_charted_reeb_disk_augment_apply,one_smul,map_neg,sub_eq_add_neg] using h

#print axioms native_hofer_charted_reeb_disk_augment_apply
#print axioms native_hofer_charted_reeb_disk_uniform_separation_near_transverse_center
end CannasHarness.Smooth.Ch11HoferNativeBoundary
