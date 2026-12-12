import CannasHarness.Chapter11HoferNativeRoundDiskGeometry

/-! The geometric circle is the actual frontier. Its distance inside
the round disk equals distance to its complement even though the
stock Cartesian product norm is not the Euclidean norm. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
noncomputable section
open Set Metric
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel

def nativeRoundBoundary (r : ℝ) : Set P := {z | nativeHoferRadiusSq z=r^2}

def nativeRoundBoundaryDist (r : ℝ) (z : P) : ℝ :=
  infDist z (nativeRoundBoundary r)

theorem native_round_boundary_nonempty (r : ℝ) : (nativeRoundBoundary r).Nonempty :=
  ⟨(r,0),by simp [nativeRoundBoundary,nativeHoferRadiusSq]⟩

theorem native_round_boundary_subset_compl (r : ℝ) :
    nativeRoundBoundary r⊆(nativeHoferRoundDisk r)ᶜ := by
  intro z hz
  change nativeHoferRadiusSq z=r^2 at hz
  change ¬nativeHoferRadiusSq z<r^2
  rw [hz]
  exact lt_irrefl _

theorem native_round_disk_closure {r : ℝ} (hr : 0<r) :
    closure (nativeHoferRoundDisk r)=nativeHoferRoundClosedDisk r := by
  apply (closure_minimal (native_hofer_round_disk_subset_closed r)
    (native_hofer_round_closed_disk_isClosed r)).antisymm
  intro z hz
  by_cases hI : z∈nativeHoferRoundDisk r
  · exact subset_closure hI
  have hle : nativeHoferRadiusSq z≤r^2 := hz
  have heq : nativeHoferRadiusSq z=r^2 :=
    hle.antisymm (le_of_not_gt hI)
  let f : ℝ→P := fun t=>t • z
  have hf : Continuous f := continuous_id.smul continuous_const
  have hIm : f '' Ioo (0:ℝ) 1⊆nativeHoferRoundDisk r := by
    rintro _ ⟨t,ht,rfl⟩
    change nativeHoferRadiusSq (t • z)<r^2
    have hQ : nativeHoferRadiusSq (t • z)=t^2*nativeHoferRadiusSq z := by
      change (t*z.1)^2+(t*z.2)^2=t^2*(z.1^2+z.2^2)
      ring
    rw [hQ,heq]
    have ht2 : t^2<1 := by nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
    have hr2 : 0<r^2 := pow_pos hr _
    simpa only [one_mul] using mul_lt_mul_of_pos_right ht2 hr2
  have hOne : (1:ℝ)∈closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  have h1 : z∈f '' closure (Ioo (0:ℝ) 1) :=
    ⟨1,hOne,one_smul ℝ z⟩
  exact closure_mono hIm (image_closure_subset_closure_image hf h1)

theorem native_round_disk_frontier {r : ℝ} (hr : 0<r) :
    frontier (nativeHoferRoundDisk r)=nativeRoundBoundary r := by
  rw [frontier,(native_hofer_round_disk_isOpen r).interior_eq,native_round_disk_closure hr]
  ext z
  change (nativeHoferRadiusSq z≤r^2 ∧ ¬nativeHoferRadiusSq z<r^2) ↔ nativeHoferRadiusSq z=r^2
  exact ⟨fun h=>h.1.antisymm (le_of_not_gt h.2),fun h=>⟨h.le,not_lt_of_ge h.ge⟩⟩

theorem native_round_boundary_dist_eq_compl {r : ℝ} {p : P}
    (hp : p∈nativeHoferRoundClosedDisk r) :
    nativeRoundBoundaryDist r p=infDist p (nativeHoferRoundDisk r)ᶜ := by
  let C := nativeRoundBoundary r
  let V := (nativeHoferRoundDisk r)ᶜ
  have hCV : C⊆V := native_round_boundary_subset_compl r
  have hCn : C.Nonempty := native_round_boundary_nonempty r
  change infDist p C=infDist p V
  refine le_antisymm ((le_infDist (hCn.mono hCV)).mpr ?_) (infDist_le_infDist_of_subset hCV hCn)
  intro q hq
  let f : ℝ→P := fun t=>p+t • (q-p)
  have h0 : f 0=p := by simp [f]
  have h1 : f 1=q := by simp [f,add_sub_cancel]
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hR : r^2∈Icc (nativeHoferRadiusSq (f 0)) (nativeHoferRadiusSq (f 1)) := by
    rw [h0,h1]
    exact ⟨hp,le_of_not_gt hq⟩
  obtain ⟨t,ht,hF⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    (native_hofer_radius_sq_continuous.comp hf).continuousOn hR
  have hD : dist p (f t)≤dist p q := by
    rw [dist_comm p (f t),dist_eq_norm,dist_comm p q,dist_eq_norm]
    change ‖p+t • (q-p)-p‖≤‖q-p‖
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact (infDist_le_dist_of_mem (show f t∈C from hF)).trans hD

theorem native_round_boundary_dist_continuous (r : ℝ) :
    Continuous (nativeRoundBoundaryDist r) :=
  continuous_infDist_pt (nativeRoundBoundary r)

theorem native_round_boundary_dist_pos {r : ℝ} {p : P}
    (hp : p∈nativeHoferRoundDisk r) : 0<nativeRoundBoundaryDist r p := by
  rw [native_round_boundary_dist_eq_compl (native_hofer_round_disk_subset_closed r hp)]
  have hC : (nativeHoferRoundDisk r)ᶜ.Nonempty :=
    (native_round_boundary_nonempty r).mono (native_round_boundary_subset_compl r)
  exact ((native_hofer_round_disk_isOpen r).isClosed_compl.notMem_iff_infDist_pos hC).mp
    (not_not_intro hp)

#print axioms native_round_disk_frontier
#print axioms native_round_boundary_dist_eq_compl
#print axioms native_round_boundary_dist_pos
end CannasHarness.Smooth.Ch11HoferNativeBubble
