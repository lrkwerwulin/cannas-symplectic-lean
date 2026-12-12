import CannasHarness.Chapter11HoferNativeWeightedGradientRescaling

/-! Exact Cartesian defining function of the positive affine
preimage of the real round disk. The offset is bounded using actual
distance to its circle in the ambient product metric. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Metric
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel

def nativeRoundNormalEval (b z : P) : ℝ := b.1*z.1+b.2*z.2

def nativeRoundBoundaryOffset (r ρ : ℝ) (b : P) : ℝ :=
  (r^2-nativeHoferRadiusSq b)/(2*ρ)

def nativeRoundAffineMargin (b : P) (ρ ℓ : ℝ) (z : P) : ℝ :=
  nativeRoundNormalEval b z+(ρ/2)*nativeHoferRadiusSq z-ℓ

theorem native_round_scaled_defining_error {r ρ : ℝ} (hρ : 0<ρ) (b z : P) :
    nativeHoferRadiusSq (nativeBubbleAffine b ρ z)-r^2=
      (2*ρ)*nativeRoundAffineMargin b ρ (nativeRoundBoundaryOffset r ρ b) z := by
  change (b.1+ρ*z.1)^2+(b.2+ρ*z.2)^2-r^2=
    (2*ρ)*(b.1*z.1+b.2*z.2+(ρ/2)*(z.1^2+z.2^2)-(r^2-(b.1^2+b.2^2))/(2*ρ))
  field_simp [hρ.ne']; ring

theorem native_round_rescaled_mem_iff_margin_neg {r ρ : ℝ} (hρ : 0<ρ) (b z : P) :
    z∈nativeBubbleAffine b ρ ⁻¹' nativeHoferRoundDisk r ↔
      nativeRoundAffineMargin b ρ (nativeRoundBoundaryOffset r ρ b) z<0 := by
  change nativeHoferRadiusSq (nativeBubbleAffine b ρ z)<r^2 ↔ _
  rw [← sub_neg, native_round_scaled_defining_error hρ b z]
  have hP : 0<2*ρ := mul_pos (by norm_num) hρ
  exact ⟨fun h=>lt_of_not_ge (fun hn=>h.not_ge (mul_nonneg hP.le hn)),
    mul_neg_of_pos_of_neg hP⟩

theorem native_round_rescaled_frontier_iff_margin_zero {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (b z : P) :
    z∈frontier (nativeBubbleAffine b ρ ⁻¹' nativeHoferRoundDisk r) ↔
      nativeRoundAffineMargin b ρ (nativeRoundBoundaryOffset r ρ b) z=0 := by
  rw [native_bubble_round_rescaled_frontier hr b hρ]
  change nativeHoferRadiusSq (nativeBubbleAffine b ρ z)=r^2 ↔ _
  rw [← sub_eq_zero, native_round_scaled_defining_error hρ b z,
    mul_eq_zero]
  simp [hρ.ne']

private theorem native_round_coord_abs_bounds {r : ℝ} (hr : 0≤r) {z : P}
    (hz : z∈nativeHoferRoundClosedDisk r) : |z.1|≤r ∧ |z.2|≤r := by
  change z.1^2+z.2^2≤r^2 at hz
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs]
    linarith [sq_nonneg z.2]
  · apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs]
    linarith [sq_nonneg z.1]

private theorem native_round_coord_sq_diff {r x y : ℝ} (hx : |x|≤r) (hy : |y|≤r) :
    |x^2-y^2|≤(2*r)*|x-y| := by
  rw [show x^2-y^2=(x+y)*(x-y) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)

theorem native_round_radius_sq_dist_bound {r : ℝ} (hr : 0≤r) {p q : P}
    (hp : p∈nativeHoferRoundClosedDisk r) (hq : q∈nativeHoferRoundClosedDisk r) :
    |nativeHoferRadiusSq p-nativeHoferRadiusSq q|≤(4*r)*dist p q := by
  obtain ⟨hPx,hPy⟩ := native_round_coord_abs_bounds hr hp
  obtain ⟨hQx,hQy⟩ := native_round_coord_abs_bounds hr hq
  have hx : |p.1-q.1|≤dist p q :=
    (le_max_left (dist p.1 q.1) (dist p.2 q.2) : _ ≤ dist p q)
  have hy : |p.2-q.2|≤dist p q :=
    (le_max_right (dist p.1 q.1) (dist p.2 q.2) : _ ≤ dist p q)
  calc
    |nativeHoferRadiusSq p-nativeHoferRadiusSq q|=|(p.1^2-q.1^2)+(p.2^2-q.2^2)| := by
      unfold nativeHoferRadiusSq
      congr 1
      ring
    _≤|p.1^2-q.1^2|+|p.2^2-q.2^2| := abs_add_le _ _
    _≤(2*r)*|p.1-q.1|+(2*r)*|p.2-q.2| :=
      add_le_add (native_round_coord_sq_diff hPx hQx) (native_round_coord_sq_diff hPy hQy)
    _≤(2*r)*dist p q+(2*r)*dist p q := add_le_add
      (mul_le_mul_of_nonneg_left hx (by positivity)) (mul_le_mul_of_nonneg_left hy (by positivity))
    _=_ := by ring

theorem native_round_boundary_offset_bounds {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) {b : P}
    (hb : b∈nativeHoferRoundClosedDisk r) :
    0≤nativeRoundBoundaryOffset r ρ b ∧
      nativeRoundBoundaryOffset r ρ b≤(2*r)*(nativeRoundBoundaryDist r b/ρ) := by
  let C := nativeRoundBoundary r
  have hClose : IsClosed C := isClosed_eq native_hofer_radius_sq_continuous continuous_const
  have hInc : C⊆nativeHoferRoundClosedDisk r := fun z h=>(show nativeHoferRadiusSq z=r^2 from h).le
  have hC : IsCompact C := (native_hofer_round_closed_disk_isCompact hr.le).of_isClosed_subset hClose hInc
  obtain ⟨p,hp,hDist⟩ := hC.exists_infDist_eq_dist (native_round_boundary_nonempty r) b
  have hpR : nativeHoferRadiusSq p=r^2 := hp
  have hN : r^2-nativeHoferRadiusSq b≤(4*r)*nativeRoundBoundaryDist r b := by
    rw [←hpR,show nativeRoundBoundaryDist r b=dist b p from hDist,dist_comm b p]
    exact (le_abs_self _).trans (native_round_radius_sq_dist_bound hr.le (hInc hp) hb)
  have hρ2 : 0<2*ρ := mul_pos (by norm_num) hρ
  refine ⟨div_nonneg (sub_nonneg.mpr hb) hρ2.le,(div_le_iff₀ hρ2).mpr ?_⟩
  exact hN.trans_eq (by field_simp [hρ.ne']; ring)

#print axioms native_round_scaled_defining_error
#print axioms native_round_rescaled_mem_iff_margin_neg
#print axioms native_round_rescaled_frontier_iff_margin_zero
#print axioms native_round_boundary_offset_bounds
end CannasHarness.Smooth.Ch11HoferNativeBubble
