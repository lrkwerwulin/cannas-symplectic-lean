import CannasHarness.Chapter11HoferNativeBishopS3ActualMobiusFamily

/-! Height-zero boundary normalization has an actual geometric
effect: the lifted images lie in distinct affine complex slices
when their genuinely chosen positive radii differ. The circle
traces are disjoint too; no source normalization is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Function Metric Topology Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "S" => NativeWeinsteinS3
local notation "iota" => nativeHoferS3PlaneProjection
local notation "B" => nativeHoferS3PlaneB

def nativeBishopS3CylinderAmbient (x : ℝ×S) : E₄ :=
  Real.exp (2*x.1) • x.2.val

theorem native_bishop_S3_mobius_actual_lift_second_real_coordinate
    (p a : ℝ) (z : P) :
    nativeBishopS3CylinderAmbient (nativeBishopS3MobiusHeight p a z,iota (nativeBishopScaledDiskMobius p a z)) 2
      =(Real.sqrt (1+a^2))⁻¹ := by
  let w := nativeBishopScaledDiskMobius p a z
  have hB : 0<B w := native_hofer_S3_plane_B_pos w
  have ha : 0<1+a^2 := by positivity
  have hE (b : ℝ) (hb : 0<b) : Real.exp ((1/2:ℝ)*Real.log b)=Real.sqrt b := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hb,mul_comm (1/2:ℝ)]
  obtain ⟨_,_,hU,_⟩ := native_hofer_S3_plane_ambient_coordinates w
  change Real.exp (2*(nativeHoferS3PlaneHeight w-nativeBishopS3UnitBoundaryTranslation a)) *
    nativeHoferS3PlaneAmbient w 2=_
  have hLog :
      2*(nativeHoferS3PlaneHeight w-nativeBishopS3UnitBoundaryTranslation a)=
        (1/2:ℝ)*Real.log (B w)-(1/2:ℝ)*Real.log (1+a^2) := by
    unfold nativeHoferS3PlaneHeight nativeBishopS3UnitBoundaryTranslation
    ring
  rw [hLog,Real.exp_sub,hE _ hB,hE _ ha,hU,nativeHoferS3PlaneScale]
  field_simp [(Real.sqrt_pos.mpr hB).ne',(Real.sqrt_pos.mpr ha).ne']

theorem native_bishop_S3_mobius_distinct_actual_lifted_disk_images
    (e p : ℕ→ℝ) (he : ∀ n,0<e n) (hE : ∀ n,e n≤1) (hp : ∀ n,|p n|<1)
    (hDistinct : Injective e) :
    let F := nativeBishopStandardS3MobiusFamily e p he hE hp
    Pairwise fun n m=>Disjoint
      ((fun z=>(F.height n z,F.projection n z)) '' nativeHoferRoundClosedDisk 1)
      ((fun z=>(F.height m z,F.projection m z)) '' nativeHoferRoundClosedDisk 1) := by
  let F := nativeBishopStandardS3MobiusFamily e p he hE hp
  change Pairwise fun n m=>Disjoint
    ((fun z=>(F.height n z,F.projection n z)) '' nativeHoferRoundClosedDisk 1)
    ((fun z=>(F.height m z,F.projection m z)) '' nativeHoferRoundClosedDisk 1)
  intro n m hnm
  apply Set.disjoint_left.mpr
  rintro x ⟨z,_hz,hz'⟩ ⟨w,_hw,hw'⟩
  have hEq : (F.height n z,F.projection n z)=(F.height m w,F.projection m w) := hz'.trans hw'.symm
  have hh := congrArg (fun q : ℝ×S=>nativeBishopS3CylinderAmbient q 2) hEq
  change nativeBishopS3CylinderAmbient
      (nativeBishopS3MobiusHeight (p n) (e n) z,iota (nativeBishopScaledDiskMobius (p n) (e n) z)) 2=
    nativeBishopS3CylinderAmbient
      (nativeBishopS3MobiusHeight (p m) (e m) w,iota (nativeBishopScaledDiskMobius (p m) (e m) w)) 2 at hh
  rw [native_bishop_S3_mobius_actual_lift_second_real_coordinate,
    native_bishop_S3_mobius_actual_lift_second_real_coordinate] at hh
  have hS : Real.sqrt (1+(e n)^2)=Real.sqrt (1+(e m)^2) := inv_injective hh
  have hSq := congrArg (fun x : ℝ=>x^2) hS
  rw [Real.sq_sqrt (by positivity : 0≤1+(e n)^2),Real.sq_sqrt (by positivity : 0≤1+(e m)^2)] at hSq
  have heq : (e n)^2=(e m)^2 := by linarith only [hSq]
  exact hnm (hDistinct ((sq_eq_sq₀ (he n).le (he m).le).mp heq))

theorem native_bishop_S3_mobius_distinct_actual_boundary_traces
    (e p : ℕ→ℝ) (he : ∀ n,0<e n) (hE : ∀ n,e n≤1) (hp : ∀ n,|p n|<1)
    (hDistinct : Injective e) :
    let F := nativeBishopStandardS3MobiusFamily e p he hE hp
    Pairwise fun n m=>Disjoint (F.projection n '' nativeRoundBoundary 1)
      (F.projection m '' nativeRoundBoundary 1) := by
  let F := nativeBishopStandardS3MobiusFamily e p he hE hp
  change Pairwise fun n m=>Disjoint (F.projection n '' nativeRoundBoundary 1)
    (F.projection m '' nativeRoundBoundary 1)
  intro n m hnm
  apply Set.disjoint_left.mpr
  rintro q ⟨z,hz,hz'⟩ ⟨w,hw,hw'⟩
  have heq : iota (F.filling n z)=iota (F.filling m w) := hz'.trans hw'.symm
  have hEq := native_bishop_standard_S3_affine_filling_injective heq
  have hN : nativeHoferRadiusSq (F.filling n z)=(e n)^2 :=
    (native_bishop_scaled_mobius_true_closed_and_circle (hp n) (he n)).2.2.1 hz
  have hM : nativeHoferRadiusSq (F.filling m w)=(e m)^2 :=
    (native_bishop_scaled_mobius_true_closed_and_circle (hp m) (he m)).2.2.1 hw
  rw [hEq,hM] at hN
  exact hnm (hDistinct ((sq_eq_sq₀ (he n).le (he m).le).mp hN.symm))

#print axioms native_bishop_S3_mobius_actual_lift_second_real_coordinate
#print axioms native_bishop_S3_mobius_distinct_actual_lifted_disk_images
#print axioms native_bishop_S3_mobius_distinct_actual_boundary_traces
end CannasHarness.Smooth.Ch11HoferNativeBubble
