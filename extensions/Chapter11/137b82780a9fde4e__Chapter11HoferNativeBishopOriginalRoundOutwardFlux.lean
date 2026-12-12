import CannasHarness.Chapter11HoferNativeBishopCayleySeamHeightDegenerateSequence

/-! A separate link to the exact old energy cap. The two signed
real equations of the original disk extend to its true circular
boundary by smoothness, and positive angular orientation gives an
identity for the integrated original outward slope, not a pointwise
lower bound or an asymptotic growth estimate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25500000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Metric Function Filter MeasureTheory Manifold
open scoped ContDiff Topology Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "k" => nativeHoferTurn

theorem native_hofer_continuous_scalar_eq_at_true_round_boundary
    {r : ℝ} (hr : 0<r) (f g : P→ℝ) {U : Set P} (hU : IsOpen U)
    (hD : nativeHoferRoundClosedDisk r⊆U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hEq : ∀ x∈nativeHoferRoundDisk r,f x=g x) (x : P) (hx : x∈nativeRoundBoundary r) :
    f x=g x := by
  let l := 𝓝[nativeHoferRoundDisk r] x
  have hxD : x∈nativeHoferRoundClosedDisk r := (show nativeHoferRadiusSq x=r^2 from hx).le
  have hxC : x∈closure (nativeHoferRoundDisk r) := (native_round_disk_closure hr).symm ▸ hxD
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxC
  have hfu : Tendsto f l (𝓝 (f x)) :=
    ((hf x (hD hxD)).continuousAt (hU.mem_nhds (hD hxD))).continuousWithinAt
  have hgu : Tendsto g l (𝓝 (g x)) :=
    ((hg x (hD hxD)).continuousAt (hU.mem_nhds (hD hxD))).continuousWithinAt
  have hMem : ∀ᶠ y in l,y∈nativeHoferRoundDisk r := self_mem_nhdsWithin
  exact tendsto_nhds_unique_of_eventuallyEq hfu hgu (hMem.mono hEq)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_signed_real_identity_on_original_circle
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r) (hα : α.IsSmooth)
    (n : ℕ) (x v : P) (hx : x∈nativeRoundBoundary r) :
    fderiv ℝ (F.height n) x v=
      Form.eval₁ α (F.projection n x) (mfderiv IP IE (F.projection n) x (nativeHoferQuarterTurn v)) := by
  let u := F.projection n
  let a := F.height n
  let U := F.neighborhood n
  have hU : IsOpen U := F.isOpen_neighborhood n
  have hH (e : P) : ContinuousOn (fun p=>fderiv ℝ a p e) U :=
    ((F.height_smooth n).continuousOn_fderiv_of_isOpen hU
      (WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞)≤⊤))).clm_apply continuousOn_const
  have hC (e : P) : ContinuousOn (nativeCharacteristicColumn α u e) U :=
    native_characteristic_column_continuousOn α hα u hU (F.projection_smooth n) e
  let A := fderiv ℝ a x
  let C : P→L[ℝ]ℝ := (nativeHoferContactCovector α (u x)).comp
    (nativeCharacteristicDiskDerivative (E:=E) u x)
  have hApply (y : P) : C y=Form.eval₁ α (u x) (mfderiv IP IE u x y) :=
    native_hofer_contact_covector_apply _ _ _
  have hS : A domainS=C domainT := by
    rw [hApply]
    exact native_hofer_continuous_scalar_eq_at_true_round_boundary hr
      (fun p=>fderiv ℝ a p domainS) (nativeCharacteristicColumn α u domainT) hU (F.roundClosed_subset n)
      (hH domainS) (hC domainT) (fun y hy=>(F.disk_CR n y hy).real_s) x hx
  have hT : A domainT=-C domainS := by
    rw [hApply]
    exact native_hofer_continuous_scalar_eq_at_true_round_boundary hr
      (fun p=>fderiv ℝ a p domainT) (fun p=>-nativeCharacteristicColumn α u domainS p) hU (F.roundClosed_subset n)
      (hH domainT) (hC domainS).neg (fun y hy=>(F.disk_CR n y hy).real_t) x hx
  have hV : v.1 • domainS+v.2 • domainT=v := by ext <;> simp [domainS,domainT]
  have hRot : (-v.2) • domainS+v.1 • domainT=nativeHoferQuarterTurn v := by
    ext <;> simp [nativeHoferQuarterTurn,domainS,domainT]
  change A v=_
  rw [←hApply]
  calc
    A v=A (v.1 • domainS+v.2 • domainT) := congrArg A hV.symm
    _=v.1*C domainT+v.2*(-C domainS) := by simp only [map_add,map_smul,smul_eq_mul,hS,hT]
    _=C ((-v.2) • domainS+v.1 • domainT) := by simp only [map_add,map_smul,smul_eq_mul]; ring
    _=C (nativeHoferQuarterTurn v) := congrArg C hRot

theorem actual_native_bishop_original_outward_height_flux_is_signed_boundary_action
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r) (hα : α.IsSmooth)
    (n : ℕ) :
    nativeDiskSignedBoundaryAction α (F.projection n) r=
      (k*r)*(∫ t in (0:ℝ)..1,nativeHoferOriginalOutwardHeightJet r (F.height n) (nativeHoferCircle r t)) := by
  rw [nativeDiskSignedBoundaryAction,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  let x := nativeHoferCircle r t
  let ν := nativeHoferRoundOutwardUnit r x
  have hx : x∈nativeRoundBoundary r := native_hofer_circle_radius_sq r t
  have hIn : x∈F.neighborhood n := F.roundClosed_subset n (native_hofer_circle_in_closed_disk r t)
  have hVel : nativeHoferCircleVelocity r t=(k*r) • nativeHoferQuarterTurn ν := by
    change nativeHoferQuarterTurn (k • x)=(k*r) • nativeHoferQuarterTurn (r⁻¹ • x)
    apply Prod.ext
    · change -(k*x.2)=(k*r)*(-(r⁻¹*x.2))
      field_simp [hr.ne']
    · change k*x.1=(k*r)*(r⁻¹*x.1)
      field_simp [hr.ne']
  change Form.eval₁ α (F.projection n x) (mfderiv IR IE (F.projection n∘nativeHoferCircle r) t (1:ℝ))=
    (k*r)*nativeHoferOriginalOutwardHeightJet r (F.height n) x
  rw [native_hofer_disk_boundary_actual_column (F.projection n) (F.isOpen_neighborhood n)
    (F.projection_smooth n) r t hIn,hVel]
  let C : P→L[ℝ]ℝ := (nativeHoferContactCovector α (F.projection n x)).comp
    (nativeCharacteristicDiskDerivative (E:=E) (F.projection n) x)
  have hC (v : P) : C v=Form.eval₁ α (F.projection n x) (mfderiv IP IE (F.projection n) x v) :=
    native_hofer_contact_covector_apply _ _ _
  change Form.eval₁ α (F.projection n x) (mfderiv IP IE (F.projection n) x ((k*r) • nativeHoferQuarterTurn ν))=
    (k*r)*fderiv ℝ (F.height n) x ν
  rw [←hC,map_smul,smul_eq_mul,hC,←actual_native_bishop_signed_real_identity_on_original_circle F hr hα n x ν hx]

theorem actual_native_bishop_original_outward_height_total_flux_has_characteristic_area_cap
    [T2Space M] (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r) (hα : α.IsSmooth)
    {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V) (hK : IsCompact K) (hKV : K⊆V)
    (n : ℕ) :
    |(k*r)*(∫ t in (0:ℝ)..1,nativeHoferOriginalOutwardHeightJet r (F.height n) (nativeHoferCircle r t))|≤
      nativeFixedCharacteristicContactArea α ι K := by
  rw [←actual_native_bishop_original_outward_height_flux_is_signed_boundary_action F hr hα n]
  exact (actual_native_characteristic_disk_signed_action_bound α hα (F.projection n) ι hV hι hK hKV
    (F.filling n) (F.isOpen_neighborhood n) (F.filling_smooth n)
    r hr (F.roundClosed_subset n) (F.filling_image n) (F.filling_injective n)
    (fun z hz=>F.boundary_filling n z hz)).1

#print axioms native_hofer_continuous_scalar_eq_at_true_round_boundary
#print axioms actual_native_bishop_signed_real_identity_on_original_circle
#print axioms actual_native_bishop_original_outward_height_flux_is_signed_boundary_action
#print axioms actual_native_bishop_original_outward_height_total_flux_has_characteristic_area_cap
end CannasHarness.Smooth.Ch11HoferNativeBoundary
