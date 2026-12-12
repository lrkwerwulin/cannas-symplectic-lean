import CannasHarness.Chapter11HoferNativeCharacteristicDiskPieceArea
import CannasHarness.Chapter11HoferNativeDiskBoundaryCutoffEnergy

/-! Exact comparison of the contact action of an actual disk
boundary with the boundary of a given true filling in one fixed
parametrized contact surface. No interior equality of the two
disk maps, no chart immersion assumption on the holomorphic disk. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14500000
set_option synthInstance.maxHeartbeats 560000
noncomputable section
open Set Filter Function MeasureTheory Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferCharacteristicDisk
open Ch11HoferEnergy Ch11HoferNativeDisk Ch16LocalExteriorCalculus Ch27ActualPullback
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "dens" => nativeHoferPlaneExteriorDensity
local notation "circ" => nativeHoferCircleOneFormIntegral
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_plane_pullback_one_coefficient
    (α : Form E M 1) (u : P→M) (q w : P) :
    nativePlaneCoefficient (Form.pullback u α) w q=
      Form.eval₁ α (u q) (mfderiv IP IE u q w) := by
  change α (u q) (fun i=>mfderiv IP IE u q (![w] i))=α (u q) ![mfderiv IP IE u q w]
  apply congrArg (α (u q))
  funext i
  fin_cases i
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_disk_signed_action_boundary_congr
    (α : Form E M 1) (u u' : P→M) (r : ℝ)
    (h : ∀ q : P,nativeHoferRadiusSq q=r^2→u q=u' q) :
    nativeDiskSignedBoundaryAction α u r=nativeDiskSignedBoundaryAction α u' r := by
  have hF : u∘nativeHoferCircle r=u'∘nativeHoferCircle r :=
    funext (fun t=>h _ (native_hofer_circle_radius_sq r t))
  unfold nativeDiskSignedBoundaryAction
  apply intervalIntegral.integral_congr
  intro t _
  change Form.eval₁ α (u (nativeHoferCircle r t)) (mfderiv IR IE (u∘nativeHoferCircle r) t (1:ℝ)) =
    Form.eval₁ α (u' (nativeHoferCircle r t)) (mfderiv IR IE (u'∘nativeHoferCircle r) t (1:ℝ))
  rw [hF,h _ (native_hofer_circle_radius_sq r t)]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_disk_signed_action_eq_circle_pullback
    (α : Form E M 1) (u : P→M) {U : Set P} (hU : IsOpen U)
    (hu : ContMDiffOn IP IE ∞ u U) (r : ℝ) (hD : nativeHoferRoundClosedDisk r⊆U) :
    nativeDiskSignedBoundaryAction α u r=circ (Form.pullback u α) r := by
  unfold nativeDiskSignedBoundaryAction nativeHoferCircleOneFormIntegral
  apply intervalIntegral.integral_congr
  intro t _
  let q := nativeHoferCircle r t
  let w := nativeHoferCircleVelocity r t
  change Form.eval₁ α (u q) (mfderiv IR IE (u∘nativeHoferCircle r) t (1:ℝ)) =
    nativePlaneCoefficient (Form.pullback u α) w q
  rw [native_plane_pullback_one_coefficient α u q w,
    native_hofer_disk_boundary_actual_column u hU hu r t (hD (native_hofer_circle_in_closed_disk r t))]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Only equality on the actual boundary is needed. The exterior and
action are computed on the supplied genuine filling, not an assumed
equality of the interiors of the two disks. -/
theorem actual_native_characteristic_disk_boundary_action_eq_piece
    (α : Form E M 1) (u ι : P→M) {V : Set P} (hV : IsOpen V)
    (hι : ContMDiffOn IP IE ∞ ι V) (v : P→P) {U : Set P} (hU : IsOpen U)
    (hv : ContDiffOn ℝ ∞ v U) (r : ℝ) (hD : nativeHoferRoundClosedDisk r⊆U)
    (hIm : MapsTo v (nativeHoferRoundClosedDisk r) V)
    (hEq : ∀ q : P,nativeHoferRadiusSq q=r^2→u q=ι (v q)) :
    nativeDiskSignedBoundaryAction α u r=circ (Form.pullback (E:=P) v (Form.pullback (E:=P) ι α)) r := by
  let W := U∩v ⁻¹' V
  have hW : IsOpen W := hv.continuousOn.isOpen_inter_preimage hU hV
  have hDW : nativeHoferRoundClosedDisk r⊆W :=
    fun _ hq=>⟨hD hq,hIm hq⟩
  have hCo : ContMDiffOn IP IE ∞ (ι∘v) W :=
    hι.comp (hv.contMDiffOn.mono inter_subset_left) (fun _ hq=>hq.2)
  rw [native_disk_signed_action_boundary_congr α u (ι∘v) r hEq,
    native_disk_signed_action_eq_circle_pullback α (ι∘v) hW hCo r hDW]
  unfold nativeHoferCircleOneFormIntegral
  apply intervalIntegral.integral_congr
  intro t _
  let q := nativeHoferCircle r t
  let w := nativeHoferCircleVelocity r t
  change nativePlaneCoefficient (Form.pullback (ι∘v) α) w q=
    nativePlaneCoefficient (Form.pullback (E:=P) v (Form.pullback (E:=P) ι α)) w q
  have hq := native_hofer_circle_in_closed_disk r t
  have hvq := ((hv q (hD hq)).contDiffAt (hU.mem_nhds (hD hq))).differentiableAt (by simp)
  have hiq := ((hι (v q) (hIm hq)).contMDiffAt (hV.mem_nhds (hIm hq))).mdifferentiableAt (by simp)
  let A : P→L[ℝ]E := mfderiv IP IE ι (v q)
  let D : P→L[ℝ]P := mfderiv IP IP v q
  have hChain : (show P→L[ℝ]E from mfderiv IP IE (ι∘v) q)=A.comp D :=
    mfderiv_comp q hiq hvq.mdifferentiableAt
  rw [native_plane_pullback_one_coefficient α (ι∘v) q w,
    native_plane_pullback_one_coefficient (Form.pullback ι α) v q w]
  change Form.eval₁ α (ι (v q)) (mfderiv IP IE (ι∘v) q w) =
    nativePlaneCoefficient (Form.pullback ι α) (D w) (v q)
  rw [native_plane_pullback_one_coefficient α ι (v q) (D w)]
  exact congrArg (fun z : E=>Form.eval₁ α (ι (v q)) z)
    (congrArg (fun L : P→L[ℝ]E=>L w) hChain)

def nativeFixedCharacteristicContactArea (α : Form E M 1) (ι : P→M) (K : Set P) : ℝ :=
  nativeFixedSurfaceAbsoluteArea (Form.pullback ι α) K

theorem native_actual_characteristic_surface_density
    (α : Form E M 1) (hα : α.IsSmooth) (ι : P→M) {V : Set P} (hV : IsOpen V)
    (hι : ContMDiffOn IP IE ∞ ι V) (q : P) (hq : q∈V) :
    dens (Form.pullback ι α) q=Form.eval₂ (Form.exteriorDerivative α) (ι q)
      (mfderiv IP IE ι q domainS) (mfderiv IP IE ι q domainT) := by
  have h := exteriorDerivative_pullback_onOpen ι hV hι α hα q hq
  change (Form.exteriorDerivative (Form.pullback ι α) q) (![domainS,domainT] : Fin 2→P)=
    (Form.exteriorDerivative α (ι q)) ![mfderiv IP IE ι q domainS,mfderiv IP IE ι q domainT]
  rw [h]
  change (Form.exteriorDerivative α (ι q)) (fun i=>mfderiv IP IE ι q (![domainS,domainT] i))=_
  apply congrArg (Form.exteriorDerivative α (ι q))
  funext i
  fin_cases i <;> rfl

theorem native_fixed_characteristic_contact_area_is_true_dalpha
    (α : Form E M 1) (hα : α.IsSmooth) (ι : P→M) {V K : Set P} (hV : IsOpen V)
    (hι : ContMDiffOn IP IE ∞ ι V) (hK : IsCompact K) (hKV : K⊆V) :
    nativeFixedCharacteristicContactArea α ι K =
      ∫ q in K,|Form.eval₂ (Form.exteriorDerivative α) (ι q)
        (mfderiv IP IE ι q domainS) (mfderiv IP IE ι q domainT)| ∂volume := by
  apply setIntegral_congr_fun hK.isClosed.measurableSet
  intro q hq
  exact congrArg abs (native_actual_characteristic_surface_density α hα ι hV hι q (hKV hq))

theorem actual_native_characteristic_disk_signed_action_bound
    (α : Form E M 1) (hα : α.IsSmooth) (u ι : P→M)
    {V K : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V)
    (hK : IsCompact K) (hKV : K⊆V)
    (v : P→P) {U : Set P} (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (r : ℝ) (hr : 0<r) (hD : nativeHoferRoundClosedDisk r⊆U)
    (hIm : MapsTo v (nativeHoferRoundClosedDisk r) K)
    (hInj : InjOn v (nativeHoferRoundDisk r))
    (hEq : ∀ q : P,nativeHoferRadiusSq q=r^2→u q=ι (v q)) :
    |nativeDiskSignedBoundaryAction α u r|≤nativeFixedCharacteristicContactArea α ι K ∧
      ((∀ z∈nativeHoferRoundDisk r,0≤(fderiv ℝ v z).det) →
       nativeDiskSignedBoundaryAction α u r=∫ q in v '' nativeHoferRoundDisk r,
          dens (Form.pullback ι α) q ∂volume) := by
  have hBV : ContDiffOn ℝ ∞ (show PlaneOneCoefficients from Form.pullback ι α) V :=
    fun z hz=>(actual_local_pullback_contDiffAt α hα ι hV hι z hz).contDiffWithinAt
  have hAct := actual_native_characteristic_disk_boundary_action_eq_piece α u ι hV hι v hU hv r hD
    (fun _ hq=>hKV (hIm hq)) hEq
  obtain ⟨_,hAbs,hSigned⟩ := native_round_piece_local_form_image_bounds (Form.pullback ι α) hK hV hKV
    hBV v hU hv r hr hD hIm hInj
  rw [hAct]
  exact ⟨hAbs,hSigned⟩

#print axioms actual_native_characteristic_disk_boundary_action_eq_piece
#print axioms native_fixed_characteristic_contact_area_is_true_dalpha
#print axioms actual_native_characteristic_disk_signed_action_bound
end CannasHarness.Smooth.Ch11HoferCharacteristicDisk
