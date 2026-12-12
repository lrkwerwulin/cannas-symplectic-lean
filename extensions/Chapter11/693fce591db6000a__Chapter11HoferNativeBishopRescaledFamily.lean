import CannasHarness.Chapter11HoferNativeBubbleScaledFrontier
import CannasHarness.Chapter11HoferNativeFixedCharacteristicDiskFamilyBudget

/-! Concrete original and rescaled disk data, recorded independently
of any limit. The characteristic-surface fillings are inputs; the
exact shifted energy and native CR identity on the new domains are
conclusions, not independent conditions on the selected maps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open Set Filter Function Manifold Bundle Metric
open scoped ContDiff Manifold ENNReal Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

/-- A given disk family with actual smooth compatible characteristic
boundary fillings. This record does not assert a Bishop family exists. -/
structure NativeFixedCharacteristicBishopFamily
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (r : ℝ) (ι : P→M) (K : Set P) where
  projection : ℕ→P→M
  height : ℕ→P→ℝ
  filling : ℕ→P→P
  boundaryHeight : ℕ→ℝ
  neighborhood : ℕ→Set P
  isOpen_neighborhood : ∀ n,IsOpen (neighborhood n)
  roundClosed_subset : ∀ n,nativeHoferRoundClosedDisk r⊆neighborhood n
  projection_smooth : ∀ n,ContMDiffOn IP IE ∞ (projection n) (neighborhood n)
  height_smooth : ∀ n,ContDiffOn ℝ ∞ (height n) (neighborhood n)
  filling_smooth : ∀ n,ContDiffOn ℝ ∞ (filling n) (neighborhood n)
  disk_CR : ∀ n q,q∈nativeHoferRoundDisk r→
    CylindricalCRAt α R (J (projection n q)) (projection n) (height n) q
  disk_constant_height : ∀ n q,q∈nativeRoundBoundary r→height n q=boundaryHeight n
  filling_injective : ∀ n,InjOn (filling n) (nativeHoferRoundDisk r)
  filling_image : ∀ n,MapsTo (filling n) (nativeHoferRoundClosedDisk r) K
  boundary_filling : ∀ n q,q∈nativeRoundBoundary r→projection n q=ι (filling n q)

structure NativeBishopPointSelection (r : ℝ)
    (u : ℕ→P→M) (a : ℕ→P→ℝ) (speed : TB→ℝ) where
  tailOffset : ℕ
  center : ℕ→P
  scale : ℕ→ℝ
  halfRadius : ℕ→ℝ
  center_inside : ∀ n,center n∈nativeHoferRoundDisk r
  selected_max : ∀ n,IsMaxOn
    (fun z=>nativeRoundBoundaryDist r z*nativeBubbleGradientSize speed (u (n+tailOffset)) (a (n+tailOffset)) z)
    (nativeHoferRoundClosedDisk r) (center n)
  scale_pos : ∀ n,0<scale n
  scale_eq_inv : ∀ n,scale n=(nativeBubbleGradientSize speed (u (n+tailOffset)) (a (n+tailOffset)) (center n))⁻¹
  halfRadius_eq : ∀ n,halfRadius n=nativeRoundBoundaryDist r (center n)/2
  scale_zero : Tendsto scale atTop (𝓝 0)
  ratio_infinite : Tendsto (fun n=>halfRadius n/scale n) atTop atTop
  origin_normalized : ∀ n,nativeBubbleGradientSize speed
    (nativeBubbleProjection (u (n+tailOffset)) (center n) (scale n))
    (nativeBubbleCenteredHeight (a (n+tailOffset)) (center n) (scale n)) 0=1
  controlled : ∀ L : ℝ,∀ᶠ n : ℕ in atTop,∀ z∈closedBall (0:P) L,
    nativeBubbleAffine (center n) (scale n) z∈nativeHoferRoundDisk r ∧
    nativeBubbleGradientSize speed (nativeBubbleProjection (u (n+tailOffset)) (center n) (scale n))
      (nativeBubbleCenteredHeight (a (n+tailOffset)) (center n) (scale n)) z≤2

namespace NativeBishopPointSelection
def affine
    {r : ℝ} {u : ℕ→P→M} {a : ℕ→P→ℝ} {speed : TB→ℝ}
    (S : NativeBishopPointSelection (E:=E) r u a speed) (n : ℕ) : P→P :=
  nativeBubbleAffine (S.center n) (S.scale n)

def domain
    {r : ℝ} {u : ℕ→P→M} {a : ℕ→P→ℝ} {speed : TB→ℝ}
    (S : NativeBishopPointSelection (E:=E) r u a speed) (n : ℕ) : Set P :=
  S.affine n ⁻¹' nativeHoferRoundDisk r

def projection
    {r : ℝ} {u : ℕ→P→M} {a : ℕ→P→ℝ} {speed : TB→ℝ}
    (S : NativeBishopPointSelection (E:=E) r u a speed) (n : ℕ) : P→M :=
  nativeBubbleProjection (u (n+S.tailOffset)) (S.center n) (S.scale n)

def height
    {r : ℝ} {u : ℕ→P→M} {a : ℕ→P→ℝ} {speed : TB→ℝ}
    (S : NativeBishopPointSelection (E:=E) r u a speed) (n : ℕ) : P→ℝ :=
  nativeBubbleCenteredHeight (a (n+S.tailOffset)) (S.center n) (S.scale n)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem eventual_domain
    {r : ℝ} {u : ℕ→P→M} {a : ℕ→P→ℝ} {speed : TB→ℝ}
    (S : NativeBishopPointSelection (E:=E) r u a speed) (z : P) :
    ∀ᶠ n : ℕ in atTop,z∈S.domain n :=
  (S.controlled ‖z‖).mono (fun _ h=>(h z (mem_closedBall_zero_iff.mpr le_rfl)).1)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem rescaled_frontiers_escape
    {r : ℝ} {u : ℕ→P→M} {a : ℕ→P→ℝ} {speed : TB→ℝ}
    (S : NativeBishopPointSelection (E:=E) r u a speed) (hr : 0<r) :
    Tendsto (fun n=>infDist (0:P) (frontier (S.domain n))) atTop atTop := by
  have hEq : (fun n=>infDist (0:P) (frontier (S.domain n)))=
      (fun n=>2*(S.halfRadius n/S.scale n)) := by
    funext n
    change infDist (0:P) (frontier (nativeBubbleAffine (S.center n) (S.scale n) ⁻¹'
      nativeHoferRoundDisk r))= _
    rw [native_bubble_round_rescaled_frontier_dist hr (S.center n) (S.scale_pos n),S.halfRadius_eq]
    ring
  rw [hEq]
  exact Tendsto.const_mul_atTop (by norm_num) S.ratio_infinite

end NativeBishopPointSelection

variable {α : Form E M 1} {R : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_characteristic_bishop_point_selection
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K) (hr : 0<r)
    (speed : TB→ℝ) (hs : Continuous speed) (hs₀ : ∀ w,0≤speed w)
    (hsScale : ∀ (p : M) (c : ℝ) (w : E),0≤c→speed (⟨p,c • w⟩ : TB)=c*speed (⟨p,w⟩ : TB))
    (q : ℕ→P) (hq : ∀ n,q n∈nativeHoferRoundDisk r)
    (hWeighted : Tendsto (fun n=>nativeRoundBoundaryDist r (q n)*
      nativeBubbleGradientSize speed (F.projection n) (F.height n) (q n)) atTop atTop) :
    Nonempty (NativeBishopPointSelection (E:=E) r F.projection F.height speed) := by
  obtain ⟨N,b,ρ,δ,hN,hSmall,hRatio,hLocal⟩ :=
    actual_native_fixed_round_disk_weighted_gradient_rescaling hr F.neighborhood F.isOpen_neighborhood
      F.roundClosed_subset F.projection F.height F.projection_smooth F.height_smooth speed hs hs₀ hsScale q hq hWeighted
  refine ⟨{
    tailOffset := N
    center := b
    scale := ρ
    halfRadius := δ
    scale_zero := hSmall
    ratio_infinite := hRatio
    controlled := hLocal
    center_inside := ?_
    selected_max := ?_
    scale_pos := ?_
    scale_eq_inv := ?_
    halfRadius_eq := ?_
    origin_normalized := ?_
  }⟩
  all_goals
    intro n
    obtain ⟨hb,hmax,hρ,hρeq,_,hδeq,_,hNorm,_⟩ := hN n
    first | exact hb | exact hmax | exact hρ | exact hρeq | exact hδeq | exact hNorm

theorem actual_native_characteristic_bishop_original_budget
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V)
    (hK : IsCompact K) (hKV : K⊆V) :
    let C := nativeFixedCharacteristicContactArea α ι K
    0≤C ∧ ENNReal.ofReal C<(∞:ℝ≥0∞) ∧
    ∀ n,let A := nativeDiskSignedBoundaryAction α (F.projection n) r
          let H := actualOpenDomainHoferEnergy α (F.projection n) (F.height n) (nativeHoferRoundDisk r)
          0≤A ∧ |A|≤C ∧ H=ENNReal.ofReal A ∧ H≤ENNReal.ofReal C :=
  actual_native_fixed_characteristic_disk_family_hofer_budget α hα R hR (fun p w=>J p w) hJ
    ι hV hι hK hKV F.projection F.height F.filling F.neighborhood
    (fun _=>r) F.boundaryHeight (fun _=>hr) F.isOpen_neighborhood F.roundClosed_subset
    F.projection_smooth F.height_smooth F.filling_smooth F.disk_CR F.disk_constant_height
    F.filling_injective F.filling_image F.boundary_filling

theorem actual_native_characteristic_bishop_rescaled_CR_energy
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K) (hr : 0<r)
    {speed : TB→ℝ} (S : NativeBishopPointSelection (E:=E) r F.projection F.height speed)
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V)
    (hK : IsCompact K) (hKV : K⊆V) (n : ℕ) :
    IsOpen (S.domain n) ∧
    ContMDiffOn IP IE ∞ (S.projection n) (S.domain n) ∧
    ContDiffOn ℝ ∞ (S.height n) (S.domain n) ∧
    (∀ z∈S.domain n,CylindricalCRAt α R (J (S.projection n z)) (S.projection n) (S.height n) z) ∧
    (∀ z∈frontier (S.domain n),S.height n z=F.boundaryHeight (n+S.tailOffset)-F.height (n+S.tailOffset) (S.center n)) ∧
    actualOpenDomainHoferEnergy α (S.projection n) (S.height n) (S.domain n)=
      ENNReal.ofReal (nativeDiskSignedBoundaryAction α (F.projection (n+S.tailOffset)) r) ∧
    actualOpenDomainHoferEnergy α (S.projection n) (S.height n) (S.domain n)≤
      ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K) := by
  let D := nativeHoferRoundDisk r
  let k := n+S.tailOffset
  let b := S.center n
  let ρ := S.scale n
  have hD : IsOpen D := native_hofer_round_disk_isOpen r
  have hW : D⊆F.neighborhood k := (native_hofer_round_disk_subset_closed r).trans (F.roundClosed_subset k)
  have hu := (F.projection_smooth k).mono hW
  have ha := (F.height_smooth k).mono hW
  have hEnergy : actualOpenDomainHoferEnergy α (S.projection n) (S.height n) (S.domain n)=
      actualOpenDomainHoferEnergy α (F.projection k) (F.height k) D :=
    actual_native_bubble_affine_hofer_energy_eq α hα _ _ hD hu ha b ρ _ (S.scale_pos n)
  obtain ⟨_,_,hB⟩ := actual_native_characteristic_bishop_original_budget F hr hα hR hJ hV hι hK hKV
  obtain ⟨_,_,hSigned,hBound⟩ := hB k
  exact ⟨native_bubble_open_preimage b ρ hD,native_bubble_projection_smoothOn _ hu b ρ,
    native_bubble_height_smoothOn _ ha b ρ _,fun z hz=>
      native_bubble_actual_CR_invariance α R J _ _ hD hu ha b ρ _ z hz (F.disk_CR k _ hz),
    native_bubble_round_rescaled_boundary_height hr (F.height k) b (S.scale_pos n) _
      (F.disk_constant_height k),hEnergy.trans hSigned,hEnergy.trans_le hBound⟩

#print axioms NativeBishopPointSelection.rescaled_frontiers_escape
#print axioms actual_native_characteristic_bishop_point_selection
#print axioms actual_native_characteristic_bishop_original_budget
#print axioms actual_native_characteristic_bishop_rescaled_CR_energy
end CannasHarness.Smooth.Ch11HoferNativeBubble
