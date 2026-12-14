import CannasHarness.Chapter11HoferNativeBishopFarAffineObservedBound

/-! The actual unweighted selected affine maps keep the original
cutoff energy, not a new model energy. No derivative convergence
or boundary-depth restriction is used in this invariant identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
open Set Filter Metric Function Manifold Bundle
open scoped ContDiff Manifold ENNReal Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_unweighted_affine_keeps_original_CR_and_energy
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    {g : ℕ→P→ℝ} (S : NativeHoferUnweightedDiskSelection r g) (n : ℕ)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V)
    (hK : IsCompact K) (hKV : K⊆V) :
    let k := n+S.tail
    let U := nativeBubbleAffine (S.center n) (S.scale n) ⁻¹' nativeHoferRoundDisk r
    let u := nativeBubbleProjection (F.projection k) (S.center n) (S.scale n)
    let a := nativeBubbleCenteredHeight (F.height k) (S.center n) (S.scale n)
    IsOpen U ∧ ContMDiffOn IP IE ∞ u U ∧ ContDiffOn ℝ ∞ a U ∧
      (∀ z∈U,CylindricalCRAt α X (J (u z)) u a z) ∧
      actualOpenDomainHoferEnergy α u a U=
        ENNReal.ofReal (nativeDiskSignedBoundaryAction α (F.projection k) r) ∧
      actualOpenDomainHoferEnergy α u a U≤ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K) ∧
      actualOpenDomainHoferEnergy α u a U<(∞:ℝ≥0∞) := by
  let D := nativeHoferRoundDisk r
  let k := n+S.tail
  let b := S.center n
  let ρ := S.scale n
  let U := nativeBubbleAffine b ρ ⁻¹' D
  let u := nativeBubbleProjection (F.projection k) b ρ
  let a := nativeBubbleCenteredHeight (F.height k) b ρ
  have hD : IsOpen D := native_hofer_round_disk_isOpen r
  have hW : D⊆F.neighborhood k := (native_hofer_round_disk_subset_closed r).trans (F.roundClosed_subset k)
  have hu := (F.projection_smooth k).mono hW
  have ha := (F.height_smooth k).mono hW
  have hEnergy : actualOpenDomainHoferEnergy α u a U=
      actualOpenDomainHoferEnergy α (F.projection k) (F.height k) D :=
    actual_native_bubble_affine_hofer_energy_eq α hα _ _ hD hu ha b ρ _ (S.scale_pos n)
  obtain ⟨_,hC,hB⟩ := actual_native_characteristic_bishop_original_budget F hr hα hX hJ hV hι hK hKV
  obtain ⟨_,_,hSigned,hBound⟩ := hB k
  exact ⟨native_bubble_open_preimage b ρ hD,native_bubble_projection_smoothOn _ hu b ρ,
    native_bubble_height_smoothOn _ ha b ρ _,fun z hz=>
      native_bubble_actual_CR_invariance α X J _ _ hD hu ha b ρ _ z hz (F.disk_CR k _ hz),
    hEnergy.trans hSigned,hEnergy.trans_le hBound,(hEnergy.trans_le hBound).trans_lt hC⟩

#print axioms actual_native_bishop_unweighted_affine_keeps_original_CR_and_energy
end CannasHarness.Smooth.Ch11HoferNativeBubble
