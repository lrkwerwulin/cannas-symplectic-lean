import CannasHarness.Chapter11HoferNativeCharacteristicDiskBoundaryTransfer

/-! A family of actual Bishop-type disk boundaries with given
genuine fillings inside one fixed compact characteristic surface
inherits one common finite cutoff budget. The existence of the
family, the fillings, and analytic bubbling are not assumed to
follow from overtwistedness here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 560000
noncomputable section
open Set Filter Function MeasureTheory Manifold
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferCharacteristicDisk
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- One real finite absolute exterior area controls all actual
disk energies, with no uniform bound on disk radii, derivatives,
boundary lengths, or the separate constant heights. -/
theorem actual_native_fixed_characteristic_disk_family_hofer_budget
    {I : Type*} (α : Form E M 1) (hα : α.IsSmooth)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (ι : P→M) {V K : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V)
    (hK : IsCompact K) (hKV : K⊆V)
    (u : I→P→M) (a : I→P→ℝ) (v : I→P→P) (U : I→Set P)
    (r b : I→ℝ) (hr : ∀ i,0<r i) (hU : ∀ i,IsOpen (U i))
    (hD : ∀ i,nativeHoferRoundClosedDisk (r i)⊆U i)
    (hu : ∀ i,ContMDiffOn IP IE ∞ (u i) (U i))
    (ha : ∀ i,ContDiffOn ℝ ∞ (a i) (U i))
    (hv : ∀ i,ContDiffOn ℝ ∞ (v i) (U i))
    (hCR : ∀ i q,q∈nativeHoferRoundDisk (r i)→CylindricalCRAt α R (J (u i q)) (u i) (a i) q)
    (hHeight : ∀ i q,nativeHoferRadiusSq q=(r i)^2→a i q=b i)
    (hInj : ∀ i,InjOn (v i) (nativeHoferRoundDisk (r i)))
    (hIm : ∀ i,MapsTo (v i) (nativeHoferRoundClosedDisk (r i)) K)
    (hBoundary : ∀ i q,nativeHoferRadiusSq q=(r i)^2→u i q=ι (v i q)) :
    let C := nativeFixedCharacteristicContactArea α ι K
    0≤C ∧ ENNReal.ofReal C<(∞:ℝ≥0∞) ∧
    ∀ i,
      let L := nativeDiskSignedBoundaryAction α (u i) (r i)
      let H := actualOpenDomainHoferEnergy α (u i) (a i) (nativeHoferRoundDisk (r i))
      0≤L ∧ |L|≤C ∧ H=ENNReal.ofReal L ∧ H≤ENNReal.ofReal C := by
  let C := nativeFixedCharacteristicContactArea α ι K
  have hC : 0≤C := by
    change 0≤∫ q in K,|nativeHoferPlaneExteriorDensity (Form.pullback ι α) q| ∂volume
    exact setIntegral_nonneg hK.isClosed.measurableSet (fun _ _=>abs_nonneg _)
  refine ⟨hC,ENNReal.ofReal_lt_top,fun i=>?_⟩
  obtain ⟨hPos,hEnergy,_⟩ := actual_native_disk_hofer_energy_eq_signed_boundary α hα R hR J
    (u i) (a i) (hU i) (hu i) (ha i) (r i) (hr i) (hD i) (hCR i) hJ (b i) (hHeight i)
  have hAbs := (actual_native_characteristic_disk_signed_action_bound α hα (u i) ι hV hι hK hKV
    (v i) (hU i) (hv i) (r i) (hr i) (hD i) (hIm i) (hInj i) (hBoundary i)).1
  refine ⟨hPos,hAbs,hEnergy,?_⟩
  rw [hEnergy]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hAbs)

#print axioms actual_native_fixed_characteristic_disk_family_hofer_budget
end CannasHarness.Smooth.Ch11HoferCharacteristicDisk
