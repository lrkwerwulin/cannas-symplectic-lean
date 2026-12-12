import CannasHarness.Chapter11HoferNativeCayleyCutoffEnergy
import CannasHarness.Chapter11HoferNativeFixedCharacteristicDiskFamilyBudget

/-! Given genuine characteristic-boundary disks, arbitrary Cayley scales,
rotations, and vertical shifts give actual half-plane curves with the same
signed action/energy. One fixed contact-area integral bounds every term
and every restricted piece. No compactness of the curves is presumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
set_option synthInstance.maxHeartbeats 560000
noncomputable section
open Set Function MeasureTheory Manifold
open scoped ENNReal ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

omit [IsManifold IE ∞ M] in
theorem actual_native_hofer_energy_mono_domain
    (α : Form E M 1) (u : P→M) (a : P→ℝ) {S V : Set P} (hSV : S⊆V) :
    actualOpenDomainHoferEnergy α u a S≤actualOpenDomainHoferEnergy α u a V := by
  unfold actualOpenDomainHoferEnergy
  apply iSup_le
  intro c
  exact (lintegral_mono_set hSV).trans (le_iSup (fun k : AdmissibleHoferCutoff=>
    ∫⁻ z in V,ENNReal.ofReal (actualHoferDensity α u a k.toFun z) ∂volume) c)

theorem actual_native_cayley_characteristic_boundary_half_plane_budget
    {I : Type*} (α : Form E M 1) (hα : α.IsSmooth)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJ : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (ι : P→M) {V K : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V)
    (hK : IsCompact K) (hKV : K⊆V)
    (u : I→P→M) (a : I→P→ℝ) (v : I→P→P) (U : I→Set P)
    (r b ρ shift : I→ℝ) (q : I→ℂ) (hr : ∀ i,0<r i) (hρ : ∀ i,0<ρ i) (hq : ∀ i,‖q i‖=1)
    (hU : ∀ i,IsOpen (U i)) (hD : ∀ i,nativeHoferRoundClosedDisk (r i)⊆U i)
    (hu : ∀ i,ContMDiffOn IP IE ∞ (u i) (U i))
    (ha : ∀ i,ContDiffOn ℝ ∞ (a i) (U i))
    (hv : ∀ i,ContDiffOn ℝ ∞ (v i) (U i))
    (hCR : ∀ i w,w∈nativeHoferRoundDisk (r i)→CylindricalCRAt α R (J (u i w)) (u i) (a i) w)
    (hHeight : ∀ i w,nativeHoferRadiusSq w=(r i)^2→a i w=b i)
    (hInj : ∀ i,InjOn (v i) (nativeHoferRoundDisk (r i)))
    (hIm : ∀ i,MapsTo (v i) (nativeHoferRoundClosedDisk (r i)) K)
    (hBoundary : ∀ i w,nativeHoferRadiusSq w=(r i)^2→u i w=ι (v i w)) :
    let C := nativeFixedCharacteristicContactArea α ι K
    0≤C ∧ ENNReal.ofReal C<(∞:ℝ≥0∞) ∧
    ∀ i,
      let T := nativeCayleyDiskChart (r i) (ρ i) (q i)
      let uH := nativeCayleyProjection (u i) (r i) (ρ i) (q i)
      let aH := nativeCayleyHeight (a i) (r i) (ρ i) (q i) (shift i)
      let A := nativeDiskSignedBoundaryAction α (u i) (r i)
      (∀ z : P,z.1<0→CylindricalCRAt α R (J (uH z)) uH aH z) ∧
      (∀ z : P,z.1=0→aH z=b i-shift i ∧ uH z=ι (v i (T z)) ∧ v i (T z)∈K) ∧
      0≤A ∧ |A|≤C ∧
      actualOpenDomainHoferEnergy α uH aH {z : P|z.1<0}=ENNReal.ofReal A ∧
      ∀ S : Set P,S⊆{z : P|z.1<0}→actualOpenDomainHoferEnergy α uH aH S≤ENNReal.ofReal C := by
  let C := nativeFixedCharacteristicContactArea α ι K
  obtain ⟨hC,hCf,hOld⟩ := actual_native_fixed_characteristic_disk_family_hofer_budget
    α hα R hR (fun p w=>J p w) hJ ι hV hι hK hKV u a v U r b hr hU hD hu ha hv
    hCR hHeight hInj hIm hBoundary
  refine ⟨hC,hCf,fun i=>?_⟩
  obtain ⟨hp,habs,he,hbound⟩ := hOld i
  let T := nativeCayleyDiskChart (r i) (ρ i) (q i)
  let uH := nativeCayleyProjection (u i) (r i) (ρ i) (q i)
  let aH := nativeCayleyHeight (a i) (r i) (ρ i) (q i) (shift i)
  let A := nativeDiskSignedBoundaryAction α (u i) (r i)
  have hCover : nativeHoferRoundDisk (r i)⊆U i :=
    (native_hofer_round_disk_subset_closed (r i)).trans (hD i)
  have hE := actual_native_cayley_hofer_energy_eq_disk α hα (u i) (a i)
    (hU i) (hu i) (ha i) (hr i) (hρ i) (hq i) hCover (shift i)
  refine ⟨?_,?_,hp,habs,hE.trans he,fun S hS=>?_⟩
  · exact actual_native_cayley_chart_interior_CR α R hR J hJ₂ (u i) (a i)
      (hU i) (hu i) (ha i) (hr i) (hρ i) (q i) (hq i) (shift i) (hD i) (hCR i)
  · intro z hz
    exact (actual_native_cayley_boundary_trace (hr i) (hρ i) (q i) (hq i)
      (u i) ι (v i) (a i) (b i) (shift i) K (hIm i) (hHeight i) (hBoundary i) z hz).2
  · exact (actual_native_hofer_energy_mono_domain α uH aH hS).trans (hE.le.trans hbound)

#print axioms actual_native_hofer_energy_mono_domain
#print axioms actual_native_cayley_characteristic_boundary_half_plane_budget
end CannasHarness.Smooth.Ch11HoferNativeBubble
