import CannasHarness.Chapter11HoferNativeFixedCharacteristicDiskFamilyBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14500000
noncomputable section
open Set Filter Function MeasureTheory Manifold
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Audit
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
local notation "P" => (ℝ×ℝ)
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_oriented_fixed_surface_image_signed_boundary_raw
    (α : Form E M 1) (hα : α.IsSmooth) (u ι : P→M) {V K : Set P}
    (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V) (hK : IsCompact K) (hKV : K⊆V)
    (v : P→P) {U : Set P} (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (r : ℝ) (hr : 0<r) (hD : {q : P|q.1^2+q.2^2≤r^2}⊆U)
    (hInj : InjOn v {q : P|q.1^2+q.2^2<r^2})
    (hIm : MapsTo v {q : P|q.1^2+q.2^2≤r^2} K)
    (hOr : ∀ q : P,q.1^2+q.2^2<r^2→0≤(fderiv ℝ v q).det)
    (hBoundary : ∀ q : P,q.1^2+q.2^2=r^2→u q=ι (v q)) :
    let γ : ℝ→M := fun t=>u (r*Real.cos (2*Real.pi*t-Real.pi),r*Real.sin (2*Real.pi*t-Real.pi))
    (∫ t in (0:ℝ)..1,Form.eval₁ α (γ t) (mfderiv IR IE γ t (1:ℝ))) =
    ∫ q in v '' {q : P|q.1^2+q.2^2<r^2},
      Form.eval₂ (Form.exteriorDerivative α) (ι q) (mfderiv IP IE ι q (1,0))
        (mfderiv IP IE ι q (0,1)) ∂volume := by
  have h := (actual_native_characteristic_disk_signed_action_bound α hα u ι hV hι hK hKV
    v hU hv r hr hD hIm hInj hBoundary).2 hOr
  refine h.trans (setIntegral_congr_fun (native_round_piece_image_measurable v hU hv r hD hInj) ?_)
  rintro q ⟨z,hz,rfl⟩
  exact native_actual_characteristic_surface_density α hα ι hV hι _ (hKV (hIm (native_hofer_round_disk_subset_closed r hz)))

theorem actual_fixed_characteristic_unit_disk_family_uniform_hofer_raw
    {I : Type*} (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (ι : P→M) {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V)
    (hFixed : {q : P|q.1^2+q.2^2≤1}⊆V)
    (u : I→P→M) (a : I→P→ℝ) (v : I→P→P) (U : I→Set P)
    (r b : I→ℝ) (hr : ∀ i,0<r i) (hU : ∀ i,IsOpen (U i))
    (hSource : ∀ i,{q : P|q.1^2+q.2^2≤(r i)^2}⊆U i)
    (hu : ∀ i,ContMDiffOn IP IE ∞ (u i) (U i))
    (ha : ∀ i,ContDiffOn ℝ ∞ (a i) (U i))
    (hv : ∀ i,ContDiffOn ℝ ∞ (v i) (U i))
    (hCR : ∀ i q,q.1^2+q.2^2<(r i)^2→CylindricalCRAt α R (J (u i q)) (u i) (a i) q)
    (hHeight : ∀ i q,q.1^2+q.2^2=(r i)^2→a i q=b i)
    (hInj : ∀ i,InjOn (v i) {q : P|q.1^2+q.2^2<(r i)^2})
    (hIm : ∀ i,MapsTo (v i) {q : P|q.1^2+q.2^2≤(r i)^2} {q : P|q.1^2+q.2^2≤1})
    (hBoundary : ∀ i q,q.1^2+q.2^2=(r i)^2→u i q=ι (v i q)) :
    let C : ℝ := ∫ q in {q : P|q.1^2+q.2^2≤1},
      |Form.eval₂ (Form.exteriorDerivative α) (ι q)
        (mfderiv IP IE ι q (1,0)) (mfderiv IP IE ι q (0,1))| ∂volume
    0≤C ∧ ENNReal.ofReal C<(∞:ℝ≥0∞) ∧
    ∀ i,
      let γ : ℝ→M := fun t=>u i (r i*Real.cos (2*Real.pi*t-Real.pi),r i*Real.sin (2*Real.pi*t-Real.pi))
      let A : ℝ := ∫ t in (0:ℝ)..1,Form.eval₁ α (γ t) (mfderiv IR IE γ t (1:ℝ))
      let G := actualOpenDomainHoferEnergy α (u i) (a i) {q : P|q.1^2+q.2^2<(r i)^2}
      0≤A ∧ |A|≤C ∧ G=ENNReal.ofReal A ∧ G≤ENNReal.ofReal C := by
  have hK : IsCompact {q : P|q.1^2+q.2^2≤1} := by
    have h := native_hofer_round_closed_disk_isCompact (r:=1) (by norm_num)
    simpa only [nativeHoferRoundClosedDisk,nativeHoferRadiusSq,one_pow] using h
  have hB := actual_native_fixed_characteristic_disk_family_hofer_budget α hα R hR J hJ ι hV hι
    hK hFixed u a v U r b hr hU hSource hu ha hv hCR hHeight hInj hIm hBoundary
  have hC := native_fixed_characteristic_contact_area_is_true_dalpha α hα ι hV hι hK hFixed
  dsimp only at hB ⊢
  rw [hC] at hB
  exact hB

#print axioms actual_oriented_fixed_surface_image_signed_boundary_raw
#print axioms actual_fixed_characteristic_unit_disk_family_uniform_hofer_raw
end CannasHarness.Smooth.Audit
