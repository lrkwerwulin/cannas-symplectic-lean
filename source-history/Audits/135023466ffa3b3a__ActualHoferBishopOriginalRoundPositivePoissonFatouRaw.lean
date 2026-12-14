import CannasHarness.Chapter11HoferNativeBishopNormalPoissonFatou

/-! Independent literal audit: the same original disk, literal
Euclidean radial poles, actual signed spot derivative, and the
actual horizontal density on product Lebesgue measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 28000000
set_option synthInstance.maxHeartbeats 1750000
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Manifold
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
open Ch11HoferNativeBoundary
namespace ActualHoferBishopOriginalRoundPositivePoissonFatouRaw
local notation "P" => ℝ×ℝ

theorem actual_outside_kernel_on_true_round_disk_and_normalized_circle
    {r : ℝ} (hr : 0<r) (p : P) (hp : p∈nativeRoundBoundary r) (n : ℕ) :
    let Z := ((1+((n:ℝ)+1)⁻¹:ℝ):ℂ)*Complex.equivRealProdCLM.symm p
    let V : Set P := {y|Z-Complex.equivRealProdCLM.symm y≠0}
    let w y := ((Z+Complex.equivRealProdCLM.symm y)/(Z-Complex.equivRealProdCLM.symm y)).re
    r<‖Z‖ ∧ IsOpen V ∧ nativeHoferRoundClosedDisk r⊆V ∧ ContDiffOn ℝ ∞ w V ∧
      (∀ y∈V,fderiv ℝ (fun q=>fderiv ℝ w q (1,0)) y (1,0)+
        fderiv ℝ (fun q=>fderiv ℝ w q (0,1)) y (0,1)=0) ∧
      (∫ t in (0:ℝ)..1,w (nativeHoferCircle r t))=1 := by
  let Z := nativeHoferExteriorRadialPole p n
  have hZ := native_hofer_exterior_radial_pole_is_strictly_outside hr hp n
  exact ⟨hZ,native_hofer_exterior_pole_domain_open Z,
    native_hofer_exterior_pole_avoids_closed_disk hr hZ,native_hofer_exterior_disk_test_smooth Z,
    native_hofer_exterior_disk_test_true_laplacian_zero Z,
    native_hofer_exterior_disk_kernel_one_turn_mass hr hZ⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,P)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_original_native_Fatou_normal_trace_has_integrable_positive_weight
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (m : ℕ) (p : P) (hp : p∈nativeRoundBoundary r) :
    let f y := let x := F.projection m y
               let v := reebProjection α X x (mfderiv IP IE (F.projection m) y (1,0))
               Form.eval₂ (Form.exteriorDerivative α) x v (J x v)
    let W y := (r^2-(y.1^2+y.2^2))/((2*Real.pi)*r*
      ((y.1-p.1)^2+(y.2-p.2)^2))*f y
    let D := fderiv ℝ (F.height m) p (r⁻¹ • p)
    IntegrableOn W (nativeHoferRoundDisk r) (volume.prod volume) ∧
      (∫ y in nativeHoferRoundDisk r,W y ∂(volume.prod volume))≤D ∧ 0≤D := by
  exact actual_native_bishop_original_disk_outward_poisson_fatou_lower F hr hα hX hJ m p hp

theorem actual_original_same_Cayley_seam_scale_needs_mass_but_not_assumed_representation
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ) (n : ℕ) (z : P) (hz : z.1=0)
    {c cap ε : ℝ} (hc : 0<c) (hC : 0<cap) (hε : 0<ε) :
    let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
    let p := T z
    let a := F.height n
    let f y := let x := F.projection n y
               let v := reebProjection α X x (mfderiv IP IE (F.projection n) y (1,0))
               Form.eval₂ (Form.exteriorDerivative α) x v (J x v)
    let V := {y∈nativeHoferRoundDisk r|‖Complex.equivRealProdCLM.symm (y-p)‖≤cap*ρ n ∧
      c*ρ n≤r-‖Complex.equivRealProdCLM.symm y‖}
    let jet := fderiv ℝ a p (r⁻¹ • p)
    let scaled := fderiv ℝ (fun w=>a (T w)-(F.boundaryHeight n-height)) z (1,0)
    let β := (c*ε)/(2*Real.pi*cap^2)
    ε≤(∫ y in V,f y ∂(volume.prod volume)) →
      β/(ρ n)≤jet ∧ β/(1+(ρ n/(2*r)*z.2)^2)≤scaled ∧
      ∀ B : ℝ,|ρ n/(2*r)*z.2|≤B→0<β/(1+B^2) ∧ β/(1+B^2)≤scaled := by
  exact actual_native_bishop_Cayley_original_mass_gives_outward_gap_unconditional_kernel
    F hr hα hX hJ b ρ hρ height n z hz hc hC hε

#print axioms actual_outside_kernel_on_true_round_disk_and_normalized_circle
#print axioms actual_original_native_Fatou_normal_trace_has_integrable_positive_weight
#print axioms actual_original_same_Cayley_seam_scale_needs_mass_but_not_assumed_representation
end ActualHoferBishopOriginalRoundPositivePoissonFatouRaw
