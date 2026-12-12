import CannasHarness.Chapter11HoferNativeBishopCayleyPoissonDepthMass
import CannasHarness.Chapter11HoferNativeRoundDiskLogGreenTrace
import CannasHarness.Chapter11HoferNativeRoundDiskDirichletGreen

/-! Independent literal checks for the actual same original ball,
Euclidean depth, coefficients, signed outward derivative and
Cayley normal axis. No new geometric family is defined. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000000
set_option synthInstance.maxHeartbeats 1600000
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
open Ch11HoferNativeBoundary
namespace ActualHoferBishopCayleyRoundDepthMassRaw
local notation "P" => ℝ×ℝ

theorem actual_round_kernel_is_outward_log_derivative_and_inverse_scale
    {r ρ c cap : ℝ} (hr : 0<r) (hρ : 0<ρ) (hc : 0<c) (hC : 0<cap) {p y : P}
    (hp : p∈nativeRoundBoundary r) (hy : y∈nativeHoferRoundDisk r)
    (hNear : ‖Complex.equivRealProdCLM.symm (y-p)‖≤cap*ρ)
    (hDeep : c*ρ≤r-‖Complex.equivRealProdCLM.symm y‖) :
    let v := (r^2-(y.1^2+y.2^2))/((2*Real.pi)*r*
      ((y.1-p.1)^2+(y.2-p.2)^2))
    HasDerivAt (fun t : ℝ=>nativeHoferRoundLogDirichletKernel r (p+t • (r⁻¹ • p)) y) v 0 ∧
      (c/(2*Real.pi*cap^2))/ρ≤v := by
  exact ⟨native_hofer_round_log_dirichlet_true_outward_derivative hr hp hy,
    native_hofer_round_boundary_poisson_weight_inverse_scale hr hρ hc hC hp ⟨hy,hNear,hDeep⟩⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,P)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_same_Bishop_raw_jet_inequalities_from_stated_green_bound
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ) (n : ℕ) (z : P) (hz : z.1=0)
    {c cap ε : ℝ} (hc : 0<c) (hC : 0<cap) (hε : 0<ε) :
    let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
    let p := T z
    let h := F.height n
    let f y := let x := F.projection n y
               let v := reebProjection α X x (mfderiv IP IE (F.projection n) y (1,0))
               Form.eval₂ (Form.exteriorDerivative α) x v (J x v)
    let g y := (r^2-(y.1^2+y.2^2))/(2*Real.pi*r*
      ((y.1-p.1)^2+(y.2-p.2)^2))*f y
    let R := {y∈nativeHoferRoundDisk r|‖Complex.equivRealProdCLM.symm (y-p)‖≤cap*ρ n ∧
      c*ρ n≤r-‖Complex.equivRealProdCLM.symm y‖}
    let jet := fderiv ℝ h p (r⁻¹ • p)
    let scaled := fderiv ℝ (fun w=>h (T w)-(F.boundaryHeight n-height)) z (1,0)
    let β := (c*ε)/(2*Real.pi*cap^2)
    (∀ y∈nativeHoferRoundDisk r,nativeCylinderLaplacian h y=f y) ∧
    (IntegrableOn g (nativeHoferRoundDisk r) volume →
      (∫ y in nativeHoferRoundDisk r,g y ∂volume)≤jet →
      ε≤(∫ y in R,f y ∂volume) →
      β/(ρ n)≤jet ∧ β/(1+(ρ n/(2*r)*z.2)^2)≤scaled ∧
      ∀ B : ℝ,|ρ n/(2*r)*z.2|≤B→0<β/(1+B^2) ∧ β/(1+B^2)≤scaled) := by
  exact ⟨fun y hy=>actual_native_bishop_original_disk_laplacian_eq_horizontal F hα hX n y hy,
    actual_native_bishop_Cayley_original_depth_mass_gives_outward_gap F hr hα hX hJ b ρ hρ
      height n z hz hc hC hε⟩

theorem actual_original_round_green_test_is_native_product_integral
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X) (n : ℕ)
    (w : P→ℝ) (hw : ContDiffOn ℝ ∞ w (F.neighborhood n))
    (hH : ∀ y∈nativeHoferRoundDisk r,
      fderiv ℝ (fun p=>fderiv ℝ w p (1,0)) y (1,0)+
        fderiv ℝ (fun p=>fderiv ℝ w p (0,1)) y (0,1)=0) :
    (∫ y in nativeHoferRoundDisk r,w y * nativeCylinderLaplacian (F.height n) y
        ∂(volume.prod volume))=
      (2*Real.pi*r)*(∫ t in (0:ℝ)..1,w (nativeHoferCircle r t)*
        fderiv ℝ (F.height n) (nativeHoferCircle r t) (r⁻¹ • nativeHoferCircle r t)) := by
  have h := (actual_native_bishop_round_disk_dirichlet_green_for_smooth_harmonic_test
    F hr hα hX n w (F.isOpen_neighborhood n) (F.roundClosed_subset n) hw hH).2
  change (∫ y in nativeHoferRoundDisk r,w y * nativeCylinderLaplacian (F.height n) y ∂volume)=_
  calc
    _=∫ y in nativeHoferRoundDisk r,
        w y*nativeHalfHorizontalDensity α X (fun p v=>J p v) (F.projection n) y ∂volume := by
      apply setIntegral_congr_fun (native_hofer_round_disk_isOpen r).measurableSet
      intro y hy
      change w y*nativeCylinderLaplacian (F.height n) y=
        w y*nativeHalfHorizontalDensity α X (fun p v=>J p v) (F.projection n) y
      rw [actual_native_bishop_original_disk_laplacian_eq_horizontal F hα hX n y hy]
    _=_ := h

#print axioms actual_round_kernel_is_outward_log_derivative_and_inverse_scale
#print axioms actual_same_Bishop_raw_jet_inequalities_from_stated_green_bound
#print axioms actual_original_round_green_test_is_native_product_integral
end ActualHoferBishopCayleyRoundDepthMassRaw
