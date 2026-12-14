import CannasHarness.Chapter11HoferNativeBishopFixedLeftMassDominated
import CannasHarness.Chapter11HoferNativeC1PositiveHorizontalPatch
import CannasHarness.Chapter11HoferNativeBishopNormalPoissonFatou

/-! A positive actual interior limit horizontal density feeds the
genuine original scaled depth block about the fixed source seam
origin. The signed disk Poisson lower bound then enforces strictly
positive actual normalized original height slope. No C1 at that
seam or regularity of its filling limit is a premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21500000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "rad" => nativeHoferEuclideanRadius
local notation "left" => nativeHoferCROpenLeft

theorem native_hofer_positive_open_left_density_has_true_compact_positive_patch
    (g : P→ℝ) (hg : ContinuousOn g left) (x : P) (hx : x∈left) (hPos : 0<g x) :
    ∃ (W : Set P) (δ R : ℝ),
      IsCompact W ∧ W⊆left ∧ 0<δ ∧ 0<R ∧
      (∀ z∈W,δ≤ -z.1 ∧ rad z≤R) ∧
      0<(∫⁻ z in W,ENNReal.ofReal (g z) ∂volume) := by
  obtain ⟨S,hS,_hSleft,hMass,δ,R,_cap,hδ,hR,_hcap,hDepth,hRad,_hNear⟩ :=
    native_hofer_actual_positive_left_patch_with_fixed_depth_and_euclidean_budgets
      native_hofer_CR_open_left_isOpen x (0:P) hx hx g hg hPos
  let W := closure S
  have hCl : IsClosed {z : P|δ≤ -z.1} := isClosed_le continuous_const continuous_fst.neg
  have hCd : W⊆{z : P|δ≤ -z.1} := closure_minimal hDepth hCl
  have hCb : W⊆{z : P|rad z≤R} :=
    closure_minimal hRad (isClosed_le native_hofer_euclidean_radius_continuous continuous_const)
  have hSphere : W⊆closedBall (0:P) R := by
    intro z hz
    have hk : ‖z‖≤rad z := by
      simpa only [nativeHoferEuclideanRadius,dist_zero_right,map_zero,sub_zero] using
        (native_hofer_original_product_and_complex_chord_bounds z (0:P)).1
    exact mem_closedBall_zero_iff.mpr (hk.trans (hCb hz))
  have hK : IsCompact W := (isCompact_closedBall (0:P) R).of_isClosed_subset isClosed_closure hSphere
  have hL : W⊆left := fun z hz=>show z.1<0 by linarith only [hδ,show δ≤ -z.1 from hCd hz]
  exact ⟨W,δ,R,hK,hL,hδ,hR,fun z hz=>⟨hCd hz,hCb hz⟩,
    hMass.trans_le (lintegral_mono_set subset_closure)⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_true_positive_open_left_horizontal_limit_forces_origin_slope
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (hr : 0<r) (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (hScale : Tendsto ρ atTop (𝓝 0)) (height : ℝ)
    {B : ℝ} (hB : 0≤B)
    (hCap : ∀ n y,y∈nativeHoferRoundDisk r→|nativeHoferBishopOriginalHorizontal F n y|≤B/(ρ n)^2)
    (g : P→ℝ) (hg : ContinuousOn g left)
    (hPoint : ∀ z∈left,
      Tendsto (fun n=>nativeHoferBishopSameCayleyUnitDensity F b ρ height n z) atTop (𝓝 (g z)))
    (x : P) (hx : x∈left) (hPositive : 0<g x) :
    ∃ η>0,∀ᶠ n in atTop,
      let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
      η≤fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height n) (0:P) domainS ∧
      η/(ρ n)≤nativeHoferOriginalOutwardHeightJet r (F.height n) (T 0) := by
  obtain ⟨W,δ,R,hW,hL,hδ,hR,hBound,hMass⟩ :=
    native_hofer_positive_open_left_density_has_true_compact_positive_patch g hg x hx hPositive
  have hD := actual_native_bishop_Cayley_fixed_left_unit_mass_tends_by_original_density_cap
    F hr hα hX b ρ hρ height hB hCap hW hL g (fun z hz=>hPoint z (hL hz))
  obtain ⟨ε,_,hεPos,hεL⟩ := ENNReal.lt_iff_exists_real_btwn.mp hMass
  have hε : 0<ε := ENNReal.ofReal_pos.mp hεPos
  have hScaleR : Tendsto (fun n=>ρ n*R) atTop (𝓝 0) := by simpa only [zero_mul] using hScale.mul_const R
  have hSmall : ∀ᶠ n in atTop,ρ n*R≤2*r :=
    (hScaleR.eventually (Iio_mem_nhds (by positivity : 0<2*r))).mono (fun _ hn=>hn.le)
  let η := ((δ/4)*ε)/(nativeHoferTurn*R^2)
  have hδ4 : 0<δ/4 := by positivity
  have hη : 0<η := div_pos (mul_pos hδ4 hε) (mul_pos native_hofer_turn_pos (sq_pos_of_pos hR))
  refine ⟨η,hη,?_⟩
  filter_upwards [hSmall,hD.eventually (Ioi_mem_nhds hεL)] with n hN hn
  have hMassN := actual_native_bishop_Cayley_patch_mass_lower_in_original_near_depth_block
    F hr hα hX hPos b ρ hρ height n hδ hN (show (0:P).1=0 from rfl) hW.isClosed.measurableSet
    (fun z hz=>(hBound z hz).1) (fun z hz=>(hBound z hz).2)
    (fun z hz=>by simpa only [sub_zero] using (hBound z hz).2) ε hn.le
  have hOut := actual_native_bishop_Cayley_original_mass_gives_outward_gap_unconditional_kernel
    F hr hα hX hPos b ρ hρ height n (0:P) rfl hδ4 hR hε hMassN
  refine ⟨?_,hOut.1⟩
  have hS := hOut.2.1
  change η/(1+(nativeCayleyScale r (ρ n)*((0:P).2))^2)≤_ at hS
  simpa only [Prod.snd_zero,mul_zero,zero_pow (show (2:ℕ)≠0 by decide),add_zero,div_one] using hS

#print axioms native_hofer_positive_open_left_density_has_true_compact_positive_patch
#print axioms actual_native_bishop_true_positive_open_left_horizontal_limit_forces_origin_slope
end CannasHarness.Smooth.Ch11HoferNativeBubble
