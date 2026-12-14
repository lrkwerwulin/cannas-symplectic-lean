import CannasHarness.Chapter11HoferNativeCayleyWindowKernelTails
import CannasHarness.Chapter11HoferNativeBishopOriginalCircleContactMeasure

/-! A fixed continuous test in the original physical circle captures
the moving Cayley weight up to a concrete error. This does not
assume any large-scale limit at a fixed original ball boundary. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "rad" => nativeHoferEuclideanRadius

def nativeHoferPhysicalAtomTest (p : P) (δ : ℝ) (y : P) : ℝ :=
  max 0 (1-dist y p/δ)

theorem native_hofer_physical_atom_test_data (p : P) {δ : ℝ} (hδ : 0<δ) :
    Continuous (nativeHoferPhysicalAtomTest p δ) ∧
    (∀ y,0≤nativeHoferPhysicalAtomTest p δ y ∧ nativeHoferPhysicalAtomTest p δ y≤1 ∧
      1-nativeHoferPhysicalAtomTest p δ y≤dist y p/δ) := by
  refine ⟨continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const _)),?_⟩
  intro y
  change 0≤max 0 (1-dist y p/δ) ∧ max 0 (1-dist y p/δ)≤1 ∧
    1-max 0 (1-dist y p/δ)≤dist y p/δ
  exact ⟨le_max_left _ _,max_le zero_le_one (by linarith [div_nonneg (dist_nonneg (x:=y) (y:=p)) hδ.le]),
    by linarith only [le_max_right 0 (1-dist y p/δ)]⟩

theorem native_hofer_moving_Cayley_window_escaping_physical_test_bound
    {r ρ R δ : ℝ} (hr : 0<r) (hρ : 0<ρ) (hR : 0<R) (hδ : 0<δ)
    {q : ℂ} (hq : ‖q‖=1) (hSmall : nativeCayleyScale r ρ*R<1)
    (p z : P) (hz : z.1≤0) :
    let T := nativeCayleyDiskChart r ρ q
    let w := nativeHoferOriginalCayleyHarmonicWindow r ρ q R (T z)
    0≤w ∧ w≤1 ∧
    (1-nativeHoferPhysicalAtomTest p δ (T z))*w≤(2*ρ*R+dist (T 0) p)/δ := by
  let T := nativeCayleyDiskChart r ρ q
  let φ := nativeHoferCayleyHarmonicWindow R z
  have hEq : nativeHoferOriginalCayleyHarmonicWindow r ρ q R (T z)=φ :=
    native_hofer_original_cayley_window_exact_pullback hr hρ hR hq hSmall z hz
  obtain ⟨h₀,h₁⟩ := native_hofer_cayley_harmonic_window_bounds hR z hz
  have hA : φ*‖z‖≤R := by
    by_cases he : ‖z‖=0
    · rw [he,mul_zero]
      exact hR.le
    · have hn : 0<‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
      exact (le_div_iff₀ hn).mp (native_hofer_cayley_harmonic_window_decay hR z hz hn le_rfl)
  have hc : rad z≤2*‖z‖ := by
    simpa only [nativeHoferEuclideanRadius,dist_zero_right,map_zero,sub_zero] using
      (native_hofer_original_product_and_complex_chord_bounds z (0:P)).2
  have hxy : dist (T z) (T 0)≤rad (T z-T 0) := by
    simpa only [nativeHoferEuclideanRadius,map_sub] using
      (native_hofer_original_product_and_complex_chord_bounds (T z) (T 0)).1
  have hs := native_hofer_Cayley_original_distance_le_rescaled hr hρ q hq
    (w:=(0:P)) hz (by exact le_rfl)
  have hMove : dist (T z) (T 0)≤ρ*(2*‖z‖) :=
    hxy.trans ((show rad (T z-T 0)≤ρ*rad z by simpa only [sub_zero] using hs).trans
      (mul_le_mul_of_nonneg_left hc hρ.le))
  have hχ := (native_hofer_physical_atom_test_data p hδ).2 (T z)
  have hDist : dist (T z) p≤ρ*(2*‖z‖)+dist (T 0) p :=
    (dist_triangle (T z) (T 0) p).trans (add_le_add hMove le_rfl)
  change 0≤nativeHoferOriginalCayleyHarmonicWindow r ρ q R (T z) ∧
    nativeHoferOriginalCayleyHarmonicWindow r ρ q R (T z)≤1 ∧ _
  rw [hEq]
  refine ⟨h₀,h₁,?_⟩
  calc
    _≤(dist (T z) p/δ)*φ := mul_le_mul_of_nonneg_right hχ.2.2 h₀
    _≤((ρ*(2*‖z‖)+dist (T 0) p)/δ)*φ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hDist hδ.le) h₀
    _=(2*ρ*(φ*‖z‖)+dist (T 0) p*φ)/δ := by ring
    _≤(2*ρ*R+dist (T 0) p)/δ :=
      div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
        ((mul_le_mul_of_nonneg_left h₁ dist_nonneg).trans_eq (mul_one _))) hδ.le

local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_moving_Cayley_window_source_ae
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (b p : P) {ρ R δ : ℝ} (hρ : 0<ρ) (hR : 0<R) (hδ : 0<δ)
    (hSmall : nativeCayleyScale r ρ*R<1) (n : ℕ) :
    let q := nativeCayleyRadialDir b
    let T := nativeCayleyDiskChart r ρ q
    let μ := nativeHoferOriginalCircleContactMeasure α (F.projection n) (nativeHoferOriginalCayleySeamArc r ρ q)
    let f := nativeHoferOriginalCayleyHarmonicWindow r ρ q R
    ∀ᵐ x ∂μ,0≤f x ∧ f x≤1 ∧
      (1-nativeHoferPhysicalAtomTest p δ x)*f x≤(2*ρ*R+dist (T 0) p)/δ := by
  let q := nativeCayleyRadialDir b
  let T := nativeCayleyDiskChart r ρ q
  let e := nativeHoferOriginalCayleySeamArc r ρ q
  let f := nativeHoferOriginalCayleyHarmonicWindow r ρ q R
  let P₀ := fun x=>0≤f x ∧ f x≤1 ∧
    (1-nativeHoferPhysicalAtomTest p δ x)*f x≤(2*ρ*R+dist (T 0) p)/δ
  let Q₀ := (volume : Measure ℝ).withDensity
    (fun t=>ENNReal.ofReal (nativeHoferOriginalArcContactDensity α (F.projection n) e t))
  have he : Continuous e := (actual_native_bishop_original_circle_contact_density
    F hr hα hX hJJ hPos n b hρ).1
  have hf : Continuous f :=
    (native_hofer_original_cayley_window_continuous_harmonic_data hr hρ hR (native_cayley_radial_dir_unit b) hSmall).1
  have hχ := (native_hofer_physical_atom_test_data p hδ).1
  have hMeas : MeasurableSet {x | P₀ x} := by
    change MeasurableSet ({x | 0≤f x}∩({x | f x≤1}∩
      {x | (1-nativeHoferPhysicalAtomTest p δ x)*f x≤(2*ρ*R+dist (T 0) p)/δ}))
    exact (measurableSet_le measurable_const hf.measurable).inter ((measurableSet_le hf.measurable measurable_const).inter
      (measurableSet_le ((continuous_const.sub hχ).mul hf).measurable measurable_const))
  change ∀ᵐ x ∂Q₀.map e,P₀ x
  rw [ae_map_iff he.measurable.aemeasurable hMeas]
  exact Eventually.of_forall fun t=>
    native_hofer_moving_Cayley_window_escaping_physical_test_bound hr hρ hR hδ
      (native_cayley_radial_dir_unit b) hSmall p ((0,t):P) le_rfl

#print axioms native_hofer_physical_atom_test_data
#print axioms native_hofer_moving_Cayley_window_escaping_physical_test_bound
#print axioms actual_native_bishop_moving_Cayley_window_source_ae
end CannasHarness.Smooth.Ch11HoferNativeBubble
