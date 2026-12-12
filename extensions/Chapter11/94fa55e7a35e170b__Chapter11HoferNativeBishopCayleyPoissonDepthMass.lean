import CannasHarness.Chapter11HoferNativeBishopOriginalDiskPoisson

/-! At the actual Cayley seam a fixed amount of horizontal area
in an original annular-depth block gives inverse-scale growth
of the original outward slope and a fixed positive normalized
slope. The true Dirichlet normal representation and the area
concentration are explicit hypotheses, not existence results. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Filter Function Manifold MeasureTheory
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "k" => nativeHoferTurn
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

/-- It suffices to have the lower-bound half of the Dirichlet
representation. Its actual density is the literal horizontal
dα area in the original Bishop family, not an abstract source. -/
theorem actual_native_bishop_Cayley_original_depth_mass_gives_outward_gap
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ) (n : ℕ) (z : P) (hz : z.1=0)
    {c cap ε : ℝ} (hc : 0<c) (hC : 0<cap) (hε : 0<ε) :
    let p := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z
    let f := nativeHalfHorizontalDensity α X (fun q v=>J q v) (F.projection n)
    let g := fun y=>nativeHoferRoundBoundaryPoissonWeight r p y*f y
    let A := fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height n) z domainS
    let D := nativeHoferOriginalOutwardHeightJet r (F.height n) p
    let lower := (c*ε)/(k*cap^2)
    IntegrableOn g (nativeHoferRoundDisk r) volume →
    (∫ y in nativeHoferRoundDisk r,g y ∂volume)≤D →
    ε≤(∫ y in nativeHoferRoundSeamConcentrationBlock r (ρ n) c cap p,f y ∂volume) →
    lower/(ρ n)≤D ∧
      lower/(1+(nativeCayleyScale r (ρ n)*z.2)^2)≤A ∧
      ∀ B : ℝ,|nativeCayleyScale r (ρ n)*z.2|≤B→0<lower/(1+B^2) ∧ lower/(1+B^2)≤A := by
  dsimp only
  let p := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) z
  let f := nativeHalfHorizontalDensity α X (fun q v=>J q v) (F.projection n)
  let g := fun y=>nativeHoferRoundBoundaryPoissonWeight r p y*f y
  let A := fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height n) z domainS
  let D := nativeHoferOriginalOutwardHeightJet r (F.height n) p
  let L := (c*ε)/(k*cap^2)
  let s := nativeCayleyScale r (ρ n)*z.2
  let d := 1+s^2
  have hP : p∈nativeRoundBoundary r := (actual_native_Cayley_seam_first_axis_is_positive_outward_unit
    hr (hρ n) (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit (b n)) z hz).1
  obtain ⟨hF,hF0⟩ := actual_native_bishop_original_disk_horizontal_integrable_nonnegative
    F hr hα hX hJ n
  change IntegrableOn g (nativeHoferRoundDisk r) volume →
    (∫ y in nativeHoferRoundDisk r,g y ∂volume)≤D →
    ε≤(∫ y in nativeHoferRoundSeamConcentrationBlock r (ρ n) c cap p,f y ∂volume) →
    L/(ρ n)≤D ∧ L/d≤A ∧ ∀ B : ℝ,|s|≤B→0<L/(1+B^2) ∧ L/(1+B^2)≤A
  intro hG hRep hMass
  have hLD : L/(ρ n)≤D :=
    (native_hofer_round_boundary_weighted_integral_lower_from_block_mass hr (hρ n)
      hc hC hP f hF hG hF0 hMass).trans hRep
  have hd : 0<d := by dsimp only [d]; positivity
  have hL : 0<L := div_pos (mul_pos hc hε) (mul_pos native_hofer_turn_pos (sq_pos_of_pos hC))
  have hA : A=(ρ n/d)*D := actual_native_bishop_Cayley_seam_original_outward_height_scale F hr b ρ hρ
    height n z hz
  have hLA : L/d≤A := calc
    _=(ρ n/d)*(L/(ρ n)) := by field_simp [(hρ n).ne',hd.ne']
    _≤(ρ n/d)*D := mul_le_mul_of_nonneg_left hLD (div_pos (hρ n) hd).le
    _=A := hA.symm
  refine ⟨hLD,hLA,?_⟩
  intro B hB
  have hB0 : 0≤B := (abs_nonneg s).trans hB
  have hSq : s^2≤B^2 := by
    rw [←sq_abs s]
    exact (sq_le_sq₀ (abs_nonneg s) hB0).mpr hB
  have hDenLe : d≤1+B^2 := by dsimp [d]; linarith only [hSq]
  exact ⟨div_pos hL (by positivity),(div_le_div_of_nonneg_left hL.le hd hDenLe).trans hLA⟩

#print axioms actual_native_bishop_Cayley_original_depth_mass_gives_outward_gap
end CannasHarness.Smooth.Ch11HoferNativeBoundary
