import CannasHarness.Chapter11HoferNativeOriginalShallowStripVolume
import CannasHarness.Chapter11HoferNativeOriginalHarmonicBoundaryAreaPairing

/-! In an actual original moving window, the true integrable horizontal
density can lose at most an explicitly bounded mass in the genuinely
shallow strip. The complementary mass is literally on points at a
positive inward radial distance in the original round disk. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_original_shallow_horizontal_mass_and_inward_complement
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ) {p : P} (hp : p∈nativeRoundBoundary r)
    {ρ w δ B : ℝ} (hρ : 0<ρ) (hw : 0≤w) (hwR : w*ρ≤r/4) (hδ : 0≤δ) (hB : 0≤B)
    (hCap : ∀ x∈nativeHoferRoundDisk r,
      |nativeHalfHorizontalDensity α X (fun y v=>J y v) (F.projection n) x|≤B/ρ^2) :
    let T := ball p (w*ρ)∩nativeHoferRoundDisk r
    let H := nativeHalfHorizontalDensity α X (fun y v=>J y v) (F.projection n)
    (∫ x in nativeHoferOriginalNearShallow r (w*ρ) (δ*ρ) p,H x)≤16*w*δ*B ∧
      (∫ x in T,H x)-16*w*δ*B≤
        ∫ x in T∩{y | δ*ρ≤nativeHoferOriginalInwardDepth r y},H x := by
  let T := ball p (w*ρ)∩nativeHoferRoundDisk r
  let H := nativeHalfHorizontalDensity α X (fun y v=>J y v) (F.projection n)
  let U := nativeHoferOriginalNearShallow r (w*ρ) (δ*ρ) p
  let c := (16*(w*ρ)*(δ*ρ))
  have hC : 0≤c := by dsimp only [c]; positivity
  have hSub : U⊆T := inter_subset_left
  have hM : MeasurableSet U := native_hofer_original_near_shallow_measurable r (w*ρ) (δ*ρ) p
  have hVol : (volume : Measure P) U≤ENNReal.ofReal c :=
    native_hofer_original_near_shallow_volume_le hr hwR (mul_nonneg hδ hρ.le) hp
  have hFin : (volume : Measure P) U≠(⊤ : ℝ≥0∞) := (hVol.trans_lt ENNReal.ofReal_lt_top).ne
  have hVolReal : (volume : Measure P).real U≤c := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hVol
    rwa [ENNReal.toReal_ofReal hC] at hh
  obtain ⟨hI,_⟩ := actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hPos n
  have hIT : IntegrableOn H T := hI.mono_set inter_subset_right
  have hIU : IntegrableOn H U := hIT.mono_set hSub
  have hNon : 0≤B/ρ^2 := by positivity
  have hIConst : IntegrableOn (fun _ : P=>B/ρ^2) U volume := integrableOn_const hFin
  have hUpper' : (∫ x in U,H x)≤(B/ρ^2)*(volume : Measure P).real U := by
    have hh := setIntegral_mono_on hIU hIConst hM
      (fun x hx=>(le_abs_self (H x)).trans (hCap x (hSub hx).2))
    rwa [setIntegral_const,smul_eq_mul,mul_comm] at hh
  have hCell : (B/ρ^2)*c=16*w*δ*B := by
    dsimp only [c]
    field_simp [hρ.ne']
  have hUpper : (∫ x in U,H x)≤16*w*δ*B :=
    hUpper'.trans ((mul_le_mul_of_nonneg_left hVolReal hNon).trans_eq hCell)
  have hSplit : T \ U=T∩{y | δ*ρ≤nativeHoferOriginalInwardDepth r y} := by
    ext y
    constructor
    · rintro ⟨hy,hn⟩
      refine ⟨hy,?_⟩
      change δ*ρ≤nativeHoferOriginalInwardDepth r y
      exact le_of_not_gt (fun ht=>hn (show y∈U from ⟨hy,ht⟩))
    · rintro ⟨hy,hz⟩
      refine ⟨hy,?_⟩
      change δ*ρ≤nativeHoferOriginalInwardDepth r y at hz
      intro hu
      exact (not_lt_of_ge hz) (show nativeHoferOriginalInwardDepth r y<δ*ρ from hu.2)
  refine ⟨hUpper,?_⟩
  change (∫ x in T,H x)-16*w*δ*B≤∫ x in T∩{y | δ*ρ≤nativeHoferOriginalInwardDepth r y},H x
  rw [←hSplit,setIntegral_sdiff hM hIT hSub]
  linarith

#print axioms actual_native_bishop_original_shallow_horizontal_mass_and_inward_complement
end CannasHarness.Smooth.Ch11HoferNativeBubble

