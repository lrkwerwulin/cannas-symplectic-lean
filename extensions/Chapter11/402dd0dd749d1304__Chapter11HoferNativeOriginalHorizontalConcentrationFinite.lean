import CannasHarness.Chapter11HoferNativeOriginalHorizontalConcentrationUpper

/-! The exact concentration threshold on the original source circle,
with respect to the same one true weak boundary-action limit. No weak
limit of the original horizontal measures is needed. Distinct source
points at any fixed positive threshold have a finite sharp budget. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

def nativeHoferOriginalHorizontalConcentratesAtLeast
    (r : ℝ) (H : ℕ→P→ℝ) (p : P) (s : ℝ) : Prop :=
  ∀ δ>0,∀ q<s,∀ᶠ n in atTop,q<∫ x in ball p δ∩nativeHoferRoundDisk r,H n x

theorem native_hofer_finite_original_source_atom_mass_budget
    (ν : Measure P) [IsFiniteMeasure ν] {C : ℝ} (hC : 0≤C)
    (hCap : ν univ≤ENNReal.ofReal C) (T : Finset P) :
    (∑ p∈T,ν.real {p})≤C := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCap
  rw [ENNReal.toReal_ofReal hC] at h
  rw [sum_measureReal_singleton]
  exact (measureReal_mono (subset_univ _)).trans h

theorem native_hofer_original_source_circle_atoms_at_fixed_positive_threshold_finite
    (ν : Measure P) [IsFiniteMeasure ν] {C r s : ℝ} (hC : 0≤C)
    (hCap : ν univ≤ENNReal.ofReal C) (hs : 0<s) :
    ∃ T : Finset P,(T:Set P)={p∈nativeRoundBoundary r | s≤ν.real {p}} ∧
      T.card≤⌊C/s⌋₊ := by
  classical
  let Z := {p∈nativeRoundBoundary r | s≤ν.real {p}}
  have hCards (T : Finset P) (hT : (T:Set P)⊆Z) : T.card≤⌊C/s⌋₊ := by
    apply (Nat.le_floor_iff (div_nonneg hC hs.le)).mpr
    apply (le_div_iff₀ hs).mpr
    calc
      _=∑ _p∈T,s := by simp [nsmul_eq_mul]
      _≤∑ p∈T,ν.real {p} := Finset.sum_le_sum (fun p hp=>(hT hp).2)
      _≤C := native_hofer_finite_original_source_atom_mass_budget ν hC hCap T
  have hFin : Z.Finite := by
    by_contra hInfinite
    obtain ⟨T,hT,hN⟩ := (show Z.Infinite from hInfinite).exists_subset_card_eq (⌊C/s⌋₊+1)
    have ht := hCards T hT
    rw [hN] at ht
    omega
  refine ⟨hFin.toFinset, hFin.coe_toFinset, hCards hFin.toFinset ?_⟩
  intro x hx
  exact hFin.mem_toFinset.mp hx

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_original_horizontal_concentration_threshold_iff_true_circle_atom
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hK : IsCompact K) (hKO : K⊆O)
    (m : ℕ→ℕ) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (ν : Measure P) [IsFiniteMeasure ν] (hSupp : ν (nativeRoundBoundary r)ᶜ=0)
    (hWeak : nativeHoferCircleActionWeakLimit
      (fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (m n))
        (nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n)))) ν)
    (p : P) (hp : p∈nativeRoundBoundary r) (s : ℝ) :
    nativeHoferOriginalHorizontalConcentratesAtLeast r
      (fun n=>nativeHoferBishopOriginalHorizontal F (m n)) p s ↔ s≤ν.real {p} := by
  constructor
  · intro h
    by_contra! hBad
    obtain ⟨q,hq,hqs⟩ := exists_between hBad
    obtain ⟨δ,hδ,hUpper⟩ :=
      actual_native_bishop_original_horizontal_small_neighborhood_under_any_upper_atom_threshold
        F hr hα hX hJJ hPos hO hι hK hKO m b ρ hρ ν hSupp hWeak p hp q hq
    obtain ⟨_,h1,h2⟩ := ((h δ hδ q hqs).and hUpper).exists
    exact (not_lt_of_ge h1.le) h2
  · intro h δ hδ q hq
    exact actual_native_bishop_source_atom_forces_same_original_horizontal_neighborhood_area
      F hr hα hX hJJ hPos hO hι hK hKO m b ρ hρ ν hWeak p hp δ hδ q (hq.trans_le h)

theorem actual_native_bishop_original_horizontal_circle_concentration_finite_budget
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hK : IsCompact K) (hKO : K⊆O)
    (m : ℕ→ℕ) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (ν : Measure P) [IsFiniteMeasure ν] (hSupp : ν (nativeRoundBoundary r)ᶜ=0)
    (hWeak : nativeHoferCircleActionWeakLimit
      (fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (m n))
        (nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n)))) ν)
    (hCap : ν univ≤ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)) :
    let C := nativeFixedCharacteristicContactArea α ι K
    let H := fun n=>nativeHoferBishopOriginalHorizontal F (m n)
    (∀ T : Finset P,(T:Set P)⊆nativeRoundBoundary r→∀ s : P→ℝ,
      (∀ p∈T,nativeHoferOriginalHorizontalConcentratesAtLeast r H p (s p))→(∑ p∈T,s p)≤C) ∧
    (∀ s>0,∃ T : Finset P,
      (T:Set P)={p∈nativeRoundBoundary r | nativeHoferOriginalHorizontalConcentratesAtLeast r H p s} ∧
      T.card≤⌊C/s⌋₊) := by
  let C := nativeFixedCharacteristicContactArea α ι K
  let H := fun n=>nativeHoferBishopOriginalHorizontal F (m n)
  have hC : 0≤C :=
    (actual_native_bishop_original_disk_horizontal_area_measure_whole_cap F hr hα hX hPos hO hι hK hKO (m 0)).1
  have hEq (p : P) (hp : p∈nativeRoundBoundary r) (s : ℝ) :
      nativeHoferOriginalHorizontalConcentratesAtLeast r H p s↔s≤ν.real {p} :=
    actual_native_bishop_original_horizontal_concentration_threshold_iff_true_circle_atom
      F hr hα hX hJJ hPos hO hι hK hKO m b ρ hρ ν hSupp hWeak p hp s
  refine ⟨?_,?_⟩
  · intro T hT s hs
    exact (Finset.sum_le_sum (fun p hp=>(hEq p (hT hp) (s p)).mp (hs p hp))).trans
      (native_hofer_finite_original_source_atom_mass_budget ν hC hCap T)
  · intro s hs
    obtain ⟨T,hT,hN⟩ := native_hofer_original_source_circle_atoms_at_fixed_positive_threshold_finite
      ν hC (r:=r) hCap hs
    refine ⟨T,hT.trans ?_,hN⟩
    ext p
    exact ⟨fun hp=>⟨hp.1,(hEq p hp.1 s).mpr hp.2⟩,fun hp=>⟨hp.1,(hEq p hp.1 s).mp hp.2⟩⟩

#print axioms native_hofer_finite_original_source_atom_mass_budget
#print axioms native_hofer_original_source_circle_atoms_at_fixed_positive_threshold_finite
#print axioms actual_native_bishop_original_horizontal_concentration_threshold_iff_true_circle_atom
#print axioms actual_native_bishop_original_horizontal_circle_concentration_finite_budget
end CannasHarness.Smooth.Ch11HoferNativeBubble

