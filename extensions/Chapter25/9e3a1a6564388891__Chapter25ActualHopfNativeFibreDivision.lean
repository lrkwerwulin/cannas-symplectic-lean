import CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph

/-! Actual smooth division for two points of the same original Hopf
fibre. A single ambient Hermitian expression supplies the phase and
agrees with either actual cap phase ratio. Smoothness is proved on an
actual open neighborhood of the literal same-fibre relation in S³×S³;
no new structure on that fibre product is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeFibreDivision
open Set Function Complex ComplexConjugate
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup circlePhase)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
open CannasHarness.Chapter29LiteralBookSphereNativePhase (bookNativeUnitPhaseChartedSpace)
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Smooth.Ch11ActualS3Stereo

attribute [local instance] actualHopfRadianGroupChartedSpace hopfS3ChartedSpace
  bookRoundSphereChartedSpace hopfUnitPhaseChartedSpace bookNativeUnitPhaseChartedSpace
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IT" => 𝓘(ℝ,X3)
local notation "IP" => 𝓘(ℝ,ℝ)
local notation "ITT" => ModelWithCorners.prod IT IT

private def actualHopfHermitianFormula (p : ComplexPair × ComplexPair) : ℂ :=
  conj (p.1 0) * p.2 0 + conj (p.1 1) * p.2 1

/-- The exact carrier is the original total-space pair, whether or not
the two points have the same base. No reference to a cap enters this scalar. -/
def actualHopfFibreScalar (p : HopfS3 × HopfS3) : ℂ :=
  actualHopfHermitianFormula (p.1.val,p.2.val)

theorem actualHopfFibreScalar_contMDiff :
    ContMDiff ITT IB ∞ actualHopfFibreScalar := by
  have hc : ContDiff ℝ ∞ (fun c : ℂ => conj c) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff
  have h (i : Fin 2) : ContDiff ℝ ∞
      (fun p : ComplexPair × ComplexPair => conj (p.1 i) * p.2 i) := by
    let L : ComplexPair →L[ℝ] ℂ := ContinuousLinearMap.proj i
    exact (hc.comp (L.contDiff.comp contDiff_fst)).mul (L.contDiff.comp contDiff_snd)
  have hF : ContDiff ℝ ∞ actualHopfHermitianFormula := (h 0).add (h 1)
  exact hF.contMDiff.comp
    ((actualHopfS3_val_contMDiff.comp contMDiff_fst).prodMk_space
      (actualHopfS3_val_contMDiff.comp contMDiff_snd))

theorem actualHopfFibreScalar_on_rotate (z : HopfS3) (g : RadianGroup) :
    actualHopfFibreScalar (z,rotate g z) = (actualHopfRadianUnitPhase g).val := by
  let u := (actualHopfRadianUnitPhase g).val
  have h0 : conj (z.val 0) * z.val 0 = (Complex.normSq (z.val 0) : ℂ) := by
    rw [mul_comm,Complex.mul_conj]
  have h1 : conj (z.val 1) * z.val 1 = (Complex.normSq (z.val 1) : ℂ) := by
    rw [mul_comm,Complex.mul_conj]
  change conj (z.val 0) * (rotate g z).val 0 + conj (z.val 1) * (rotate g z).val 1 = u
  rw [rotate_coordinate,rotate_coordinate]
  change conj (z.val 0) * (u * z.val 0) + conj (z.val 1) * (u * z.val 1) = u
  calc
    _ = u * (conj (z.val 0) * z.val 0 + conj (z.val 1) * z.val 1) := by ring
    _ = u := by rw [h0,h1,← Complex.ofReal_add,hopfSphere_unit,Complex.ofReal_one,mul_one]

def actualHopfSameFibre : Set (HopfS3 × HopfS3) :=
  {p | actualHopfRound p.1 = actualHopfRound p.2}

def actualHopfDivision (p : HopfS3 × HopfS3) : RadianGroup :=
  actualHopfRadianPhaseDiffeomorph.symm (hopfUnitPhaseOfBook (bookUnitize (actualHopfFibreScalar p)))

theorem actualHopfDivision_on_rotate (z : HopfS3) (g : RadianGroup) :
    actualHopfDivision (z,rotate g z) = g := by
  let u := actualHopfRadianUnitPhase g
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [u.property]; exact one_ne_zero)
  have h : hopfUnitPhaseOfBook (bookUnitize (actualHopfFibreScalar (z,rotate g z))) = u := by
    apply Subtype.ext
    change bookUnitizeValue (actualHopfFibreScalar (z,rotate g z)) = u.val
    rw [actualHopfFibreScalar_on_rotate]
    change bookUnitizeValue u.val = u.val
    rw [bookUnitizeValue_of_ne hu,u.property,Complex.ofReal_one,div_one]
  rw [actualHopfDivision,h]
  exact actualHopfRadianPhaseDiffeomorph.symm_apply_apply g

theorem actualHopfDivision_sends_and_unique (p : HopfS3 × HopfS3)
    (hp : p ∈ actualHopfSameFibre) :
    rotate (actualHopfDivision p) p.1 = p.2 ∧
      ∀ g : RadianGroup, rotate g p.1 = p.2 → g = actualHopfDivision p := by
  rcases p with ⟨z,w⟩
  have hf : actualHopfRound z = actualHopfRound w := hp
  obtain ⟨g,hg⟩ := (actualHopfRound_fibers w z).mp hf.symm
  constructor
  · change rotate (actualHopfDivision (z,w)) z = w
    rw [← hg,actualHopfDivision_on_rotate]
  · intro h hh
    change rotate h z = w at hh
    rw [← hh,actualHopfDivision_on_rotate]

theorem actualHopfDivision_phase_eq_fibreScalar (p : HopfS3 × HopfS3)
    (hp : p ∈ actualHopfSameFibre) :
    (actualHopfRadianUnitPhase (actualHopfDivision p)).val = actualHopfFibreScalar p := by
  rcases p with ⟨z,w⟩
  let g := actualHopfDivision (z,w)
  have h : rotate g z = w := (actualHopfDivision_sends_and_unique (z,w) hp).1
  change (actualHopfRadianUnitPhase g).val = actualHopfFibreScalar (z,w)
  calc
    _ = actualHopfFibreScalar (z,rotate g z) := (actualHopfFibreScalar_on_rotate z g).symm
    _ = _ := congrArg (fun w' : HopfS3 => actualHopfFibreScalar (z,w')) h

theorem actualHopfFibreScalar_norm_on_same (p : HopfS3 × HopfS3)
    (hp : p ∈ actualHopfSameFibre) : ‖actualHopfFibreScalar p‖ = 1 := by
  rw [← actualHopfDivision_phase_eq_fibreScalar p hp]
  exact (actualHopfRadianUnitPhase (actualHopfDivision p)).property

def actualHopfDivisionOpen : Set (HopfS3 × HopfS3) :=
  {p | actualHopfFibreScalar p ≠ 0}

theorem actualHopfDivisionOpen_isOpen : IsOpen actualHopfDivisionOpen :=
  isOpen_ne_fun actualHopfFibreScalar_contMDiff.continuous continuous_const

theorem actualHopfSameFibre_subset_divisionOpen : actualHopfSameFibre ⊆ actualHopfDivisionOpen := by
  intro p hp
  exact norm_ne_zero_iff.mp (by rw [actualHopfFibreScalar_norm_on_same p hp]; exact one_ne_zero)

theorem actualHopfDivision_contMDiffOn_open :
    ContMDiffOn ITT IR ∞ actualHopfDivision actualHopfDivisionOpen := by
  intro p hp
  have hn : actualHopfFibreScalar p ≠ 0 := hp
  have h₁ := (bookNativeUnitize_contMDiffAt (actualHopfFibreScalar p) hn).comp p
    actualHopfFibreScalar_contMDiff.contMDiffAt
  have h₂ := hopfUnitPhaseOfBook_contMDiff.contMDiffAt.comp p h₁
  exact (actualHopfRadianPhase_inverse_contMDiff.contMDiffAt.comp p h₂).contMDiffWithinAt

theorem actualHopfDivision_contMDiffOn_sameFibre :
    ContMDiffOn ITT IR ∞ actualHopfDivision actualHopfSameFibre :=
  actualHopfDivision_contMDiffOn_open.mono actualHopfSameFibre_subset_divisionOpen

/-- For either original cap, the actual dividing phase is the displayed
ratio of the two genuine cap phases. Thus it is independent of the cap. -/
theorem actualHopfDivision_eq_cap_ratio (i : Fin 2) (z w : HopfS3)
    (h : actualHopfRound z = actualHopfRound w) (hz : actualHopfRound z ∈ cap i) :
    (actualHopfRadianUnitPhase (actualHopfDivision (z,w))).val =
      (actualCapDiffeomorph i ⟨w,show actualHopfRound w ∈ cap i from h ▸ hz⟩).2.val /
        (actualCapDiffeomorph i ⟨z,hz⟩).2.val := by
  let z₀ : hopfCapTotalOpen i := ⟨z,hz⟩
  let w₀ : hopfCapTotalOpen i := ⟨w,show actualHopfRound w ∈ cap i from h ▸ hz⟩
  let g := actualHopfDivision (z,w)
  have hg : rotate g z = w := (actualHopfDivision_sends_and_unique (z,w) h).1
  have hcap : rotateCap i g z₀ = w₀ := Subtype.ext hg
  have he := (actualHopfCapDiffeomorph_equivariant i g z₀).2
  rw [hcap] at he
  have hn : (actualCapDiffeomorph i z₀).2.val ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [(actualCapDiffeomorph i z₀).2.property]; exact one_ne_zero)
  exact (eq_div_iff hn).mpr he.symm

#print axioms actualHopfFibreScalar_contMDiff
#print axioms actualHopfFibreScalar_on_rotate
#print axioms actualHopfDivision_on_rotate
#print axioms actualHopfDivision_sends_and_unique
#print axioms actualHopfDivision_phase_eq_fibreScalar
#print axioms actualHopfDivisionOpen_isOpen
#print axioms actualHopfDivision_contMDiffOn_sameFibre
#print axioms actualHopfDivision_eq_cap_ratio
end CannasHarness.Chapter25ActualHopfNativeFibreDivision
