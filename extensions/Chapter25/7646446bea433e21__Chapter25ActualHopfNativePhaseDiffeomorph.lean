import CannasHarness.Chapter25ActualHopfNativeRadianAction
import CannasHarness.Chapter24WeightedDirectChartCompatibility

/-! The actual original radian phase is a native diffeomorphism onto
the literal geometric UnitPhase. Its inverse is checked in both actual
clock charts, with the explicit factor 2π. No global real angle or
new circle model is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3100000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph
open Set Function Filter Topology
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (Radian RadianGroup)
open CannasHarness.Chapter24WeightedDirectChartCompatibility (unitPhase unitPhase_injective)
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter29LiteralBookCylinderSphere (BookUnitPhase)
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation (bookSpherePeriodRate)
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters

attribute [local instance] actualHopfRadianGroupChartedSpace hopfUnitPhaseChartedSpace
  bookNativeUnitPhaseChartedSpace
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IRR" => ModelWithCorners.prod IR IR
local instance : IsManifold IR ∞ RadianGroup := actualHopfRadianGroup_isManifold
local instance : IsManifold IP ∞ BookUnitPhase := bookNativeUnitPhase_isManifold

theorem actualHopfRadianUnitPhase_injective : Injective actualHopfRadianUnitPhase := by
  intro g h he
  apply unitPhase_injective
  apply Units.ext
  exact congrArg (fun u : UnitPhase => u.val) he

theorem actualHopfRadianUnitPhase_surjective : Surjective actualHopfRadianUnitPhase := by
  intro u
  refine ⟨Multiplicative.ofAdd (u.val.arg : Radian),Subtype.ext ?_⟩
  rw [actualHopfRadianUnitPhase_on_real]
  simpa only [u.property,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I u.val

def actualHopfRadianPhaseEquiv : RadianGroup ≃ UnitPhase :=
  Equiv.ofBijective actualHopfRadianUnitPhase
    ⟨actualHopfRadianUnitPhase_injective,actualHopfRadianUnitPhase_surjective⟩

/-- The original unit phase, viewed as the same point in the old
geometric circle, using the existing generic normalized map. -/
def actualHopfPhaseToBook (u : UnitPhase) : BookUnitPhase := bookUnitize u.val

theorem actualHopfPhaseToBook_val (u : UnitPhase) : (actualHopfPhaseToBook u).val = u.val := by
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [u.property]; exact one_ne_zero)
  change bookUnitizeValue u.val = u.val
  rw [bookUnitizeValue_of_ne hu,u.property,Complex.ofReal_one,div_one]

theorem actualHopfPhaseToBook_contMDiff : ContMDiff IP IP ∞ actualHopfPhaseToBook := by
  intro u
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [u.property]; exact one_ne_zero)
  exact (bookNativeUnitize_contMDiffAt u.val hu).comp u hopfUnitPhase_val_contMDiff.contMDiffAt

private theorem actualHopfPhase_book_parameter (k : Bool) (t : ℝ) :
    actualHopfRadianUnitPhase (Multiplicative.ofAdd
      ((2 * Real.pi * (t + phaseChartShift k) : ℝ) : Radian)) =
      hopfUnitPhaseOfBook (phaseChartParameter k t) := by
  apply Subtype.ext
  change (actualHopfRadianUnitPhase _).val = (phaseChartParameter k t).val
  rw [actualHopfRadianUnitPhase_on_real,phaseChartParameter_coe,phaseClock_apply,
    bookSpherePeriodRate]
  congr 1
  push_cast
  ring

/-- In each *actual* alternate phase chart the inverse is the scaled
clock representative, taken in an actual target native radian window. -/
theorem actualHopfRadianPhase_inverse_from_book_contMDiff :
    ContMDiff IP IR ∞ (actualHopfRadianPhaseEquiv.symm ∘ hopfUnitPhaseOfBook) := by
  intro u
  obtain ⟨k,hu⟩ : ∃ k : Bool, u ∈ (bookPhaseClockChart k).source := by
    rcases bookPhaseClockChart_cover u with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let e := bookPhaseClockChart k
  let a := (2 * Real.pi) * (phaseChartShift k - 1/2)
  let C := actualCircleWindow (2 * Real.pi) Real.two_pi_pos a
  let g := fun x : BookUnitPhase => (2 * Real.pi) * (e x + phaseChartShift k)
  have ht : e u ∈ Ioo (-(1/2 : ℝ)) (1/2) := e.map_source hu
  have hw : g u ∈ C.source := by
    change (2 * Real.pi) * (e u + phaseChartShift k) ∈
      (actualCircleWindow (2 * Real.pi) Real.two_pi_pos a).source
    rw [actualCircleWindow_source]
    change _ < _ ∧ _ < _
    have hl := mul_lt_mul_of_pos_left ht.1 Real.two_pi_pos
    have hr := mul_lt_mul_of_pos_left ht.2 Real.two_pi_pos
    constructor <;> dsimp [a] <;> linarith
  have hm : C.symm ∈ IsManifold.maximalAtlas IR ∞ RadianGroup :=
    IsManifold.subset_maximalAtlas (actualAddCircleWindow_mem_atlas (2 * Real.pi) Real.two_pi_pos a)
  have hC : ContMDiffAt IR IR ∞ (fun t : ℝ => Multiplicative.ofAdd (C t)) (g u) :=
    contMDiffAt_symm_of_mem_maximalAtlas hm hw
  have he : ContMDiffAt IP IR ∞ e u :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (bookPhaseClockChart_mem_atlas k)) hu
  have hg : ContMDiffAt IP IR ∞ g u := by
    have h : ContDiff ℝ ∞ (fun t : ℝ => (2 * Real.pi) * (t + phaseChartShift k)) :=
      contDiff_const.mul (contDiff_id.add contDiff_const)
    exact h.contDiffAt.contMDiffAt.comp u he
  apply (hC.comp u hg).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hu] with v hv
  apply actualHopfRadianPhaseEquiv.injective
  change actualHopfRadianPhaseEquiv (actualHopfRadianPhaseEquiv.symm (hopfUnitPhaseOfBook v)) =
    actualHopfRadianPhaseEquiv (Multiplicative.ofAdd (C (g v)))
  rw [actualHopfRadianPhaseEquiv.apply_symm_apply]
  change hopfUnitPhaseOfBook v =
    actualHopfRadianUnitPhase (Multiplicative.ofAdd (C (g v)))
  rw [show C (g v) = (g v : Radian) from actualCircleWindow_apply (2 * Real.pi) Real.two_pi_pos a (g v),
    actualHopfPhase_book_parameter]
  exact congrArg hopfUnitPhaseOfBook (e.left_inv hv).symm

theorem actualHopfRadianPhase_inverse_contMDiff :
    ContMDiff IP IR ∞ actualHopfRadianPhaseEquiv.symm := by
  have h : (actualHopfRadianPhaseEquiv.symm : UnitPhase → RadianGroup) =
      (actualHopfRadianPhaseEquiv.symm ∘ hopfUnitPhaseOfBook) ∘ actualHopfPhaseToBook := by
    funext u
    have hu : hopfUnitPhaseOfBook (actualHopfPhaseToBook u) = u :=
      Subtype.ext (actualHopfPhaseToBook_val u)
    change actualHopfRadianPhaseEquiv.symm u =
      actualHopfRadianPhaseEquiv.symm (hopfUnitPhaseOfBook (actualHopfPhaseToBook u))
    rw [hu]
  rw [h]
  exact actualHopfRadianPhase_inverse_from_book_contMDiff.comp actualHopfPhaseToBook_contMDiff

def actualHopfRadianPhaseDiffeomorph :
    Diffeomorph IR IP RadianGroup UnitPhase ∞ where
  toEquiv := actualHopfRadianPhaseEquiv
  contMDiff_toFun := actualHopfRadianUnitPhase_contMDiff
  contMDiff_invFun := actualHopfRadianPhase_inverse_contMDiff

theorem actualHopfRadianPhaseDiffeomorph_mul (g h : RadianGroup) :
    (actualHopfRadianPhaseDiffeomorph (g*h)).val =
      (actualHopfRadianPhaseDiffeomorph g).val * (actualHopfRadianPhaseDiffeomorph h).val :=
  congrArg (fun u : ℂˣ => (u : ℂ)) (map_mul unitPhase g h)

/-- Real smooth multiplication of the very same original RadianGroup. -/
theorem actualHopfRadianGroup_mul_contMDiff :
    ContMDiff IRR IR ∞ (fun x : RadianGroup × RadianGroup => x.1*x.2) := by
  let c := fun x : RadianGroup × RadianGroup =>
    (actualHopfRadianPhaseDiffeomorph x.1).val * (actualHopfRadianPhaseDiffeomorph x.2).val
  have hF₁ : ContMDiff IRR IB ∞ (fun x : RadianGroup × RadianGroup =>
      (actualHopfRadianPhaseDiffeomorph x.1).val) :=
    hopfUnitPhase_val_contMDiff.comp
      (actualHopfRadianUnitPhase_contMDiff.comp contMDiff_fst)
  have hF₂ : ContMDiff IRR IB ∞ (fun x : RadianGroup × RadianGroup =>
      (actualHopfRadianPhaseDiffeomorph x.2).val) :=
    hopfUnitPhase_val_contMDiff.comp
      (actualHopfRadianUnitPhase_contMDiff.comp contMDiff_snd)
  have hC : ContMDiff IRR IB ∞ c :=
    (show ContDiff ℝ ∞ (fun a : ℂ × ℂ => a.1*a.2) from contDiff_fst.mul contDiff_snd).contMDiff.comp
      (hF₁.prodMk_space hF₂)
  have hc (x : RadianGroup × RadianGroup) : ‖c x‖ = 1 := by
    change ‖(actualHopfRadianPhaseDiffeomorph x.1).val *
      (actualHopfRadianPhaseDiffeomorph x.2).val‖ = 1
    rw [norm_mul,(actualHopfRadianPhaseDiffeomorph x.1).property,
      (actualHopfRadianPhaseDiffeomorph x.2).property,one_mul]
  have hn (x : RadianGroup × RadianGroup) : c x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hc x]; exact one_ne_zero)
  have hP : ContMDiff IRR IP ∞ (hopfUnitPhaseOfBook ∘ bookUnitize ∘ c) := by
    intro x
    exact hopfUnitPhaseOfBook_contMDiff.contMDiffAt.comp x
      ((bookNativeUnitize_contMDiffAt (c x) (hn x)).comp x hC.contMDiffAt)
  have he : (fun x : RadianGroup × RadianGroup => x.1*x.2) =
      actualHopfRadianPhaseDiffeomorph.symm ∘ (hopfUnitPhaseOfBook ∘ bookUnitize ∘ c) := by
    funext x
    apply actualHopfRadianPhaseDiffeomorph.injective
    change actualHopfRadianPhaseDiffeomorph (x.1*x.2) =
      actualHopfRadianPhaseDiffeomorph (actualHopfRadianPhaseDiffeomorph.symm
        (hopfUnitPhaseOfBook (bookUnitize (c x))))
    rw [Diffeomorph.apply_symm_apply]
    apply Subtype.ext
    rw [actualHopfRadianPhaseDiffeomorph_mul]
    change c x = bookUnitizeValue (c x)
    rw [bookUnitizeValue_of_ne (hn x),hc x,Complex.ofReal_one,div_one]
  rw [he]
  exact actualHopfRadianPhase_inverse_contMDiff.comp hP

#print axioms actualHopfRadianUnitPhase_injective
#print axioms actualHopfRadianUnitPhase_surjective
#print axioms actualHopfRadianPhase_inverse_from_book_contMDiff
#print axioms actualHopfRadianPhaseDiffeomorph
#print axioms actualHopfRadianPhaseDiffeomorph_mul
#print axioms actualHopfRadianGroup_mul_contMDiff
end CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph
