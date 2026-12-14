import CannasHarness.Chapter11HoferNativeBishopGivenFarC1OriginalCutoffsBound

/-! The whole-domain Hofer supremum on the existing admissible cutoff
type, with genuine first-order densities. A pointwise cutoff comparison
is taken before the supremum and never exchanges it with a limit.
The original source exterior definition is recovered on a smooth map;
we do not assert that a C¹ source pullback has classical smooth d. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1150000
noncomputable section
open Set Filter Function Manifold Bundle MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary Ch16LocalExteriorCalculus
local notation "P" => CylinderModel
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,P)

def nativeFirstOrderHoferEnergy (α : Form E M 1) (u : P→M) (a : P→ℝ) (U : Set P) : ℝ≥0∞ :=
  ⨆ c : AdmissibleHoferCutoff,∫⁻ z in U,ENNReal.ofReal (nativeBubbleCutoffJet α u a c z) ∂volume

theorem native_first_order_hofer_energy_eq_actual_of_smooth
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U) :
    nativeFirstOrderHoferEnergy α u a U=actualOpenDomainHoferEnergy α u a U := by
  unfold nativeFirstOrderHoferEnergy actualOpenDomainHoferEnergy
  apply iSup_congr
  intro c
  apply setLIntegral_congr_fun hU.measurableSet
  intro z hz
  exact congrArg ENNReal.ofReal (native_bubble_cutoff_jet_is_actual α hα u a hU hu ha c z hz).symm

theorem native_first_order_hofer_cutoff_continuous_of_C1
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ)
    (hu : ContMDiff IP IE 1 u) (ha : ContDiff ℝ 1 a) (c : AdmissibleHoferCutoff) :
    Continuous (nativeBubbleCutoffJet α u a c) := by
  have hU (e : P) : Continuous (fun z=>nativeBubbleDirection (E:=E) u z e) := by
    let k : P→TangentBundle IP P := fun z=>⟨z,e⟩
    have hk : Continuous k :=
      (tangentBundleModelSpaceHomeomorph IP).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    have hT : Continuous (tangentMap IP IE u) := hu.continuous_tangentMap (by simp)
    exact hT.comp hk
  have hD (e : P) : Continuous (fun z=>fderiv ℝ a z e) :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have hαD (e : P) : Continuous (fun z=>Form.eval₁ α (u z) (mfderiv IP IE u z e)) :=
    (native_horizontal_covector_value_continuous α hα).comp (hU e)
  have hb : Continuous (fun z=>Form.eval₂ (Form.exteriorDerivative α) (u z)
      (mfderiv IP IE u z domainS) (mfderiv IP IE u z domainT)) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact native_bubble_two_form_tangent_limit _ (exteriorDerivative_isSmooth α hα) u
      (fun y=>mfderiv IP IE u y domainS) (fun y=>mfderiv IP IE u y domainT) (u z)
      (mfderiv IP IE u z domainS) (mfderiv IP IE u z domainT)
      ((hU domainS).continuousAt (x:=z)) ((hU domainT).continuousAt (x:=z))
  unfold nativeBubbleCutoffJet
  exact (((c.smooth.continuous_deriv (by simp)).comp ha.continuous).mul
    (((hD domainS).mul (hαD domainT)).sub ((hD domainT).mul (hαD domainS)))).add
    ((c.smooth.continuous.comp ha.continuous).mul hb)

theorem native_first_order_hofer_supremum_le_original_liminf
    (α : Form E M 1) (hα : α.IsSmooth)
    {U : ℕ→Set P} (hU : ∀ n,IsOpen (U n)) (hEx : ∀ z : P,∀ᶠ n in atTop,z∈U n)
    {uₙ : ℕ→P→M} {aₙ : ℕ→P→ℝ} {v : P→M} {a : P→ℝ}
    (huₙ : ∀ n,ContMDiffOn IP IE ∞ (uₙ n) (U n)) (haₙ : ∀ n,ContDiffOn ℝ ∞ (aₙ n) (U n))
    (hJ : NativeBubbleFirstJets (E:=E) uₙ aₙ v a) :
    nativeFirstOrderHoferEnergy α v a univ≤
      liminf (fun n=>actualOpenDomainHoferEnergy α (uₙ n) (aₙ n) (U n)) atTop := by
  unfold nativeFirstOrderHoferEnergy
  apply iSup_le
  intro c
  simp only [Measure.restrict_univ]
  refine (native_bishop_C1_true_original_cutoff_fatou α hα hU hEx huₙ haₙ hJ c).2.trans ?_
  exact liminf_le_liminf (Eventually.of_forall (fun n=>
    le_iSup (fun d : AdmissibleHoferCutoff=>∫⁻ z in U n,
      ENNReal.ofReal (actualHoferDensity α (uₙ n) (aₙ n) d.toFun z) ∂volume) c))

#print axioms native_first_order_hofer_energy_eq_actual_of_smooth
#print axioms native_first_order_hofer_cutoff_continuous_of_C1
#print axioms native_first_order_hofer_supremum_le_original_liminf
end CannasHarness.Smooth.Ch11HoferNativeBubble
