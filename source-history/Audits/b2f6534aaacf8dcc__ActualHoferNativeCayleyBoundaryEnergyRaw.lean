import CannasHarness.Chapter11HoferNativeCayleyCharacteristicBudget

/-! Independent expanded checks against the native real Jacobian,
the literal rational chart, Cartesian round disk, and all smooth
monotone scalar cutoffs. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8100000
noncomputable section
open Set MeasureTheory
open scoped ENNReal Topology Manifold ContDiff
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ,P)

theorem actual_hofer_cayley_cartesian_jacobian_raw {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    {q : ℂ} (hq : ‖q‖=1) (z : P) (hz : z.1≤0) :
    let ι := Complex.equivRealProdCLM
    let T (w : P) := ι ((q*(r:ℂ))*((1+((ρ/(2*r):ℝ):ℂ)*ι.symm w)/
      (1-((ρ/(2*r):ℝ):ℂ)*ι.symm w)))
    let J := ‖(ρ:ℂ)*(q/(1-((ρ/(2*r):ℝ):ℂ)*ι.symm z)^2)‖^2
    (fderiv ℝ T z).det=J ∧ 0<J := by
  change (fderiv ℝ (nativeCayleyDiskChart r ρ q) z).det=
    ‖nativeCayleyWorldDeriv r ρ q (Complex.equivRealProdCLM.symm z)‖^2 ∧
    0<‖nativeCayleyWorldDeriv r ρ q (Complex.equivRealProdCLM.symm z)‖^2
  simpa only [nativeCayleyChartJacobian,Complex.normSq_eq_norm_sq] using
    native_cayley_chart_actual_jacobian hr hρ hq z hz

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- The signed cutoff does not acquire an extra scale, even though the
underlying coordinate has a nonconstant Jacobian. -/
theorem actual_hofer_cayley_cutoff_integral_raw
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) {q : ℂ} (hq : ‖q‖=1)
    (hD : {w : P|w.1^2+w.2^2<r^2}⊆U)
    (shift : ℝ) (φ : AdmissibleHoferCutoff) :
    let ι := Complex.equivRealProdCLM
    let T (w : P) := ι ((q*(r:ℂ))*((1+((ρ/(2*r):ℝ):ℂ)*ι.symm w)/
      (1-((ρ/(2*r):ℝ):ℂ)*ι.symm w)))
    (∫⁻ z in {z : P|z.1<0},ENNReal.ofReal
      (actualHoferDensity α (u∘T) (fun z=>a (T z)-shift) φ.toFun z) ∂volume)=
    ∫⁻ w in {w : P|w.1^2+w.2^2<r^2},ENNReal.ofReal
      (actualHoferDensity α u a (fun t=>φ.toFun (t-shift)) w) ∂volume := by
  have h := native_cayley_cutoff_lintegral_image α hα u a hU hu ha hr hρ hq hD shift φ
    (isOpen_lt continuous_fst continuous_const).measurableSet Subset.rfl
  rw [(native_cayley_cartesian_bijective_open hr hρ q hq).image_eq] at h
  exact h

theorem actual_hofer_cayley_energy_literal_supremum_raw
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M) (a : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) {q : ℂ} (hq : ‖q‖=1)
    (hD : {w : P|w.1^2+w.2^2<r^2}⊆U) (shift : ℝ) :
    let ι := Complex.equivRealProdCLM
    let T (w : P) := ι ((q*(r:ℂ))*((1+((ρ/(2*r):ℝ):ℂ)*ι.symm w)/
      (1-((ρ/(2*r):ℝ):ℂ)*ι.symm w)))
    (⨆ φ : AdmissibleHoferCutoff,
      ∫⁻ z in {z : P|z.1<0},ENNReal.ofReal
        (actualHoferDensity α (u∘T) (fun z=>a (T z)-shift) φ.toFun z) ∂volume)=
    ⨆ φ : AdmissibleHoferCutoff,
      ∫⁻ w in {w : P|w.1^2+w.2^2<r^2},ENNReal.ofReal
        (actualHoferDensity α u a φ.toFun w) ∂volume :=
  actual_native_cayley_hofer_energy_eq_disk α hα u a hU hu ha hr hρ hq hD shift

#print axioms actual_hofer_cayley_cartesian_jacobian_raw
#print axioms actual_hofer_cayley_cutoff_integral_raw
#print axioms actual_hofer_cayley_energy_literal_supremum_raw
#print axioms actual_native_cayley_characteristic_boundary_half_plane_budget
