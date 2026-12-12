import CannasHarness.Chapter16CauchyParameterHolomorphic

/-! A uniform spatial neighborhood and actual vanishing of untouched
complex parameter bar-partials, for arbitrary original local smooth data. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16UniformLocalDbarSolver
open Ch16CauchyKernel Ch16CauchyTransformSmooth Ch13MetricChartCutoff
open Ch16OneVariableDbarSolver Ch16CauchyParameterDerivatives Ch16CauchyParameterHolomorphic
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def compactLocalizedData (β : ℂ → ℝ) (a : P → ℂ → ℂ) (p : P) (z : ℂ) : ℂ := β z • a p z

theorem localized_joint_smooth (β : ℂ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (a : P → ℂ → ℂ) {S : Set P} {U : Set ℂ} (hS : IsOpen S) (hU : IsOpen U)
    (hβU : tsupport β ⊆ U)
    (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (S ×ˢ U)) :
    ContDiffOn ℝ ∞ (Function.uncurry (compactLocalizedData β a)) (S ×ˢ univ) := by
  intro q hq
  by_cases hz : q.2 ∈ U
  · have h := (ha q ⟨hq.1,hz⟩).contDiffAt ((hS.prod hU).mem_nhds ⟨hq.1,hz⟩)
    exact ((hβ.comp contDiff_snd).contDiffAt.smul h).contDiffWithinAt
  · have ht : q.2 ∉ tsupport β := fun h => hz (hβU h)
    have hn := continuous_snd.continuousAt.eventually_mem ((isClosed_tsupport β).isOpen_compl.mem_nhds ht)
    have heq : Function.uncurry (compactLocalizedData β a) =ᶠ[𝓝 q] (fun _ : P × ℂ => (0 : ℂ)) := by
      filter_upwards [hn] with y hy
      change β y.2 • a y.1 y.2 = 0
      rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
    exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt

/-- A spatial-only cutoff commutes with the actual complex parameter
bar-partial, including points outside the original spatial domain. -/
theorem localized_parameter_dbar (β : ℂ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hβK : HasCompactSupport β) (a : P → ℂ → ℂ)
    {S : Set P} {U : Set ℂ} (hS : IsOpen S) (hU : IsOpen U) (hβU : tsupport β ⊆ U)
    (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (S ×ˢ U))
    (v p : P) (hp : p ∈ S) (z : ℂ) :
    parameterDbar (compactLocalizedData β a) v p z = β z • parameterDbar a v p z := by
  have hb := localized_joint_smooth β hβ a hS hU hβU ha
  by_cases hz : z ∈ U
  · have hA : DifferentiableAt ℝ (Function.uncurry a) (p,z) :=
      (ha.contDiffAt ((hS.prod hU).mem_nhds ⟨hp,hz⟩)).differentiableAt (by simp)
    have hB : DifferentiableAt ℝ (Function.uncurry (compactLocalizedData β a)) (p,z) :=
      (hb.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp,mem_univ z⟩)).differentiableAt (by simp)
    have hι : DifferentiableAt ℝ (fun q : P => (q,z)) p :=
      (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const z)
    have hD : fderiv ℝ (fun q : P => compactLocalizedData β a q z) p =
        β z • fderiv ℝ (fun q : P => a q z) p :=
      ((hA.comp p hι).hasFDerivAt.const_smul (β z)).fderiv
    rw [parameterDbar_eq_slice _ v p z hB,parameterDbar_eq_slice _ v p z hA,hD]
    simp only [smul_apply,Complex.real_smul]
    ring
  · have ht : z ∉ tsupport β := fun h => hz (hβU h)
    have hZero : fderiv ℝ (Function.uncurry (compactLocalizedData β a)) (p,z) = 0 := by
      apply jointDerivative_support (compactLocalizedData β a) hS hβK
        (fun q y _ hy => ?_) p hp z ht
      change β y • a q y = 0
      rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
    unfold parameterDbar
    rw [hZero,map_zero,image_eq_zero_of_notMem_tsupport ht,zero_smul]

/-- Genuine one-variable local solution on a SINGLE spatial ball for
all parameters in S. Every untouched complex parameter bar-partial which
vanishes on original data is proved to vanish on the constructed solution. -/
theorem exists_uniform_local_solver (a : P → ℂ → ℂ) {S : Set P} {U : Set ℂ}
    (hS : IsOpen S) (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (S ×ˢ U))
    (z₀ : ℂ) (hz₀ : z₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball z₀ r ⊆ U ∧ ∃ u : P → ℂ → ℂ,
      ContDiffOn ℝ ∞ (Function.uncurry u) (S ×ˢ univ) ∧
      (∀ p ∈ S, ∀ z ∈ ball z₀ r, dbarScalar (u p) z = a p z) ∧
      (∀ v : P, (∀ p ∈ S, ∀ z ∈ U, parameterDbar a v p z = 0) →
        ∀ p ∈ S, ∀ z : ℂ, parameterDbar u v p z = 0) := by
  obtain ⟨β,hβ,hβK,hβU,hβOne⟩ := exists_contDiff_cutoff hU hz₀
  obtain ⟨r,hr,hrBall⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hz₀) hβOne)
  let b := compactLocalizedData β a
  have hb := localized_joint_smooth β hβ a hS hU hβU ha
  have hSupport (p : P) (z : ℂ) (_ : p ∈ S) (hz : z ∉ tsupport β) : b p z = 0 := by
    change β z • a p z = 0
    rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
  refine ⟨r,hr,(fun z hz => (hrBall hz).1),fun p => cauchyTransform (b p),
    transform_parameter_contDiff hS hβK b hSupport hb,?_,?_⟩
  · intro p hp z hz
    have hbK : HasCompactSupport (b p) := HasCompactSupport.intro hβK (fun y hy => hSupport p y hp hy)
    have hbs : ContDiff ℝ ∞ (b p) := by
      rw [← contDiffOn_univ]
      exact hb.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y _ => ⟨hp,mem_univ y⟩)
    rw [dbar_transform_eq (b p) hbK hbs z]
    change β z • a p z = a p z
    rw [(hrBall hz).2,one_smul]
  · intro v hZero p hp z
    apply transform_preserves_parameter_dbar_zero b hS hβK hSupport hb v p hp
    intro y
    rw [localized_parameter_dbar β hβ hβK a hS hU hβU ha v p hp y]
    by_cases hy : y ∈ U
    · rw [hZero p hp y hy,smul_zero]
    · have ht : y ∉ tsupport β := fun h => hy (hβU h)
      rw [image_eq_zero_of_notMem_tsupport ht,zero_smul]

#print axioms localized_joint_smooth
#print axioms localized_parameter_dbar
#print axioms exists_uniform_local_solver
end CannasHarness.Smooth.Ch16UniformLocalDbarSolver
