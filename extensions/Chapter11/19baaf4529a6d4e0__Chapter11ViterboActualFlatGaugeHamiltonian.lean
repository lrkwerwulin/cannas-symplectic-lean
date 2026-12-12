import CannasHarness.Chapter11ViterboActualGaugeGradientLipschitz
import CannasHarness.Chapter11ViterboActualSmoothPlateauProfile

/-! An actual globally smooth flat-inside Hamiltonian whose gradient
has a compactly supported residual from the homogeneous gauge gradient.
The residual is not dishonestly compared to a linear Euclidean tail. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
open Set Function Filter Topology Metric Module
open scoped RealInnerProductSpace NNReal ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ViterboActualFlatGaugeHamiltonian
open Ch11ViterboActualSphereGauge Ch11ViterboActualHomogeneousGaugeGradient
  Ch11ViterboActualGaugeGradientLipschitz Ch11ViterboActualSmoothPlateauProfile
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {n : ℕ} [Fact (Module.finrank ℝ E=n+1)]
local notation "S" => Metric.sphere (0:E) 1
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

def actualViterboFlatGaugeHamiltonian (r : S→ℝ) (a : ℝ) (x : E) : ℝ :=
  actualViterboFlatRadialProfile a (actualViterboSphereGauge r x)

def actualViterboFlatGaugeGradient (r : S→ℝ) (a : ℝ) (x : E) : E :=
  (a*actualViterboRamp (actualViterboSphereGauge r x))•actualViterboGaugeGradient r x

theorem actual_viterbo_gauge_two_sublevel_compact (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) :
    IsCompact {x : E | actualViterboSphereGauge r x≤2} := by
  let g := actualViterboSphereGauge r
  let K : Set E := {x : E | g x≤2}
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨b,hb⟩ := (isCompact_univ : IsCompact (univ : Set S)).bddAbove_image hR.continuous.continuousOn
  let c := max b 0
  have hc : 0≤c := le_max_right _ _
  have hK : IsClosed K := isClosed_le (actual_viterbo_gauge_contDiff_one r hr hR).continuous continuous_const
  apply (isCompact_closedBall (0:E) (2*c)).of_isClosed_subset hK
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_cases h₀ : x=0
  · subst x
    rw [norm_zero]
    exact mul_nonneg (by norm_num) hc
  · let u := actualViterboUnitDirection x h₀
    have hu : r u≤c := (hb (mem_image_of_mem r (mem_univ u))).trans (le_max_left _ _)
    have hp : (‖x‖/r u)^2≤2 := by
      have hx' : g x≤2 := hx
      change actualViterboSphereGauge r x≤2 at hx'
      rw [actualViterboSphereGauge,dif_pos h₀] at hx'
      exact hx'
    have hQ : ‖x‖/r u≤2 := by
      by_contra h
      have hh : (2:ℝ)^2<(‖x‖/r u)^2 :=
        pow_lt_pow_left₀ (lt_of_not_ge h) (by norm_num) (by decide)
      linarith only [hh,hp]
    exact ((div_le_iff₀ (hr u)).mp hQ).trans (mul_le_mul_of_nonneg_left hu (by norm_num))

theorem actual_viterbo_flat_gauge_hamiltonian_contDiff (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) (a : ℝ) :
    ContDiff ℝ ∞ (actualViterboFlatGaugeHamiltonian r a) := by
  let g := actualViterboSphereGauge r
  let H := actualViterboFlatGaugeHamiltonian r a
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=0
  · subst x
    have hC : Continuous g := (actual_viterbo_gauge_contDiff_one r hr hR).continuous
    have h0 : g 0<1 := by simp [g,actualViterboSphereGauge]
    have hN : {x : E | g x<1}∈𝓝 (0:E) := (isOpen_lt hC continuous_const).mem_nhds h0
    have he : H=ᶠ[𝓝 (0:E)] (fun _ : E=>0) := by
      filter_upwards [hN] with y hy
      exact actual_viterbo_flat_profile_zero a (le_of_lt hy)
    exact contDiff_const.contDiffAt.congr_of_eventuallyEq he
  · have hG := (actual_viterbo_gauge_contDiffOn_punctured r hr hR).contDiffAt
      (isOpen_compl_singleton.mem_nhds hx)
    exact (actual_viterbo_flat_profile_contDiff a).contDiffAt.comp x hG

theorem actual_viterbo_flat_gauge_hamiltonian_hasFDerivAt (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) (a : ℝ) (x : E) :
    HasFDerivAt (actualViterboFlatGaugeHamiltonian r a)
      (innerSL ℝ (actualViterboFlatGaugeGradient r a x)) x := by
  let g := actualViterboSphereGauge r
  let p := actualViterboGaugeGradient r
  let b := a*actualViterboRamp (g x)
  have hEq : innerSL ℝ (b•p x)=b•innerSL ℝ (p x) := by
    apply ContinuousLinearMap.ext
    intro v
    exact real_inner_smul_left _ _ _
  change HasFDerivAt (actualViterboFlatRadialProfile a∘g) (innerSL ℝ (b•p x)) x
  rw [hEq]
  exact (actual_viterbo_flat_profile_hasDerivAt a (g x)).comp_hasFDerivAt x
    (actual_viterbo_gauge_hasFDerivAt_gradient r hr hR x)

theorem actual_viterbo_flat_gauge_gradient_good (r : S→ℝ) (hr : ∀p,0<r p)
    (hR : ContMDiff IV IR ∞ r) (a : ℝ) :
    let p := actualViterboFlatGaugeGradient r a
    ContDiff ℝ ∞ p ∧ (∃ L : ℝ≥0,LipschitzWith L p) ∧
      (∃ B : ℝ,∀ x,‖p x-a•actualViterboGaugeGradient r x‖≤B) ∧
      (∀ x,2≤actualViterboSphereGauge r x→p x=a•actualViterboGaugeGradient r x) := by
  let g := actualViterboSphereGauge r
  let H := actualViterboFlatGaugeHamiltonian r a
  let q := actualViterboGaugeGradient r
  let p := actualViterboFlatGaugeGradient r a
  let K : Set E := {x : E | g x≤2}
  let A := InnerProductSpace.toDual ℝ E
  have hK : IsCompact K := actual_viterbo_gauge_two_sublevel_compact r hr hR
  have hg : Continuous g := (actual_viterbo_gauge_contDiff_one r hr hR).continuous
  have hH : ContDiff ℝ ∞ H := actual_viterbo_flat_gauge_hamiltonian_contDiff r hr hR a
  have hDp : p=A.symm∘(fderiv ℝ H) := by
    funext x
    change p x=A.symm (fderiv ℝ H x)
    rw [(actual_viterbo_flat_gauge_hamiltonian_hasFDerivAt r hr hR a x).fderiv]
    change p x=A.symm (A (p x))
    exact (A.symm_apply_apply _).symm
  have hP : ContDiff ℝ ∞ p := by
    rw [hDp]
    exact A.symm.toContinuousLinearEquiv.contDiff.comp (hH.fderiv_right (by rfl))
  obtain ⟨L,hL⟩ := actual_viterbo_gauge_gradient_global_lipschitz r hr hR
  have hTail (x : E) (hx : 2≤g x) : p x=a•q x := by
    change (a*actualViterboRamp (g x))•q x=a•q x
    rw [actual_viterbo_ramp_one hx,mul_one]
  have hOutside (x : E) (hx : x∉K) : ‖fderiv ℝ p x‖≤‖a‖*L := by
    have hx' : 2<g x := lt_of_not_ge hx
    have hNear : p=ᶠ[𝓝 x](fun y : E=>a•q y) :=
      Filter.mem_of_superset ((isOpen_lt continuous_const hg).mem_nhds hx') fun y hy=>hTail y hy.le
    have hX : x≠0 := by
      rintro rfl
      norm_num [g,actualViterboSphereGauge] at hx'
    have hDq : HasFDerivAt q (fderiv ℝ q x) x := (((actual_viterbo_gauge_gradient_contDiffOn r hr hR).contDiffAt
      (isOpen_compl_singleton.mem_nhds hX)).differentiableAt (by simp)).hasFDerivAt
    have hDr : HasFDerivAt (fun y : E=>a•q y) (a•fderiv ℝ q x) x := hDq.const_smul a
    rw [hNear.fderiv_eq,hDr.fderiv,norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _)
  obtain ⟨C,hC⟩ := hK.bddAbove_image
    ((hP.fderiv_right (m:=0) (by simp)).continuous.norm.continuousOn)
  let M : ℝ≥0 := ⟨max C (‖a‖*L),(mul_nonneg (norm_nonneg a) (NNReal.coe_nonneg L)).trans (le_max_right _ _)⟩
  have hM (x : E) : ‖fderiv ℝ p x‖₊≤M := by
    change ‖fderiv ℝ p x‖≤(M:ℝ)
    by_cases hx : x∈K
    · exact (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · exact (hOutside x hx).trans (le_max_right _ _)
  have hPL : LipschitzWith M p :=
    lipschitzWith_of_nnnorm_fderiv_le (hP.differentiable (by simp)) hM
  obtain ⟨B,hB⟩ := hK.bddAbove_image
    ((hP.continuous.sub (hL.continuous.const_smul a)).norm.continuousOn)
  refine ⟨hP,⟨M,hPL⟩,⟨max B 0,?_⟩,hTail⟩
  intro x
  by_cases hx : x∈K
  · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · change ‖p x-a•q x‖≤max B 0
    rw [hTail x (le_of_lt (lt_of_not_ge hx)),sub_self,norm_zero]
    exact le_max_right _ _

#print axioms actual_viterbo_flat_gauge_hamiltonian_contDiff
#print axioms actual_viterbo_flat_gauge_gradient_good
end CannasHarness.Smooth.Ch11ViterboActualFlatGaugeHamiltonian
