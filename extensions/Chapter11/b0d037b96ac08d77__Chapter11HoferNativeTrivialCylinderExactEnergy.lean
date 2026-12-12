import CannasHarness.Chapter11HoferNativeTrivialCylinderStrip
import CannasHarness.Chapter11HoferNativeSupremumEnergy

/-! Actual exact energy of the trivial cylinder over an already
given genuine positive-period normalized Reeb trajectory. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter Function MeasureTheory Manifold
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

def cylinderFundamentalStrip : Set P := (univ:Set ℝ) ×ˢ Ioc (0:ℝ) 1

private def cylinderFiniteWindow (n : ℕ) : Set P :=
  Ioc (-(n:ℝ)) (n:ℝ) ×ˢ Ioc (0:ℝ) 1

private theorem cylinderFiniteWindow_mono : Monotone cylinderFiniteWindow := by
  intro n m hnm
  have hnm' : (n:ℝ)≤m := Nat.cast_le.mpr hnm
  exact Set.prod_mono (Ioc_subset_Ioc (neg_le_neg hnm') hnm') subset_rfl

private theorem cylinderFiniteWindow_subset (n : ℕ) :
    cylinderFiniteWindow n ⊆ cylinderFundamentalStrip :=
  Set.prod_mono (subset_univ _) subset_rfl

private theorem cylinder_windows_exhaust : (⋃ n, cylinderFiniteWindow n)=cylinderFundamentalStrip := by
  apply Subset.antisymm
  · exact iUnion_subset cylinderFiniteWindow_subset
  · intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt |z.1|
    change z.1∈(univ:Set ℝ) ∧ z.2∈Ioc (0:ℝ) 1 at hz
    refine mem_iUnion.mpr ⟨n,⟨⟨?_,?_⟩,hz.2⟩⟩
    · exact (neg_lt_neg hn).trans_le (neg_abs_le _)
    · exact (le_abs_self _).trans hn.le

private theorem strict_cutoff_atTop :
    Tendsto strictHoferCutoff.toFun atTop (𝓝 1) := by
  change Tendsto (fun x : ℝ=>(1+Real.exp (-x))⁻¹) atTop (𝓝 1)
  simpa using! Real.tendsto_exp_comp_nhds_zero.mpr tendsto_neg_atTop_atBot
    |>.const_add 1 |>.inv₀ (by norm_num)

private theorem strict_cutoff_atBot :
    Tendsto strictHoferCutoff.toFun atBot (𝓝 0) := by
  change Tendsto (fun x : ℝ=>(1+Real.exp (-x))⁻¹) atBot (𝓝 0)
  exact tendsto_const_nhds.add_atTop (Real.tendsto_exp_comp_atTop.mpr tendsto_neg_atBot_atTop)
    |>.inv_tendsto_atTop

/-- The literal supremum of all admissible cutoffs on one true
fundamental t-strip of the original trivial cylinder is exactly
the given positive period. No unknown orbit is constructed. -/
theorem actual_native_trivial_cylinder_hofer_energy_eq_period
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (γ : ℝ→M) (hγ : IsMIntegralCurve (I:=IE) γ R.atPoint)
    (T : ℝ) (hT : 0<T) (hPer : Function.Periodic γ T) :
    actualOpenDomainHoferEnergy α (trivialCylinderMap γ T) (trivialCylinderHeight T)
      cylinderFundamentalStrip=ENNReal.ofReal T := by
  let u := trivialCylinderMap γ T
  let a := trivialCylinderHeight T
  let μ : Measure P := (volume : Measure ℝ).prod volume
  let F (c : AdmissibleHoferCutoff) : P→ℝ := actualHoferDensity α u a c.toFun
  have hu : ContMDiff IP IE ∞ u :=
    (actual_compact_native_trajectory_contMDiff R γ hγ).comp (trivialCylinderTime T).contDiff.contMDiff
  have hCont (c : AdmissibleHoferCutoff) : Continuous (F c) :=
    continuous_iff_continuousAt.mpr (fun z=>actual_hofer_density_continuousAt α hα u
      isOpen_univ hu.contMDiffOn a c.toFun z (mem_univ z) a.contDiff.contDiffAt c.smooth.contDiffAt)
  have hNN (c : AdmissibleHoferCutoff) (z : P) : 0≤F c z := by
    change 0≤actualHoferDensity α u a c.toFun z
    rw [actual_hofer_trivialCylinder_density α hα R hR γ hγ T c.toFun
      (c.smooth.differentiable (by simp))]
    exact mul_nonneg (c.deriv_nonneg _) (sq_nonneg _)
  have hWindow (c : AdmissibleHoferCutoff) (n : ℕ) :
      (∫⁻ z in cylinderFiniteWindow n, ENNReal.ofReal (F c z) ∂μ) =
        ENNReal.ofReal (T*(c.toFun (T*(n:ℝ))-c.toFun (T*(-(n:ℝ))))) := by
    have hi : IntegrableOn (F c) (cylinderFiniteWindow n) μ := by
      have hc : IntegrableOn (F c) (Icc (-(n:ℝ)) (n:ℝ) ×ˢ Icc (0:ℝ) 1) μ :=
        (hCont c).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      exact hc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hNN c))]
    have hs : -(n:ℝ)≤(n:ℝ) := (neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n)
    exact congrArg ENNReal.ofReal
      (actual_hofer_trivialCylinder_cutoff_strip_integral α hα R hR γ hγ T hPer c.toFun c.smooth
        (-(n:ℝ)) (n:ℝ) hs)
  let V : AdmissibleHoferCutoff→ℝ≥0∞ :=
    fun c=>∫⁻ z in cylinderFundamentalStrip, ENNReal.ofReal (F c z) ∂μ
  change (⨆ c, V c)=ENNReal.ofReal T
  apply le_antisymm
  · refine iSup_le (fun c=>?_ )
    unfold V
    rw [← cylinder_windows_exhaust,setLIntegral_iUnion_of_directed _ cylinderFiniteWindow_mono.directed_le]
    refine iSup_le fun n=>?_ 
    rw [hWindow]
    exact ENNReal.ofReal_le_ofReal (by
      have hDiff : c.toFun (T*(n:ℝ))-c.toFun (T*(-(n:ℝ))) ≤ 1 :=
        (sub_le_self _ (c.lower _)).trans (c.upper _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hDiff hT.le)
  · let c := strictHoferCutoff
    have hNat : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hHi : Tendsto (fun n : ℕ=>T*(n:ℝ)) atTop atTop := hNat.const_mul_atTop hT
    have hLo : Tendsto (fun n : ℕ=>T*(-(n:ℝ))) atTop atBot := (tendsto_neg_atTop_atBot.comp hNat).const_mul_atBot hT
    have hEnd : Tendsto (fun n : ℕ=>T*(c.toFun (T*(n:ℝ))-c.toFun (T*(-(n:ℝ))))) atTop (𝓝 T) := by
      simpa [c] using ((strict_cutoff_atTop.comp hHi).sub (strict_cutoff_atBot.comp hLo)).const_mul T
    have hE := ENNReal.tendsto_ofReal hEnd
    apply le_of_tendsto hE
    exact Eventually.of_forall fun n=>by
      rw [← hWindow c n]
      exact (lintegral_mono_set (cylinderFiniteWindow_subset n)).trans (le_iSup V c)

#print axioms actual_native_trivial_cylinder_hofer_energy_eq_period
end CannasHarness.Smooth.Ch11HoferEnergy
