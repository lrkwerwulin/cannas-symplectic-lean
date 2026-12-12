import CannasHarness.Chapter11ViterboActualPeriodicL2Modulus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences

/-! Actual relative compactness in the sup norm, not merely pointwise compactness.
The forcing functions here are still actual smooth periodic curves. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff BoundedContinuousFunction

namespace CannasHarness.Smooth.Ch11ViterboActualPeriodicCompactness
open Ch11ViterboActualSmoothPeriodicInverse Ch11ViterboActualPeriodicL1Bounds
open Ch11ViterboActualPeriodicL2Modulus

abbrev ViterboPeriodInterval (T : ℝ) := ↥(Icc (0:ℝ) T)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def actualViterboRestrictToPeriod (J : E→L[ℝ]E) (k T : ℝ) (f : ℝ→E)
    (hf : ContDiff ℝ ∞ f) : ViterboPeriodInterval T →ᵇ E := by
  letI : CompactSpace (ViterboPeriodInterval T) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  exact BoundedContinuousFunction.mkOfCompact
    ⟨fun t : ViterboPeriodInterval T=>actualViterboPeriodicInverse J k T f (t:ℝ),
      (actual_viterbo_periodic_inverse_smooth J k T f hf).continuous.comp continuous_subtype_val⟩

@[simp] theorem actual_viterbo_restrict_eval (J : E→L[ℝ]E) (k T : ℝ) (f : ℝ→E)
    (hf : ContDiff ℝ ∞ f) (t : ViterboPeriodInterval T) :
    actualViterboRestrictToPeriod J k T f hf t = actualViterboPeriodicInverse J k T f t := rfl

def actualViterboEnergyImage (J : E→L[ℝ]E) (k T B : ℝ) :
    Set (ViterboPeriodInterval T →ᵇ E) :=
  {x | ∃ (f : ℝ→E) (hf : ContDiff ℝ ∞ f),
    Periodic f T ∧ actualViterboEnergy T f≤B ∧ x=actualViterboRestrictToPeriod J k T f hf}

def actualViterboCommonModulus (J : E→L[ℝ]E) (k T B δ : ℝ) : ℝ :=
  ‖J‖*Real.sqrt (δ*B)+δ*(|k| * ‖J‖*
    actualViterboL1BoundConst J k T)*Real.sqrt (T*B)

omit [CompleteSpace E] in
theorem actual_viterbo_common_modulus_tendsto_zero (J : E→L[ℝ]E) (k T B : ℝ) :
    Tendsto (actualViterboCommonModulus J k T B) (𝓝 0) (𝓝 0) := by
  have hs : Continuous (fun δ : ℝ=>Real.sqrt (δ*B)) := Real.continuous_sqrt.comp
    (continuous_id.mul continuous_const)
  have hc : Continuous (actualViterboCommonModulus J k T B) :=
    (continuous_const.mul hs).add ((continuous_id.mul continuous_const).mul continuous_const)
  have h0 : actualViterboCommonModulus J k T B 0=0 := by simp [actualViterboCommonModulus]
  have ht : Tendsto (actualViterboCommonModulus J k T B) (𝓝 0)
      (𝓝 (actualViterboCommonModulus J k T B 0)) := hc.continuousAt
  simpa only [h0] using ht

theorem actual_viterbo_energy_image_modulus (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v)
    (k T B : ℝ) (hT : 0≤T) (x : ViterboPeriodInterval T →ᵇ E)
    (hx : x∈actualViterboEnergyImage J k T B) (r s : ViterboPeriodInterval T) :
    dist (x r) (x s)≤actualViterboCommonModulus J k T B (dist r s) := by
  obtain ⟨f,hf,_,hB,rfl⟩ := hx
  have hC : 0≤actualViterboL1BoundConst J k T := actual_viterbo_L1_const_nonneg J k T
  have h (a b : ViterboPeriodInterval T) (hab : (a:ℝ)≤b) :
      dist (actualViterboRestrictToPeriod J k T f hf b)
        (actualViterboRestrictToPeriod J k T f hf a)≤
        actualViterboCommonModulus J k T B ((b:ℝ)-a) := by
    rw [dist_eq_norm,actual_viterbo_restrict_eval,actual_viterbo_restrict_eval]
    refine (actual_viterbo_inverse_L2_modulus J hJ k T f hf a.2.1 hab b.2.2).trans ?_
    unfold actualViterboCommonModulus
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hab))) (norm_nonneg _)) ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB hT))
      (mul_nonneg (sub_nonneg.mpr hab)
        (mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hC))
  rcases le_total (r:ℝ) (s:ℝ) with hrs | hsr
  · rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hrs),neg_sub,dist_comm]
    exact h r s hrs
  · rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hsr)]
    exact h s r hsr

theorem actual_viterbo_smooth_energy_image_compact_closure [FiniteDimensional ℝ E]
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (k T B : ℝ) (hT : 0≤T) :
    IsCompact (closure (actualViterboEnergyImage J k T B)) := by
  letI : CompactSpace (ViterboPeriodInterval T) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let R := actualViterboL1BoundConst J k T * Real.sqrt (T*B)
  refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0:E) R)
    (isCompact_closedBall _ _) (actualViterboEnergyImage J k T B) ?_ ?_
  · intro x t hx
    obtain ⟨f,hf,_,hB,rfl⟩ := hx
    rw [Metric.mem_closedBall,dist_zero_right,actual_viterbo_restrict_eval]
    exact (actual_viterbo_inverse_uniform_energy_bound J k T f hf t.2.1 t.2.2).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB hT))
        (actual_viterbo_L1_const_nonneg J k T))
  · exact Metric.equicontinuous_of_continuity_modulus (actualViterboCommonModulus J k T B)
      (actual_viterbo_common_modulus_tendsto_zero J k T B) _
      (fun a b x=>actual_viterbo_energy_image_modulus J hJ k T B hT x.1 x.2 a b)

/-- Every energy-bounded sequence of genuine smooth forcings has an
actual uniformly convergent subsequence of inverse curves on the whole interval. -/
theorem actual_viterbo_smooth_energy_uniform_subsequence [FiniteDimensional ℝ E]
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (k T B : ℝ) (hT : 0≤T)
    (f : ℕ→ℝ→E) (hf : ∀n,ContDiff ℝ ∞ (f n)) (hP : ∀n,Periodic (f n) T)
    (hB : ∀n,actualViterboEnergy T (f n)≤B) :
    ∃ y : ViterboPeriodInterval T →ᵇ E, ∃ ψ : ℕ→ℕ, StrictMono ψ ∧
      ∀ε>0,∀ᶠ n in atTop,∀t : ViterboPeriodInterval T,
        dist (actualViterboPeriodicInverse J k T (f (ψ n)) t) (y t)<ε := by
  let x := fun n=>actualViterboRestrictToPeriod J k T (f n) (hf n)
  have hx (n : ℕ) : x n∈closure (actualViterboEnergyImage J k T B) :=
    subset_closure ⟨f n,hf n,hP n,hB n,rfl⟩
  obtain ⟨y,_,ψ,hψ,hconv⟩ := IsCompact.tendsto_subseq
    (actual_viterbo_smooth_energy_image_compact_closure J hJ k T B hT) hx
  refine ⟨y,ψ,hψ,?_⟩
  intro ε hε
  have he : ∀ᶠ n in atTop,dist (x (ψ n)) y<ε :=
    hconv.eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [he] with n hn t
  simpa only [x,actual_viterbo_restrict_eval] using
    (BoundedContinuousFunction.dist_coe_le_dist (f := x (ψ n)) (g := y) t).trans_lt hn


#print axioms actual_viterbo_smooth_energy_uniform_subsequence
#print axioms actual_viterbo_restrict_eval
#print axioms actual_viterbo_energy_image_modulus
#print axioms actual_viterbo_smooth_energy_image_compact_closure
end CannasHarness.Smooth.Ch11ViterboActualPeriodicCompactness

