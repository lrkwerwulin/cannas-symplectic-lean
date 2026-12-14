import CannasHarness.Chapter24ActualFixedLevelDiscardedDrift
import CannasHarness.Chapter24ActualCyclicReconstruction

/-! Cannas §24.2 b006: the actual time lift on an arbitrary prescribed
adapted open patch, from one fixed level's intrinsic discarded speed.
The signed endpoint integral reconstructs position on a supplied
compact convex time set, and the full Hamilton equations hold only
where the constructed lift actually lies in the original patch. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Function Filter
open scoped ContDiff Topology

namespace CannasHarness.Chapter24ActualFixedLevelCyclicLift
open Chapter24ActualDarbouxReductionRows Chapter24ActualCyclicProjectedDomain
  Chapter24ActualFixedLevelDiscardedDrift Chapter24ActualCyclicReconstruction

variable {n : ℕ}

/-- Same marked signed endpoint integral and actual phase coordinates.
There is no requirement of one common rectangle covering the path. -/
def fixedLevelCyclicLift
    (V : Reduced n → ℝ) (r : ℝ → Reduced n) (c t₀ a₀ t : ℝ) : Full n :=
  fixedSlice (reconstructedPosition (V ∘ r) t₀ a₀ t) c (r t)

theorem fixedLevelCyclicLift_initial
    (V : Reduced n → ℝ) (r : ℝ → Reduced n) (c t₀ a₀ : ℝ) :
    fixedLevelCyclicLift V r c t₀ a₀ t₀ = fixedSlice a₀ c (r t₀) := by
  rw [fixedLevelCyclicLift,reconstructedPosition_initial]

private theorem pair_derivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {J : Set ℝ} {t : ℝ}
    {f : ℝ → E} {g : ℝ → F} {df : E} {dg : F}
    (hf : HasDerivWithinAt f df J t) (hg : HasDerivWithinAt g dg J t) :
    HasDerivWithinAt (fun u => (f u,g u)) (df,dg) J t := by
  simpa [ContinuousLinearMap.smulRight_apply] using
    (hf.hasFDerivWithinAt.prodMk hg.hasFDerivWithinAt).hasDerivWithinAt

theorem fixedLevelCyclicLift_hasDerivWithinAt
    {J : Set ℝ} (hJ : IsCompact J) (hconv : Convex ℝ J)
    (V : Reduced n → ℝ) (r Y : ℝ → Reduced n)
    (hν : ContinuousOn (V ∘ r) J)
    (hr : ∀ t ∈ J, HasDerivWithinAt r (Y t) J t)
    (c t₀ a₀ : ℝ) (ht₀ : t₀ ∈ J) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fixedLevelCyclicLift V r c t₀ a₀)
      (((Y t).1,V (r t)),((Y t).2,0)) J t := by
  have hA := reconstructedPosition_hasDerivWithinAt hJ hconv hν t₀ a₀ ht₀ ht
  have hp := (ContinuousLinearMap.fst ℝ (N n) (N n)).hasFDerivAt.comp_hasDerivWithinAt t (hr t ht)
  have hq := (ContinuousLinearMap.snd ℝ (N n) (N n)).hasFDerivAt.comp_hasDerivWithinAt t (hr t ht)
  exact pair_derivative (pair_derivative hp hA)
    (pair_derivative hq (hasDerivWithinAt_const t J c))

/-- Original native Hamilton lift, supplied the retained trajectory for
the genuine descended K. Smoothness and representative independence of
the *original* speed are derived solely from fixed-level fibers. -/
theorem actual_fixed_level_reconstruction_from_retained
    {J : Set ℝ} (hJ : IsCompact J) (hconv : Convex ℝ J)
    {U : Set (Full n)} (hU : IsOpen U) (H : Full n → ℝ)
    (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (lastPosition : Full n) = 0)
    (K : Reduced n → ℝ) (c : ℝ)
    (hK : ∀ r a, fixedSlice a c r ∈ U → K r = H (fixedSlice a c r))
    (hconn : ∀ r : Reduced n, IsPreconnected (actualCyclicFiber U (r,c)))
    (r Y : ℝ → Reduced n) (hr : ∀ t ∈ J, HasDerivWithinAt r (Y t) J t)
    (hPath : MapsTo r J (cyclicLevelBase U c))
    (hY : ∀ t ∈ J, ∀ v, reducedDarboux (Y t) v = fderiv ℝ K (r t) v)
    (t₀ a₀ : ℝ) (ht₀ : t₀ ∈ J) :
    ∃ V : Reduced n → ℝ, ContDiffOn ℝ ∞ V (cyclicLevelBase U c) ∧
      (∀ q a, fixedSlice a c q ∈ U → V q = originalDiscardedDrift H (fixedSlice a c q)) ∧
      let γ := fixedLevelCyclicLift V r c t₀ a₀
      γ t₀ = fixedSlice a₀ c (r t₀) ∧
      (∀ t ∈ J, let X : Full n := (((Y t).1,V (r t)),((Y t).2,0))
        HasDerivWithinAt γ X J t ∧
        (γ t ∈ U → ∀ w, fullDarboux X w = fderiv ℝ H (γ t) w)) ∧
      (fixedSlice a₀ c (r t₀) ∈ U → ∀ᶠ t in 𝓝[J] t₀, γ t ∈ U) := by
  obtain ⟨V,hV,he,_⟩ := actual_fixed_level_smooth_discarded_drift hU H hH hzero c hconn
  let γ := fixedLevelCyclicLift V r c t₀ a₀
  have hν : ContinuousOn (V ∘ r) J :=
    hV.continuousOn.comp (fun t ht => (hr t ht).continuousWithinAt) hPath
  have hi : γ t₀ = fixedSlice a₀ c (r t₀) := fixedLevelCyclicLift_initial V r c t₀ a₀
  have hd (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt γ (((Y t).1,V (r t)),((Y t).2,0)) J t :=
    fixedLevelCyclicLift_hasDerivWithinAt hJ hconv V r Y hν hr c t₀ a₀ ht₀ ht
  refine ⟨V,hV,he,hi,?_,?_⟩
  · intro t ht
    dsimp only
    refine ⟨hd t ht,?_⟩
    intro hz w
    exact actual_fixed_level_hamilton_pairing hU H hH hzero K V c hK he (r t) (Y t)
      (reconstructedPosition (V ∘ r) t₀ a₀ t) hz (hY t ht) w
  · intro h₀
    have hz : γ t₀ ∈ U := hi.symm ▸ h₀
    exact (hd t₀ ht₀).continuousWithinAt (hU.mem_nhds hz)

/-- Genuine other Hamilton lifts on this same admissible time set are
the same lift for the same retained curve, fixed level and initial point.
The horizon may pass through more than one local anchor neighborhood. -/
theorem actual_fixed_level_cyclic_lift_unique
    {J : Set ℝ} (hJ : IsCompact J) (hconv : Convex ℝ J)
    {U : Set (Full n)} (H : Full n → ℝ) (V : Reduced n → ℝ)
    (c : ℝ) (he : ∀ q a, fixedSlice a c q ∈ U → V q = originalDiscardedDrift H (fixedSlice a c q))
    (r : ℝ → Reduced n) (hν : ContinuousOn (V ∘ r) J)
    (t₀ a₀ : ℝ) (ht₀ : t₀ ∈ J) (B : ℝ → ℝ) (hinit : B t₀ = a₀)
    (hB : ∀ t ∈ J, fixedSlice (B t) c (r t) ∈ U)
    (hBH : ∀ t ∈ J, ∃ X : Full n,
      HasDerivWithinAt (fun s => fixedSlice (B s) c (r s)) X J t ∧
      ∀ w, fullDarboux X w = fderiv ℝ H (fixedSlice (B t) c (r t)) w) :
    EqOn (fun t => fixedSlice (B t) c (r t)) (fixedLevelCyclicLift V r c t₀ a₀) J := by
  have hD (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt B ((V ∘ r) t) J t := by
    obtain ⟨X,hX,hHX⟩ := hBH t ht
    let L : Full n →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (N n) ℝ).comp
        (ContinuousLinearMap.fst ℝ (N n × ℝ) (N n × ℝ))
    have h := L.hasFDerivAt.comp_hasDerivWithinAt t hX
    have hXeq : L X = (V ∘ r) t := by
      change X.1.2 = V (r t)
      exact (actual_last_Darboux_tangent_rows _ X hHX).1.trans (he (r t) (B t) (hB t ht)).symm
    rw [hXeq] at h
    exact h
  have hu := reconstructedPosition_unique hJ hconv hν hD t₀ a₀ ht₀ hinit
  intro t ht
  change fixedSlice (B t) c (r t) =
    fixedSlice (reconstructedPosition (V ∘ r) t₀ a₀ t) c (r t)
  rw [hu ht]

#print axioms fixedLevelCyclicLift_initial
#print axioms fixedLevelCyclicLift_hasDerivWithinAt
#print axioms actual_fixed_level_reconstruction_from_retained
#print axioms actual_fixed_level_cyclic_lift_unique
end CannasHarness.Chapter24ActualFixedLevelCyclicLift
