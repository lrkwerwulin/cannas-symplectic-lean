import CannasHarness.Chapter19ActualLegendreVelocityBlocks
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The original variational equation is equivalent to the displayed
second-order ODE, with the same minus sign on the mixed term. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Filter Function ContinuousLinearMap
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch19ActualLegendre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def phaseField (F : Phase E → ℝ) (z : Phase E) : Phase E := (z.2, acceleration F z)

theorem phaseField_contDiffOn [FiniteDimensional ℝ E]
    {F : Phase E → ℝ} {S : Set (Phase E)} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F S) (hB : Nonsingular F S) :
    ContDiffOn ℝ ∞ (phaseField F) S :=
  contDiffOn_snd.prodMk (acceleration_contDiffOn hS hF hB)

theorem hasDerivAt_momentum_phase {F : Phase E → ℝ}
    {γ v : ℝ → E} {t : ℝ} {a : E}
    (hM : DifferentiableAt ℝ (momentum F) (γ t, v t))
    (hγ : HasDerivAt γ (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s : ℝ => momentum F (γ s, v s))
      (mixedBlock F (γ t, v t) (v t) + velocityBlock F (γ t, v t) a) t := by
  have h := hM.hasFDerivAt.comp_hasDerivAt t (hγ.prodMk hv)
  rw [momentum_fderiv_apply hM] at h
  exact h

theorem actual_eulerLagrange_iff_acceleration [FiniteDimensional ℝ E]
    {F : Phase E → ℝ} {S : Set (Phase E)} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F S) {γ v : ℝ → E} {t : ℝ} {a : E}
    (hz : (γ t, v t) ∈ S) (hB : Bijective (velocityBlock F (γ t, v t)))
    (hγ : HasDerivAt γ (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s : ℝ => momentum F (γ s, v s)) (position F (γ t, v t)) t ↔
      a = acceleration F (γ t, v t) := by
  have hM := ((momentum_contDiffOn hS hF) (γ t, v t) hz).contDiffAt (hS.mem_nhds hz)
  have hchain := hasDerivAt_momentum_phase (hM.differentiableAt (by simp)) hγ hv
  let z : Phase E := (γ t, v t)
  have hsolve : (a = acceleration F z) ↔
      mixedBlock F z (v t) + velocityBlock F z a = position F z := by
    change (a = (velocityBlock F z).inverse (position F z - mixedBlock F z (v t))) ↔ _
    rw [eq_comm (a := a), (invertible_of_bijective hB).inverse_apply_eq]
    constructor
    · intro h
      exact ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _)).symm
    · intro h
      exact sub_eq_iff_eq_add.mpr (h.symm.trans (add_comm _ _))
  exact ⟨fun h => hsolve.mpr (hchain.unique h), fun h => hchain.congr_deriv (hsolve.mp h)⟩

/-- Closed physical interval version using the true endpoint-aware velocity.
The original variational equation and the solved ODE are imposed in its interior. -/
theorem actual_eulerLagrangeOn_iff_normalForm [FiniteDimensional ℝ E]
    {F : Phase E → ℝ} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set E)))
    (hB : Nonsingular F (U ×ˢ (univ : Set E)))
    {a b : ℝ} (hab : a < b) {γ : ℝ → E}
    (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) (hm : MapsTo γ (Icc a b) U) :
    let v := fun t : ℝ => derivWithin γ (Icc a b) t
    (∀ t ∈ Ioo a b, HasDerivWithinAt (fun s : ℝ => momentum F (γ s, v s))
        (position F (γ t, v t)) (Icc a b) t) ↔
      ∀ t ∈ Ioo a b, derivWithin v (Icc a b) t = acceleration F (γ t, v t) := by
  dsimp only
  let v := fun t : ℝ => derivWithin γ (Icc a b) t
  have hv : ContDiffOn ℝ ∞ v (Icc a b) := hγ.derivWithin (uniqueDiffOn_Icc hab) (by simp)
  have ht_iff (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivWithinAt (fun s : ℝ => momentum F (γ s, v s))
          (position F (γ t, v t)) (Icc a b) t ↔
        derivWithin v (Icc a b) t = acceleration F (γ t, v t) := by
    have hn := Icc_mem_nhds ht.1 ht.2
    have ht' := Ioo_subset_Icc_self ht
    have dγ := ((hγ t ht').differentiableWithinAt (by simp)).hasDerivWithinAt.hasDerivAt hn
    have dv := ((hv t ht').differentiableWithinAt (by simp)).hasDerivWithinAt.hasDerivAt hn
    have hz : (γ t, v t) ∈ U ×ˢ (univ : Set E) := ⟨hm ht', mem_univ _⟩
    exact ⟨fun h => (actual_eulerLagrange_iff_acceleration (hU.prod isOpen_univ)
        hF hz (hB _ hz) dγ dv).mp (h.hasDerivAt hn),
      fun h => ((actual_eulerLagrange_iff_acceleration (hU.prod isOpen_univ)
        hF hz (hB _ hz) dγ dv).mpr h).hasDerivWithinAt⟩
  exact ⟨fun h t ht => (ht_iff t ht).mp (h t ht), fun h t ht => (ht_iff t ht).mpr (h t ht)⟩

#print axioms phaseField_contDiffOn
#print axioms hasDerivAt_momentum_phase
#print axioms actual_eulerLagrange_iff_acceleration
#print axioms actual_eulerLagrangeOn_iff_normalForm

end CannasHarness.Smooth.Ch19ActualLegendre
