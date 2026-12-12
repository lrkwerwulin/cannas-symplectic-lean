import CannasHarness.Chapter19OriginalLegendreUniformConstants
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Variation.Ch19OriginalShortEulerLagrangeMinimum
open Ch19ActualFirstVariation Ch19ActualVariationByParts Ch19UniformHessianLocalMinimum Ch19OriginalLegendreUniformConstants
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Restricting a genuine smooth path does not change its actual velocity,
including newly created closed endpoints. No velocity equality is input. -/
theorem derivWithin_eqOn_subinterval (f : ℝ → A) (a b c d : ℝ)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) (hf : ContDiffOn ℝ ∞ f (Icc a b)) :
    EqOn (derivWithin f (Icc c d)) (derivWithin f (Icc a b)) (Icc c d) := by
  have hsub := Icc_subset_Icc hac hdb
  intro t ht
  have hd := ((hf.differentiableOn (by simp)) t (hsub ht)).hasDerivWithinAt
  exact (hd.mono hsub).derivWithin (uniqueDiffOn_Icc hcd t ht)

/-- Original pointwise E-L restricts to actual nondegenerate subintervals,
using the newly created interval's ACTUAL derivatives in BOTH places. -/
theorem eulerLagrangeOn_restrict (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b c d : ℝ)
    (hab : a < b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hEL : EulerLagrangeOn F γ a b) :
    EulerLagrangeOn F γ c d := by
  have hv := derivWithin_eqOn_subinterval γ a b c d hac hcd hdb hγ.1
  have hphase (t : ℝ) (ht : t ∈ Icc c d) : phase γ c d t = phase γ a b t := Prod.ext rfl (hv ht)
  let Q := fun s => velocityCovector F (phase γ a b s)
  have hp := phase_contDiffOn γ a b hab hγ.1
  have hmap : MapsTo (phase γ a b) (Icc a b) (U ×ˢ (univ : Set A)) := fun _ ht => ⟨hγ.2.1 ht, mem_univ _⟩
  have hQ : ContDiffOn ℝ ∞ Q (Icc a b) := (partial_covectors_contDiffOn U F hU hF).2.comp hp hmap
  intro t ht u
  have htf : t ∈ Ioo a b := ⟨lt_of_le_of_lt hac ht.1, lt_of_lt_of_le ht.2 hdb⟩
  have hcc := Ioo_subset_Icc_self ht
  have hsmooth : ContDiffOn ℝ ∞ (fun s => Q s u) (Icc a b) := hQ.clm_apply contDiffOn_const
  have hder := derivWithin_eqOn_subinterval (fun s => Q s u) a b c d hac hcd hdb hsmooth
  have hsame : EqOn (fun s => velocityCovector F (phase γ c d s) u) (fun s => Q s u) (Icc c d) := by
    intro s hs
    change velocityCovector F (phase γ c d s) u = velocityCovector F (phase γ a b s) u
    rw [hphase s hs]
  change fderiv ℝ (fun x : A => F (x, derivWithin γ (Icc c d) t)) (γ t) u =
    derivWithin (fun s => velocityCovector F (phase γ c d s) u) (Icc c d) t
  rw [hv hcc, derivWithin_congr hsame (hsame hcc), hder hcc]
  exact hEL t htf u

variable [FiniteDimensional ℝ A]

/-- FULL ORIGINAL Theorem19.3, the unchanged historical interface:
original pointwise positive velocity Hessian + original smooth E-L path
construct ONE positive short-time bound for ALL subintervals and the
ORIGINAL genuine C1 local minimum. No uniform Hessian, second-variation,
Poincare, remainder, stationary or minimum witness is an input. -/
theorem shortEulerLagrangeMinimizes (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ) :
    shortEulerLagrangeMinimizesStatement U F γ a b := by
  letI := FiniteDimensional.complete ℝ A
  intro hU hF hpos hγ hEL
  by_cases hab : a < b
  · obtain ⟨δ, m, C, hδ, hm, hC, hH⟩ := original_legendre_constructs_uniform_constants U F γ a b hab hU hF hpos hγ
    let ε := min 1 (m / (C + 1))
    have hε : 0 < ε := by dsimp [ε]; exact lt_min zero_lt_one (div_pos hm (by linarith))
    refine ⟨ε, hε, ?_⟩
    intro c d hac hcd hdb hsmall
    have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
    have hγsub : IsAdmissible U γ c d (γ c) (γ d) := ⟨hγ.1.mono hsub, hγ.2.1.mono hsub (subset_refl U), rfl, rfl⟩
    have hELsub := eulerLagrangeOn_restrict U F γ a b c d hab hac hcd hdb hU hF hγ hEL
    have hv := derivWithin_eqOn_subinterval γ a b c d hac hcd hdb hγ.1
    have hHsub : UniformPhaseHessianLower F γ c d δ m C := by
      intro t ht z hz u v
      have heq : phase γ c d t = phase γ a b t := Prod.ext rfl (hv ht)
      rw [heq] at hz
      exact hH t (hsub ht) z hz u v
    have hℓ : 0 < d - c := sub_pos.mpr hcd
    have h1 : d - c < 1 := lt_of_lt_of_le hsmall (min_le_left _ _)
    have hratio : d - c < m / (C + 1) := lt_of_lt_of_le hsmall (min_le_right _ _)
    have hlength : (d - c) * (C + 1) < m := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hratio
    have hsq : (d - c) ^ 2 ≤ d - c := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq hC
    have hshort : C * (d - c) ^ 2 ≤ m := by nlinarith
    exact uniform_native_hessian_local_minimum U F γ c d δ m C hcd hU hF hγsub hELsub hδ hm hC hHsub hshort
  · refine ⟨1, zero_lt_one, ?_⟩
    intro c d hac hcd hdb _hsmall
    exact False.elim (hab (lt_of_le_of_lt hac (lt_of_lt_of_le hcd hdb)))

#print axioms derivWithin_eqOn_subinterval
#print axioms eulerLagrangeOn_restrict
#print axioms shortEulerLagrangeMinimizes
end CannasHarness.Variation.Ch19OriginalShortEulerLagrangeMinimum
