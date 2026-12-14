import CannasHarness.Chapter30MarkedSmallDisplacement
import Mathlib.Analysis.Asymptotics.Defs

/-! Genuine Fréchet first jets of evaluations of a *supplied*
actual candidate family, proved by a uniform little-o estimate.
No parameter regularity of the family is assumed. Neighborhood
existence, open image and symplectic transport are not inferred. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 780000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology

section Evaluation
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "I" => (Icc (0:ℝ) 1)

def MarkedChosenUniformDisplacement (γ : X → ℝ → X) (S : Set X) (c : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d > 0, ∀ p ∈ S, ‖p-c‖ < d →
    ∀ t ∈ I, ‖γ p t-p‖ ≤ ε*‖p-c‖

/-- Metric little-o on the actual initial set yields both the
ordinary fixed-clock within derivative and the joint within
derivative, including at the ends of the real unit clock. -/
theorem marked_chosen_evaluation_within_firstJet {γ : X → ℝ → X} {S : Set X} {c : X}
    (hMark : ∀ t ∈ I, γ c t = c) (hFlat : MarkedChosenUniformDisplacement γ S c) :
    ∀ t ∈ I, HasFDerivWithinAt (fun p => γ p t) (ContinuousLinearMap.id ℝ X) S c ∧
      HasFDerivWithinAt (fun z : X × ℝ => γ z.1 z.2)
        (ContinuousLinearMap.fst ℝ X ℝ) (S ×ˢ I) (c,t) := by
  intro t ht
  refine ⟨?_,?_⟩
  · rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨d,hd,hsub⟩ := hFlat ε hε
    have hb : Metric.ball c d ∈ 𝓝[S] c :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hd)
    filter_upwards [self_mem_nhdsWithin (s := S),hb] with p hp hb'
    have hn : ‖p-c‖ < d := by simpa only [Metric.mem_ball,dist_eq_norm] using hb'
    have he : γ p t-γ c t - (ContinuousLinearMap.id ℝ X) (p-c) = γ p t-p := by
      rw [hMark t ht]
      change γ p t-c-(p-c) = γ p t-p
      abel
    rw [he]
    exact hsub p hp hn t ht
  · rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨d,hd,hsub⟩ := hFlat ε hε
    have hb : Metric.ball (c,t) d ∈ 𝓝[S ×ˢ I] (c,t) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (c,t) hd)
    filter_upwards [self_mem_nhdsWithin (s := S ×ˢ I),hb] with z hz hzB
    have hn : ‖z-(c,t)‖ < d := by simpa only [Metric.mem_ball,dist_eq_norm] using hzB
    have hn' : ‖z.1-c‖ ≤ ‖z-(c,t)‖ := by
      rw [Prod.norm_def]
      exact le_max_left _ _
    have he : γ z.1 z.2-γ c t - (ContinuousLinearMap.fst ℝ X ℝ) (z-(c,t)) =
        γ z.1 z.2-z.1 := by
      rw [hMark t ht]
      change γ z.1 z.2-c-(z.1-c) = γ z.1 z.2-z.1
      abel
    rw [he]
    exact (hsub z.1 hz.1 (hn'.trans_lt hn) z.2 hz.2).trans (mul_le_mul_of_nonneg_left hn' hε.le)

end Evaluation

section ActualEvaluation
variable {G : Type*} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "X" => (E × N)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "I" => (Icc (0:ℝ) 1)

/-- The actual identity derivative for the supplied genuine
chosen solutions on their actual initial set. Joint regularity is
not a hypothesis: the partial derivative estimate and first-hit
theorem give the needed small displacement on the full unit
clock at once. -/
theorem actual_marked_chosen_evaluation_firstJet
    {O : Set X} {B δ : X → Two} {α : X → Cov}
    (H : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O)
    {S : Set X} (hS : (x,(0:N)) ∈ S) (γ : X → ℝ → X)
    (hγ : ∀ p ∈ S, markedUnitCurveSolves (markedRelativeMoserVector B δ α) (γ p))
    (hStart : ∀ p ∈ S, γ p 0 = p) :
    let c : X := (x,0)
    (∀ t ∈ I, γ c t = c) ∧ MarkedChosenUniformDisplacement γ S c ∧
      ∀ t ∈ I, HasFDerivWithinAt (fun p => γ p t) (ContinuousLinearMap.id ℝ X) S c ∧
        HasFDerivWithinAt (fun z : X × ℝ => γ z.1 z.2)
          (ContinuousLinearMap.fst ℝ X ℝ) (S ×ˢ I) (c,t) := by
  let c : X := (x,0)
  have hFlat : MarkedChosenUniformDisplacement γ S c := by
    intro ε hε
    obtain ⟨r,hr,hD⟩ := exists_actual_marked_unit_small_displacement ρ η H hx hε
    refine ⟨r/2,by positivity,?_⟩
    intro p hp hpc t ht
    have h0 : ‖γ p 0-c‖ < r/2 := by rw [hStart p hp]; exact hpc
    have hf := hD (γ p) (hγ p hp) h0 t ht
    simpa only [hStart p hp] using hf
  have hMark (t : ℝ) (ht : t ∈ I) : γ c t = c := by
    obtain ⟨r,hr,hD⟩ := hFlat 1 (by norm_num)
    have hc : ‖c-c‖ < r := by rwa [sub_self,norm_zero]
    have he := hD c hS hc t ht
    rw [sub_self,norm_zero,mul_zero] at he
    exact sub_eq_zero.mp (norm_le_zero_iff.mp he)
  exact ⟨hMark,hFlat,marked_chosen_evaluation_within_firstJet hMark hFlat⟩

/-- When the supplied initial set is genuinely a neighborhood of
the original marked point, the identity fixed-clock derivative
is unrestricted. This does not supply any such initial set. -/
theorem actual_marked_chosen_evaluation_hasFDerivAt
    {O : Set X} {B δ : X → Two} {α : X → Cov}
    (H : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) {S : Set X} (hS : S ∈ 𝓝 (x,(0:N)))
    (γ : X → ℝ → X)
    (hγ : ∀ p ∈ S, markedUnitCurveSolves (markedRelativeMoserVector B δ α) (γ p))
    (hStart : ∀ p ∈ S, γ p 0 = p) {t : ℝ} (ht : t ∈ I) :
    HasFDerivAt (fun p => γ p t) (ContinuousLinearMap.id ℝ X) (x,0) := by
  have H' := actual_marked_chosen_evaluation_firstJet ρ η H hx (mem_of_mem_nhds hS) γ hγ hStart
  exact (H'.2.2 t ht).1.hasFDerivAt hS

end ActualEvaluation
end Cannas.ActualCoisotropicAffine
