import CannasHarness.Chapter30MarkedEndpointFTC

/-! The actual endpoint integral on the same field from the marked
relative pencil. This is an ODE–Picard equation equivalence and a
quantitative operator estimate, NOT a Picard fixed point or existence. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 330000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)

omit [CompleteSpace X] in
def markedPicardUpdate (F : X × ℝ → X) (p : X) (γ : ℝ → X) (t : ℝ) : X :=
  p + markedEndpointIntegral (fun u => F (γ u,u)) 0 t

omit [CompleteSpace X] in
theorem marked_picard_update_zero (F : X × ℝ → X) (p : X) (γ : ℝ → X) :
    markedPicardUpdate F p γ 0 = p := by
  rw [markedPicardUpdate,marked_endpoint_integral_self,add_zero]

theorem marked_picard_update_hasDerivWithinAt {F : X × ℝ → X} {D : Set (X × ℝ)}
    (hF : ContinuousOn F D) {γ : ℝ → X} (hγ : ContinuousOn γ I)
    (hMap : MapsTo (fun u => (γ u,u)) I D) (p : X) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (markedPicardUpdate F p γ) (F (γ t,t)) I t := by
  have hGraph : ContinuousOn (fun u : ℝ => (γ u,u)) I :=
    hγ.prodMk continuous_id.continuousOn
  have hFγ : ContinuousOn (fun u : ℝ => F (γ u,u)) I := hF.comp hGraph hMap
  exact (marked_endpoint_integral_hasDerivWithinAt isCompact_Icc (convex_Icc 0 1)
    hFγ (show (0:ℝ) ∈ I by norm_num) ht).const_add p

theorem marked_unit_solves_iff_integral {F : X × ℝ → X} {D : Set (X × ℝ)}
    (hF : ContinuousOn F D) {γ : ℝ → X} (hγ : ContinuousOn γ I)
    (hMap : MapsTo (fun u => (γ u,u)) I D) :
    markedUnitCurveSolves F γ ↔ EqOn γ (markedPicardUpdate F (γ 0) γ) I := by
  constructor
  · intro h t ht
    have hGraph : ContinuousOn (fun u : ℝ => (γ u,u)) I :=
      hγ.prodMk continuous_id.continuousOn
    have hFγ : ContinuousOn (fun u : ℝ => F (γ u,u)) I := hF.comp hGraph hMap
    have hJ := marked_endpoint_integral_eq_sub_of_hasDerivWithinAt isCompact_Icc (convex_Icc 0 1)
      hFγ h (show (0:ℝ) ∈ I by norm_num) ht
    rw [markedPicardUpdate,hJ,add_comm,sub_add_cancel]
  · intro h t ht
    exact (marked_picard_update_hasDerivWithinAt hF hγ hMap (γ 0) ht).congr h (h ht)

theorem marked_picard_update_difference_bound {F : X × ℝ → X} {D : Set (X × ℝ)}
    (hF : ContinuousOn F D) {γ ζ : ℝ → X} (hγ : ContinuousOn γ I) (hζ : ContinuousOn ζ I)
    (hγMap : MapsTo (fun u => (γ u,u)) I D) (hζMap : MapsTo (fun u => (ζ u,u)) I D)
    {C : ℝ} (hC : ∀ u ∈ I, ‖F (γ u,u) - F (ζ u,u)‖ ≤ C)
    (p : X) {t : ℝ} (ht : t ∈ I) :
    ‖markedPicardUpdate F p γ t - markedPicardUpdate F p ζ t‖ ≤ t * C := by
  have h0 : (0:ℝ) ∈ I := by norm_num
  have hγGraph : ContinuousOn (fun u : ℝ => (γ u,u)) I :=
    hγ.prodMk continuous_id.continuousOn
  have hζGraph : ContinuousOn (fun u : ℝ => (ζ u,u)) I :=
    hζ.prodMk continuous_id.continuousOn
  have hg : ContinuousOn (fun u : ℝ => F (γ u,u)) I := hF.comp hγGraph hγMap
  have hh : ContinuousOn (fun u : ℝ => F (ζ u,u)) I := hF.comp hζGraph hζMap
  have h := marked_endpoint_integral_sub_norm_le isCompact_Icc (convex_Icc 0 1)
    hg hh h0 ht (fun u hu => hC _ (markedClockBetween_mapsTo (convex_Icc 0 1) h0 ht hu))
  simpa only [markedPicardUpdate,add_sub_add_left_eq_sub,sub_zero,abs_of_nonneg ht.1] using h

section ActualRelativeField

variable {G : Type*} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)

local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)

/-- On the literal invariant entry of the actual signed pencil,
the genuine ODE is equivalent to the genuine signed integral
equation with continuous path in the actual margin. Forward
staying uses the previously proved trapping, not a new hypothesis. -/
theorem actual_marked_pencil_integral_equation_iff
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α) {c : V} {r : ℝ}
    (H : MarkedInvariantUnitCurveControl RR c r (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ (markedRadialCore O)))
    {γ : ℝ → V} (hγ₀ : γ 0 ∈ markedInvariantCurveEntry RR c r) :
    markedUnitCurveSolves (markedRelativeMoserVector B δ α) γ ↔
      ContinuousOn γ I ∧ MapsTo γ I (markedInvariantCurveMargin RR c r) ∧
        EqOn γ (markedPicardUpdate (markedRelativeMoserVector B δ α) (γ 0) γ) I := by
  let F := markedRelativeMoserVector B δ α
  have hMap (hStay : MapsTo γ I (markedInvariantCurveMargin RR c r)) :
      MapsTo (fun u => (γ u,u)) I (markedPencilLocus B δ (markedRadialCore O)) := by
    intro u hu
    exact H.marginJoint ⟨hStay hu,(Icc_subset_Icc (by norm_num) (by norm_num) : I ⊆ K) hu⟩
  constructor
  · intro hODE
    have hγ : ContinuousOn γ I := fun t ht => (hODE t ht).continuousWithinAt
    have hStay : MapsTo γ I (markedInvariantCurveMargin RR c r) :=
      fun t ht => H.trap γ hODE hγ₀ t ht
    exact ⟨hγ,hStay,(marked_unit_solves_iff_integral h.fieldSmooth.continuousOn hγ (hMap hStay)).1 hODE⟩
  · rintro ⟨hγ,hStay,hFix⟩
    exact (marked_unit_solves_iff_integral h.fieldSmooth.continuousOn hγ (hMap hStay)).2 hFix

end ActualRelativeField
end Cannas.ActualCoisotropicAffine
