import CannasHarness.Chapter30MarkedActualRelativeMoserPencil

/-! On one further genuinely invariant open neighborhood of the
fixed marked center, the actual inverse has one finite operator
norm bound for the entire closed buffered clock. This does not
require the original compact split action to be isometric.
No associated uniform existence interval for the nonlinear ODE
is claimed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 680000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Topology

variable {G E N : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "X" => (E × N)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "Clock" => (X × ℝ)
local notation "R" => (splitLinearRepresentation ρ η)
local notation "K" => (Icc (-1:ℝ) 2)

/-- A spatial open subwindow carrying a uniform strict bound for the
same inverse, including its explicit covector operator estimate.
All bound assertions are on the genuinely invertible joint domain. -/
theorem exists_marked_fixed_center_uniform_inverse_bound
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set X} {B δ : X → Two} {α : X → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) (hFix : ∀ g : G, ρ g x = x) :
    let D := markedPencilLocus B δ (markedRadialCore O)
    ∃ (W : Set X) (C : ℝ), IsOpen W ∧ (x,(0:N)) ∈ W ∧ 0 < C ∧
      W ⊆ markedCompactClockCore D K ∧ (∀ g : G, MapsTo (R g) W W) ∧
      (∀ p ∈ W, ∀ t ∈ K, ‖markedPencilInverse B δ (p,t)‖ < C) ∧
      ∀ p ∈ W, ∀ t ∈ K, ∀ v : Cov, ‖markedPencilInverse B δ (p,t) v‖ ≤ C * ‖v‖ := by
  let p₀ : X := (x,0)
  let D := markedPencilLocus B δ (markedRadialCore O)
  let V := markedCompactClockCore D K
  let f : Clock → ℝ := fun z => ‖markedPencilInverse B δ z‖
  have hi : ContinuousOn (markedPencilInverse B δ) D := h.inverseSmooth.continuousOn
  have hn := (continuous_norm (E := Cov →L[ℝ] X)).comp_continuousOn hi
  have hf : ContinuousOn f D := hn
  have hp : p₀ ∈ V := (h.commonMark x).2 hx
  have hC : MapsTo (fun t : ℝ => (p₀,t)) K D := fun _ hₜ => h.commonClock ⟨hp,hₜ⟩
  have h₁ : ContinuousOn (fun t : ℝ => f (p₀,t)) K :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn hC
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 2)).bddAbove_image h₁
  let C := max b 0 + 1
  have hCpos : 0 < C := by
    dsimp [C]
    have hm : 0 ≤ max b 0 := le_max_right _ _
    linarith
  have hlt (t : ℝ) (ht : t ∈ K) : f (p₀,t) < C := by
    have hb' : f (p₀,t) ≤ b := hb ⟨t,ht,rfl⟩
    exact (hb'.trans (le_max_left _ _)).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  let D' := D ∩ f ⁻¹' Iio C
  have hD' : IsOpen D' := hf.isOpen_inter_preimage h.jointOpen isOpen_Iio
  let V' := markedCompactClockCore D' K
  have hV' : IsOpen V' := markedCompactClockCore_isOpen hD' isCompact_Icc
  have h₀' : p₀ ∈ V' := fun t ht => ⟨hC ht,hlt t ht⟩
  let W := compactLinearInvariantCore R V'
  have hW : IsOpen W :=
    compactLinearInvariantCore_isOpen R V' (splitLinearRepresentation_continuous ρ η hρ hη) hV'
  have hpW : p₀ ∈ W := by
    intro g
    change R g (x,0) ∈ V'
    rw [splitLinearRepresentation_apply,hFix g,map_zero]
    exact h₀'
  have hs : W ⊆ V' := compactLinearInvariantCore_subset R V'
  have hWV : W ⊆ V := fun p hw t ht => ((hs hw) t ht).1
  have hBV (p : X) (hw : p ∈ W) (t : ℝ) (ht : t ∈ K) :
      ‖markedPencilInverse B δ (p,t)‖ < C := ((hs hw) t ht).2
  refine ⟨W,C,hW,hpW,hCpos,hWV,compactLinearInvariantCore_mapsTo R V',hBV,?_⟩
  intro p hw t ht v
  exact ((markedPencilInverse B δ (p,t)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hBV p hw t ht).le (norm_nonneg v))

end Cannas.ActualCoisotropicAffine
