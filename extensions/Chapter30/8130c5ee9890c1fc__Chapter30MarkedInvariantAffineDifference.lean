import CannasHarness.Chapter30MarkedActualTwoPullback

/-! The actual signed difference of the two smooth original coordinate
forms on the unchanged affine IFT comparison source. Its exterior
identity is derived from true pullback naturality and derivative
linearity; full zero-slice vanishing comes from the implemented
marked first jet. Invariance comes from the actual local action
identity differentiated inside the same genuine open source. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 690000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Topology

variable {G : Type*} [Group G] {E N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
local notation "X" => (E × N₀)
local notation "Y" => (E × N₁)
local notation "A₀" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "A₁" => (Y [⋀^Fin 2]→L[ℝ] ℝ)

def markedTwoDifference (f : X → Y) (B₀ : X → A₀) (B₁ : Y → A₁) : X → A₀ :=
  fun p => markedTwoPullback f B₁ p - B₀ p

theorem markedTwoDifference_exterior_balance {f : X → Y} {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f U) (hfUV : MapsTo f U V)
    {B₀ : X → A₀} {B₁ : Y → A₁} (h₀ : ContDiffOn ℝ ∞ B₀ U) (h₁ : ContDiffOn ℝ ∞ B₁ V)
    {p : X} (hp : p ∈ U) :
    markedExteriorTwo (markedTwoDifference f B₀ B₁) p =
      (markedExteriorTwo B₁ (f p)).compContinuousLinearMap (fderiv ℝ f p) -
        markedExteriorTwo B₀ p := by
  have hP := markedTwoPullback_smoothOn hU hf h₁ hfUV
  have hdP := ((hP p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hd₀ := ((h₀ p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  unfold markedTwoDifference
  conv_lhs =>
    unfold markedExteriorTwo
    rw [fderiv_fun_sub hdP hd₀]
  change ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℝ (_-_) = _
  rw [map_sub]
  change markedExteriorTwo (markedTwoPullback f B₁) p - markedExteriorTwo B₀ p = _
  rw [markedTwoPullback_exterior_naturalOn hU hV hf h₁ hfUV hp]

theorem markedTwoDifference_smoothClosed {f : X → Y} {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f U) (hfUV : MapsTo f U V)
    {B₀ : X → A₀} {B₁ : Y → A₁} (h₀ : ContDiffOn ℝ ∞ B₀ U) (h₁ : ContDiffOn ℝ ∞ B₁ V)
    (hc₀ : ∀ p ∈ U, markedExteriorTwo B₀ p = 0) (hc₁ : ∀ p ∈ V, markedExteriorTwo B₁ p = 0) :
    ContDiffOn ℝ ∞ (markedTwoDifference f B₀ B₁) U ∧
      ∀ p ∈ U, markedExteriorTwo (markedTwoDifference f B₀ B₁) p = 0 := by
  refine ⟨(markedTwoPullback_smoothOn hU hf h₁ hfUV).sub h₀, fun p hp => ?_⟩
  rw [markedTwoDifference_exterior_balance hU hV hf hfUV h₀ h₁ hp,hc₀ p hp,hc₁ _ (hfUV hp)]
  exact sub_eq_zero.mpr (by rfl)

theorem markedTwoDifference_zero_of_marked_affine_jet
    {A : E → X ≃L[ℝ] Y} {f : X → Y} (he : f = markedAffineJet A)
    (B₀ : X → A₀) (B₁ : Y → A₁) (x : E)
    (hA : ContDiffAt ℝ ∞ (fun y => (A y : X →L[ℝ] Y)) x)
    (hAx : ∀ t : E, A x (t,0) = (t,0))
    (hB : (B₁ (x,0)).compContinuousLinearMap (A x : X →L[ℝ] Y) = B₀ (x,0)) :
    markedTwoDifference f B₀ B₁ (x,0) = 0 := by
  change (B₁ (f (x,0))).compContinuousLinearMap (fderiv ℝ f (x,0)) - B₀ (x,0) = 0
  rw [he,markedAffineJet_twoForm_pullback_zero A x hA hAx B₀ B₁ hB,sub_self]

section Action
variable (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)
local notation "R₀" => (splitLinearRepresentation ρ η₀)
local notation "R₁" => (splitLinearRepresentation ρ η₁)

theorem markedComparison_fderiv_equivariant {f : X → Y} {O : Set X} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hinv : ∀ g : G, MapsTo (R₀ g) O O)
    (heq : ∀ (g : G) (p : X), p ∈ O → f (R₀ g p) = R₁ g (f p))
    (g : G) {p : X} (hp : p ∈ O) (u : X) :
    fderiv ℝ f (R₀ g p) (R₀ g u) = R₁ g (fderiv ℝ f p u) := by
  let L₀ : X →L[ℝ] X := (R₀ g).toContinuousLinearMap
  let L₁ : Y →L[ℝ] Y := (R₁ g).toContinuousLinearMap
  let J := fderiv ℝ f
  have hF (q : X) (hq : q ∈ O) : HasFDerivAt f (J q) q :=
    ((hf q hq).contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp) |>.hasFDerivAt
  have h₀ : HasFDerivAt (f ∘ L₀) ((J (L₀ p)).comp L₀) p :=
    HasFDerivAt.comp (E := X) (F := X) (G := Y) (f := L₀) (g := f) p
      (hF (L₀ p) (hinv g hp)) L₀.hasFDerivAt
  have h₁ : HasFDerivAt (L₁ ∘ f) (L₁.comp (J p)) p :=
    HasFDerivAt.comp (E := X) (F := Y) (G := Y) (f := f) (g := L₁) p
      L₁.hasFDerivAt (hF p hp)
  have he : (f ∘ L₀) =ᶠ[𝓝 p] (L₁ ∘ f) := by
    filter_upwards [hO.mem_nhds hp] with q hq
    exact heq g q hq
  have hder := h₀.unique (h₁.congr_of_eventuallyEq he)
  exact congrArg (fun A : X →L[ℝ] Y => A u) hder

theorem markedTwoDifference_equivariant {f : X → Y} {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfUV : MapsTo f U V)
    (hinv : ∀ g : G, MapsTo (R₀ g) U U)
    (heq : ∀ (g : G) (p : X), p ∈ U → f (R₀ g p) = R₁ g (f p))
    {B₀ : X → A₀} {B₁ : Y → A₁}
    (h₀ : ∀ (g : G) (p : X), p ∈ U → ∀ u v : X, B₀ (R₀ g p) ![R₀ g u,R₀ g v] = B₀ p ![u,v])
    (h₁ : ∀ (g : G) (q : Y), q ∈ V → ∀ u v : Y, B₁ (R₁ g q) ![R₁ g u,R₁ g v] = B₁ q ![u,v])
    (g : G) (p : X) (hp : p ∈ U) (u v : X) :
    markedTwoDifference f B₀ B₁ (R₀ g p) ![R₀ g u,R₀ g v] =
      markedTwoDifference f B₀ B₁ p ![u,v] := by
  simp only [markedTwoDifference,ContinuousAlternatingMap.sub_apply,markedTwoPullback_slots]
  rw [heq g p hp,markedComparison_fderiv_equivariant ρ η₀ η₁ hU hf hinv heq g hp u,
    markedComparison_fderiv_equivariant ρ η₀ η₁ hU hf hinv heq g hp v,
    h₀ g p hp u v,h₁ g (f p) (hfUV hp)]

/-- The actual difference on the same original affine window;
no closed difference, invariant primitive, or separate ambient
shooting map is an input. -/
theorem actual_affine_window_closed_relative_difference
    (A : E → X ≃L[ℝ] Y) (e : OpenPartialHomeomorph X Y)
    (he : (e : X → Y) = markedAffineJet A)
    (hs : ContDiffOn ℝ ∞ e e.source)
    (hinv : ∀ g : G, MapsTo (R₀ g) e.source e.source)
    (heq : ∀ (g : G) (p : X), p ∈ e.source → e (R₀ g p) = R₁ g (e p))
    (B₀ : X → A₀) (B₁ : Y → A₁)
    (h₀ : ContDiffOn ℝ ∞ B₀ e.source) (h₁ : ContDiffOn ℝ ∞ B₁ e.target)
    (hc₀ : ∀ p ∈ e.source, markedExteriorTwo B₀ p = 0)
    (hc₁ : ∀ p ∈ e.target, markedExteriorTwo B₁ p = 0)
    (h₀inv : ∀ (g : G) (p : X), p ∈ e.source → ∀ u v : X, B₀ (R₀ g p) ![R₀ g u,R₀ g v] = B₀ p ![u,v])
    (h₁inv : ∀ (g : G) (q : Y), q ∈ e.target → ∀ u v : Y, B₁ (R₁ g q) ![R₁ g u,R₁ g v] = B₁ q ![u,v])
    (hMark : ∀ x : E, (x,(0 : N₀)) ∈ e.source →
      ContDiffAt ℝ ∞ (fun y => (A y : X →L[ℝ] Y)) x ∧
      (∀ t : E, A x (t,0) = (t,0)) ∧
      (B₁ (x,0)).compContinuousLinearMap (A x : X →L[ℝ] Y) = B₀ (x,0)) :
    let δ := markedTwoDifference e B₀ B₁
    ContDiffOn ℝ ∞ δ e.source ∧
      (∀ p ∈ e.source, markedExteriorTwo δ p = 0) ∧
      (∀ x : E, (x,(0 : N₀)) ∈ e.source → δ (x,0) = 0) ∧
      ∀ (g : G) (p : X), p ∈ e.source → ∀ u v : X,
        δ (R₀ g p) ![R₀ g u,R₀ g v] = δ p ![u,v] := by
  obtain ⟨hd,hc⟩ := markedTwoDifference_smoothClosed e.open_source e.open_target hs e.mapsTo
    h₀ h₁ hc₀ hc₁
  refine ⟨hd,hc,?_,markedTwoDifference_equivariant ρ η₀ η₁ e.open_source hs e.mapsTo hinv heq h₀inv h₁inv⟩
  intro x hx
  obtain ⟨hA,hAx,hB⟩ := hMark x hx
  exact markedTwoDifference_zero_of_marked_affine_jet he B₀ B₁ x hA hAx hB

end Action
end Cannas.ActualCoisotropicAffine
