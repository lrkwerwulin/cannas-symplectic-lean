import CannasHarness.Chapter30MarkedActualConstructedMomentRestriction

/-! At an original point of the actual retained comparison domain, the
same native comparison differential intertwines the full moment
differentials and their literal kernels. Restricted form equality is the
original signed pullback evaluated on the same kernel vectors. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 630000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Manifold Topology

variable {G D E N₀ N₁ : Type} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
local notation "X" => (E × N₀)
local notation "Y" => (E × N₁)
local notation "Dual" => (D →L[ℝ] ℝ)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)

structure MarkedActualMomentKernelComparison
    (e : OpenPartialHomeomorph X Y) (p : X)
    (B₀ : X → Two) (B₁ : Y → Two') (μ₀ : X → Dual) (μ₁ : Y → Dual)
    (J : X ≃L[ℝ] Y)
    (K : (fderiv ℝ μ₀ p).ker ≃L[ℝ] (fderiv ℝ μ₁ (e p)).ker) : Prop where
  ambientForward : (J : X →L[ℝ] Y) = fderiv ℝ e p
  ambientInverse : (J.symm : Y →L[ℝ] X) = fderiv ℝ e.symm (e p)
  momentDerivative : (fderiv ℝ μ₁ (e p)).comp (J : X →L[ℝ] Y) = fderiv ℝ μ₀ p
  sameRankCondition : Surjective (fderiv ℝ μ₀ p) ↔ Surjective (fderiv ℝ μ₁ (e p))
  kernelForward : ∀ u : (fderiv ℝ μ₀ p).ker, ((K u) : Y) = J u
  kernelInverse : ∀ v : (fderiv ℝ μ₁ (e p)).ker, ((K.symm v) : X) = J.symm v
  kernelForm : ∀ u v : (fderiv ℝ μ₀ p).ker,
    B₁ (e p) ![((K u) : Y),((K v) : Y)] = B₀ p ![(u : X),(v : X)]

/-- An actual regular condition on either side of the very same
retained moment comparison is equivalent to the other. The map of
physical kernels is constructed from the real forward and inverse
differentials, not chosen independently. -/
theorem actual_marked_moment_kernel_comparison_of_retained_comparison
    (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)
    {A : E → X ≃L[ℝ] Y} {U : Set E} {S₀ : Set X} {S₁ : Set Y} {x : E}
    {B₀ : X → Two} {B₁ : Y → Two'} {μ₀ : X → Dual} {μ₁ : Y → Dual}
    {d e : OpenPartialHomeomorph X Y}
    (H : MarkedActualConstructedMomentRestriction ρ η₀ η₁ A U S₀ S₁ x B₀ B₁ μ₀ μ₁ d e)
    {p : X} (hp : p ∈ e.source) (hμ₁ : DifferentiableAt ℝ μ₁ (e p)) :
    ∃ (J : X ≃L[ℝ] Y) (K : (fderiv ℝ μ₀ p).ker ≃L[ℝ] (fderiv ℝ μ₁ (e p)).ker),
      MarkedActualMomentKernelComparison e p B₀ B₁ μ₀ μ₁ J K := by
  let q := e p
  have hq : q ∈ e.target := e.map_source hp
  let F := fderiv ℝ e p
  let I := fderiv ℝ e.symm q
  have hF : HasFDerivAt e F p :=
    ((H.forwardSmooth p hp).contDiffAt (e.open_source.mem_nhds hp)).differentiableAt
      (by simp) |>.hasFDerivAt
  have hI : HasFDerivAt e.symm I q :=
    ((H.inverseSmooth q hq).contDiffAt (e.open_target.mem_nhds hq)).differentiableAt
      (by simp) |>.hasFDerivAt
  have hLeft : ∀ u : X, I (F u) = u := by
    have h : e.symm ∘ e =ᶠ[𝓝 p] id := by
      filter_upwards [e.open_source.mem_nhds hp] with z hz
      exact e.left_inv hz
    have hLI := (hI.comp p hF).unique ((hasFDerivAt_id p).congr_of_eventuallyEq h)
    intro u
    exact congrArg (fun L : X →L[ℝ] X => L u) hLI
  have hRight : ∀ v : Y, F (I v) = v := by
    have h : e ∘ e.symm =ᶠ[𝓝 q] id := by
      filter_upwards [e.open_target.mem_nhds hq] with z hz
      exact e.right_inv hz
    have hF' : HasFDerivAt e F (e.symm q) := by
      rw [e.left_inv hp]
      exact hF
    have hRI := (hF'.comp q hI).unique ((hasFDerivAt_id q).congr_of_eventuallyEq h)
    intro v
    exact congrArg (fun L : Y →L[ℝ] Y => L v) hRI
  let J := ContinuousLinearEquiv.equivOfInverse F I hLeft hRight
  let T₀ := fderiv ℝ μ₀ p
  let T₁ := fderiv ℝ μ₁ q
  have hm : μ₁ ∘ e =ᶠ[𝓝 p] μ₀ := by
    filter_upwards [e.open_source.mem_nhds hp] with z hz
    exact H.forwardMoment hz
  have hComp : T₁.comp F = T₀ :=
    ((hμ₁.hasFDerivAt.comp p hF).congr_of_eventuallyEq hm.symm).fderiv.symm
  have hj (u : X) : T₁ (J u) = T₀ u :=
    congrArg (fun L : X →L[ℝ] Dual => L u) hComp
  have hji (v : Y) : T₀ (J.symm v) = T₁ v := by
    rw [← hj,J.apply_symm_apply]
  let kf : T₀.ker →L[ℝ] T₁.ker :=
    (F.comp T₀.ker.subtypeL).codRestrict T₁.ker (fun u => by
      change T₁ (J u) = 0
      exact (hj u).trans u.property)
  let ki : T₁.ker →L[ℝ] T₀.ker :=
    (I.comp T₁.ker.subtypeL).codRestrict T₀.ker (fun v => by
      change T₀ (J.symm v) = 0
      exact (hji v).trans v.property)
  let K := ContinuousLinearEquiv.equivOfInverse kf ki
    (fun u => Subtype.ext (hLeft u)) (fun v => Subtype.ext (hRight v))
  refine ⟨J,K,rfl,rfl,hComp,?_,fun _ => rfl,fun _ => rfl,?_⟩
  · constructor
    · intro hs b
      obtain ⟨u,hu⟩ := hs b
      exact ⟨J u,(hj u).trans hu⟩
    · intro hs b
      obtain ⟨v,hv⟩ := hs b
      exact ⟨J.symm v,(hji v).trans hv⟩
  · intro u v
    change B₁ q ![F u,F v] = B₀ p ![(u : X),(v : X)]
    rw [← markedTwoPullback_slots e B₁ p (u : X) (v : X),H.forwardPullback hp]

end Cannas.ActualCoisotropicAffine
