import CannasHarness.Chapter30MarkedConstructedCompactOrbitComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The positive original Hamiltonian sign, with the native
generator defined by the derivative of the actual split orbit
map at 1. Equality is shown on the specified original radial
core by its actual marked-to-point paths, not by a connectedness
hypothesis for the original open or by choosing an equality locus. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 590000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Manifold Topology

variable {D G V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IG" => 𝓘(ℝ,D)
local notation "Dual" => (D →L[ℝ] ℝ)
local notation "Lie" => (TangentSpace IG (1 : G))

/-- The original infinitesimal generator in literal split coordinates.
There is no supplied vector field or supplied differential of the
orbit map. -/
def markedNativeOrbitGenerator
    (R : G →* V ≃L[ℝ] V) (p : V) (ξ : Lie) : V :=
  mfderiv IG 𝓘(ℝ,V) (fun g : G => R g p) 1 ξ

/-- The actual local differential equations of the original moment.
The coefficient (and its whole continuous Lie-dual value) is the
original one, with dμᵡ = ι_(Xᵡ) ω. The coadjoint-equivariance clause
is not needed for this retained-core equality. -/
structure MarkedNativeHamiltonianOn
    (R : G →* V ≃L[ℝ] V) (O : Set V) (B : V → V [⋀^Fin 2]→L[ℝ] ℝ)
    (μ : V → Dual) : Prop where
  orbitDifferentiable : ∀ p ∈ O,
    MDifferentiableAt IG 𝓘(ℝ,V) (fun g : G => R g p) (1 : G)
  momentDifferentiable : ∀ p ∈ O, DifferentiableAt ℝ μ p
  hamiltonian : ∀ p ∈ O, ∀ (ξ : Lie) (v : V),
    fderiv ℝ (fun q => μ q ξ) p v = B p ![markedNativeOrbitGenerator R p ξ,v]

theorem MarkedNativeHamiltonianOn.mono
    {R : G →* V ≃L[ℝ] V} {O O' : Set V} {B : V → V [⋀^Fin 2]→L[ℝ] ℝ}
    {μ : V → Dual} (H : MarkedNativeHamiltonianOn R O B μ) (h : O' ⊆ O) :
    MarkedNativeHamiltonianOn R O' B μ :=
  ⟨fun p hp => H.orbitDifferentiable p (h hp),fun p hp => H.momentDifferentiable p (h hp),
    fun p hp => H.hamiltonian p (h hp)⟩

variable {E N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
  (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)
local notation "X" => (E × N₀)
local notation "Y" => (E × N₁)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)
local notation "R" => (splitLinearRepresentation ρ η₀)
local notation "R'" => (splitLinearRepresentation ρ η₁)

private theorem marked_moment_difference_zero_derivative
    (d : OpenPartialHomeomorph X Y)
    (hC : ContDiffOn ℝ ∞ d d.source)
    (hCov : ∀ (g : G) (p : X), p ∈ d.source → d (R g p) = R' g (d p))
    {B₀ : X → Two} {B₁ : Y → Two'}
    (hPull : EqOn (markedTwoPullback d B₁) B₀ d.source)
    {μ₀ : X → Dual} {μ₁ : Y → Dual}
    (H₀ : MarkedNativeHamiltonianOn R d.source B₀ μ₀)
    (H₁ : MarkedNativeHamiltonianOn R' d.target B₁ μ₁)
    {p : X} (hp : p ∈ d.source) (ξ : Lie) :
    HasFDerivAt (fun q : X => μ₁ (d q) ξ - μ₀ q ξ) (0 : X →L[ℝ] ℝ) p := by
  have hd : DifferentiableAt ℝ d p :=
    ((hC p hp).contDiffAt (d.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hOne : R (1:G) p = p :=
    congrArg (fun L : X ≃L[ℝ] X => L p) (map_one R)
  have hCovOrbit : d ∘ (fun g : G => R g p) = fun g : G => R' g (d p) :=
    funext fun g => hCov g p hp
  have hOrb : fderiv ℝ d p (markedNativeOrbitGenerator R p ξ) =
      markedNativeOrbitGenerator R' (d p) ξ := by
    have h := mfderiv_comp_apply_of_eq (1:G) hd.mdifferentiableAt
      (H₀.orbitDifferentiable p hp) hOne ξ
    rw [hCovOrbit,mfderiv_eq_fderiv] at h
    exact h.symm
  have hEq : (fderiv ℝ (fun q => μ₁ q ξ) (d p)).comp (fderiv ℝ d p) =
      fderiv ℝ (fun q => μ₀ q ξ) p := by
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (fun q => μ₁ q ξ) (d p) (fderiv ℝ d p v) =
      fderiv ℝ (fun q => μ₀ q ξ) p v
    rw [H₁.hamiltonian (d p) (d.map_source hp),H₀.hamiltonian p hp,← hOrb,
      ← markedTwoPullback_slots d B₁ p, hPull hp]
  have hm₀ : DifferentiableAt ℝ (fun q => μ₀ q ξ) p :=
    (H₀.momentDifferentiable p hp).clm_apply (differentiableAt_const (ξ : D))
  have hm₁ : DifferentiableAt ℝ (fun q => μ₁ q ξ) (d p) :=
    (H₁.momentDifferentiable (d p) (d.map_source hp)).clm_apply (differentiableAt_const (ξ : D))
  have h := (hm₁.hasFDerivAt.comp p hd.hasFDerivAt).sub hm₀.hasFDerivAt
  rw [hEq,sub_self] at h
  exact h

/-- The actual map d preserves the two original Lie-dual-valued moments
on its actual radial core. The entire straight normal path is
contained in the original source for each point of this core. -/
theorem marked_native_moment_equality_on_retained_radial_core
    (d : OpenPartialHomeomorph X Y)
    (hC : ContDiffOn ℝ ∞ d d.source)
    (hCov : ∀ (g : G) (p : X), p ∈ d.source → d (R g p) = R' g (d p))
    {B₀ : X → Two} {B₁ : Y → Two'}
    (hPull : EqOn (markedTwoPullback d B₁) B₀ d.source)
    {μ₀ : X → Dual} {μ₁ : Y → Dual}
    (H₀ : MarkedNativeHamiltonianOn R d.source B₀ μ₀)
    (H₁ : MarkedNativeHamiltonianOn R' d.target B₁ μ₁)
    (hMark : ∀ y : E, (y,(0:N₀)) ∈ d.source → d (y,0) = (y,0))
    (hAnchor : ∀ y : E, (y,(0:N₀)) ∈ d.source → μ₁ (y,0) = μ₀ (y,0)) :
    EqOn (μ₁ ∘ d) μ₀ (markedRadialCore d.source) := by
  intro p hp
  apply ContinuousLinearMap.ext
  intro ξ
  let path : ℝ → X := fun t => markedRadial (p,t)
  have hPath (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : path t ∈ d.source := hp t ht
  have hP₀ : path 0 = (p.1,(0:N₀)) := by simp [path,markedRadial]
  have hP₁ : path 1 = p := by simp [path,markedRadial]
  let f : ℝ → ℝ := fun t => μ₁ (d (path t)) ξ - μ₀ (path t) ξ
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasFDerivAt f (0 : ℝ →L[ℝ] ℝ) t := by
    have hz := marked_moment_difference_zero_derivative ρ η₀ η₁ d hC hCov
      hPull H₀ H₁ (hPath t ht) ξ
    have h := hz.comp t (markedRadial_hasDerivAt p t).hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h
    exact h
  have hL : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hR : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hConst : f 1 = f 0 :=
    (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc_zero_one t ht)) hR hL
  have hms : (p.1,(0:N₀)) ∈ d.source := hP₀ ▸ hPath 0 hL
  have hf₀ : f 0 = 0 := by
    change μ₁ (d (path 0)) ξ - μ₀ (path 0) ξ = 0
    rw [hP₀,hMark p.1 hms,hAnchor p.1 hms,sub_self]
  have hf₁ : f 1 = 0 := hConst.trans hf₀
  change μ₁ (d (path 1)) ξ - μ₀ (path 1) ξ = 0 at hf₁
  rw [hP₁] at hf₁
  exact sub_eq_zero.mp hf₁

end Cannas.ActualCoisotropicAffine
