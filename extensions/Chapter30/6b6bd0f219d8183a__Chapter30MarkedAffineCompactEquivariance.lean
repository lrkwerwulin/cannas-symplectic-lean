import CannasHarness.Chapter30MarkedAffineRelativeIFT
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Actual compact-group invariant open realization of a marked affine jet

This local result is for a genuine split linear action in the adapted
models at a fixed centre. The original smooth marked symplectic first
jet is supplied. No invariant inverse-function neighborhood is assumed.
-/

namespace Cannas.ActualCoisotropicAffine

open Set
open scoped ContDiff

section InvariantCore

variable {G H : Type*} [Group G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  (ρ : G →* H ≃L[ℝ] H) (W : Set H)

def compactLinearInvariantCore : Set H :=
  {q | ∀ g : G, ρ g q ∈ W}

theorem compactLinearInvariantCore_subset : compactLinearInvariantCore ρ W ⊆ W := by
  intro q hq
  have h := hq 1
  rw [map_one] at h
  exact h

theorem compactLinearInvariantCore_mapsTo (g : G) :
    MapsTo (ρ g) (compactLinearInvariantCore ρ W) (compactLinearInvariantCore ρ W) := by
  intro q hq k
  have h := hq (k*g)
  rw [map_mul] at h
  exact h

theorem compactLinearInvariantCore_isOpen [TopologicalSpace G] [CompactSpace G]
    (hρ : Continuous (fun q : G × H => ρ q.1 q.2)) (hW : IsOpen W) :
    IsOpen (compactLinearInvariantCore ρ W) := by
  classical
  have he : (compactLinearInvariantCore ρ W)ᶜ =
      (Prod.snd : G × H → H) '' ((fun q : G × H => ρ q.1 q.2) ⁻¹' Wᶜ) := by
    ext q
    constructor
    · intro hq
      change ¬ ∀ g : G, ρ g q ∈ W at hq
      obtain ⟨g,hg⟩ := not_forall.mp hq
      exact ⟨(g,q),hg,rfl⟩
    · rintro ⟨⟨g,q'⟩,hg,rfl⟩ hq
      exact hg (hq g)
  apply isClosed_compl_iff.mp
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ (hW.isClosed_compl.preimage hρ)

end InvariantCore

section ProductRepresentation

variable {G E N : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)

def splitLinearRepresentation : G →* (E × N) ≃L[ℝ] (E × N) where
  toFun g := (ρ g).prodCongr (η g)
  map_one' := by
    apply ContinuousLinearEquiv.ext
    funext p
    change (ρ 1 p.1,η 1 p.2) = p
    rw [map_one,map_one]
    exact Prod.ext rfl rfl
  map_mul' g h := by
    apply ContinuousLinearEquiv.ext
    funext p
    change (ρ (g*h) p.1,η (g*h) p.2) = (ρ g (ρ h p.1),η g (η h p.2))
    rw [map_mul,map_mul]
    exact Prod.ext rfl rfl

theorem splitLinearRepresentation_apply (g : G) (p : E × N) :
    splitLinearRepresentation ρ η g p = (ρ g p.1,η g p.2) := rfl

theorem splitLinearRepresentation_continuous [TopologicalSpace G]
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2)) :
    Continuous (fun q : G × (E × N) => splitLinearRepresentation ρ η q.1 q.2) :=
  (hρ.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    (hη.comp (continuous_fst.prodMk continuous_snd.snd))

end ProductRepresentation

section Equivariance

variable {G E N₀ N₁ : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
  (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)
  (A : E → (E × N₀) ≃L[ℝ] (E × N₁))

local notation "R₀" => (splitLinearRepresentation ρ η₀)
local notation "R₁" => (splitLinearRepresentation ρ η₁)

theorem markedAffineJet_equivariant {g : G} {q : E × N₀}
    (h : ∀ w : E × N₀, A (ρ g q.1) (R₀ g w) = R₁ g (A q.1 w)) :
    markedAffineJet A (R₀ g q) = R₁ g (markedAffineJet A q) := by
  change (ρ g q.1,0) + A (ρ g q.1) (0,η₀ g q.2) =
    R₁ g ((q.1,0) + A q.1 (0,q.2))
  have hv := h (0,q.2)
  rw [splitLinearRepresentation_apply, map_zero] at hv
  rw [hv,map_add]
  have ht : R₁ g (q.1,0) = (ρ g q.1,0) := by
    rw [splitLinearRepresentation_apply, map_zero]
  rw [ht]

variable [TopologicalSpace G] [CompactSpace G] [CompleteSpace E] [CompleteSpace N₀]

/-- True compact-invariant open neighborhoods of the two represented
zero-base points, obtained by shrinking the actual affine inverse window. -/
theorem exists_markedAffine_equivariant_open_realization
    {U : Set E} (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : E × N₀ →L[ℝ] E × N₁)) U)
    (hMark : ∀ x ∈ U, ∀ t : E, A x (t,0) = (t,0))
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη₀ : Continuous (fun q : G × N₀ => η₀ q.1 q.2))
    (hCov : ∀ (g : G) (x : E), x ∈ U → ρ g x ∈ U →
      ∀ w : E × N₀, A (ρ g x) (R₀ g w) = R₁ g (A x w))
    {x₀ : E} (hx₀ : x₀ ∈ U) (hFix : ∀ g : G, ρ g x₀ = x₀)
    {S₀ : Set (E × N₀)} {S₁ : Set (E × N₁)}
    (hS₀ : IsOpen S₀) (hS₁ : IsOpen S₁) (hxS₀ : (x₀,0) ∈ S₀) (hxS₁ : (x₀,0) ∈ S₁) :
    ∃ e : OpenPartialHomeomorph (E × N₀) (E × N₁),
      (x₀,0) ∈ e.source ∧ (x₀,0) ∈ e.target ∧
      (e : E × N₀ → E × N₁) = markedAffineJet A ∧
      e.source ⊆ ((Prod.fst : E × N₀ → E) ⁻¹' U) ∩ S₀ ∧ e.target ⊆ S₁ ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ g : G, MapsTo (R₀ g) e.source e.source) ∧
      (∀ g : G, MapsTo (R₁ g) e.target e.target) ∧
      (∀ g : G, ∀ q ∈ e.source, e (R₀ g q) = R₁ g (e q)) ∧
      (∀ g : G, ∀ q ∈ e.target, e.symm (R₁ g q) = R₀ g (e.symm q)) := by
  obtain ⟨d,hd₀,_,hdcoe,hdU,hd₁,hdF,hdI⟩ :=
    exists_markedAffine_open_realization A hU hA hMark hx₀ hS₀ hS₁ hxS₀ hxS₁
  let C := compactLinearInvariantCore R₀ d.source
  have Copen : IsOpen C :=
    compactLinearInvariantCore_isOpen R₀ d.source (splitLinearRepresentation_continuous ρ η₀ hρ hη₀)
      d.open_source
  have Csub : C ⊆ d.source := compactLinearInvariantCore_subset R₀ d.source
  have hstart : ((x₀,0) : E × N₀) ∈ C := by
    intro g
    rw [splitLinearRepresentation_apply, hFix g, map_zero]
    exact hd₀
  let e := d.restrOpen C Copen
  have hsrc : e.source = C := by
    change (d.restrOpen C Copen).source = C
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right.mpr Csub]
  have hecoe : (e : E × N₀ → E × N₁) = markedAffineJet A := hdcoe
  have hEs : e.source ⊆ d.source := hsrc.symm ▸ Csub
  have hEt : e.target ⊆ d.target := fun _ h => h.1
  have heU : e.source ⊆ ((Prod.fst : E × N₀ → E) ⁻¹' U) ∩ S₀ := hEs.trans hdU
  have hE₀ : (x₀,0) ∈ e.source := hsrc.symm ▸ hstart
  have hE₁ : (x₀,0) ∈ e.target := by
    have h := e.map_source hE₀
    rw [hecoe,markedAffineJet_onZero] at h
    exact h
  have hI₀ (g : G) : MapsTo (R₀ g) e.source e.source := by
    rw [hsrc]
    exact compactLinearInvariantCore_mapsTo R₀ d.source g
  have hequiv (g : G) (q : E × N₀) (hq : q ∈ e.source) : e (R₀ g q) = R₁ g (e q) := by
    have hu : q.1 ∈ U := (heU hq).1
    have hgu : ρ g q.1 ∈ U := (heU (hI₀ g hq)).1
    rw [hecoe]
    exact markedAffineJet_equivariant ρ η₀ η₁ A (hCov g q.1 hu hgu)
  have hI₁ (g : G) : MapsTo (R₁ g) e.target e.target := by
    intro y hy
    let q := e.symm y
    have hq : q ∈ e.source := e.map_target hy
    have h := e.map_source (hI₀ g hq)
    have hxy : e q = y := e.right_inv hy
    rwa [hequiv g q hq, hxy] at h
  refine ⟨e,hE₀,hE₁,hecoe,heU,hEt.trans hd₁,hdF.mono hEs,hdI.mono hEt,hI₀,hI₁,hequiv,?_⟩
  intro g y hy
  let q := e.symm y
  have hq : q ∈ e.source := e.map_target hy
  have hxy : e q = y := e.right_inv hy
  have heq := e.left_inv (hI₀ g hq)
  rw [hequiv g q hq, hxy] at heq
  exact heq

end Equivariance

end Cannas.ActualCoisotropicAffine
