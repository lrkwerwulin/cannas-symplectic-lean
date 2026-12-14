import CannasHarness.Chapter30MarkedActualOrbitAffineGerms

/-! The explicit original marked affine map is a true smooth
equivariant open realization near one compact, possibly nonfixed
orbit. Local inverse windows along the marked orbit give a common
injective neighborhood by compactness, not by assuming a tube. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 620000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Topology

variable {G E N₀ N₁ : Type} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
  (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)
local notation "X" => (E × N₀)
local notation "Y" => (E × N₁)
local notation "R" => (splitLinearRepresentation ρ η₀)
local notation "R'" => (splitLinearRepresentation ρ η₁)

structure MarkedCompactOrbitAffineRealization
    (A : E → X ≃L[ℝ] Y) (U : Set E) (S₀ : Set X) (S₁ : Set Y) (x : E)
    (e : OpenPartialHomeomorph X Y) : Prop where
  sourceOrbit : markedSplitOrbit ρ η₀ x ⊆ e.source
  targetOrbit : markedSplitOrbit ρ η₁ x ⊆ e.target
  orbitImage : e '' markedSplitOrbit ρ η₀ x = markedSplitOrbit ρ η₁ x
  sourceIn : e.source ⊆ ((Prod.fst : X → E) ⁻¹' U) ∩ S₀
  targetIn : e.target ⊆ S₁
  actualMap : (e : X → Y) = markedAffineJet A
  forwardSmooth : ContDiffOn ℝ ∞ e e.source
  inverseSmooth : ContDiffOn ℝ ∞ e.symm e.target
  phase : ∀ g : G, MapsTo (R g) e.source e.source ∧ MapsTo (R' g) e.target e.target ∧
    (∀ p ∈ e.source, e (R g p) = R' g (e p)) ∧
    (∀ q ∈ e.target, e.symm (R' g q) = R g (e.symm q))
  markedJet : ∀ y : E, (y,(0:N₀)) ∈ e.source →
    e (y,0) = (y,0) ∧ HasFDerivAt e (A y : X →L[ℝ] Y) (y,0)

variable [TopologicalSpace G] [CompactSpace G] [CompleteSpace E] [CompleteSpace N₀]

/-- The supplied data are the true split actions, the smooth
marked ambient first jets over an open base, and ordinary ambient
opens containing both original orbits. The maps and their open
source and target are actual and jointly constructed. No fixed
centre, global injectivity or normalization along an arbitrary
embedded submanifold is assumed. -/
theorem exists_markedAffine_compact_orbit_open_realization
    (A : E → X ≃L[ℝ] Y) {U : Set E} (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun y => (A y : X →L[ℝ] Y)) U)
    (hMark : ∀ y ∈ U, ∀ v : E, A y (v,0) = (v,0))
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη₀ : Continuous (fun q : G × N₀ => η₀ q.1 q.2))
    (hCov : ∀ (g : G) (y : E), y ∈ U → ρ g y ∈ U →
      ∀ w : X, A (ρ g y) (R g w) = R' g (A y w))
    {x : E} (hBase : ∀ g : G, ρ g x ∈ U)
    {S₀ : Set X} {S₁ : Set Y} (hS₀ : IsOpen S₀) (hS₁ : IsOpen S₁)
    (hK₀ : markedSplitOrbit ρ η₀ x ⊆ S₀) (hK₁ : markedSplitOrbit ρ η₁ x ⊆ S₁) :
    ∃ e : OpenPartialHomeomorph X Y, MarkedCompactOrbitAffineRealization ρ η₀ η₁ A U S₀ S₁ x e := by
  let K := markedSplitOrbit ρ η₀ x
  let D := markedAffineOrbitWindowUnion A U S₀ S₁
  let f := markedAffineJet A
  have hK : IsCompact K := markedSplitOrbit_isCompact ρ η₀ hρ hη₀ x
  have hDK : K ⊆ D := marked_orbit_subset_actual_affine_windows ρ η₀ η₁ A hU hA hMark hBase hS₀ hS₁ hK₀ hK₁
  have hDS := markedAffineOrbitWindowUnion_sourceSub A U S₀ S₁
  have hDT := markedAffineOrbitWindowUnion_mapsTo A U S₀ S₁
  have hF : ContDiffOn ℝ ∞ f D := (markedAffineJet_contDiffOn A hA).mono (fun _ hp => (hDS hp).1)
  have hInjK : InjOn f K := markedAffineJet_injOn_marked_orbit ρ η₀ A x
  have hLoc (p : X) (hp : p ∈ K) : ∃ O : Set X, IsOpen O ∧ p ∈ O ∧ InjOn f O := by
    obtain ⟨d,hd,hpd⟩ := hDK hp
    refine ⟨d.source,d.open_source,hpd,?_⟩
    change InjOn (markedAffineJet A) d.source
    rw [← hd.actualMap]
    exact d.injOn
  obtain ⟨W,hW,hKW,hWD,hWI⟩ := marked_compact_injective_neighborhood hK
    (markedAffineOrbitWindowUnion_isOpen A U S₀ S₁) hDK hF.continuousOn hInjK hLoc
  let C := compactLinearInvariantCore R W
  have hC : IsOpen C := compactLinearInvariantCore_isOpen R W
    (splitLinearRepresentation_continuous ρ η₀ hρ hη₀) hW
  have hCW : C ⊆ W := compactLinearInvariantCore_subset R W
  have hCD : C ⊆ D := hCW.trans hWD
  have hKC : K ⊆ C := by
    intro p hp g
    exact hKW (markedSplitOrbit_invariant ρ η₀ x g hp)
  obtain ⟨e,heS,heT,heF,heSm,heSi⟩ := marked_glue_actual_local_affine_diffeomorphs hC
    (hWI.mono hCW) (hF.mono hCD) (fun p hp => by
      obtain ⟨d,hd,hpd⟩ := hCD hp
      exact ⟨d,hpd,hd.actualMap,hd.inverseSmooth⟩)
  have heK : K ⊆ e.source := by rw [heS]; exact hKC
  have heS₀ : e.source ⊆ ((Prod.fst : X → E) ⁻¹' U) ∩ S₀ := by
    rw [heS]
    exact hCD.trans hDS
  have heT₁ : e.target ⊆ S₁ := by
    rw [heT]
    rintro _ ⟨p,hp,rfl⟩
    exact hDT (hCD hp)
  have heIm : e '' K = markedSplitOrbit ρ η₁ x := by
    rw [heF]
    exact markedAffineJet_image_marked_orbit ρ η₀ η₁ A x
  have hK₁' : markedSplitOrbit ρ η₁ x ⊆ e.target := by
    rw [← heIm]
    rintro _ ⟨p,hp,rfl⟩
    exact e.map_source (heK hp)
  have hG₀ (g : G) : MapsTo (R g) e.source e.source := by
    rw [heS]
    exact compactLinearInvariantCore_mapsTo R W g
  have hCovE (g : G) (p : X) (hp : p ∈ e.source) : e (R g p) = R' g (e p) := by
    have hv : ρ g p.1 ∈ U := (heS₀ (hG₀ g hp)).1
    rw [heF]
    exact markedAffineJet_equivariant ρ η₀ η₁ A (hCov g p.1 (heS₀ hp).1 hv)
  have hG₁ (g : G) (q : Y) (hq : q ∈ e.target) :
      R' g q ∈ e.target ∧ e.symm (R' g q) = R g (e.symm q) := by
    let p := e.symm q
    have hp : p ∈ e.source := e.map_target hq
    have hgp := hG₀ g hp
    have heq : e (R g p) = R' g q := (hCovE g p hp).trans (congrArg (R' g) (e.right_inv hq))
    exact ⟨heq ▸ e.map_source hgp,(congrArg e.symm heq.symm).trans (e.left_inv hgp)⟩
  refine ⟨e,heK,hK₁',heIm,heS₀,heT₁,heF,heSm,heSi,?_,?_⟩
  · intro g
    exact ⟨hG₀ g,fun q hq => (hG₁ g q hq).1,hCovE g,fun q hq => (hG₁ g q hq).2⟩
  · intro y hy
    have hyU : y ∈ U := (heS₀ hy).1
    rw [heF]
    exact ⟨markedAffineJet_onZero A y,markedAffineJet_hasFDerivAt_zero A y
      ((hA y hyU).contDiffAt (hU.mem_nhds hyU)) (hMark y hyU)⟩

end Cannas.ActualCoisotropicAffine
