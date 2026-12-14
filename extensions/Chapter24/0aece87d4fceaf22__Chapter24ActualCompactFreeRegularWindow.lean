import CannasHarness.Chapter24ActualFreePointAmbientGraph
import CannasHarness.Chapter24ActualFirstMomentRegularWindow
import Mathlib.Topology.Compactness.Compact

/-! Cannas §24.3 b010: an actual invariant free and regular neighborhood
of the full zero level. Compact separation handles stabilizers outside
the identity neighborhood produced by the genuine action graph. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualCompactFreeRegular

open Ch22OrbitStabilizer Ch24ActualFreePointGraph Ch24ActualFirstRegular
open Ch24NativeMomentRestriction

variable {D G E M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Exact original group freeness, not infinitesimal freeness. -/
def actualFreeLocus : Set M := {x | ∀ g : G, ψ.action g x = x → g = 1}

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualFreeLocus_translate (g : G) (x : M) (hx : x ∈ actualFreeLocus ψ) :
    ψ.action g x ∈ actualFreeLocus ψ := by
  have hb : ψ.stabilizer x = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    exact hx
  have hB : ψ.stabilizer (ψ.action g x) = ⊥ := by
    rw [hom_stabilizer_conjugate ψ g x,hb,Subgroup.map_bot]
  rw [Subgroup.eq_bot_iff_forall] at hB
  exact hB

variable [CompactSpace G] [T2Space M]

/-- The entire literal free locus in the original manifold is open.
Near-unit stabilizers are excluded uniformly by the true ambient
graph. The remaining compact group parameters project a closed fixed
incidence set, which does not meet the given free point. -/
theorem actualCompactFreeLocus_isOpen : IsOpen (actualFreeLocus ψ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨V,U,hV,hV₁,hU,hUp,hNear⟩ := actual_nearIdentity_stabilizers_trivial ψ p hp
  let K := (Vᶜ : Set G)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hV.isClosed_compl.isCompact
  let A : Set (K × M) := {z | ψ.action z.1.val z.2 = z.2}
  have ha : Continuous (fun z : K × M ↦ ψ.action z.1.val z.2) :=
    ψ.smooth.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hA : IsClosed A := isClosed_eq ha continuous_snd
  let B : Set M := Prod.snd '' A
  have hB : IsClosed B := isClosedMap_snd_of_compactSpace _ hA
  have hpB : p ∉ B := by
    rintro ⟨⟨g,y⟩,hgy,hy⟩
    change y = p at hy
    subst y
    have hg : g.val = 1 := hp g.val hgy
    exact g.property (hg.symm ▸ hV₁)
  refine mem_of_superset ((hU.inter hB.isOpen_compl).mem_nhds ⟨hUp,hpB⟩) ?_
  intro x hx g hg
  by_cases hv : g ∈ V
  · exact hNear g hv x hx.1 hg
  · have hBad : x ∈ B := ⟨(⟨g,hv⟩,x),hg,rfl⟩
    exact (hx.2 hBad).elim

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))

local notation "IE" => 𝓘(ℝ,E)
local notation "ICdual" => 𝓘(ℝ,C →L[ℝ] ℝ)
local notation "IDdual" => 𝓘(ℝ,D →L[ℝ] ℝ)
local notation "μN" => restrictedMoment (C := C) N.subtype μ

include hi hm in
/-- The very same previous regular set is intersected with the true
open G-free locus. This gives a genuine invariant neighborhood of the
original zero fiber, with first regularity and actual subgroup
freeness on that neighborhood. No smooth reduction data are installed. -/
theorem actual_first_free_regular_window
    (hf : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1) :
    ∃ W : Set M, W = {x : M | Surjective (mfderiv IE IDdual μ x)} ∩ actualFreeLocus ψ ∧
      IsOpen W ∧ μ ⁻¹' {0} ⊆ W ∧
      (∀ g x, x ∈ W → ψ.action g x ∈ W) ∧
      (∀ x ∈ W, Surjective (mfderiv IE ICdual μN x)) ∧
      ∀ x ∈ W, ∀ n : N, ψ.action n.val x = x → n = 1 := by
  obtain ⟨U,hEq,hU,hZero,hInv,hReg⟩ :=
    actualFirstMoment_invariant_open_regular_window ψ w μ hm N hi hf
  refine ⟨U ∩ actualFreeLocus ψ,congrArg (· ∩ actualFreeLocus ψ) hEq,
    hU.inter (actualCompactFreeLocus_isOpen ψ),?_,?_,?_,?_⟩
  · intro x hx
    exact ⟨hZero hx,hf x hx⟩
  · intro g x hx
    exact ⟨hInv g x hx.1,actualFreeLocus_translate ψ g x hx.2⟩
  · exact fun x hx ↦ hReg x hx.1
  · intro x hx n hn
    exact Subtype.ext (hx.2 n.val hn)

#print axioms actualFreeLocus_translate
#print axioms actualCompactFreeLocus_isOpen
#print axioms actual_first_free_regular_window
end CannasHarness.Smooth.Ch24ActualCompactFreeRegular
