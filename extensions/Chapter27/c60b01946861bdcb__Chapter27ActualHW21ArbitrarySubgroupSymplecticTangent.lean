import CannasHarness.Chapter27ActualHW21ArbitrarySubgroupFixed
import CannasHarness.Chapter27ActualHW21OriginalInvariantCompatibleJ

/-!
# The original form on the actual common fixed derivative subspace

The invariant J of the previous exercise, together with its actual
positive induced metric, proves nondegeneracy for an arbitrary subgroup
without placing a compactness, density or manifold assumption on it.
This theorem does not assert that the fixed locus is already a manifold.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27HW21ArbitraryFixed
open Ch27HW21NativePolar
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local instance hw21NDAtlas : ChartedSpace D T := standardCircleProductChartedSpace K

/-- Equivariance of the actual tangent field restricts it to the true
simultaneous fixed derivative subspace at every actual fixed point. -/
theorem hw21InvariantField_maps_fixedTangent (ψ : SmoothAction D T E M)
    (J : M → Op E)
    (hJ : ∀ (a : T) (p : M) (u : E),
      J (ψ.action a p) (mfderiv IM IM (ψ.action a) p u) = mfderiv IM IM (ψ.action a) p (J p u))
    (G : Subgroup T) (p : M) (hp : p ∈ hw21SubgroupFix ψ G) :
    MapsTo (J p) (hw21SubgroupFixedTangent ψ G p) (hw21SubgroupFixedTangent ψ G p) := by
  intro u hu a
  let d : Op E := mfderiv IM IM (ψ.action a) p
  change d (J p u) = J p u
  have he : d u = u := hu a
  have h : J (ψ.action a p) (d u) = d (J p u) := hJ a p u
  rw [hp a,he] at h
  exact h.symm

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]

/-- For ANY original subgroup, its actual simultaneous fixed tangent
vectors at an actual fixed point carry a nondegenerate restriction of
the original ordered form. The possible test vector J u is itself
proved to lie in the restriction. -/
theorem hw21OriginalSubgroupFixedTangent_nondegenerate (ψ : SmoothAction D T E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w) (G : Subgroup T)
    (p : M) (hp : p ∈ hw21SubgroupFix ψ G) :
    let L := hw21SubgroupFixedTangent ψ G p
    ∀ x : L, (∀ y : L, Form.eval₂ w.form p x.val y.val = 0) → x = 0 := by
  let L := hw21SubgroupFixedTangent ψ G p
  change ∀ x : L, (∀ y : L, Form.eval₂ w.form p x.val y.val = 0) → x = 0
  obtain ⟨J,g,_,_,hG,hJ⟩ := hw21OriginalInvariantCompatibleJ ψ w hψ
  let J₀ : M → Op E := fun q => J q
  have hs : MapsTo (J₀ p) L L :=
    hw21InvariantField_maps_fixedTangent ψ J₀ hJ G p hp
  intro x hx
  apply Subtype.ext
  change x.val = 0
  by_contra hn
  have hPos : 0 < (g.metric p).bilinear x.val x.val := (g.metric p).positive _ hn
  have hZero := hx (⟨J₀ p x.val,hs x.property⟩ : L)
  rw [hG] at hPos
  exact hPos.ne' hZero

#print axioms hw21InvariantField_maps_fixedTangent
#print axioms hw21OriginalSubgroupFixedTangent_nondegenerate
end CannasHarness.Smooth.Ch27HW21ArbitraryFixed
