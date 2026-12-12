import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch27HigherRank

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An actual nonempty open subset of a real affine subspace fills its
entire affine direction. Use the literal translate into the linear
direction, not a supplied nondegeneracy of a polytope. -/
theorem actual_affine_subspace_containing_open_is_top
    (A : AffineSubspace ℝ V) (U : Set V) (hU : IsOpen U) (hN : U.Nonempty) (hAU : U⊆A) :
    A=⊤ := by
  obtain ⟨p,hp⟩ := hN
  let W := (fun x : V => x+p) ⁻¹' U
  have hW : IsOpen W := hU.preimage (continuous_id.add continuous_const)
  have h0 : 0∈W := by
    change (0 : V)+p∈U
    rw [zero_add]
    exact hp
  have hSub : W⊆A.direction := by
    intro x hx
    have hP : p∈A := hAU hp
    have hXP : x+p∈A := hAU hx
    have h := A.vsub_mem_direction hXP hP
    change x+p-p∈A.direction at h
    rwa [add_sub_cancel_right] at h
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p,hAU hp⟩).mp
  exact A.direction.eq_top_of_nonempty_interior' ⟨0,interior_maximal hSub hW h0⟩

/-- A finite set whose actual convex hull has a genuine open patch
contains an actual affine subbasis of the whole space, with exactly
dimension + 1 distinct members. This gives an actual embedding rather
than a cardinal convention on potentially infinite fixed sets. -/
theorem actual_affine_fixed_image_subbasis_embedding [FiniteDimensional ℝ V]
    (F U : Set V) (hF : F.Finite) (hU : IsOpen U) (hN : U.Nonempty)
    (hUF : U⊆convexHull ℝ F) :
    Nonempty (Fin (Module.finrank ℝ V+1) ↪ F) := by
  have hSpan : affineSpan ℝ F=⊤ :=
    actual_affine_subspace_containing_open_is_top (affineSpan ℝ F) U hU hN
      (hUF.trans (convexHull_subset_affineSpan F))
  obtain ⟨S,hSF,b,_hb⟩ := AffineBasis.exists_affine_subbasis hSpan
  letI : Fintype S := (hF.subset hSF).fintype
  have hCard : Fintype.card (Fin (Module.finrank ℝ V+1))=Fintype.card S := by
    rw [Fintype.card_fin,b.card_eq_finrank_add_one]
  let e := Fintype.equivOfCardEq hCard
  let j : S ↪ F := ⟨fun x => ⟨x,hSF x.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun y : F => (y : V)) h)⟩
  exact ⟨e.toEmbedding.trans j⟩

#print axioms actual_affine_subspace_containing_open_is_top
#print axioms actual_affine_fixed_image_subbasis_embedding
end CannasHarness.Smooth.Ch27HigherRank
