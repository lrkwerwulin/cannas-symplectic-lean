import CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.RawActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOrbitSymplecticSubspace

abbrev RawPair := ℝ×ℝ
abbrev RawSpace := RawPair × RawPair

private def pairValue (x y:RawSpace) : ℝ :=
  x.1.1*y.1.2-x.1.2*y.1.1+x.2.1*y.2.2-x.2.2*y.2.1

private def rawB : BilinForm ℝ RawSpace :=
  LinearMap.mk₂ ℝ pairValue
    (by intro a b c; simp [pairValue]; ring)
    (by intro a b c; simp [pairValue, smul_eq_mul]; ring)
    (by intro a b c; simp [pairValue]; ring)
    (by intro a b c; simp [pairValue, smul_eq_mul]; ring)

private theorem rawAlt : rawB.IsAlt := by
  intro x
  change pairValue x x=0
  simp [pairValue]; ring

private theorem rawND : rawB.Nondegenerate := by
  have hL (x:RawSpace) (h:∀y:RawSpace,rawB x y=0) : x=0 := by
    have a : x.1.1=0 := by simpa [rawB,pairValue] using h ((0,1),(0,0))
    have b : x.1.2=0 := by simpa [rawB,pairValue] using h ((1,0),(0,0))
    have c : x.2.1=0 := by simpa [rawB,pairValue] using h ((0,0),(0,1))
    have d : x.2.2=0 := by simpa [rawB,pairValue] using h ((0,0),(1,0))
    exact Prod.ext (Prod.ext a b) (Prod.ext c d)
  exact ⟨hL,fun y hy↦hL y (fun x↦rawAlt.isRefl x y (hy x))⟩

private def rawTail : RawSpace→ₗ[ℝ](ℝ×RawPair) :=
  ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ RawPair RawPair)).prod
    (LinearMap.snd ℝ RawPair RawPair)

private def rawFirst : RawSpace→ₗ[ℝ]ℝ :=
  (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ RawPair RawPair)

private def rawU := rawTail.ker
private def rawV := rawFirst.ker

private theorem rawU_second {x:RawSpace} (hx:x∈rawU) : x.1.2=0 ∧ x.2=0 := by
  change (x.1.2,x.2)=(0,0) at hx
  exact ⟨congrArg Prod.fst hx,congrArg Prod.snd hx⟩

private theorem rawCompl : IsCompl rawU rawV := by
  apply IsCompl.of_eq
  · apply eq_bot_iff.mpr
    intro x hx
    have h := rawU_second hx.1
    have h0 : x.1.1=0 := hx.2
    exact Prod.ext (Prod.ext h0 h.1) h.2
  · apply eq_top_iff.mpr
    intro x _
    exact Submodule.mem_sup.mpr ⟨((x.1.1,0),0),rfl,((0,x.1.2),x.2),rfl,by simp⟩

private theorem rawIso : rawU≤rawU.orthogonalBilin rawB := by
  intro x hx y hy
  have h₁ := rawU_second hx
  have h₂ := rawU_second hy
  change pairValue y x=0
  simp [pairValue,h₁.1,h₁.2,h₂.1,h₂.2]

/-- In a genuine four-dimensional two-plane model, the exact
intersection picks out the entire second symplectic plane.
The resulting restriction is not the zero-space example. -/
theorem raw_actual_intersection_is_second_plane :
    (actualSymplecticSliceSubspace rawB rawU rawV)=
      (LinearMap.fst ℝ RawPair RawPair).ker := by
  ext z
  constructor
  · intro hz
    have h0 : z.1.1=0 := hz.1
    have h1 := hz.2 ((1,0),(0,0)) (show ((1,0),(0,0))∈rawU from rfl)
    change pairValue ((1,0),(0,0)) z=0 at h1
    have hz2 : z.1.2=0 := by simpa [pairValue] using h1
    exact Prod.ext h0 hz2
  · intro hz
    have h0 : z.1=0 := hz
    have hz1 : z.1.1=0 := congrArg Prod.fst h0
    refine ⟨hz1,?_⟩
    intro y hy
    change pairValue y z=0
    simp [pairValue,h0,(rawU_second hy).2]

theorem raw_actual_intersection_pair_nonzero_and_nondegenerate :
    let W := actualSymplecticSliceSubspace rawB rawU rawV
    (rawB.restrict W).Nondegenerate ∧ ∃x y:W,(rawB.restrict W) x y=1 := by
  refine ⟨actualSymplecticSliceSubspace_nondegenerate rawB rawND rawAlt.isRefl rawU rawV
    rawCompl rawIso,?_⟩
  let u : RawSpace := (0,(1,0))
  let v : RawSpace := (0,(0,1))
  have hu : u∈actualSymplecticSliceSubspace rawB rawU rawV := by
    rw [raw_actual_intersection_is_second_plane]
    rfl
  have hv : v∈actualSymplecticSliceSubspace rawB rawU rawV := by
    rw [raw_actual_intersection_is_second_plane]
    rfl
  refine ⟨⟨u,hu⟩,⟨v,hv⟩,?_⟩
  change pairValue u v=1
  norm_num [u,v,pairValue]

#print axioms raw_actual_intersection_is_second_plane
#print axioms raw_actual_intersection_pair_nonzero_and_nondegenerate
end CannasHarness.RawActualOriginalOrbitSymplecticSlice
