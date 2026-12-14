import CannasHarness.Chapter24ActualFirstLevelSaturatedDiffeomorph
import Mathlib.Topology.Algebra.ConstMulAction

/-! The original orbit carrier, and the genuine restricted open
quotient map for an open saturated piece of the original manifold. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualOrbitPatchProjection

open Ch22OrbitStabilizer

variable {C K H M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group H] [TopologicalSpace H] [ChartedSpace C H]
  [TopologicalSpace M] [ChartedSpace K M]
  (α : SmoothAction C H K M)

/-- The canonical orbit quotient by the same actual action, endowed
with its quotient topology (not transported from a chart). -/
abbrev NativeActionOrbitQuotient :=
  letI : MulAction H M := asMulAction α
  Quotient (MulAction.orbitRel H M)

local notation "Q" => NativeActionOrbitQuotient α

def nativeActionOrbitProjection : M → Q := by
  letI : MulAction H M := asMulAction α
  exact Quotient.mk (MulAction.orbitRel H M)

local notation "π" => nativeActionOrbitProjection α

theorem nativeActionOrbitProjection_eq_iff (x y : M) :
    π x = π y ↔ ∃ g : H, α.action g y = x := by
  letI : MulAction H M := asMulAction α
  exact ⟨fun h ↦ MulAction.orbitRel_apply.mp (Quotient.exact h),
    fun h ↦ Quotient.sound (MulAction.orbitRel_apply.mpr h)⟩

/-- Projection on the original orbit carrier is genuinely open. -/
theorem nativeActionOrbitProjection_openQuotient : IsOpenQuotientMap π := by
  letI : MulAction H M := asMulAction α
  letI : ContinuousConstSMul H M := ⟨fun g ↦
    α.smooth.continuous.comp (continuous_const.prodMk continuous_id)⟩
  exact MulAction.isOpenQuotientMap_quotientMk

variable (R : Opens M)

/-- The actual open image in the unchanged quotient topology. -/
def nativeOrbitPatchOpen : Opens Q :=
  ⟨π '' (R : Set M),(nativeActionOrbitProjection_openQuotient α).isOpenMap _ R.isOpen⟩

local notation "O" => nativeOrbitPatchOpen α R

def nativeOrbitPatchProjection (x : R) : O :=
  ⟨π x.val,⟨x.val,x.property,rfl⟩⟩

local notation "q" => nativeOrbitPatchProjection α R

theorem nativeOrbitPatchProjection_openQuotient : IsOpenQuotientMap q := by
  have hπ := nativeActionOrbitProjection_openQuotient α
  refine ⟨?_,(hπ.continuous.comp continuous_subtype_val).subtype_mk _,?_⟩
  · intro y
    obtain ⟨x,hx,he⟩ := y.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  · intro B hB
    let V := (Subtype.val : R → M) '' B
    have hV : IsOpen V := R.isOpen.isOpenMap_subtype_val _ hB
    have hEq : q '' B = (Subtype.val : O → Q) ⁻¹' (π '' V) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.val,⟨z,hz,rfl⟩,rfl⟩
      · rintro ⟨x,⟨z,hz,rfl⟩,he⟩
        exact ⟨z,hz,Subtype.ext he⟩
    rw [hEq]
    exact (hπ.isOpenMap _ hV).preimage continuous_subtype_val

/-- An original saturated piece is exactly the preimage of its
open quotient image, rather than merely mapping into that image. -/
theorem nativeOrbitPatch_preimage_eq
    (hR : ∀ g : H, α.action g '' (R : Set M) = R) :
    π ⁻¹' (O : Set Q) = (R : Set M) := by
  ext x
  constructor
  · rintro ⟨y,hy,hq⟩
    obtain ⟨g,hg⟩ := (nativeActionOrbitProjection_eq_iff α x y).mp hq.symm
    have hx : x ∈ α.action g '' (R : Set M) := ⟨y,hy,hg⟩
    rw [hR] at hx
    exact hx
  · intro hx
    exact ⟨x,hx,rfl⟩

#print axioms nativeActionOrbitProjection_eq_iff
#print axioms nativeActionOrbitProjection_openQuotient
#print axioms nativeOrbitPatchProjection_openQuotient
#print axioms nativeOrbitPatch_preimage_eq
end CannasHarness.Smooth.Ch24ActualOrbitPatchProjection

