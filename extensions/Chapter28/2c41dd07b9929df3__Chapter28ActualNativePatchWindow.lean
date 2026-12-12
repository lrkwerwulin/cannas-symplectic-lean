import Mathlib.Geometry.Manifold.LocalDiffeomorph
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativePatchWindow
variable {E F H K M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
variable {IM : ModelWithCorners ℝ E H} {INM : ModelWithCorners ℝ F K}
variable {U : Opens M} {V : Opens N}

/-- Preimage of a genuine ambient window in a native patch, regarded
as an actual open in the ORIGINAL ambient manifold rather than a new
nested subtype atlas. -/
def actualPatchWindow (e : Diffeomorph IM INM U V ∞) (W : Opens N) : Opens M :=
  ⟨(Subtype.val : U→M) '' ((Subtype.val : V→N) ∘ e) ⁻¹' W,
    (U.isOpen.isOpenMap_subtype_val) _ (W.isOpen.preimage
      (continuous_subtype_val.comp e.continuous))⟩

theorem actualPatchWindow_le (e : Diffeomorph IM INM U V ∞) (W : Opens N) :
    actualPatchWindow e W≤U := by
  rintro _ ⟨y,_,rfl⟩
  exact y.property

theorem actualPatchWindow_mem_iff (e : Diffeomorph IM INM U V ∞) (W : Opens N) (x : U) :
    (x:M)∈actualPatchWindow e W ↔ (e x:N)∈W := by
  constructor
  · rintro ⟨y,hy,h⟩
    have e' : y=x := Subtype.ext h
    rwa [←e']
  · intro h
    exact ⟨x,h,rfl⟩

/-- Restrict an ACTUAL native diffeomorphism to an arbitrary ambient
target window. Both resulting domains inherit their actual ambient
charts and the underlying formula has not changed. -/
def actualPatchWindowDiffeomorph (e : Diffeomorph IM INM U V ∞) (W : Opens N) :
    Diffeomorph IM INM (actualPatchWindow e W) (V⊓W : Opens N) ∞ := by
  let j : actualPatchWindow e W→U := Opens.inclusion (actualPatchWindow_le e W)
  let k : (V⊓W : Opens N)→V := Opens.inclusion inf_le_left
  let f : actualPatchWindow e W→(V⊓W : Opens N) := fun x↦
    ⟨(e (j x)).val,(e (j x)).property,
      (actualPatchWindow_mem_iff e W (j x)).mp x.property⟩
  let g : (V⊓W : Opens N)→actualPatchWindow e W := fun y↦
    ⟨(e.symm (k y)).val,(actualPatchWindow_mem_iff e W (e.symm (k y))).mpr
      (by rw [e.apply_symm_apply];exact y.property.2)⟩
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    have h : k (f x)=e (j x) := Subtype.ext rfl
    change (e.symm (k (f x)):M)=x.val
    rw [h,e.symm_apply_apply]
  · intro y
    apply Subtype.ext
    have h : j (g y)=e.symm (k y) := Subtype.ext rfl
    change (e (j (g y)):N)=y.val
    rw [h,e.apply_symm_apply]
  · apply (ContMDiff.subtypeVal_comp_iff (V⊓W) f).mp
    exact (contMDiff_subtype_val.comp e.contMDiff).comp
      (contMDiff_inclusion (actualPatchWindow_le e W))
  · apply (ContMDiff.subtypeVal_comp_iff (actualPatchWindow e W) g).mp
    exact (contMDiff_subtype_val.comp e.symm.contMDiff).comp (contMDiff_inclusion inf_le_left)

theorem actualPatchWindowDiffeomorph_value (e : Diffeomorph IM INM U V ∞) (W : Opens N)
    (x : actualPatchWindow e W) :
    (actualPatchWindowDiffeomorph e W x:N)=e (Opens.inclusion (actualPatchWindow_le e W) x) := rfl

theorem actualPatchWindowDiffeomorph_inverse_value (e : Diffeomorph IM INM U V ∞) (W : Opens N)
    (y : (V⊓W : Opens N)) :
    ((actualPatchWindowDiffeomorph e W).symm y:M)=e.symm (Opens.inclusion inf_le_left y) := rfl

/-- Exchange the order of TWO actual ambient window conditions,
without installing a duplicate manifold chart. -/
def actualInfWindowComm (A B : Opens N) :
    Diffeomorph INM INM (A⊓B : Opens N) (B⊓A : Opens N) ∞ := by
  have hAB : A⊓B≤B⊓A := by rw [inf_comm]
  have hBA : B⊓A≤A⊓B := by rw [inf_comm]
  let f : (A⊓B : Opens N)→(B⊓A : Opens N) := Opens.inclusion hAB
  let g : (B⊓A : Opens N)→(A⊓B : Opens N) := Opens.inclusion hBA
  exact ⟨⟨f,g,fun _↦Subtype.ext rfl,fun _↦Subtype.ext rfl⟩,
    contMDiff_inclusion hAB,contMDiff_inclusion hBA⟩

end CannasHarness.Chapter28ActualNativePatchWindow
