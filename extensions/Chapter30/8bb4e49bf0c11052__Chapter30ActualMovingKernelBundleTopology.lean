import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.VectorBundle.Basic

/-!
# The actual total space of the kernel bundle

The topology here is inherited from the original kernel subset. It is not
defined by a chosen atlas or a bundle core.
-/

namespace Cannas.ActualMovingKernel

open Set Topology

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P : X → E →L[ℝ] E) (U : Set X)

/-- Actual dependent fibres, not a new family of abstract copies. -/
abbrev kernelBundleFiber (b : U) : Type _ :=
  ↥(P b.1).ker

abbrev kernelBundleTotal (F : Type*) :=
  Bundle.TotalSpace F (kernelBundleFiber P U)

/-- Retain the literal base point and the literal ambient vector. -/
def kernelBundlePoint (F : Type*) (q : kernelBundleTotal P U F) : U × E :=
  (q.proj, q.2.1)

/-- The inherited product topology on the actual dependent total space. The
scope is opt-in, to avoid changing general stock bundle instances. -/
scoped instance actualKernelBundleTopology (F : Type*) :
    TopologicalSpace (kernelBundleTotal P U F) :=
  TopologicalSpace.induced (kernelBundlePoint P U F) inferInstance

open scoped Cannas.ActualMovingKernel

theorem kernelBundlePoint_isInducing (F : Type*) :
    IsInducing (kernelBundlePoint P U F) :=
  IsInducing.induced _

theorem kernelBundlePoint_continuous (F : Type*) : Continuous (kernelBundlePoint P U F) :=
  (kernelBundlePoint_isInducing P U F).continuous

theorem kernelBundleProj_continuous (F : Type*) :
    Continuous (fun q : kernelBundleTotal P U F => q.proj) :=
  (kernelBundlePoint_continuous P U F).fst

theorem kernelBundleMk_isInducing (F : Type*) (b : U) :
    IsInducing (@Bundle.TotalSpace.mk U F (kernelBundleFiber P U) b) :=
  (kernelBundlePoint_isInducing P U F).of_comp_iff.mp
    (isInducing_const_prod.mpr (IsInducing.subtypeVal :
      IsInducing (Subtype.val : kernelBundleFiber P U b → E)))

/-- The native bundle total space is literally the dependent version of the
kernel subset, with the same topology in both directions. -/
def kernelBundleAsSubset (F : Type*) :
    kernelBundleTotal P U F ≃ₜ {w : U × E // P w.1.1 w.2 = 0} where
  toFun q := ⟨kernelBundlePoint P U F q, q.2.2⟩
  invFun w := ⟨w.1.1, ⟨w.1.2, w.2⟩⟩
  left_inv := by rintro ⟨b, v, hv⟩; rfl
  right_inv := by rintro ⟨⟨b,v⟩,hv⟩; rfl
  continuous_toFun := (kernelBundlePoint_continuous P U F).subtype_mk _
  continuous_invFun := (kernelBundlePoint_isInducing P U F).continuous_iff.mpr
    continuous_subtype_val

theorem kernelBundleAsSubset_proj (F : Type*) (q : kernelBundleTotal P U F) :
    (kernelBundleAsSubset P U F q).1.1 = q.proj := rfl

end Cannas.ActualMovingKernel
