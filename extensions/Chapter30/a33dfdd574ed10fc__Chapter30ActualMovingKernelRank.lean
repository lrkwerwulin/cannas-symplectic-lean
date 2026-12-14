import CannasHarness.Chapter30ActualMovingKernelSmoothChart
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Actual rank of a continuously moving projected kernel

A continuous idempotent family has locally constant kernel rank in the inherited
topology of its base set, with no openness or local connectedness assumed of that set.
The rank is cardinal-valued, not a finite-rank convention hiding infinite rank.
-/

namespace Cannas.ActualMovingKernel

universe v

open Set

variable {X : Type*} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P : X → E →L[ℝ] E) (U : Set X)

/-- On the very same unit window used for the actual chart, the exact kernel
of the moving projection has the same rank as the fixed reference kernel. -/
theorem kernelRank_same_window (a : X) (ha : a ∈ U)
    (idem : ∀ z ∈ U, P z * P z = P z) {x : X}
    (hx : x ∈ kernelWindow P U a) :
    Module.rank ℝ (P x).ker = Module.rank ℝ (P a).ker :=
  (projectionTransport_kernelEquiv (P x) (P a) (idem x hx.1) (idem a ha)
    hx.2).toLinearEquiv.rank_eq.symm

variable [TopologicalSpace X] [CompleteSpace E]

/-- Only operator-norm continuity on U is required. The base of this result
is the actual subspace U, which need not be open or connected. -/
theorem kernelRank_isLocallyConstant (hP : ContinuousOn P U)
    (idem : ∀ z ∈ U, P z * P z = P z) :
    IsLocallyConstant (fun z : U => Module.rank ℝ (P z.1).ker) := by
  have cP : Continuous (U.restrict P) :=
    continuousOn_iff_continuous_restrict.mp hP
  refine (IsLocallyConstant.iff_exists_open _).2 (fun a => ?_)
  let T : U → E →L[ℝ] E := fun z => kernelTransport P a.1 z.1
  have cT : Continuous T := by
    change Continuous (fun z : U =>
      U.restrict P z * P a.1 + (1 - U.restrict P z) * (1 - P a.1))
    exact (cP.mul continuous_const).add ((continuous_const.sub cP).mul continuous_const)
  let W : Set U := {z | IsUnit (T z)}
  have op : IsOpen W := Units.isOpen.preimage cT
  refine ⟨W, op, (kernelWindow_center P U a.1 a.2 (idem a.1 a.2)).2, ?_⟩
  intro z hz
  exact kernelRank_same_window P U a.1 a.2 idem ⟨z.2,hz⟩

/-- The locus of a prescribed true cardinal rank is clopen in the actual base. -/
theorem kernelRank_stratum_isClopen (hP : ContinuousOn P U)
    (idem : ∀ z ∈ U, P z * P z = P z) (r : Cardinal.{v}) :
    IsClopen {z : U | Module.rank ℝ (P z.1).ker = r} :=
  (kernelRank_isLocallyConstant P U hP idem).isClopen_fiber r

theorem kernelRank_eq_on_component (hP : ContinuousOn P U)
    (idem : ∀ z ∈ U, P z * P z = P z) {a z : U} (hz : z ∈ connectedComponent a) :
    Module.rank ℝ (P z.1).ker = Module.rank ℝ (P a.1).ker :=
  (kernelRank_isLocallyConstant P U hP idem).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hz mem_connectedComponent

/-- The natural-valued finrank is also locally constant, so on a
finite-dimensional ambient space the genuine normal fibre dimension is locally constant. -/
theorem kernelFinrank_isLocallyConstant (hP : ContinuousOn P U)
    (idem : ∀ z ∈ U, P z * P z = P z) :
    IsLocallyConstant (fun z : U => Module.finrank ℝ (P z.1).ker) :=
  (kernelRank_isLocallyConstant P U hP idem).comp Cardinal.toNat

theorem kernelFinrank_eq_on_component (hP : ContinuousOn P U)
    (idem : ∀ z ∈ U, P z * P z = P z) {a z : U} (hz : z ∈ connectedComponent a) :
    Module.finrank ℝ (P z.1).ker = Module.finrank ℝ (P a.1).ker :=
  congrArg Cardinal.toNat (kernelRank_eq_on_component P U hP idem hz)

end Cannas.ActualMovingKernel
