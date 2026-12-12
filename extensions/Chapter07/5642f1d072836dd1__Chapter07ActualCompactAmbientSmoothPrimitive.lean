import CannasHarness.Chapter07ActualAmbientOneFormDescent
import CannasHarness.Chapter07ActualCompactAmbientPrimitiveCocycle

/-! Compact ambient smooth selection of primitives in its actual
formulation: DO NOT assume the cover, local potentials, global
compatible smooth primitive, or differentiability outside the original
parameter set. The actual ambient open W is given, not a global chart
of an arbitrary compact manifold. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Chapter07ActualCompactAmbientSmoothPrimitive
open Chapter07ActualAmbientOneFormDescent Chapter07ActualCompactAmbientPrimitiveCocycle
open Chapter07ActualCompactConvexCover
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℝ)

/-- The actual pointwise exact two-form is closed at every point of the
given open domain, even though the chosen primitives need no regularity
as a family. -/
theorem closed_slice_of_pointwise_exact (W : Set E) (hW : IsOpen W) (B : E→A₂)
    (hExact : ∃L : E→A₁,ContDiffOn ℝ ∞ L W ∧∀x∈W,extDeriv L x=B x) :
    ∀x∈W,extDeriv B x=0 := by
  obtain ⟨L,hL,hEq⟩:=hExact
  intro x hx
  have hN := hW.mem_nhds hx
  have he : B =ᶠ[𝓝 x] extDeriv L := by
    filter_upwards [hN] with y hy
    exact (hEq y hy).symm
  rw [he.extDeriv_eq]
  exact extDeriv_extDeriv_apply (hL.contDiffAt hN) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)

variable [FiniteDimensional ℝ E]

/-- True parameterized primitive selection near an arbitrary compact
subset of the finite-dimensional ambient domain. Only separate exact
smooth primitives at each original time are assumed. Construct one joint
C∞ family with the original dL=B on one common neighborhood. -/
theorem exists_actual_smooth_primitive_near_compact
    (s : Set ℝ) (hs : IsClosed s) (hCs : Convex ℝ s) (hIs : (interior s).Nonempty)
    (K W : Set E) (hK : IsCompact K) (hW : IsOpen W) (hKW : K⊆W)
    (B : ℝ×E→A₂) (hB : ContDiffOn ℝ ∞ B (s×ˢW))
    (hExact : ∀t∈s,∃L : E→A₁,ContDiffOn ℝ ∞ L W ∧∀x∈W,extDeriv L x=B (t,x)) :
    ∃V : Set E,IsOpen V ∧ K⊆V ∧ V⊆W ∧
      ∃L : ℝ×E→A₁,ContDiffOn ℝ ∞ L (s×ˢV) ∧∀t∈s,∀x∈V,
        extDeriv (fun y=>L (t,y)) x=B (t,x) := by
  have hClosed (t : ℝ) (ht : t∈s) : ∀x∈W,extDeriv (fun y=>B (t,y)) x=0 :=
    closed_slice_of_pointwise_exact W hW (fun y=>B (t,y)) (hExact t ht)
  have hExact' (t : ℝ) (ht : t∈s) :
      ∃L : E→A₁,DifferentiableOn ℝ L W ∧∀x∈W,extDeriv L x=B (t,x) := by
    obtain ⟨L,hL,hE⟩:=hExact t ht
    exact ⟨L,hL.differentiableOn (by simp),hE⟩
  obtain ⟨C,A,G,hA,hDA,hG,hDG,hC⟩:=exists_actual_compact_ambient_primitive_cocycle
    s hs hCs hIs K W hK hW hKW B hB hClosed hExact'
  letI := C.finiteIndex
  let U := fun i=>interior (C.outer i)
  obtain ⟨hVo,hKV,hVC,hCc,hCU⟩:=C.neighborhood_properties
  have hUW : (⋃i,U i)⊆W := iUnion_subset fun i=>interior_subset.trans (C.outer_inside i)
  refine ⟨C.neighborhood,hVo,hKV,hVC.trans (hCU.trans hUW),?_⟩
  exact exists_smooth_ambient_primitive_from_corrected_overlap s hs
    (uniqueDiffOn_convex hCs hIs) C.carrier C.neighborhood hCc hVo hVC U
    (fun _=>isOpen_interior) hCU B A G
    (fun i=>(hA i).mono (fun _ h=>⟨h.1,interior_subset h.2⟩))
    hDA hG hDG hC

#print axioms closed_slice_of_pointwise_exact
#print axioms exists_actual_smooth_primitive_near_compact
end CannasHarness.Chapter07ActualCompactAmbientSmoothPrimitive

