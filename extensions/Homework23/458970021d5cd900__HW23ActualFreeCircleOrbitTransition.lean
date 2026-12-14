import CannasHarness.HW23ActualStockCircleOrbitQuotientWindow

/-! Genuine orbit-space transitions and principal gauge. The base overlap
is computed in the original manifold and detected exactly by quotient
equality. Neither formula chooses a circle element relating two points. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.HW23
open Smooth.Ch30ActualNativeOrbitWindow

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)

namespace ActualStockFreeCircleWindow
variable {p r t : M} (V : ActualStockFreeCircleWindow (E:=E) p)
  (W : ActualStockFreeCircleWindow (E:=E) r)
  (Z : ActualStockFreeCircleWindow (E:=E) t)
local instance (U : ActualStockFreeCircleWindow (E:=E) p) : ChartedSpace U.normal U.base :=
  TopologicalSpace.Opens.instChartedSpace (H:=U.normal) U.base
local instance (U : ActualStockFreeCircleWindow (E:=E) p) : ChartedSpace U.normal U.slice :=
  actualNativeTwoOpenLevelsChart (E:=U.normal) U.outer U.slice
local instance (U : ActualStockFreeCircleWindow (E:=E) p) : ChartedSpace E U.target :=
  TopologicalSpace.Opens.instChartedSpace (H:=E) U.target

def overlap : Opens V.slice :=
  ⟨V.sliceSection ⁻¹' (W.target : Set M), W.target.isOpen.preimage V.section_smooth.continuous⟩

theorem mem_overlap_iff (x : V.slice) :
    x ∈ V.overlap W ↔ V.orbitAnchor x ∈ range W.orbitAnchor := by
  constructor
  · intro hx
    rw [W.orbitAnchor_range]
    exact ⟨V.sliceSection x,hx,rfl⟩
  · rintro ⟨y,hy⟩
    have he : hw23ActualCircleOrbitClass (W.sliceSection y) =
        hw23ActualCircleOrbitClass (V.sliceSection x) := hy
    have hr : MulAction.orbitRel Circle M (W.sliceSection y) (V.sliceSection x) :=
      Quotient.exact he
    obtain ⟨a,ha⟩ := hr
    change V.sliceSection x ∈ W.target
    change a • V.sliceSection x = W.sliceSection y at ha
    have hh := W.target_invariant a⁻¹ (W.sliceSection y) (W.product (1,y)).property
    simpa only [←ha,inv_smul_smul] using hh

def overlapLift (x : V.overlap W) : W.target :=
  ⟨V.sliceSection x.val,x.property⟩

theorem overlapLift_smooth :
    ContMDiff 𝓘(ℝ,V.normal) IM ∞ (V.overlapLift W) := by
  apply (ContMDiff.subtypeVal_comp_iff W.target _).mp
  exact V.section_smooth.comp contMDiff_subtype_val

def transition (x : V.overlap W) : W.slice :=
  W.orbitCoordinate (V.overlapLift W x)

def gauge (x : V.overlap W) : Circle :=
  (W.product.symm (V.overlapLift W x)).1

theorem transition_smooth :
    ContMDiff 𝓘(ℝ,V.normal) 𝓘(ℝ,W.normal) ∞ (V.transition W) :=
  W.orbitCoordinate_smooth.comp (V.overlapLift_smooth W)

theorem gauge_smooth : ContMDiff 𝓘(ℝ,V.normal) IC ∞ (V.gauge W) :=
  contMDiff_fst.comp (W.product.symm.contMDiff.comp (V.overlapLift_smooth W))

theorem transition_anchor (x : V.overlap W) :
    W.orbitAnchor (V.transition W x) = V.orbitAnchor x.val :=
  W.orbitCoordinate_exact (V.overlapLift W x)

theorem transition_onto_overlap (x : V.overlap W) : V.transition W x ∈ W.overlap V :=
  (W.mem_overlap_iff V _).mpr ⟨x.val,V.transition_anchor W x |>.symm⟩

theorem transition_inverse (x : V.overlap W) :
    W.transition V ⟨V.transition W x,V.transition_onto_overlap W x⟩ = x.val :=
  V.orbitAnchor_injective ((W.transition_anchor V _).trans (V.transition_anchor W _))

theorem transition_cocycle (x : V.overlap W) (hx : x.val ∈ V.overlap Z) :
    ∃ hy : V.transition W x ∈ W.overlap Z,
      W.transition Z ⟨V.transition W x,hy⟩ = V.transition Z ⟨x.val,hx⟩ := by
  have hy : V.transition W x ∈ W.overlap Z := (W.mem_overlap_iff Z _).mpr
    ((V.transition_anchor W x).symm ▸ (V.mem_overlap_iff Z x.val).mp hx)
  refine ⟨hy,Z.orbitAnchor_injective ?_⟩
  exact (W.transition_anchor Z _).trans
    ((V.transition_anchor W x).trans (V.transition_anchor Z ⟨x.val,hx⟩).symm)

theorem gauge_section (x : V.overlap W) :
    V.gauge W x • W.sliceSection (V.transition W x) = V.sliceSection x.val := by
  change V.gauge W x • W.sliceSection (V.transition W x) = (V.overlapLift W x).val
  rw [← W.image_eq_phaseSection]
  exact congrArg Subtype.val (W.product.apply_symm_apply (V.overlapLift W x))

theorem product_transition (x : V.overlap W) (g : Circle) :
    (W.product (g*V.gauge W x,V.transition W x)).val = (V.product (g,x.val)).val := by
  rw [W.image_eq_phaseSection,V.image_eq_phaseSection,mul_smul,V.gauge_section]

theorem gauge_cocycle (x : V.overlap W) (hx : x.val ∈ V.overlap Z) :
    ∃ hy : V.transition W x ∈ W.overlap Z,
      V.gauge Z ⟨x.val,hx⟩ = V.gauge W x * W.gauge Z ⟨V.transition W x,hy⟩ := by
  obtain ⟨hy,he⟩ := V.transition_cocycle W Z x hx
  refine ⟨hy,?_⟩
  let y : W.overlap Z := ⟨V.transition W x,hy⟩
  let z : V.overlap Z := ⟨x.val,hx⟩
  have hval : (Z.product (V.gauge Z z,V.transition Z z)).val =
      (Z.product (V.gauge W x * W.gauge Z y,W.transition Z y)).val := by
    calc
      _ = V.sliceSection x.val := (Z.image_eq_phaseSection _ _).trans (V.gauge_section Z z)
      _ = (W.product (V.gauge W x,y.val)).val :=
        ((W.image_eq_phaseSection _ _).trans (V.gauge_section W x)).symm
      _ = _ := (W.product_transition Z y (V.gauge W x)).symm
  exact congrArg Prod.fst (Z.product.injective (Subtype.ext hval))

end ActualStockFreeCircleWindow

#print axioms ActualStockFreeCircleWindow.mem_overlap_iff
#print axioms ActualStockFreeCircleWindow.overlapLift_smooth
#print axioms ActualStockFreeCircleWindow.transition_smooth
#print axioms ActualStockFreeCircleWindow.gauge_smooth
#print axioms ActualStockFreeCircleWindow.transition_anchor
#print axioms ActualStockFreeCircleWindow.transition_onto_overlap
#print axioms ActualStockFreeCircleWindow.transition_inverse
#print axioms ActualStockFreeCircleWindow.transition_cocycle
#print axioms ActualStockFreeCircleWindow.gauge_section
#print axioms ActualStockFreeCircleWindow.product_transition
#print axioms ActualStockFreeCircleWindow.gauge_cocycle

end CannasHarness.HW23
