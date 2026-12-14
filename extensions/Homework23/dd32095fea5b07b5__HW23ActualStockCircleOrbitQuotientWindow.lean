import CannasHarness.HW23ActualStockFreeCircleProductWindow
import Mathlib.Topology.Algebra.ConstMulAction

/-! The local slice maps to an actual open subset of the orbit quotient
of M, not to a separate equivalent quotient of a Hamiltonian level.
The native product realizes the ordinary projection and its section. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 65000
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
local notation "Q" => Quotient (MulAction.orbitRel Circle M)

def hw23ActualCircleOrbitClass (x : M) : Q := Quotient.mk (MulAction.orbitRel Circle M) x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] in
theorem hw23ActualCircleOrbitClass_smul (a : Circle) (x : M) :
    hw23ActualCircleOrbitClass (a • x) = hw23ActualCircleOrbitClass x := by
  change Quotient.mk (MulAction.orbitRel Circle M) (a • x) =
    Quotient.mk (MulAction.orbitRel Circle M) x
  apply Quotient.sound
  exact ⟨a,rfl⟩

namespace ActualStockFreeCircleWindow
variable {p : M} (W : ActualStockFreeCircleWindow (E:=E) p)

def orbitAnchor (x : W.slice) : Q := hw23ActualCircleOrbitClass (W.sliceSection x)

theorem orbitAnchor_injective : Injective W.orbitAnchor := by
  intro x y hxy
  have hxy' : hw23ActualCircleOrbitClass (W.sliceSection x) =
      hw23ActualCircleOrbitClass (W.sliceSection y) := hxy
  have hRel : MulAction.orbitRel Circle M (W.sliceSection x) (W.sliceSection y) :=
    Quotient.exact hxy'
  obtain ⟨a,ha⟩ := hRel
  have hF : W.product (a,y) = W.product (1,x) := by
    apply Subtype.ext
    exact (W.image_eq_phaseSection a y).trans ha
  exact (congrArg Prod.snd (W.product.injective hF)).symm

theorem orbitAnchor_continuous : Continuous W.orbitAnchor := by
  have hq : Continuous (hw23ActualCircleOrbitClass (M:=M)) :=
    continuous_quotient_mk' (s := MulAction.orbitRel Circle M)
  exact hq.comp (continuous_subtype_val.comp
    (W.product.continuous.comp (continuous_const.prodMk continuous_id)))

theorem orbitAnchor_range :
    range W.orbitAnchor = hw23ActualCircleOrbitClass '' (W.target : Set M) := by
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨W.sliceSection x,(W.product (1,x)).property,rfl⟩
  · rintro ⟨m,hm,rfl⟩
    obtain ⟨⟨g,x⟩,he⟩ := W.product.surjective ⟨m,hm⟩
    have hs : (W.product (g,x)).val = m := congrArg Subtype.val he
    exact ⟨x,(hw23ActualCircleOrbitClass_smul g (W.sliceSection x)).symm.trans
      (congrArg hw23ActualCircleOrbitClass ((W.image_eq_phaseSection g x).symm.trans hs))⟩

theorem orbitAnchor_image (S : Set W.slice) :
    W.orbitAnchor '' S =
      (hw23ActualCircleOrbitClass ∘ Subtype.val ∘ W.product) ''
        ((univ : Set Circle) ×ˢ S) := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(1,x),⟨mem_univ _,hx⟩,rfl⟩
  · rintro ⟨⟨g,x⟩,hg,rfl⟩
    have hEq : W.orbitAnchor x = hw23ActualCircleOrbitClass ((W.product (g,x)).val) :=
      (hw23ActualCircleOrbitClass_smul g (W.sliceSection x)).symm.trans
        (congrArg hw23ActualCircleOrbitClass (W.image_eq_phaseSection g x).symm)
    exact ⟨x,hg.2,hEq⟩

theorem orbitAnchor_open [ContinuousConstSMul Circle M] : IsOpenMap W.orbitAnchor := by
  intro S hS
  rw [W.orbitAnchor_image S]
  have hq : IsOpenMap (hw23ActualCircleOrbitClass (M:=M)) :=
    (MulAction.isOpenQuotientMap_quotientMk (Γ:=Circle) (T:=M)).isOpenMap
  have hI : IsOpenMap (Subtype.val : W.target → M) := W.target.isOpen.isOpenMap_subtype_val
  exact (hq.comp (hI.comp W.product.toHomeomorph.isOpenMap)) _ (isOpen_univ.prod hS)

theorem orbitAnchor_openEmbedding [ContinuousConstSMul Circle M] :
    IsOpenEmbedding W.orbitAnchor :=
  .of_continuous_injective_isOpenMap W.orbitAnchor_continuous W.orbitAnchor_injective W.orbitAnchor_open

def orbitCoordinate (x : W.target) : W.slice := (W.product.symm x).2

theorem orbitCoordinate_exact (x : W.target) :
    W.orbitAnchor (W.orbitCoordinate x) = hw23ActualCircleOrbitClass x.val := by
  let g := (W.product.symm x).1
  let t := W.orbitCoordinate x
  have hx : W.product (g,t) = x := W.product.apply_symm_apply x
  have h1 : g • W.sliceSection t = x.val :=
    (W.image_eq_phaseSection g t).symm.trans (congrArg Subtype.val hx)
  exact (hw23ActualCircleOrbitClass_smul g (W.sliceSection t)).symm.trans
    (congrArg hw23ActualCircleOrbitClass h1)

theorem orbitCoordinate_section (x : W.slice) :
    W.orbitCoordinate (W.product (1,x)) = x :=
  congrArg Prod.snd (W.product.symm_apply_apply (1,x))

theorem orbitCoordinate_smooth :
    letI : ChartedSpace W.normal W.base := TopologicalSpace.Opens.instChartedSpace (H:=W.normal) W.base
    letI : ChartedSpace W.normal W.slice :=
      actualNativeTwoOpenLevelsChart (E:=W.normal) W.outer W.slice
    letI : ChartedSpace E W.target := TopologicalSpace.Opens.instChartedSpace (H:=E) W.target
    ContMDiff IM 𝓘(ℝ,W.normal) ∞ W.orbitCoordinate := by
  exact contMDiff_snd.comp W.product.symm.contMDiff

theorem section_smooth :
    letI : ChartedSpace W.normal W.base := TopologicalSpace.Opens.instChartedSpace (H:=W.normal) W.base
    letI : ChartedSpace W.normal W.slice :=
      actualNativeTwoOpenLevelsChart (E:=W.normal) W.outer W.slice
    ContMDiff 𝓘(ℝ,W.normal) IM ∞ W.sliceSection := by
  exact contMDiff_subtype_val.comp (W.product.contMDiff.comp
    ((contMDiff_const (c := (1:Circle))).prodMk contMDiff_id))

end ActualStockFreeCircleWindow

#print axioms hw23ActualCircleOrbitClass_smul
#print axioms ActualStockFreeCircleWindow.orbitAnchor_injective
#print axioms ActualStockFreeCircleWindow.orbitAnchor_continuous
#print axioms ActualStockFreeCircleWindow.orbitAnchor_range
#print axioms ActualStockFreeCircleWindow.orbitAnchor_image
#print axioms ActualStockFreeCircleWindow.orbitAnchor_open
#print axioms ActualStockFreeCircleWindow.orbitAnchor_openEmbedding
#print axioms ActualStockFreeCircleWindow.orbitCoordinate_exact
#print axioms ActualStockFreeCircleWindow.orbitCoordinate_section
#print axioms ActualStockFreeCircleWindow.orbitCoordinate_smooth
#print axioms ActualStockFreeCircleWindow.section_smooth

end CannasHarness.HW23
