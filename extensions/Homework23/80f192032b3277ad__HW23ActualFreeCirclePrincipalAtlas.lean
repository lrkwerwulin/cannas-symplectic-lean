import CannasHarness.HW23ActualFreeCircleOrbitAtlas

/-! Local smooth principal products over the literal orbit quotient in
its actual finite-dimensional atlas. No pre-existing quotient charts,
arbitrary gauge choices, or Hamiltonian assumptions are required. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 18000
noncomputable section
open Set Function Topology TopologicalSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.HW23
open Smooth.Ch30ActualNativeOrbitWindow

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "IB" => 𝓘(ℝ,B)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] in
theorem hw23CircleOrbitHausdorff [T2Space M] [ContinuousSMul Circle M] : T2Space Q := by
  rw [t2_iff_isClosed_diagonal]
  let q := hw23ActualCircleOrbitClass (M:=M)
  let F := Prod.map q q
  have hq : IsOpenQuotientMap q :=
    MulAction.isOpenQuotientMap_quotientMk (Γ:=Circle) (T:=M)
  have hF : IsOpenQuotientMap F := hq.prodMap hq
  let C : Set (Circle × (M × M)) := {z | z.1 • z.2.2 = z.2.1}
  have hC : IsClosed C := isClosed_eq (continuous_fst.smul (continuous_snd.comp continuous_snd))
    (continuous_fst.comp continuous_snd)
  have he : F ⁻¹' diagonal Q = Prod.snd '' C := by
    ext z
    constructor
    · intro hz
      have hz' : q z.1 = q z.2 := hz
      obtain ⟨a,ha⟩ := Quotient.exact hz'
      exact ⟨(a,z),ha,rfl⟩
    · rintro ⟨⟨a,z⟩,ha,rfl⟩
      exact Quotient.sound ⟨a,ha⟩
  have hh : IsClosed (Prod.snd '' C) :=
    isClosedMap_snd_of_compactSpace (X:=Circle) (Y:=M×M) _ hC
  exact hF.isQuotientMap.isClosed_preimage.mp (he.symm ▸ hh)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] in
theorem hw23CircleOrbitSecondCountable [SecondCountableTopology M] [ContinuousConstSMul Circle M] :
    SecondCountableTopology Q := ContinuousConstSMul.secondCountableTopology

variable [ContinuousConstSMul Circle M]

namespace ActualStockFreeCircleWindow
variable {p : M} (V : ActualStockFreeCircleWindow (E:=E) p)
local instance (U : ActualStockFreeCircleWindow (E:=E) p) : ChartedSpace U.normal U.base :=
  TopologicalSpace.Opens.instChartedSpace (H:=U.normal) U.base
local instance (U : ActualStockFreeCircleWindow (E:=E) p) : ChartedSpace U.normal U.slice :=
  actualNativeTwoOpenLevelsChart (E:=U.normal) U.outer U.slice
local instance (U : ActualStockFreeCircleWindow (E:=E) p) : ChartedSpace E U.target :=
  TopologicalSpace.Opens.instChartedSpace (H:=E) U.target

local instance (U : ActualStockFreeCircleWindow (E:=E) p) : Nonempty U.slice := ⟨U.origin⟩

def orbitOpen : Opens Q :=
  ⟨range V.orbitAnchor, by rw [← image_univ]; exact V.orbitAnchor_open _ isOpen_univ⟩

def orbitOpenEquiv : V.slice ≃ V.orbitOpen :=
  Equiv.ofInjective V.orbitAnchor V.orbitAnchor_injective

theorem target_exact_preimage : (V.target : Set M) = hw23ActualCircleOrbitClass ⁻¹' V.orbitOpen := by
  ext m
  constructor
  · intro hm
    exact ⟨V.orbitCoordinate ⟨m,hm⟩,V.orbitCoordinate_exact ⟨m,hm⟩⟩
  · rintro ⟨x,hx⟩
    have hr : MulAction.orbitRel Circle M (V.sliceSection x) m := Quotient.exact hx
    obtain ⟨a,ha⟩ := hr
    change a • m = V.sliceSection x at ha
    have hh := V.target_invariant a⁻¹ (V.sliceSection x) (V.product (1,x)).property
    change m ∈ V.target
    simpa only [←ha,inv_smul_smul] using hh

variable [FiniteDimensional ℝ E]
  [ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))
    (Quotient (MulAction.orbitRel Circle M))]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) ∞
    (Quotient (MulAction.orbitRel Circle M))]

def smoothAnchor (hV : V.quotientChart ∈ atlas B Q) : Diffeomorph 𝓘(ℝ,V.normal) IB V.slice V.orbitOpen ∞ where
  toEquiv := V.orbitOpenEquiv
  contMDiff_toFun := by
    have hmax := IsManifold.subset_maximalAtlas (I:=IB) (n:=∞) hV
    have hh : ContMDiffOn IB IB ∞ V.quotientChart.symm V.quotientChart.target :=
      contMDiffOn_symm_of_mem_maximalAtlas hmax
    have hm : MapsTo V.encode univ V.quotientChart.target := by
      intro x _
      rw [V.quotientChart_target,V.coordinate_target]
      exact mem_range_self _
    have hs := contMDiffOn_univ.mp (hh.comp V.encode_smooth.contMDiffOn hm)
    apply (ContMDiff.subtypeVal_comp_iff V.orbitOpen _).mp
    change ContMDiff 𝓘(ℝ,V.normal) IB ∞ V.orbitAnchor
    have e : V.orbitAnchor = V.quotientChart.symm ∘ V.encode := by
      funext x
      rw [comp_apply,V.quotientChart_symm_apply]
      exact congrArg V.orbitAnchor
        (V.encode_openEmbedding.toOpenPartialHomeomorph_left_inv V.encode).symm
    rwa [e]
  contMDiff_invFun := by
    have hmax := IsManifold.subset_maximalAtlas (I:=IB) (n:=∞) hV
    have hh : ContMDiffOn IB IB ∞ V.quotientChart V.quotientChart.source :=
      contMDiffOn_of_mem_maximalAtlas hmax
    have hm : MapsTo (Subtype.val : V.orbitOpen → Q) univ V.quotientChart.source := by
      intro q _
      rw [V.quotientChart_source]
      exact q.property
    have hs := hh.comp contMDiff_subtype_val.contMDiffOn hm
    have ht : MapsTo (V.quotientChart ∘ (Subtype.val : V.orbitOpen → Q)) univ V.coordinate.target := by
      intro x hx
      rw [← V.quotientChart_target]
      exact V.quotientChart.map_source (hm hx)
    have e : (V.orbitOpenEquiv.symm : V.orbitOpen → V.slice)
        = V.coordinate.symm ∘ V.quotientChart ∘ Subtype.val := by
      funext x
      obtain ⟨y,hy⟩ := x.property
      have he : (⟨V.orbitAnchor y,mem_range_self y⟩ : V.orbitOpen) = x := Subtype.ext hy
      rw [←he]
      change V.orbitOpenEquiv.symm (V.orbitOpenEquiv y) =
        V.coordinate.symm (V.quotientChart (V.orbitAnchor y))
      rw [Equiv.symm_apply_apply,V.quotientChart_apply_anchor]
      exact (V.encode_openEmbedding.toOpenPartialHomeomorph_left_inv V.encode).symm
    change ContMDiff IB 𝓘(ℝ,V.normal) ∞
      (V.orbitOpenEquiv.symm : V.orbitOpen → V.slice)
    have hs' : ContMDiff IB 𝓘(ℝ,V.normal) ∞
        (V.coordinate.symm ∘ V.quotientChart ∘ (Subtype.val : V.orbitOpen → Q)) :=
      contMDiffOn_univ.mp (V.coordinate_inverse_smooth.comp hs ht)
    rwa [e]

theorem smoothAnchor_val (hV : V.quotientChart ∈ atlas B Q) (x : V.slice) : (V.smoothAnchor hV x).val = V.orbitAnchor x := rfl

def principalProduct (hV : V.quotientChart ∈ atlas B Q) : Diffeomorph ((IC).prod IB) IM (Circle × V.orbitOpen) V.target ∞ := by
  let A : Diffeomorph 𝓘(ℝ,V.normal) IB V.slice V.orbitOpen ∞ := V.smoothAnchor hV
  let F : Diffeomorph ((IC).prod IB) ((IC).prod 𝓘(ℝ,V.normal))
      (Circle × V.orbitOpen) (Circle × V.slice) ∞ :=
    { toEquiv := (Equiv.refl Circle).prodCongr A.toEquiv.symm
      contMDiff_toFun := by
        change ContMDiff ((IC).prod IB) ((IC).prod 𝓘(ℝ,V.normal)) ∞
          (fun z : Circle × V.orbitOpen => (z.1,A.symm z.2))
        exact contMDiff_fst.prodMk (A.symm.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := by
        change ContMDiff ((IC).prod 𝓘(ℝ,V.normal)) ((IC).prod IB) ∞
          (fun z : Circle × V.slice => (z.1,A z.2))
        exact contMDiff_fst.prodMk (A.contMDiff.comp contMDiff_snd) }
  exact F.trans V.product

theorem principalProduct_base (hV : V.quotientChart ∈ atlas B Q) (g : Circle) (q : V.orbitOpen) :
    hw23ActualCircleOrbitClass ((V.principalProduct hV (g,q)).val) = q.val := by
  let x := (V.smoothAnchor hV).symm q
  change hw23ActualCircleOrbitClass ((V.product (g,x)).val) = q.val
  rw [V.image_eq_phaseSection,hw23ActualCircleOrbitClass_smul]
  exact congrArg Subtype.val ((V.smoothAnchor hV).apply_symm_apply q)

theorem principalProduct_equivariant (hV : V.quotientChart ∈ atlas B Q) (a g : Circle) (q : V.orbitOpen) :
    (V.principalProduct hV (a*g,q)).val = a • (V.principalProduct hV (g,q)).val :=
  V.phase a g ((V.smoothAnchor hV).symm q)

theorem principalProduct_baseInverse (hV : V.quotientChart ∈ atlas B Q) (m : V.target) :
    ((V.principalProduct hV).symm m).2.val = hw23ActualCircleOrbitClass m.val := by
  let v := (V.principalProduct hV).symm m
  have he : V.principalProduct hV (v.1,v.2) = m := (V.principalProduct hV).apply_symm_apply m
  exact (V.principalProduct_base hV v.1 v.2).symm.trans
    (congrArg (fun u : V.target => hw23ActualCircleOrbitClass u.val) he)

theorem principalProduct_smoothSection (hV : V.quotientChart ∈ atlas B Q) :
    ContMDiff IB IM ∞ (fun q : V.orbitOpen => (V.principalProduct hV (1,q)).val) :=
  contMDiff_subtype_val.comp ((V.principalProduct hV).contMDiff.comp
    ((contMDiff_const (c:=(1:Circle))).prodMk contMDiff_id))

theorem orbitClass_smooth_on_window (hV : V.quotientChart ∈ atlas B Q) :
    ContMDiff IM IB ∞ (fun m : V.target => hw23ActualCircleOrbitClass m.val) := by
  have hs : ContMDiff IM IB ∞
      (fun m : V.target => ((V.principalProduct hV).symm m).2.val) :=
    contMDiff_subtype_val.comp (contMDiff_snd.comp (V.principalProduct hV).symm.contMDiff)
  have e : (fun m : V.target => hw23ActualCircleOrbitClass m.val) =
      (fun m : V.target => ((V.principalProduct hV).symm m).2.val) :=
    funext (V.principalProduct_baseInverse hV · |>.symm)
  rwa [e]

end ActualStockFreeCircleWindow

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem hw23ActualCircleOrbitProjectionSmooth
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    letI := hw23ActualFreeCircleOrbitChartedSpace h free
    ContMDiff IM IB ∞ (hw23ActualCircleOrbitClass (M:=M)) := by
  letI := hw23ActualFreeCircleOrbitChartedSpace h free
  letI := hw23ActualFreeCircleOrbitIsManifold h free
  intro p
  let V := hw23ChosenFreeCircleWindow h free p
  have hp : p ∈ V.target :=
    (congrArg (fun m : M => m ∈ V.target) V.center).mp (V.product (1,V.origin)).property
  have hV : V.quotientChart ∈ atlas B Q := by
    change V.quotientChart ∈ range (fun U : Σ p : M, ActualStockFreeCircleWindow (E:=E) p => U.2.quotientChart)
    exact ⟨⟨p,V⟩,rfl⟩
  exact (contMDiffAt_subtype_iff (x := (⟨p,hp⟩ : V.target))).mp
    (V.orbitClass_smooth_on_window hV ⟨p,hp⟩)

#print axioms hw23CircleOrbitHausdorff
#print axioms hw23CircleOrbitSecondCountable
#print axioms ActualStockFreeCircleWindow.target_exact_preimage
#print axioms ActualStockFreeCircleWindow.smoothAnchor_val
#print axioms ActualStockFreeCircleWindow.principalProduct_base
#print axioms ActualStockFreeCircleWindow.principalProduct_equivariant
#print axioms ActualStockFreeCircleWindow.principalProduct_baseInverse
#print axioms ActualStockFreeCircleWindow.principalProduct_smoothSection
#print axioms ActualStockFreeCircleWindow.orbitClass_smooth_on_window
#print axioms hw23ActualCircleOrbitProjectionSmooth

end CannasHarness.HW23
