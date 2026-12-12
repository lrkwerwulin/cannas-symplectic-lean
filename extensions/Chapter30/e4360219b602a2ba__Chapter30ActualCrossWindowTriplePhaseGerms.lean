import CannasHarness.Chapter30ActualCrossWindowTriplePhaseDomain

/-! Actual three-window cocycle as a *local germ*. A genuine
open injectivity sheet of the third phase projection compares
the original physical anchors. With a changed third label,
compare against the actual target translation of the composite;
the normalized varying phases still agree. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3750000
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow

variable {G D E K₁ K₂ K₃ L₁ L₂ L₃ M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [TopologicalSpace L₁] [ChartedSpace K₁ L₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂] [TopologicalSpace L₂] [ChartedSpace K₂ L₂]
  [NormedAddCommGroup K₃] [NormedSpace ℝ K₃] [TopologicalSpace L₃] [ChartedSpace K₃ L₃]
local notation "ID" => 𝓘(ℝ,D)
variable {ψ : SmoothAction D G E M} {a₁ : L₁→M} {a₂ : L₂→M} {a₃ : L₃→M}
  {g₁₂ g₂₃ g₁₃ : G} {u : L₁} {v : L₂} {w : L₃}
  (A : ActualCrossWindowPhaseLift (K₁:=K₁) (K₂:=K₂) ψ a₁ a₂ g₁₂ u v)
  (B : ActualCrossWindowPhaseLift (K₁:=K₂) (K₂:=K₃) ψ a₂ a₃ g₂₃ v w)
  (C : ActualCrossWindowPhaseLift (K₁:=K₁) (K₂:=K₃) ψ a₁ a₃ g₁₃ u w)
local notation "U" => actualCrossWindowTripleDomain A B C

theorem actual_cross_window_triple_composed_anchor (x : U) :
    ψ.action (actualCrossWindowTriplePhase A B C x) (a₃ (actualCrossWindowTripleLift A B C x)) =
      ψ.action (g₂₃*g₁₂) (a₁ x.val.val) := by
  let y := actualCrossWindowTripleMiddle A B C x
  have hComm (p q : G) (z : M) : ψ.action p (ψ.action q z)=ψ.action q (ψ.action p z) := by
    rw [←ψ.mul,←ψ.mul,mul_comm p q]
  calc
    ψ.action (actualCrossWindowTriplePhase A B C x) (a₃ (actualCrossWindowTripleLift A B C x)) =
        ψ.action (A.phase x.val) (ψ.action (B.phase y) (a₃ (B.lift y))) := by
      change ψ.action (B.phase y*A.phase x.val) (a₃ (B.lift y))=_
      rw [mul_comm (B.phase y),ψ.mul]
    _=ψ.action (A.phase x.val) (ψ.action g₂₃ (a₂ (A.lift x.val))) :=
      congrArg (ψ.action (A.phase x.val)) (B.original_anchor y)
    _=ψ.action g₂₃ (ψ.action (A.phase x.val) (a₂ (A.lift x.val))) := hComm _ _ _
    _=ψ.action g₂₃ (ψ.action g₁₂ (a₁ x.val.val)) := congrArg (ψ.action g₂₃) (A.original_anchor x.val)
    _=ψ.action (g₂₃*g₁₂) (a₁ x.val.val) := (ψ.mul _ _ _).symm

/-- The genuine local phase and slice equations, both on the
same explicitly available open restriction of the true triple
domain. The correcting map is on the target slice. -/
def ActualCrossWindowTripleGermComparison (s : L₃→L₃) : Prop :=
  ∃ V : Opens U,actualCrossWindowTripleCenter A B C∈V ∧
    ∀ x∈V,
      C.phase (actualCrossWindowTripleDirect A B C x)=actualCrossWindowTriplePhase A B C x ∧
      C.lift (actualCrossWindowTripleDirect A B C x)=s (actualCrossWindowTripleLift A B C x)

theorem actual_cross_window_triple_germ_eventuallyEq (s : L₃→L₃)
    (h : ActualCrossWindowTripleGermComparison A B C s) :
    (fun x : U=>(C.phase (actualCrossWindowTripleDirect A B C x),
        C.lift (actualCrossWindowTripleDirect A B C x))) =ᶠ[𝓝 (actualCrossWindowTripleCenter A B C)]
      (fun x : U=>(actualCrossWindowTriplePhase A B C x,s (actualCrossWindowTripleLift A B C x))) := by
  obtain ⟨V,hV,h⟩ := h
  exact Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds hV) (fun x hx=>Prod.ext (h x hx).1 (h x hx).2)

theorem actual_cross_window_triple_germ_compare_with_target_translation
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun x : G×G=>x.1*x.2))
    (b : G) (s : L₃→L₃) (hs : Continuous s) (hw : s w=w)
    (hTrans : ∀ x,a₃ (s x)=ψ.action b (a₃ x)) (hg : g₁₃=b*(g₂₃*g₁₂))
    (P : Opens (G×L₃)) (hP : ((1:G),w)∈P)
    (hInj : InjOn (fun t : G×L₃=>ψ.action t.1 (a₃ t.2)) (P:Set (G×L₃))) :
    ActualCrossWindowTripleGermComparison A B C s := by
  let p := actualCrossWindowTripleCenter A B C
  let f : U→G×L₃ := fun x=>(C.phase (actualCrossWindowTripleDirect A B C x),
    C.lift (actualCrossWindowTripleDirect A B C x))
  let d : U→G×L₃ := fun x=>(actualCrossWindowTriplePhase A B C x,s (actualCrossWindowTripleLift A B C x))
  have hF : Continuous f :=
    (C.phase_smooth.comp (actual_cross_window_triple_direct_smooth A B C)).continuous.prodMk
      (C.lift_smooth.comp (actual_cross_window_triple_direct_smooth A B C)).continuous
  have hD : Continuous d := (actual_cross_window_triple_phase_smooth A B C hmul).continuous.prodMk
    (hs.comp (actual_cross_window_triple_lift_smooth A B C).continuous)
  have hF₀ : f p=((1:G),w) := by
    change (C.phase (actualCrossWindowTripleDirect A B C p),C.lift (actualCrossWindowTripleDirect A B C p))=(1,w)
    rw [actual_cross_window_triple_direct_center,C.phase_center,C.lift_center]
  have hD₀ : d p=((1:G),w) := by
    change (actualCrossWindowTriplePhase A B C p,s (actualCrossWindowTripleLift A B C p))=(1,w)
    rw [actual_cross_window_triple_phase_center,actual_cross_window_triple_lift_center,hw]
  let V : Opens U := ⟨f⁻¹'(P:Set (G×L₃))∩d⁻¹'(P:Set (G×L₃)),
    (P.isOpen.preimage hF).inter (P.isOpen.preimage hD)⟩
  have hp : p∈V := by
    change f p∈P ∧ d p∈P
    rw [hF₀,hD₀]
    exact ⟨hP,hP⟩
  refine ⟨V,hp,fun x hx=>?_⟩
  have hC : ψ.action (f x).1 (a₃ (f x).2)=ψ.action g₁₃ (a₁ x.val.val) :=
    C.original_anchor (actualCrossWindowTripleDirect A B C x)
  have hB : ψ.action (d x).1 (a₃ (d x).2)=ψ.action g₁₃ (a₁ x.val.val) := calc
    _=ψ.action (actualCrossWindowTriplePhase A B C x) (ψ.action b (a₃ (actualCrossWindowTripleLift A B C x))) :=
      congrArg (ψ.action (actualCrossWindowTriplePhase A B C x)) (hTrans (actualCrossWindowTripleLift A B C x))
    _=ψ.action b (ψ.action (actualCrossWindowTriplePhase A B C x) (a₃ (actualCrossWindowTripleLift A B C x))) := by
      rw [←ψ.mul,←ψ.mul,mul_comm (actualCrossWindowTriplePhase A B C x)]
    _=ψ.action b (ψ.action (g₂₃*g₁₂) (a₁ x.val.val)) :=
      congrArg (ψ.action b) (actual_cross_window_triple_composed_anchor A B C x)
    _=ψ.action g₁₃ (a₁ x.val.val) :=
      (ψ.mul b (g₂₃*g₁₂) (a₁ x.val.val)).symm.trans
        (congrArg (fun k : G=>ψ.action k (a₁ x.val.val)) hg.symm)
  have h := hInj hx.1 hx.2 (hC.trans hB.symm)
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem actual_cross_window_triple_germ_compare_product_label
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun x : G×G=>x.1*x.2))
    (hg : g₁₃=g₂₃*g₁₂) (P : Opens (G×L₃)) (hP : ((1:G),w)∈P)
    (hInj : InjOn (fun t : G×L₃=>ψ.action t.1 (a₃ t.2)) (P:Set (G×L₃))) :
    ActualCrossWindowTripleGermComparison A B C id :=
  actual_cross_window_triple_germ_compare_with_target_translation A B C hmul 1 id
    continuous_id rfl (fun x=>(ψ.one (a₃ x)).symm)
    (by simpa only [one_mul] using hg) P hP hInj

#print axioms actual_cross_window_triple_composed_anchor
#print axioms actual_cross_window_triple_germ_eventuallyEq
#print axioms actual_cross_window_triple_germ_compare_with_target_translation
#print axioms actual_cross_window_triple_germ_compare_product_label
end CannasHarness.Smooth.Ch30ActualCrossWindow
