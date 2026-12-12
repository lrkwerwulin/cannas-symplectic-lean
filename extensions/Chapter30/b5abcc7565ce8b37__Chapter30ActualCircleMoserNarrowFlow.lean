import CannasHarness.Chapter30ActualCircleNarrowMomentBand
import CannasHarness.Chapter30ActualCircleMoserCompleteClock

/-! Restrict the actual complete original comparison flow to the
literal smaller moment product, using the proven conserved moment.
There is a genuine smooth inverse at time 1 via the original
backward flow. No local ODE, inverse or clock equality is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativeCompactFlow

variable {δ ε c : ℝ} {G F Z : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  [IsManifold 𝓘(ℝ,F) ∞ Z] [T2Space Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IK" => ModelWithCorners.prod IH IR
local notation "IP" => 𝓘(ℝ,(F×ℝ)×ℝ)
local notation "IU" => ModelWithCorners.prod IP IR
local notation "N" => Z×nativeMomentInterval δ
local notation "S" => Z×nativeMomentInterval c
local notation "L" => N×ℝ
local notation "W" => S×ℝ

local instance (priority := 10) actualNarrowFlowChart (d : ℝ) :
    ChartedSpace (F×ℝ) (Z×nativeMomentInterval d) :=
  prodChartedSpace F Z ℝ (nativeMomentInterval d)
local instance (priority := 10) actualNarrowFlowSpacetimeChart (d : ℝ) :
    ChartedSpace ((F×ℝ)×ℝ) ((Z×nativeMomentInterval d)×ℝ) :=
  prodChartedSpace (F×ℝ) (Z×nativeMomentInterval d) ℝ ℝ
local instance actualNarrowFlowMani (d : ℝ) : IsManifold IH ∞ (Z×nativeMomentInterval d) := by
  have h : IsManifold (ModelWithCorners.prod 𝓘(ℝ,F) IR) ∞ (Z×nativeMomentInterval d) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h
local instance actualNarrowFlowSpacetimeMani (d : ℝ) :
    IsManifold IP ∞ ((Z×nativeMomentInterval d)×ℝ) := by
  have h : IsManifold IK ∞ ((Z×nativeMomentInterval d)×ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

def actualNativeCircleMoserNarrowSpaceIncl (hc : c≤δ) (q : W) : L :=
  (actualNativeCircleMomentProductIncl hc q.1,q.2)

omit [IsManifold 𝓘(ℝ,F) ∞ Z] [T2Space Z] in
theorem actual_native_circle_moser_narrow_space_incl_smooth (hc : c≤δ) :
    ContMDiff IP IP ∞ (actualNativeCircleMoserNarrowSpaceIncl (Z:=Z) hc) := by
  rw [modelWithCornersSelf_prod]
  exact ((actual_native_circle_moment_product_incl_smooth hc).comp contMDiff_fst).prodMk contMDiff_snd

omit [TopologicalSpace Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [T2Space Z] in
theorem actual_native_circle_moser_narrow_space_incl_injective (hc : c≤δ) :
    Injective (actualNativeCircleMoserNarrowSpaceIncl (Z:=Z) hc) := by
  intro p q hpq
  exact Prod.ext (actual_native_circle_moment_product_incl_injective hc (congrArg Prod.fst hpq))
    (congrArg (Prod.snd : L→ℝ) hpq)

omit [T2Space Z] in
def actualNativeCircleMoserNarrowEval
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ) (q : W×ℝ) : W := by
  let j : W→L := actualNativeCircleMoserNarrowSpaceIncl hc
  let p : L := Φ.eval (j q.1,q.2)
  have he : (p.1.2:ℝ)=(q.1.1.2:ℝ) :=
    actual_native_circle_moser_complete_flow_preserves_moment φ Γ σ P t₀ h Φ (j q.1) q.2
  have hx : |(p.1.2:ℝ)|<c := (congrArg abs he).trans_lt (abs_lt.mpr q.1.1.2.2)
  exact (actualNativeCircleMomentProductRestrict (c:=c) p.1 hx,p.2)

omit [T2Space Z] in
theorem actual_native_circle_moser_narrow_eval_incl
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ) (q : W×ℝ) :
    actualNativeCircleMoserNarrowSpaceIncl hc (actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc q)=
      Φ.eval (actualNativeCircleMoserNarrowSpaceIncl hc q.1,q.2) := by
  exact Prod.ext (Prod.ext rfl (Subtype.ext rfl)) rfl

omit [T2Space Z] in
theorem actual_native_circle_moser_narrow_eval_smooth
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ)
    (hΦ : ContMDiff IU IP ∞ Φ.eval) :
    ContMDiff IU IP ∞ (actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc) := by
  let f := actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc
  let H : W×ℝ→L := fun q => Φ.eval (actualNativeCircleMoserNarrowSpaceIncl hc q.1,q.2)
  have hH : ContMDiff IU IP ∞ H :=
    hΦ.comp ((actual_native_circle_moser_narrow_space_incl_smooth hc).comp contMDiff_fst |>.prodMk contMDiff_snd)
  have ha : ContMDiff IP IH ∞ (Prod.fst : L→N) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have hb : ContMDiff IP IR ∞ (Prod.snd : L→ℝ) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_snd
  have hα : ContMDiff IH 𝓘(ℝ,F) ∞ (Prod.fst : N→Z) := actual_native_cylinder_fst_smooth
  have hβ₀ : ContMDiff IU IR ∞ (fun q : W×ℝ => ((H q).1.2:ℝ)) :=
    (actual_native_cylinder_time_smooth (δ:=δ) (Z:=Z)).comp (ha.comp hH)
  have hβ : ContMDiff IU IR ∞ (fun q => (f q).1.2) :=
    (ContMDiff.subtypeVal_comp_iff (nativeMomentInterval c) _).mp hβ₀
  let IZ := ModelWithCorners.prod 𝓘(ℝ,F) IR
  have hx₀ : ContMDiff IU IZ ∞ (fun q => (f q).1) :=
    (hα.comp (ha.comp hH)).prodMk hβ
  have he : IH=IZ := modelWithCornersSelf_prod
  have hx : ContMDiff IU IH ∞ (fun q => (f q).1) := he.symm ▸ hx₀
  have hF : ContMDiff IU IK ∞ f := hx.prodMk (hb.comp hH)
  have hEq : IP=IK := modelWithCornersSelf_prod
  exact hEq.symm ▸ hF

omit [T2Space Z] in
theorem actual_native_circle_moser_narrow_eval_zero
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ) (q : W) :
    actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc (q,0)=q := by
  apply actual_native_circle_moser_narrow_space_incl_injective hc
  rw [actual_native_circle_moser_narrow_eval_incl,Φ.zero]

theorem actual_native_circle_moser_narrow_eval_add
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ) (q : W) (s t : ℝ) :
    actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc (q,s+t)=
      actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc
        (actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc (q,s),t) := by
  apply actual_native_circle_moser_narrow_space_incl_injective hc
  have ht := Φ.time_add (actualNativeCircleMoserNarrowSpaceIncl hc q) t s
  rw [add_comm t s] at ht
  simpa only [actual_native_circle_moser_narrow_eval_incl] using ht

omit [T2Space Z] in
theorem actual_native_circle_moser_narrow_clock
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ) (hcε : c≤ε/4)
    (q : W) (hq : q.2∈Ioo (-1/4:ℝ) (5/4)) (s : ℝ)
    (hs : q.2+s∈Ioo (-1/4:ℝ) (5/4)) :
    (actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc (q,s)).2=q.2+s :=
  actual_native_circle_moser_complete_flow_clock_translation φ Γ σ P t₀ h Φ
    (actualNativeCircleMoserNarrowSpaceIncl hc q) ((abs_lt.mpr q.1.2.2).le.trans hcε) hq s hs

omit [T2Space Z] in
theorem actual_native_circle_moser_narrow_moment
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ) (q : W) (t : ℝ) :
    (((actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc (q,t)).1.2):ℝ)=(q.1.2:ℝ) :=
  actual_native_circle_moser_complete_flow_preserves_moment φ Γ σ P t₀ h Φ
    (actualNativeCircleMoserNarrowSpaceIncl hc q) t

theorem actual_native_circle_moser_narrow_equivariant
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ) (g : G) (q : W) (t : ℝ) :
    let a := (actualNativeCircleMoserSuspendedAction (δ:=c) φ).action g
    actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc (a q,t)=
      a (actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc (q,t)) := by
  dsimp only
  let a : W→W := (actualNativeCircleMoserSuspendedAction (δ:=c) φ).action g
  let b : L→L := (actualNativeCircleMoserSuspendedAction (δ:=δ) φ).action g
  let j := actualNativeCircleMoserNarrowSpaceIncl (Z:=Z) hc
  let Q := actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc
  have hj (p : W) : j (a p)=b (j p) := rfl
  have hJ (p : W) (s : ℝ) : j (Q (p,s))=Φ.eval (j p,s) :=
    actual_native_circle_moser_narrow_eval_incl φ Γ σ P t₀ h Φ hc (p,s)
  apply actual_native_circle_moser_narrow_space_incl_injective hc
  change j (Q (a q,t))=j (a (Q (q,t)))
  rw [hJ,hj,hj,hJ]
  exact actual_native_complete_flow_equivariant (actualNativeCircleMoserSuspendedAction φ)
    (actualNativeCircleMoserSuspension φ Γ σ P t₀ h) Φ
    (actual_native_circle_moser_suspension_equivariant φ Γ σ P t₀ h) g (j q) t

/-- These are both literal endpoint maps on exactly the same
whole narrow cylindrical moment band. -/
def actualNativeCircleMoserEndpointDiffeomorph
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ) (hcε : c≤ε/4)
    (hΦ : ContMDiff IU IP ∞ Φ.eval) : Diffeomorph IH IH S S ∞ := by
  let Q := actualNativeCircleMoserNarrowEval φ Γ σ P t₀ h Φ hc
  let f : S→S := fun p => (Q ((p,0),1)).1
  let g : S→S := fun p => (Q ((p,1),-1)).1
  have hF (p : S) : Q ((p,0),1)=(f p,1) := by
    refine Prod.ext ?_ ?_
    · rfl
    · simpa using actual_native_circle_moser_narrow_clock φ Γ σ P t₀ h Φ hc hcε (p,0)
        (by norm_num) 1 (by norm_num)
  have hG (p : S) : Q ((p,1),-1)=(g p,0) := by
    refine Prod.ext ?_ ?_
    · rfl
    · simpa using actual_native_circle_moser_narrow_clock φ Γ σ P t₀ h Φ hc hcε (p,1)
        (by norm_num) (-1) (by norm_num)
  have hQadd (p : W) (s t : ℝ) : Q (p,s+t)=Q (Q (p,s),t) :=
    actual_native_circle_moser_narrow_eval_add φ Γ σ P t₀ h Φ hc p s t
  have hQzero (p : W) : Q (p,0)=p :=
    actual_native_circle_moser_narrow_eval_zero φ Γ σ P t₀ h Φ hc p
  have hfg (p : S) : f (g p)=p := by
    change (Q ((g p,0),1)).1=p
    rw [←hG p,←hQadd,neg_add_cancel,hQzero]
  have hgf (p : S) : g (f p)=p := by
    change (Q ((f p,1),-1)).1=p
    rw [←hF p,←hQadd,add_neg_cancel,hQzero]
  have hQ : ContMDiff IU IP ∞ Q := actual_native_circle_moser_narrow_eval_smooth φ Γ σ P t₀ h Φ hc hΦ
  have hα : ContMDiff IP IH ∞ (Prod.fst : W→S) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have hF₀ (t : ℝ) : ContMDiff IH IP ∞ (fun p : S => (p,t)) := by
    have he : IP=IK := modelWithCornersSelf_prod
    rw [he]
    exact contMDiff_id.prodMk contMDiff_const
  have hF₁ (t s : ℝ) : ContMDiff IH IU ∞ (fun p : S => ((p,t),s)) :=
    (hF₀ t).prodMk contMDiff_const
  exact ⟨⟨f,g,hgf,hfg⟩,hα.comp (hQ.comp (hF₁ 0 1)),hα.comp (hQ.comp (hF₁ 1 (-1)))⟩

theorem actual_native_circle_moser_endpoint_moment_equivariant
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (hc : c≤δ) (hcε : c≤ε/4)
    (hΦ : ContMDiff IU IP ∞ Φ.eval) :
    let e : Diffeomorph IH IH S S ∞ := actualNativeCircleMoserEndpointDiffeomorph φ Γ σ P t₀ h Φ hc hcε hΦ
    (∀ p : S, ((e p).2:ℝ)=(p.2:ℝ)) ∧
      ∀ (g : G) (p : S), e (φ.action g p.1,p.2)=(φ.action g (e p).1,(e p).2) := by
  dsimp only
  refine ⟨fun p => actual_native_circle_moser_narrow_moment φ Γ σ P t₀ h Φ hc (p,0) 1,?_⟩
  intro g p
  exact congrArg Prod.fst (actual_native_circle_moser_narrow_equivariant φ Γ σ P t₀ h Φ hc g (p,0) 1)

#print axioms actual_native_circle_moser_narrow_eval_smooth
#print axioms actual_native_circle_moser_narrow_clock
#print axioms actual_native_circle_moser_narrow_equivariant
#print axioms actualNativeCircleMoserEndpointDiffeomorph
#print axioms actual_native_circle_moser_endpoint_moment_equivariant
end CannasHarness.Smooth.Ch30ActualCircleCoupling
