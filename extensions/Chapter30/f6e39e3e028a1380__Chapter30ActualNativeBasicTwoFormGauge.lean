import CannasHarness.Chapter30ActualNativeBasicClockCoupling
import CannasHarness.Chapter30NativeCouplingContraction

/-! The genuine native derivative of changing a section by a moving
circle phase has a fixed-phase part and a true period-one vertical
part. Basic two-forms annihilate both added slots, so their actual
pullbacks along the two maps really coincide. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3750000
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch30BookCircle Ch30ActualCircleCoupling

variable {E F B P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace E B]
  [TopologicalSpace P] [ChartedSpace F P]
local notation "IB" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IR" => 𝓘(ℝ,ℝ)

private theorem actual_native_stock_gauge_derivative
    (act : SmoothAction StockCircleModel Circle F P) (s₀ s₁ : B→P) (f : B→ℝ) (x : B)
    (hf : MDifferentiableAt IB IR f x) (h₀ : MDifferentiableAt IB IP s₀ x)
    (h : s₁=ᶠ[𝓝 x] fun y=>act.action (actualBookCircleExp (f y)) (s₀ y)) :
    ∃ L : E→L[ℝ]ℝ, ∀ v : E,
      (show E→L[ℝ]F from mfderiv IB IP s₁ x) v=
        L v • actualNativeStockBandOrbitJet (F:=F) act (s₁ x) +
          (show F→L[ℝ]F from mfderiv IP IP (act.action (actualBookCircleExp (f x))) (s₀ x))
            ((show E→L[ℝ]F from mfderiv IB IP s₀ x) v) := by
  let t : B→ℝ := fun y=>f y-f x
  let g := actualBookCircleExp (f x)
  let s : B→P := fun y=>act.action g (s₀ y)
  let z := s x
  let U : ℝ×P→P := fun p=>act.action (actualBookCircleExp p.1) p.2
  let L : E→L[ℝ]ℝ := mfderiv IB IR t x
  let Sd : E→L[ℝ]F := mfderiv IB IP s x
  let J : ℝ→L[ℝ]F := mfderiv IR IP (fun t : ℝ=>U (t,z)) 0
  have ht : t x=0 := sub_self _
  have hs : MDifferentiableAt IB IP s x :=
    ((actual_native_stock_band_action_element_smooth act g).mdifferentiableAt (by simp)).comp x h₀
  have ht' : MDifferentiableAt IB IR t x := hf.sub mdifferentiableAt_const
  have hU : ContMDiff ((IR).prod IP) IP ∞ U :=
    act.smooth.comp ((actual_book_circle_exp_smooth.comp contMDiff_fst).prodMk contMDiff_snd)
  have hQ : s₁=ᶠ[𝓝 x] U∘fun y=>(t y,s y) := by
    filter_upwards [h] with y hy
    change s₁ y=act.action (actualBookCircleExp (f y-f x)) (act.action (actualBookCircleExp (f x)) (s₀ y))
    rw [←act.mul,←actual_book_circle_exp_add,sub_add_cancel]
    exact hy
  have hV : s₁ x=z := h.eq_of_nhds
  refine ⟨L,?_⟩
  intro v
  have hD := mfderiv_comp x (hU.mdifferentiableAt (by simp) (x:=(t x,s x))) (ht'.prodMk hs)
  rw [←hQ.mfderiv_eq (I:=IB) (I':=IP),mfderiv_prodMk ht' hs] at hD
  let D (a : ℝ) : (ℝ×F)→L[ℝ]F := mfderiv ((IR).prod IP) IP U (a,z)
  have hDv : (show E→L[ℝ]F from mfderiv IB IP s₁ x) v=D (t x) (L v,Sd v) :=
    DFunLike.congr_fun hD v
  rw [ht] at hDv
  have hU0 : (fun p : P=>U (0,p))=id :=
    funext fun p=>actual_native_stock_band_orbit_starts act p
  have hId : (show F→L[ℝ]F from mfderiv IP IP (fun p : P=>U (0,p)) z)=ContinuousLinearMap.id ℝ F :=
    (congrArg (fun t : P→P=>(show F→L[ℝ]F from mfderiv IP IP t z)) hU0).trans mfderiv_id
  have hT := mfderiv_prod_eq_add_apply (I:=IR) (I':=IP) (I'':=IP)
    (f:=U) (p:=(0,z)) (v:=(L v,Sd v)) (hU.mdifferentiableAt (by simp))
  change D 0 (L v,Sd v)=J (L v)+
    (show F→L[ℝ]F from mfderiv IP IP (fun p : P=>U (0,p)) z) (Sd v) at hT
  rw [hId,ContinuousLinearMap.id_apply] at hT
  have hsD := mfderiv_comp x
    ((actual_native_stock_band_action_element_smooth act g).mdifferentiableAt (by simp)) h₀
  have hzJ : J 1=actualNativeStockBandOrbitJet (F:=F) act (s₁ x) :=
    congrArg (actualNativeStockBandOrbitJet (F:=F) act) hV.symm
  have hJL : J (L v)=(L v) • J 1 := by rw [←J.map_smul,smul_eq_mul,mul_one]
  rw [hDv,hT,hJL,hzJ]
  exact congrArg (fun q : F=>(L v) • actualNativeStockBandOrbitJet (F:=F) act (s₁ x)+q)
    (DFunLike.congr_fun hsD v)

/-- Two genuine local sections related by a smooth real phase log
induce the same basic two-form at the original base point. -/
theorem actual_native_basic_two_form_gauge
    (act : SmoothAction StockCircleModel Circle F P) (A : Form F P 2)
    (hInv : ∀ g,Form.pullback (act.action g) A=A)
    (hVert : ∀ (p : P) (v : F),Form.eval₂ A p (actualNativeStockBandOrbitJet (F:=F) act p) v=0)
    (s₀ s₁ : B→P) (f : B→ℝ) (x : B)
    (hf : MDifferentiableAt IB IR f x) (h₀ : MDifferentiableAt IB IP s₀ x)
    (h : s₁=ᶠ[𝓝 x] fun y=>act.action (actualBookCircleExp (f y)) (s₀ y)) :
    Form.pullback (E:=E) s₁ A x=Form.pullback (E:=E) s₀ A x := by
  apply book_native_two_form_ext_of_eval (Form.pullback (E:=E) s₁ A)
    (Form.pullback (E:=E) s₀ A) x
  intro u v
  obtain ⟨L,hL⟩ := actual_native_stock_gauge_derivative act s₀ s₁ f x hf h₀ h
  let g := actualBookCircleExp (f x)
  let J : F→L[ℝ]F := mfderiv IP IP (act.action g) (s₀ x)
  let D : E→L[ℝ]F := mfderiv IB IP s₀ x
  let z := s₁ x
  let X₀ := actualNativeStockBandOrbitJet (F:=F) act z
  let B := nativePairContraction (show F [⋀^Fin 2]→L[ℝ]ℝ from A z)
  have hL0 (w₀ : F) : B X₀ w₀=0 :=
    (nativePairContraction_eval _ _ _).trans (hVert z w₀)
  have hR0 (w₀ : F) : B w₀ X₀=0 := by
    rw [show B w₀ X₀= -B X₀ w₀ from nativePairContraction_swap _ _ _,hL0,neg_zero]
  have hG : B (L u • X₀+J (D u)) (L v • X₀+J (D v))=B (J (D u)) (J (D v)) := by
    simp only [map_add,map_smul,add_apply,smul_apply,hL0,hR0,smul_zero,zero_add]
  have hZ : z=act.action g (s₀ x) := h.eq_of_nhds
  have hI := congrArg (fun A : Form F P 2=>Form.eval₂ A (s₀ x) (D u) (D v)) (hInv g)
  rw [book_native_eval_two_form_pullback] at hI
  rw [book_native_eval_two_form_pullback,book_native_eval_two_form_pullback,hL u,hL v]
  calc
    _ = B (L u • X₀+J (D u)) (L v • X₀+J (D v)) := (nativePairContraction_eval _ _ _).symm
    _ = B (J (D u)) (J (D v)) := hG
    _ = Form.eval₂ A z (J (D u)) (J (D v)) := nativePairContraction_eval _ _ _
    _ = _ := (congrArg (fun p=>Form.eval₂ A p (J (D u)) (J (D v))) hZ).trans hI

#print axioms actual_native_basic_two_form_gauge
end CannasHarness.Smooth.Ch30ActualBasicBand
