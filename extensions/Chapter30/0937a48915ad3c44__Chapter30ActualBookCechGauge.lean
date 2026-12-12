import CannasHarness.Chapter30ActualCechNativeScalarDifferential
import CannasHarness.Chapter27ActualLocalPullbackSmooth

/-! Actual smooth gauge differentiation for a period-one
action. The connection is evaluated on the genuine orbit
velocity. The two partial derivatives at the zero clock
are the actual orbit jet and the identity, respectively. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

variable {E F D B P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace G] [ChartedSpace D G] [Group G]
local notation "IB" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,F)
local notation "IG" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem book_native_eval_one_pullback (s : B→P) (A : Form F P 1) (x : B) (v : E) :
    Form.eval₁ (Form.pullback s A) x v=
      Form.eval₁ A (s x) ((show E→L[ℝ]F from mfderiv IB IP s x) v) := by
  unfold Form.eval₁ Form.pullback
  let L : E→L[ℝ]F := mfderiv IB IP s x
  change A (s x) (fun i : Fin 1 => L (![v] i))=A (s x) ![L v]
  congr 1
  funext i
  fin_cases i
  rfl

theorem book_native_gauge_oneForm_eval
    (act : SmoothAction D G F P) (e : ℝ→G) (he : ContMDiff IR IG ∞ e)
    (he0 : e 0=1) (heAdd : ∀ a b,e (a+b)=e a*e b)
    (A : Form F P 1)
    (hInv : ∀ g p (v : F),Form.eval₁ A (act.action g p)
      ((show F→L[ℝ]F from mfderiv IP IP (act.action g) p) v)=Form.eval₁ A p v)
    (hNorm : ∀ p : P,Form.eval₁ A p
      ((show ℝ→L[ℝ]F from mfderiv IR IP (fun t : ℝ => act.action (e t) p) 0) 1)=1)
    (s₀ s₁ : B→P) (f : B→ℝ) (x : B) (hf : MDifferentiableAt IB IR f x)
    (hs : MDifferentiableAt IB IP s₀ x)
    (hGauge : s₁ =ᶠ[𝓝 x] fun y => act.action (e (f y)) (s₀ y)) (v : E) :
    Form.eval₁ (Form.pullback s₁ A) x v-Form.eval₁ (Form.pullback s₀ A) x v=
      (show E→L[ℝ]ℝ from mfderiv IB IR f x) v := by
  let t : B→ℝ := fun y => f y-f x
  let a := e (f x)
  let s : B→P := fun y => act.action a (s₀ y)
  let z := s x
  let U : ℝ×P→P := fun p => act.action (e p.1) p.2
  have ht : t x=0 := sub_self _
  have hAct : ContMDiff IP IP ∞ (act.action a) :=
    act.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hs' : MDifferentiableAt IB IP s x := (hAct.mdifferentiableAt (by simp)).comp x hs
  have ht' : MDifferentiableAt IB IR t x := hf.sub mdifferentiableAt_const
  have hdt : (show E→L[ℝ]ℝ from mfderiv IB IR t x)=mfderiv IB IR f x := by
    change (show E→L[ℝ]ℝ from mfderiv IB IR (f-fun _ => f x) x)=_
    rw [mfderiv_sub hf (mdifferentiableAt_const (c:=f x)),mfderiv_const,sub_zero]
  have hU : ContMDiff ((IR).prod IP) IP ∞ U :=
    act.smooth.comp ((he.comp contMDiff_fst).prodMk contMDiff_snd)
  have hU0 (p : P) : U (0,p)=p := by
    change act.action (e 0) p=p
    rw [he0,act.one]
  have hUcomp : s₁ =ᶠ[𝓝 x] U ∘ fun y => (t y,s y) := by
    filter_upwards [hGauge] with y hy
    change s₁ y=act.action (e (f y-f x)) (act.action (e (f x)) (s₀ y))
    rw [←act.mul,←heAdd,sub_add_cancel]
    exact hy
  let Fd : E→L[ℝ]ℝ := mfderiv IB IR f x
  let Sd : E→L[ℝ]F := mfderiv IB IP s x
  let J : ℝ→L[ℝ]F := mfderiv IR IP (fun t : ℝ => U (t,z)) 0
  have hDer : (show E→L[ℝ]F from mfderiv IB IP s₁ x) v=J (Fd v)+Sd v := by
    have C := mfderiv_comp x (hU.mdifferentiableAt (by simp) (x:=(t x,s x))) (ht'.prodMk hs')
    rw [←hUcomp.mfderiv_eq (I:=IB) (I':=IP),mfderiv_prodMk ht' hs'] at C
    let D : ℝ×F→L[ℝ]F := mfderiv ((IR).prod IP) IP U (t x,z)
    let D0 : ℝ×F→L[ℝ]F := mfderiv ((IR).prod IP) IP U (0,z)
    have Ct : (show E→L[ℝ]F from mfderiv IB IP s₁ x) v=
        D ((show E→L[ℝ]ℝ from mfderiv IB IR t x) v,Sd v) := DFunLike.congr_fun C v
    have htv : (show E→L[ℝ]ℝ from mfderiv IB IR t x) v=Fd v := DFunLike.congr_fun hdt v
    have hD : D=D0 := congrArg (fun r : ℝ =>
      (show ℝ×F→L[ℝ]F from mfderiv ((IR).prod IP) IP U (r,z))) ht
    have Ce := (Ct.trans (congrArg (fun r : ℝ => D (r,Sd v)) htv)).trans
      (congrArg (fun A : ℝ×F→L[ℝ]F => A (Fd v,Sd v)) hD)
    have T := mfderiv_prod_eq_add_apply (I:=IR) (I':=IP) (I'':=IP)
      (f:=U) (p:=(0,z)) (v:=(Fd v,Sd v)) (hU.mdifferentiableAt (by simp))
    have hId : (fun p : P => U (0,p))=id := funext hU0
    have hT0 : (show F→L[ℝ]F from mfderiv IP IP (fun p : P => U (0,p)) z)=
        ContinuousLinearMap.id ℝ F :=
      (congrArg (fun k : P→P => (show F→L[ℝ]F from mfderiv IP IP k z)) hId).trans mfderiv_id
    have Ta : D0 (Fd v,Sd v)=J (Fd v)+
        (show F→L[ℝ]F from mfderiv IP IP (fun p : P => U (0,p)) z) (Sd v) := T
    have Tb := congrArg (fun L : F→L[ℝ]F => J (Fd v)+L (Sd v)) hT0
    exact Ce.trans (Ta.trans Tb)
  have hval : s₁ x=z := by
    change s₁ x=act.action (e (f x)) (s₀ x)
    exact hGauge.eq_of_nhds
  have hAfix : Form.eval₁ A z (Sd v)=Form.eval₁ A (s₀ x)
      ((show E→L[ℝ]F from mfderiv IB IP s₀ x) v) := by
    have hds := mfderiv_comp x (hAct.mdifferentiableAt (by simp) (x:=s₀ x)) hs
    rw [show Sd v=(show F→L[ℝ]F from mfderiv IP IP (act.action a) (s₀ x))
      ((show E→L[ℝ]F from mfderiv IB IP s₀ x) v) from DFunLike.congr_fun hds v]
    exact hInv a (s₀ x) _
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=F) (F:=ℝ) (0:Fin 1)).symm (A z)
  have hL (u : F) : L u=Form.eval₁ A z u := by
    change A z (fun _ => u)=A z ![u]
    congr 1
    funext i
    fin_cases i
    rfl
  have hJ : L (J 1)=1 := (hL _).trans (hNorm z)
  have hJF : J (Fd v)=(Fd v) • J 1 := by rw [← J.map_smul,smul_eq_mul,mul_one]
  rw [book_native_eval_one_pullback,book_native_eval_one_pullback,hval,hDer,hJF,
    ←hL,map_add,map_smul,hJ,hL,hAfix,smul_eq_mul,mul_one,add_sub_cancel_right]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ B] [IsManifold 𝓘(ℝ,F) ∞ P]

/-- Genuine pullback on an open set of the original manifold,
without any extension or smoothness premise on the map outside it. -/
theorem book_native_pullback_smooth_on_open {k : ℕ}
    (A : Form F P k) (hA : A.IsSmooth) (s : B→P) (W : Set B) (hW : IsOpen W)
    (hs : ContMDiffOn IB IP ∞ s W) :
    (Form.pullback s A : Form E B k).IsSmoothOn W := by
  intro q
  let c := chartAt E q
  let g : E→P := s∘c.symm
  let V := c.target∩c.symm ⁻¹' W
  have hV : IsOpen V := c.symm.isOpen_inter_preimage hW
  have hc (y : E) (hy : y∈V) : ContMDiffAt IB IB ∞ c.symm y :=
    (contMDiffOn_chart_symm (I:=IB) (n:=∞) y hy.1).contMDiffAt (c.open_target.mem_nhds hy.1)
  have hS (y : E) (hy : y∈V) : ContMDiffAt IB IP ∞ s (c.symm y) :=
    hs.contMDiffAt (hW.mem_nhds hy.2)
  have hg : ContMDiffOn IB IP ∞ g V := fun y hy => ((hS y hy).comp y (hc y hy)).contMDiffWithinAt
  have he (y : E) (hy : y∈V) : Form.inChart (Form.pullback (E:=E) s A) q y=
      Form.pullback (E:=E) g A y := by
    have D := mfderiv_comp y ((hS y hy).mdifferentiableAt (by simp))
      ((hc y hy).mdifferentiableAt (by simp))
    apply ContinuousAlternatingMap.ext
    intro u
    change (show F [⋀^Fin k]→L[ℝ]ℝ from A (s (c.symm y)))
      (fun i => (show E→L[ℝ]F from mfderiv IB IP s (c.symm y))
        ((show E→L[ℝ]E from mfderiv IB IB c.symm y) (u i)))=
        (show F [⋀^Fin k]→L[ℝ]ℝ from A (s (c.symm y)))
          (fun i => (show E→L[ℝ]F from mfderiv IB IP g y) (u i))
    apply congrArg (show F [⋀^Fin k]→L[ℝ]ℝ from A (s (c.symm y)))
    funext i
    exact (congrArg (fun L : E→L[ℝ]F => L (u i)) D).symm
  have h : ContDiffOn ℝ ∞
      (fun y => (show E [⋀^Fin k]→L[ℝ]ℝ from Form.pullback (E:=E) g A y)) V :=
    fun y hy => (Ch27ActualPullback.actual_local_pullback_contDiffAt A hA g hV hg y hy).contDiffWithinAt
  exact h.congr he

#print axioms book_native_gauge_oneForm_eval
#print axioms book_native_pullback_smooth_on_open
end CannasHarness.Smooth.Ch30NativeChern
